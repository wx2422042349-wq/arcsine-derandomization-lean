"""Generate Lean certificates for one-dimensional worst-case bounds of a stepsize block.

Statement proved in Lean (for a fixed block h_0..h_{n-1} and class GradClass m M):
    g(0) = 0, x_0 = 1, x_{k+1} = x_k - h_k g(x_k)   ==>   -B <= x_n <= B.

Method.  The samples (0, 0), (x_k, g(x_k)) must be pairwise comparable.  We branch on the
order of pairs of abscissae (`le_total`), and at every node solve an *exact* LP.  A leaf is
either infeasible (Farkas multipliers) or has optimum <= B (dual multipliers).  The Lean file
contains only the case tree and, at every leaf, one `linear_combination` line whose
coefficients are the multipliers; Lean never searches.

Usage:  python3 gen_block_cert.py            (writes ../Arcsine/Cert/*.lean)
"""
from fractions import Fraction as F
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exactlp import Q2, dual_bound, farkas_infeasible  # noqa: E402

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "Arcsine", "Cert")


# ---------- number formatting ----------
def frac(q):
    q = F(q)
    if q.denominator == 1:
        return str(q.numerator) if q >= 0 else f"({q.numerator})"
    return f"({q.numerator}/{q.denominator})"


def num(v):
    """Lean text of a field element (uses the variable `r` for sqrt 2)."""
    if isinstance(v, Q2):
        if v.b == 0:
            return frac(v.a)
        return f"({frac(v.a)} + {frac(v.b)} * r)"
    return frac(v)


# ---------- affine forms: dict symbol -> coefficient, '' is the constant ----------
def fadd(f, g, c=1):
    out = dict(f)
    for k, v in g.items():
        nv = out.get(k, 0) + c * v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def fscale(f, c):
    return {k: c * v for k, v in f.items() if c * v != 0}


class Block:
    def __init__(self, name, steps, step_txt, m, M, m_txt, M_txt, bound, use_r=False):
        self.name, self.steps, self.step_txt = name, steps, step_txt
        self.m, self.M, self.m_txt, self.M_txt = m, M, m_txt, M_txt
        self.bound, self.use_r = bound, use_r
        self.n = n = len(steps)
        self.one = (Q2(1) if use_r else F(1))
        # point 0 is the origin; point k >= 1 is (x_{k-1}, g x_{k-1})
        self.xtxt = ["0"] + [f"x{k}" for k in range(n)]
        self.gtxt = ["g 0"] + [f"g x{k}" for k in range(n)]
        self.X = [{}] + [{f"x{k}": self.one} for k in range(n)]
        self.G = [{g: self.one} for g in self.gtxt]
        # defining equalities  symbol = rhs
        self.eqs = [("hg0", "g 0", {})]
        self.eqs.append(("e0", "x0", {"": self.one}))
        for k in range(1, n + 1):
            rhs = fadd({f"x{k-1}": self.one}, {f"g x{k-1}": self.one}, -steps[k - 1])
            self.eqs.append((f"e{k}", f"x{k}", rhs))
        self.elim = list(reversed(self.eqs))       # x_n, ..., x_0, g 0
        self.vars = [f"g x{k}" for k in range(n)]
        self.leaves = self.infeasible = self.branches = 0

    def reduce(self, f):
        f = dict(f)
        for _, s, rhs in self.elim:
            if s in f:
                c = f.pop(s)
                f = fadd(f, rhs, c)
        return f

    def facts(self, a, b):
        """Hypotheses available once X_a <= X_b is decided: (name, lhs, rhs)."""
        dX = fadd(self.X[b], self.X[a], -1)
        dG = fadd(self.G[b], self.G[a], -1)
        return [(f"o{a}_{b}", self.X[a], self.X[b]),
                (f"p{a}_{b}", fscale(dX, self.m), dG),
                (f"q{a}_{b}", dG, fscale(dX, self.M))]

    def lp(self, hyps):
        rows, rhs = [], []
        zero = self.one * 0
        for _, l, r_ in hyps:
            d = self.reduce(fadd(l, r_, -1))          # d(z) <= 0
            rows.append([d.get(v, zero) for v in self.vars])
            rhs.append(zero - d.get("", zero))
        return rows, rhs

    # ----- one leaf: emit the linear_combination -----
    def certificate(self, hyps, lam, gl, gr, ind):
        used = [(h, c) for h, c in zip(hyps, lam) if c != 0]
        V = fadd(gl, gr, -1)
        for (_, l, r_), c in used:
            V = fadd(V, fadd(l, r_, -1), -c)
        mus = []
        for name, s, rhs in self.elim:
            if s in V:
                mu = V[s]
                mus.append((name, mu))
                V = fadd(V, fadd({s: self.one}, rhs, -1), -mu)
        assert set(V) <= {""}, V
        const = V.get("", self.one * 0)
        assert const <= 0, const
        lines = []
        if not self.use_r:
            terms = [f"{num(c)} * {h[0]}" for h, c in used] + [f"{num(mu)} * {nm}" for nm, mu in mus]
            lines.append(ind + "linear_combination " + " + ".join(terms))
            return lines
        # Q(sqrt 2): products are formed explicitly, r*r = 2 is used with an explicit multiplier
        tn = []
        for i, (h, c) in enumerate(used):
            lines.append(ind + f"have t{i} := mul_nonneg (show (0:ℝ) ≤ {num(c)} by linarith) "
                               f"(sub_nonneg.2 {h[0]})")
            tn.append(f"t{i}")
        rho = -const
        if rho != 0:
            lines.append(ind + f"have tr : (0:ℝ) ≤ {num(rho)} := by linarith")
            tn.append("tr")
        # multiplier of (r*r - 2): the r^2-part of  goal + sum lam*(rhs-lhs) + rho - sum mu*(eq)
        W = {}

        def acc(coef, form, sgn):
            for s, v in form.items():
                c2 = Q2.lift(coef).b * Q2.lift(v).b * sgn
                if c2 != 0:
                    W[s] = W.get(s, 0) + c2
        for (_, l, r_), c in used:
            acc(c, fadd(r_, l, -1), 1)
        for (name, mu) in mus:
            _, s, rhs = next(e for e in self.eqs if e[0] == name)
            acc(mu, fadd({s: self.one}, rhs, -1), -1)
        wtxt = " + ".join(f"{frac(v)} * {s}" if s else frac(v) for s, v in W.items() if v != 0) or "0"
        terms = tn + [f"{num(mu)} * {nm}" for nm, mu in mus] + [f"({wtxt}) * hr2"]
        lines.append(ind + "linear_combination " + " + ".join(terms))
        return lines

    # ----- recursive case tree -----
    def node(self, decided, hyps, gl, gr, pairs, ind):
        rows, rhs = self.lp(hyps)
        lam = farkas_infeasible(rows, rhs)
        if lam is not None:
            self.infeasible += 1
            out = [ind + "exfalso",
                   ind + "have hc : (1:ℝ) ≤ 0 := by"]
            out += self.certificate(hyps, lam, {"": self.one}, {}, ind + "  ")
            out.append(ind + "norm_num at hc")
            return out
        obj = self.reduce(fadd(gl, gr, -1))            # want obj(z) <= 0
        zero = self.one * 0
        res = dual_bound(rows, rhs, [obj.get(v, zero) for v in self.vars])
        if res[0] == "opt" and res[2] + obj.get("", zero) <= 0:
            self.leaves += 1
            return self.certificate(hyps, res[1], gl, gr, ind)
        rest = [p for p in pairs if p not in decided and (p[1], p[0]) not in decided]
        assert rest, "no certificate and nothing left to branch on"
        a, b = rest[0]
        self.branches += 1
        out = [ind + f"rcases le_total {self.xtxt[a]} {self.xtxt[b]} with o{a}_{b} | o{b}_{a}"]
        for (u, v) in ((a, b), (b, a)):
            out.append(ind + f"· obtain ⟨p{u}_{v}, q{u}_{v}⟩ := hg {self.xtxt[u]} {self.xtxt[v]} o{u}_{v}")
            out += self.node(decided | {(u, v)}, hyps + self.facts(u, v), gl, gr, pairs, ind + "  ")
        return out

    def lemma(self, which):
        n = self.n
        xn = {f"x{n}": self.one}
        B = {"": self.one * self.bound}
        if which == "upper":
            gl, gr, goal = xn, B, f"x{n} ≤ {num(self.bound)}"
        else:
            gl, gr, goal = fscale(B, -1), xn, f"-{num(self.bound)} ≤ x{n}"
        pairs = [(a, b) for b in range(1, n + 1) for a in range(b)]
        rparams = " (r : ℝ) (hr2 : r * r = 2) (hr0 : 0 < r)" if self.use_r else ""
        xs = " ".join(f"x{k}" for k in range(n + 1))
        eqs = " ".join(
            ["(e0 : x0 = 1)"] +
            [f"(e{k} : x{k} = x{k-1} - {self.step_txt[k-1]} * g x{k-1})" for k in range(1, n + 1)])
        out = [f"theorem {self.name}_{which}{rparams} (g : ℝ → ℝ)",
               f"    (hg : GradClass {self.m_txt} {self.M_txt} g) (hg0 : g 0 = 0)",
               f"    ({xs} : ℝ) {eqs} :",
               f"    {goal} := by"]
        ind = "  "
        if self.use_r:
            out.append(ind + "have hrlo : (1.41421356 : ℝ) < r := by nlinarith")
            out.append(ind + "have hrhi : r < (1.41421357 : ℝ) := by nlinarith")
        out.append(ind + "have o0_1 : (0:ℝ) ≤ x0 := by rw [e0]; norm_num")
        out.append(ind + "obtain ⟨p0_1, q0_1⟩ := hg 0 x0 o0_1")
        self.leaves = self.infeasible = self.branches = 0
        out += self.node(frozenset({(0, 1)}), self.facts(0, 1), gl, gr, pairs, ind)
        stats = (self.leaves, self.infeasible, self.branches)
        return out, stats


def write(fname, header, blocks):
    text = [header]
    summary = []
    for blk in blocks:
        for which in ("upper", "lower"):
            lines, stats = blk.lemma(which)
            summary.append((blk.name, which, stats))
            text.append(f"/-- 自动生成：{stats[0]} 个对偶证书叶子、{stats[1]} 个 Farkas 不可行叶子、"
                        f"{stats[2]} 次分支。 -/")
            text += lines
            text.append("")
    text.append("end Arcsine.Cert")
    with open(os.path.join(OUT, fname), "w") as fh:
        fh.write("\n".join(text) + "\n")
    return summary


HEADER = """import Arcsine.Basic

/-!
# {title}

**本文件由 `scripts/gen_block_cert.py` 自动生成，请勿手改。**
每个叶子只有一条 `linear_combination`，其系数是 Python 端用精确算术（`Fraction`{field}）
解线性规划得到的对偶 / Farkas 乘子；Lean 只做环恒等式与数值符号的核对。
-/

set_option maxHeartbeats 400000

namespace Arcsine.Cert
"""

if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    four = [F(214, 125), F(403, 200), F(1231, 1000), F(3479, 500)]
    blk4 = Block("fourStep", four, [frac(h) for h in four], F(0), F(1), "0", "1", F(1))
    s = write("FourStep.lean", HEADER.format(
        title="有理四步块 (214/125, 403/200, 1231/1000, 3479/500) 的一维不扩张证书", field=""), [blk4])
    print(s)
    r = Q2(0, 1)
    silver = [r, 2 + r]
    blk2 = Block("silverTwo", silver, ["r", "(2 + r)"], Q2(0), Q2(1), "0", "1", Q2(1), use_r=True)
    s = write("SilverTwo.lean", HEADER.format(
        title="两步块 (√2, 2+√2) 的一维不扩张证书", field=" 与 ℚ(√2)"), [blk2])
    print(s)
