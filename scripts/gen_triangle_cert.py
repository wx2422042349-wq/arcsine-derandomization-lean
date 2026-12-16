"""Generate the Lean certificate for the 2-D triangle counterexample.

K = conv{(1,0), (-5,-3), (9/40, 27/200)},  grad f = projection onto K,  x0 = (1,0),  x* = 0.
For every step the script finds (in exact arithmetic) the edge parameter of the projection and
emits: membership as a convex combination, the three vertex inequalities <x-g, v-g> <= 0, and
the update.  Lean checks each line with `norm_num`.

Usage:  python3 gen_triangle_cert.py     (writes ../Arcsine/Cert/Triangle.lean)
"""
from fractions import Fraction as F
from itertools import combinations
import os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "Arcsine", "Cert", "Triangle.lean")
VERTS = {"vA": (F(1), F(0)), "vB": (F(-5), F(-3)), "vC": (F(9, 40), F(27, 200))}
STEPS = [F(214, 125), F(403, 200), F(1231, 1000), F(3479, 500)]


def q(v):
    v = F(v)
    if v.denominator == 1:
        return str(v.numerator) if v >= 0 else f"({v.numerator})"
    return f"({v.numerator}/{v.denominator})"


def mk(p):
    return f"mk2 {q(p[0])} {q(p[1])}"


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def project(x):
    """Return (name_a, name_b, t, g) with g = (1-t) a + t b the projection of x onto K."""
    for (na, a), (nb, b) in combinations(VERTS.items(), 2):
        side = sub(b, a)
        t = min(F(1), max(F(0), dot(sub(x, a), side) / dot(side, side)))
        g = (a[0] + t * side[0], a[1] + t * side[1])
        if all(dot(sub(x, g), sub(v, g)) <= 0 for v in VERTS.values()):
            return na, nb, t, g
    raise AssertionError("projection is not on an edge")


def proj_lemma(name, x, doc):
    na, nb, t, g = project(x)
    L = [f"/-- {doc} -/",
         f"lemma {name} (P : E2 → E2) (hP : IsProj K P) :",
         f"    P ({mk(x)}) = {mk(g)} := by",
         f"  have hmem : {mk(g)} ∈ K := by",
         f"    have e : {mk(g)} = (1 - {q(t)} : ℝ) • {na} + ({q(t)} : ℝ) • {nb} := by",
         f"      rw [{na}, {nb}, smul_mk2, smul_mk2, mk2_add]",
         f"      congr 1 <;> norm_num",
         f"    rw [e]",
         f"    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))",
         f"      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)",
         f"  refine hP.eq_of_vi hmem (vi_convexHull ?_)",
         f"  intro v hv",
         f"  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv",
         f"  rcases hv with rfl | rfl | rfl",
         f"  · simp only [vA, mk2_sub, inner_mk2]; norm_num",
         f"  · simp only [vB, mk2_sub, inner_mk2]; norm_num",
         f"  · simp only [vC, mk2_sub, inner_mk2]; norm_num",
         ""]
    return L, g


def main():
    x = VERTS["vA"]
    xs, gs, body = [x], [], []
    for k, h in enumerate(STEPS):
        L, g = proj_lemma(f"proj{k}", x, f"第 {k} 步：`Π_K x_{k}`。")
        body += L
        nx = (x[0] - h * g[0], x[1] - h * g[1])
        body += [f"lemma upd{k} : {mk(x)} - ({q(h)} : ℝ) • {mk(g)} = {mk(nx)} := by",
                 f"  rw [smul_mk2, mk2_sub]",
                 f"  congr 1 <;> norm_num",
                 ""]
        gs.append(g)
        x = nx
        xs.append(x)
    assert x == (F(-646736926989, 420818000000), F(-980675076687, 2104090000000))
    assert dot(x, x) > F(5, 2)
    L0, g0 = proj_lemma("proj_origin", (F(0), F(0)), "原点属于 `K`（在边 `vB vC` 上），`Π_K 0 = 0`。")
    assert g0 == (0, 0)
    steps = ", ".join(q(h) for h in STEPS)
    rw = ", ".join(f"proj{k} P hP, upd{k}" for k in range(len(STEPS)))
    text = (f"""import Arcsine.Plane

/-!
# 二维三角形反例（《有限块与递推》第 3 节）

**本文件由 `scripts/gen_triangle_cert.py` 自动生成，请勿手改。**

`K = conv{{(1,0), (-5,-3), (9/40, 27/200)}}`，`∇f = Π_K`（见 `Arcsine/Projection.lean`：
`f` 凸、1-光滑，`∇f = Π_K`）。原点在 `K` 的边 `vB vC` 上，故 `∇f(0) = 0`；零梯度集是一条射线，
极小点不唯一，这里只针对极小点 `x* = 0`。以四步有理块从 `x₀ = (1,0)` 出发，`‖x₄‖² > 5/2`。
-/

namespace Arcsine.Cert

noncomputable def vA : E2 := mk2 1 0
noncomputable def vB : E2 := mk2 (-5) (-3)
noncomputable def vC : E2 := mk2 (9/40) (27/200)

/-- 三角形 `K`。 -/
noncomputable def K : Set E2 := convexHull ℝ {{vA, vB, vC}}

"""
        + "\n".join(body) + "\n" + "\n".join(L0) + f"""
/-- 四步后的精确终点。 -/
theorem triangle_endpoint (P : E2 → E2) (hP : IsProj K P) :
    gdVec [{steps}] P (mk2 1 0) = {mk(x)} := by
  simp only [gdVec, List.foldl]
  rw [{rw}]

/-- **二维反例**：对极小点 `x* = 0`，四步有理块把距离平方放大到 `5/2` 倍以上。 -/
theorem triangle_expands (P : E2 → E2) (hP : IsProj K P) :
    P 0 = 0 ∧
    5 / 2 * ‖mk2 1 0 - 0‖ ^ 2 < ‖gdVec [{steps}] P (mk2 1 0) - 0‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have := proj_origin P hP
    rwa [mk2_zero] at this
  · rw [triangle_endpoint P hP, sub_zero, sub_zero, norm_sq_mk2, norm_sq_mk2]
    norm_num

/-- 投影存在（`K` 是紧凸集），所以上面的定理不是空真的。 -/
theorem exists_proj_K : ∃ P : E2 → E2, IsProj K P := by
  have hfin : ({{vA, vB, vC}} : Set E2).Finite := by simp
  refine exists_isProj ⟨vA, subset_convexHull ℝ _ (by simp)⟩
    (hfin.isCompact_convexHull ℝ).isComplete (convex_convexHull ℝ _)

/-- 合并陈述：存在凸、1-光滑的 `f : ℝ² → ℝ`（`∇f = P`，`P` 为 1-Lipschitz，`∇f(0) = 0` 且原点是
全局极小点），使四步有理块满足 `‖x₄‖² > (5/2) ‖x₀‖²`。 -/
theorem triangle_counterexample :
    ∃ (f : E2 → ℝ) (P : E2 → E2),
      (∀ x, HasGradientAt f (P x) x) ∧ LipschitzWith 1 P ∧
      (∀ x y, f x + inner ℝ (P x) (y - x) ≤ f y) ∧
      P 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
      5 / 2 * ‖mk2 1 0 - 0‖ ^ 2 < ‖gdVec [{steps}] P (mk2 1 0) - 0‖ ^ 2 := by
  obtain ⟨P, hP⟩ := exists_proj_K
  have h0 : (0 : E2) ∈ K := by
    have := (hP 0).1
    rwa [(triangle_expands P hP).1] at this
  exact ⟨projPotential P, P, hP.hasGradientAt, hP.lipschitz, hP.potential_lower,
    (triangle_expands P hP).1, (hP.zero_isMin h0).2, (triangle_expands P hP).2⟩

end Arcsine.Cert
""")
    with open(OUT, "w") as fh:
        fh.write(text)
    print("gradients:", gs)
    print("x4 =", x, " |x4|^2 =", float(dot(x, x)))


if __name__ == "__main__":
    main()
