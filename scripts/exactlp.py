"""Exact linear programming over an ordered field (Fraction or Q(sqrt 2)).

Only what the certificate generator needs:
  * `Q2`            -- numbers a + b*sqrt(2) with exact comparison
  * `simplex_min`   -- min c.x  s.t.  A x = b, x >= 0   (Bland's rule, exact)
  * `dual_bound`    -- Farkas/dual multipliers for  max c.z  s.t.  A z <= b
  * `farkas_infeasible` -- multipliers proving  {z : A z <= b}  empty
No floating point is used anywhere.
"""
from fractions import Fraction as F


class Q2:
    """a + b*sqrt(2), a, b rational."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Q2) else Q2(x)

    def __add__(self, o):
        o = Q2.lift(o)
        return Q2(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Q2.lift(o))

    def __rsub__(self, o):
        return Q2.lift(o) - self

    def __mul__(self, o):
        o = Q2.lift(o)
        return Q2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - 2 * self.b * self.b
        assert n != 0
        return Q2(self.a / n, -self.b / n)

    def __truediv__(self, o):
        return self * Q2.lift(o).inv()

    def __rtruediv__(self, o):
        return Q2.lift(o) * self.inv()

    def sign(self):
        a, b = self.a, self.b
        sa = (a > 0) - (a < 0)
        sb = (b > 0) - (b < 0)
        if sa == sb or sb == 0:
            return sa
        if sa == 0:
            return sb
        # opposite signs: compare a^2 with 2 b^2
        d = a * a - 2 * b * b
        return sa if d > 0 else (sb if d < 0 else 0)

    def __eq__(self, o):
        o = Q2.lift(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __le__(self, o):
        return (self - o).sign() <= 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __repr__(self):
        return f"Q2({self.a}, {self.b})"

    def __float__(self):
        return float(self.a) + float(self.b) * 2 ** 0.5


def simplex_min(A, b, c, phase1_only=False):
    """min c.x s.t. A x = b, x >= 0.  Returns ('opt', x, value) | ('infeasible',) | ('unbounded',)."""
    m, n = len(A), len(c)
    zero = c[0] * 0 if n else F(0)
    one = zero + 1
    T = []
    for i in range(m):
        row = [zero + v for v in A[i]] + [zero] * m + [zero + b[i]]
        if row[-1] < 0:
            row = [-v for v in row]
        row[n + i] = one
        T.append(row)
    basis = [n + i for i in range(m)]

    def pivot(r, col):
        pv = T[r][col]
        T[r] = [v / pv for v in T[r]]
        for i in range(len(T)):
            if i != r and T[i][col] != 0:
                f = T[i][col]
                T[i] = [vi - f * vr for vi, vr in zip(T[i], T[r])]
        basis[r] = col

    def run(cost, allowed):
        while True:
            # reduced costs
            red = list(cost)
            for i, bi in enumerate(basis):
                cb = cost[bi]
                if cb != 0:
                    red = [rv - cb * tv for rv, tv in zip(red, T[i][:-1])]
            enter = next((j for j in allowed if red[j] < 0), None)   # Bland
            if enter is None:
                return "opt"
            best, r = None, None
            for i in range(len(T)):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best or (ratio == best and basis[i] < basis[r]):
                        best, r = ratio, i
            if r is None:
                return "unbounded"
            pivot(r, enter)

    cost1 = [zero] * n + [one] * m
    run(cost1, range(n + m))
    if any(basis[i] >= n and T[i][-1] != 0 for i in range(len(T))):
        return ("infeasible",)
    # drive artificials out
    i = 0
    while i < len(T):
        if basis[i] >= n:
            col = next((j for j in range(n) if T[i][j] != 0), None)
            if col is None:
                T.pop(i)
                basis.pop(i)
                continue
            pivot(i, col)
        i += 1
    x = [zero] * n
    if phase1_only:
        for i, bi in enumerate(basis):
            x[bi] = T[i][-1]
        return ("opt", x, zero)
    cost2 = list(c) + [zero] * m
    status = run(cost2, range(n))
    if status == "unbounded":
        return ("unbounded",)
    for i, bi in enumerate(basis):
        x[bi] = T[i][-1]
    return ("opt", x, sum((ci * xi for ci, xi in zip(c, x)), zero))


def dual_bound(rows, rhs, obj):
    """max obj.z s.t. rows[i].z <= rhs[i].  Dual: min rhs.lam, sum lam_i rows[i] = obj, lam >= 0.
    Returns ('opt', lam, value) | ('infeasible',) | ('unbounded',) for the DUAL problem."""
    d = len(obj)
    At = [[rows[i][k] for i in range(len(rows))] for k in range(d)]
    return simplex_min(At, list(obj), list(rhs))


def farkas_infeasible(rows, rhs):
    """Find lam >= 0 with sum lam_i rows[i] = 0 and rhs.lam = -1; None if the system is feasible."""
    d = len(rows[0])
    At = [[rows[i][k] for i in range(len(rows))] for k in range(d)]
    At.append(list(rhs))
    zero = rhs[0] * 0
    res = simplex_min(At, [zero] * d + [zero - 1], [zero] * len(rows), phase1_only=True)
    return None if res[0] != "opt" else res[1]
