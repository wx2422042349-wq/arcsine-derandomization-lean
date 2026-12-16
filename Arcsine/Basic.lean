import Mathlib

/-!
# 基本定义：一维梯度类与梯度下降

一维时 `f ∈ F_{m,M}`（可微、`m`-强凸、梯度 `M`-Lipschitz）等价于
`f' - m·id` 与 `M·id - f'` 都单调不减，即 `f'` 的所有割线斜率都在 `[m, M]` 内。
本项目用梯度 `g = f'` 上的这个条件 `GradClass m M g` 作为工作定义；
（与 Mathlib 的 `StrongConvexOn` + `LipschitzWith` 的桥接尚未形式化，见 lean_report.md 的缺口清单。）
-/

namespace Arcsine

/-- `g` 的所有割线斜率都在 `[m, M]` 内。 -/
def GradClass (m M : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → m * (y - x) ≤ g y - g x ∧ g y - g x ≤ M * (y - x)

/-- 无限步长序列的梯度下降：`x_{i+1} = x_i - h_i g(x_i)`。 -/
def gd (h : ℕ → ℝ) (g : ℝ → ℝ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | n + 1 => gd h g x0 n - h n * g (gd h g x0 n)

@[simp] lemma gd_zero (h : ℕ → ℝ) (g : ℝ → ℝ) (x0 : ℝ) : gd h g x0 0 = x0 := rfl

@[simp] lemma gd_succ (h : ℕ → ℝ) (g : ℝ → ℝ) (x0 : ℝ) (n : ℕ) :
    gd h g x0 (n + 1) = gd h g x0 n - h n * g (gd h g x0 n) := rfl

/-- 有限步长块的梯度下降终点。 -/
def gdList (hs : List ℝ) (g : ℝ → ℝ) (x0 : ℝ) : ℝ :=
  hs.foldl (fun x h => x - h * g x) x0

@[simp] lemma gdList_nil (g : ℝ → ℝ) (x0 : ℝ) : gdList [] g x0 = x0 := rfl

@[simp] lemma gdList_cons (h : ℝ) (hs : List ℝ) (g : ℝ → ℝ) (x0 : ℝ) :
    gdList (h :: hs) g x0 = gdList hs g (x0 - h * g x0) := rfl

/-- 加速率 `q = (√κ - 1)/(√κ + 1)`，`κ = M/m`。 -/
noncomputable def qRate (m M : ℝ) : ℝ :=
  (Real.sqrt (M / m) - 1) / (Real.sqrt (M / m) + 1)

lemma GradClass.mono {m M : ℝ} {g : ℝ → ℝ} (hg : GradClass m M g) (hm : 0 ≤ m) :
    Monotone g := by
  intro x y hxy
  have := (hg x y hxy).1
  nlinarith [mul_nonneg hm (sub_nonneg.2 hxy)]

lemma GradClass.abs_sub_le {m M : ℝ} {g : ℝ → ℝ} (hg : GradClass m M g) (x y : ℝ) :
    |g y - g x| ≤ max |m| |M| * |y - x| := by
  have key : ∀ a b : ℝ, a ≤ b → |g b - g a| ≤ max |m| |M| * |b - a| := by
    intro a b hab
    obtain ⟨h1, h2⟩ := hg a b hab
    have hd : 0 ≤ b - a := sub_nonneg.2 hab
    rw [abs_of_nonneg hd, abs_le]
    constructor
    · have : -(max |m| |M|) ≤ m := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le m)
      nlinarith [mul_le_mul_of_nonneg_right this hd]
    · have : M ≤ max |m| |M| := (le_abs_self M).trans (le_max_right _ _)
      nlinarith [mul_le_mul_of_nonneg_right this hd]
  rcases le_total x y with h | h
  · exact key x y h
  · have := key y x h
    rwa [abs_sub_comm (g x), abs_sub_comm x] at this

lemma GradClass.continuous {m M : ℝ} {g : ℝ → ℝ} (hg : GradClass m M g) : Continuous g := by
  have : LipschitzWith (Real.toNNReal (max |m| |M|)) g := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact hg.abs_sub_le y x
  exact this.continuous

/-- 把梯度积分成函数：`f(x) = ∫₀ˣ g`，处处可导且 `f' = g`。 -/
theorem GradClass.exists_primitive {m M : ℝ} {g : ℝ → ℝ} (hg : GradClass m M g) :
    ∃ f : ℝ → ℝ, ∀ x, HasDerivAt f (g x) x :=
  ⟨fun u => ∫ t in (0 : ℝ)..u, g t, fun x =>
    (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt⟩

/-- 平移、缩放（含反射）不变性：把 `(x*, x0)` 归一化为 `(0, 1)`。 -/
lemma GradClass.rescale {m M : ℝ} {g : ℝ → ℝ} (hg : GradClass m M g) (c s : ℝ) (hs : s ≠ 0) :
    GradClass m M (fun y => g (c + s * y) / s) := by
  intro x y hxy
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hle : c + s * y ≤ c + s * x := by nlinarith
    obtain ⟨h1, h2⟩ := hg _ _ hle
    have e : g (c + s * y) / s - g (c + s * x) / s
        = (g (c + s * x) - g (c + s * y)) / (-s) := by
      field_simp
      ring
    have hs' : 0 < -s := by linarith
    rw [e]
    constructor
    · rw [le_div_iff₀ hs']
      nlinarith
    · rw [div_le_iff₀ hs']
      nlinarith
  · have hle : c + s * x ≤ c + s * y := by nlinarith
    obtain ⟨h1, h2⟩ := hg _ _ hle
    have e : g (c + s * y) / s - g (c + s * x) / s
        = (g (c + s * y) - g (c + s * x)) / s := by ring
    rw [e]
    constructor
    · rw [le_div_iff₀ hpos]
      nlinarith
    · rw [div_le_iff₀ hpos]
      nlinarith

lemma gdList_rescale (hs : List ℝ) (g : ℝ → ℝ) (c s : ℝ) (hs0 : s ≠ 0) (y : ℝ) :
    gdList hs (fun y => g (c + s * y) / s) y = (gdList hs g (c + s * y) - c) / s := by
  induction hs generalizing y with
  | nil => simp [gdList]; field_simp
  | cons h t ih =>
    simp only [gdList_cons]
    rw [ih]
    congr 3
    field_simp
    ring

end Arcsine
