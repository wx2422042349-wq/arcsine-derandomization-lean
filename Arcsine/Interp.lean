import Arcsine.Basic

/-!
# 一维插值引理（《精确渐近因子的障碍》第 4 节；Fable 报告引理 `lem:interp`）

任意（不必可数、不必有限）一族样本 `(xs i, gs i)`，只要两两割线斜率都在 `[m, M]` 内，
就存在整条实轴上的 `g ∈ GradClass m M` 插值它们。

证明不走“闭包 + 分段线性”的路线，而用 McShane 型的显式公式：
令 `u i = gs i - m * xs i`、`L = M - m`，取
`U x = ⨅ i, u i + L * max (x - xs i) 0`，再令 `g x = U x + m * x`。
-/

namespace Arcsine

open Set

variable {ι : Type*} {m M : ℝ}

/-- 样本两两割线斜率在 `[m, M]` 内。 -/
def SecantCond (m M : ℝ) (xs gs : ι → ℝ) : Prop :=
  ∀ i j, xs i ≤ xs j →
    m * (xs j - xs i) ≤ gs j - gs i ∧ gs j - gs i ≤ M * (xs j - xs i)

private lemma interp_lower (hmM : m ≤ M) {xs gs : ι → ℝ} (h : SecantCond m M xs gs)
    (x : ℝ) (i₀ i : ι) :
    (gs i₀ - m * xs i₀) - (M - m) * max (xs i₀ - x) 0
      ≤ (gs i - m * xs i) + (M - m) * max (x - xs i) 0 := by
  have hL : 0 ≤ M - m := sub_nonneg.2 hmM
  have hA : 0 ≤ max (xs i₀ - x) 0 := le_max_right _ _
  have hB : 0 ≤ max (x - xs i) 0 := le_max_right _ _
  have hA' : xs i₀ - x ≤ max (xs i₀ - x) 0 := le_max_left _ _
  have hB' : x - xs i ≤ max (x - xs i) 0 := le_max_left _ _
  rcases le_total (xs i) (xs i₀) with hle | hle
  · obtain ⟨-, h2⟩ := h i i₀ hle
    have : (M - m) * (xs i₀ - xs i)
        ≤ (M - m) * (max (xs i₀ - x) 0 + max (x - xs i) 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hL
    nlinarith
  · obtain ⟨h1, -⟩ := h i₀ i hle
    nlinarith [mul_nonneg hL hA, mul_nonneg hL hB]

/-- **一维插值引理。** -/
theorem exists_gradClass_interp (hmM : m ≤ M) (xs gs : ι → ℝ)
    (h : SecantCond m M xs gs) :
    ∃ g : ℝ → ℝ, GradClass m M g ∧ ∀ i, g (xs i) = gs i := by
  have hL : 0 ≤ M - m := sub_nonneg.2 hmM
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun x => m * x, fun x y hxy => ⟨by nlinarith, ?_⟩, fun i => (hι.false i).elim⟩
    have := mul_le_mul_of_nonneg_right hmM (sub_nonneg.2 hxy)
    nlinarith
  have i₀ : ι := Classical.choice hι
  set φ : ι → ℝ → ℝ := fun i x => (gs i - m * xs i) + (M - m) * max (x - xs i) 0 with hφ
  have hbdd : ∀ x, BddBelow (range fun i => φ i x) := fun x =>
    ⟨(gs i₀ - m * xs i₀) - (M - m) * max (xs i₀ - x) 0, by
      rintro _ ⟨i, rfl⟩
      exact interp_lower hmM h x i₀ i⟩
  set U : ℝ → ℝ := fun x => ⨅ i, φ i x with hU
  have hφmono : ∀ i x y, x ≤ y → φ i x ≤ φ i y := by
    intro i x y hxy
    have : max (x - xs i) 0 ≤ max (y - xs i) 0 := max_le_max (by linarith) le_rfl
    simp only [hφ]
    nlinarith [mul_le_mul_of_nonneg_left this hL]
  have hφlip : ∀ i x y, x ≤ y → φ i y ≤ φ i x + (M - m) * (y - x) := by
    intro i x y hxy
    have : max (y - xs i) 0 ≤ max (x - xs i) 0 + (y - x) := by
      rcases le_total (y - xs i) 0 with h0 | h0
      · rw [max_eq_right h0]
        have : 0 ≤ max (x - xs i) 0 := le_max_right _ _
        linarith
      · rw [max_eq_left h0]
        have : x - xs i ≤ max (x - xs i) 0 := le_max_left _ _
        linarith
    simp only [hφ]
    nlinarith [mul_le_mul_of_nonneg_left this hL]
  have hUmono : ∀ x y, x ≤ y → U x ≤ U y := fun x y hxy =>
    le_ciInf fun i => (ciInf_le (hbdd x) i).trans (hφmono i x y hxy)
  have hUlip : ∀ x y, x ≤ y → U y ≤ U x + (M - m) * (y - x) := by
    intro x y hxy
    have : U y - (M - m) * (y - x) ≤ U x :=
      le_ciInf fun i => by
        have := (ciInf_le (hbdd y) i).trans (hφlip i x y hxy)
        linarith
    linarith
  have hUval : ∀ i, U (xs i) = gs i - m * xs i := by
    intro i
    apply le_antisymm
    · refine (ciInf_le (hbdd (xs i)) i).trans ?_
      simp [hφ]
    · refine le_ciInf fun j => ?_
      have := interp_lower hmM h (xs i) i j
      simpa [hφ] using this
  refine ⟨fun x => U x + m * x, fun x y hxy => ⟨?_, ?_⟩, fun i => ?_⟩
  · have := hUmono x y hxy
    nlinarith
  · have := hUlip x y hxy
    nlinarith
  · simp only [hUval i]
    ring

/-- 集合形式：定义在 `S` 上、割线斜率在 `[m, M]` 内的函数可延拓到整条实轴。 -/
theorem exists_gradClass_extension (hmM : m ≤ M) (S : Set ℝ) (g₀ : ℝ → ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y →
      m * (y - x) ≤ g₀ y - g₀ x ∧ g₀ y - g₀ x ≤ M * (y - x)) :
    ∃ g : ℝ → ℝ, GradClass m M g ∧ ∀ x ∈ S, g x = g₀ x := by
  obtain ⟨g, hg, hgi⟩ := exists_gradClass_interp (ι := S) hmM (fun s => (s : ℝ))
    (fun s => g₀ s) (fun i j hij => h i i.2 j j.2 hij)
  exact ⟨g, hg, fun x hx => hgi ⟨x, hx⟩⟩

/-- 插值引理的函数形式：存在处处可导的 `f`，`f' ∈ GradClass m M`，且 `f'(xs i) = gs i`。 -/
theorem exists_function_interp (hmM : m ≤ M) (xs gs : ι → ℝ)
    (h : SecantCond m M xs gs) :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ GradClass m M g ∧ ∀ i, g (xs i) = gs i := by
  obtain ⟨g, hg, hgi⟩ := exists_gradClass_interp hmM xs gs h
  obtain ⟨f, hf⟩ := hg.exists_primitive
  exact ⟨f, g, hf, hg, hgi⟩

end Arcsine
