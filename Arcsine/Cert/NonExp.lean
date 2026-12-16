import Arcsine.Cert.FourStep
import Arcsine.Cert.SilverTwo

/-!
# 一维不扩张块：定义、归一化与 `S₂ = 2 + 2√2`

* `NonExp hs`：块 `hs` 对一维凸、1-光滑函数类（`GradClass 0 1`）的所有极小点 `x*`
  （`g x* = 0`）与所有初值都不扩张。
* `nonExp_iff_norm`：由平移、缩放、反射不变性，只需检验 `x* = 0`、`x₀ = 1`。
* `fourStep_nonExp`：有理四步块 `(214/125, 403/200, 1231/1000, 3479/500)` 不扩张，
  总步长 `2979/250 > 2(1+√2)²`。
* `S2_isGreatest` / `S2_unique`：`S₂ = 2 + 2√2`，唯一最优解 `(√2, 2+√2)`（Fable 报告定理 8）。
-/

namespace Arcsine.Cert

open Real

/-- 一维不扩张（一般形式）。 -/
def NonExp (hs : List ℝ) : Prop :=
  ∀ g : ℝ → ℝ, GradClass 0 1 g → ∀ xs x0 : ℝ, g xs = 0 →
    |gdList hs g x0 - xs| ≤ |x0 - xs|

/-- 一维不扩张（归一化形式：`x* = 0`、`x₀ = 1`）。 -/
def NonExpNorm (hs : List ℝ) : Prop :=
  ∀ g : ℝ → ℝ, GradClass 0 1 g → g 0 = 0 → |gdList hs g 1| ≤ 1

lemma gdList_fixed (hs : List ℝ) (g : ℝ → ℝ) (xs : ℝ) (h : g xs = 0) :
    gdList hs g xs = xs := by
  induction hs with
  | nil => rfl
  | cons a t ih => simp [gdList_cons, h, ih]

theorem nonExp_iff_norm (hs : List ℝ) : NonExp hs ↔ NonExpNorm hs := by
  constructor
  · intro h g hg hg0
    simpa using h g hg 0 1 hg0
  · intro hN g hg xs x0 hxs
    by_cases hs0 : x0 = xs
    · subst hs0
      rw [gdList_fixed hs g x0 hxs]
    · have hs' : x0 - xs ≠ 0 := sub_ne_zero.2 hs0
      have := hN (fun y => g (xs + (x0 - xs) * y) / (x0 - xs))
        (hg.rescale xs (x0 - xs) hs') (by simp [hxs])
      rw [gdList_rescale _ _ _ _ hs', abs_div, div_le_one (abs_pos.2 hs')] at this
      simpa using this

/-! ### 四步有理块 -/

theorem fourStep_nonExpNorm : NonExpNorm [214 / 125, 403 / 200, 1231 / 1000, 3479 / 500] := by
  intro g hg hg0
  exact abs_le.2 ⟨fourStep_lower g hg hg0 1 _ _ _ _ rfl rfl rfl rfl rfl,
    fourStep_upper g hg hg0 1 _ _ _ _ rfl rfl rfl rfl rfl⟩

theorem fourStep_nonExp : NonExp [214 / 125, 403 / 200, 1231 / 1000, 3479 / 500] :=
  (nonExp_iff_norm _).2 fourStep_nonExpNorm

/-- 四步块的总步长 `2979/250` 严格大于 Silver 四步的 `2(1+√2)²`。 -/
theorem fourStep_sum_gt :
    2 * (1 + √2) ^ 2 < (214 / 125 + 403 / 200 + 1231 / 1000 + 3479 / 500 : ℝ) := by
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-! ### 两步：Silver 块可行 -/

theorem silverTwo_nonExpNorm : NonExpNorm [√2, 2 + √2] := by
  intro g hg hg0
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  exact abs_le.2 ⟨silverTwo_lower _ h2 h0 g hg hg0 1 _ _ rfl rfl rfl,
    silverTwo_upper _ h2 h0 g hg hg0 1 _ _ rfl rfl rfl⟩

theorem silverTwo_nonExp : NonExp [√2, 2 + √2] :=
  (nonExp_iff_norm _).2 silverTwo_nonExpNorm

/-! ### 两步：必要条件（二次函数与截断梯度对手） -/

/-- 单侧 Huber 梯度 `clip(x, 0, δ)`。 -/
noncomputable def clip0 (δ x : ℝ) : ℝ := max 0 (min x δ)

lemma gradClass_clip0 (δ : ℝ) : GradClass 0 1 (clip0 δ) := by
  intro x y hxy
  unfold clip0
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

lemma clip0_zero (δ : ℝ) : clip0 δ 0 = 0 := by
  unfold clip0
  exact max_eq_left (min_le_left _ _)

lemma gradClass_id : GradClass 0 1 (fun x : ℝ => x) := by
  intro x y hxy
  constructor <;> linarith

/-- 两步不扩张块的三个必要条件。 -/
lemma two_necessary {h0 h1 : ℝ} (hh0 : 0 ≤ h0) (hne : NonExp [h0, h1]) :
    |(1 - h0) * (1 - h1)| ≤ 1 ∧ h0 ≤ 2 ∧ h1 ≤ 2 + h0 := by
  have hN := (nonExp_iff_norm _).1 hne
  refine ⟨?_, ?_, ?_⟩
  · have := hN _ gradClass_id rfl
    simp only [gdList_cons, gdList_nil] at this
    have e : (1 - h0) * (1 - h1) = 1 - h0 * 1 - h1 * (1 - h0 * 1) := by ring
    rwa [e]
  · by_contra hcon
    push Not at hcon
    have := hN _ (gradClass_clip0 1) (clip0_zero 1)
    simp only [gdList_cons, gdList_nil] at this
    have e1 : clip0 1 1 = 1 := by simp [clip0]
    have e2 : clip0 1 (1 - h0 * 1) = 0 := by
      unfold clip0
      rw [max_eq_left]
      exact (min_le_left _ _).trans (by linarith)
    rw [e1, e2] at this
    rw [abs_le] at this
    linarith [this.1]
  · by_contra hcon
    push Not at hcon
    have hpos : 0 < 1 + h0 := by linarith
    set δ : ℝ := 1 / (1 + h0) with hδ
    have hδpos : 0 < δ := by positivity
    have hδle : δ ≤ 1 := by
      rw [hδ, div_le_one hpos]
      linarith
    have hδmul : δ * (1 + h0) = 1 := by
      rw [hδ]
      field_simp
    have := hN _ (gradClass_clip0 δ) (clip0_zero δ)
    simp only [gdList_cons, gdList_nil] at this
    have e1 : clip0 δ 1 = δ := by
      unfold clip0
      rw [min_eq_right hδle, max_eq_right hδpos.le]
    have ex : 1 - h0 * δ = δ := by linarith
    have e2 : clip0 δ δ = δ := by
      unfold clip0
      rw [min_self, max_eq_right hδpos.le]
    rw [e1, ex, e2] at this
    rw [abs_le] at this
    nlinarith [this.1, mul_pos hδpos (show 0 < h1 - 2 - h0 by linarith)]

/-- 由三个必要条件推出上界与等号情形。 -/
lemma two_algebra {h0 h1 r : ℝ} (hr2 : r * r = 2) (hr0 : 0 < r)
    (hA : |(1 - h0) * (1 - h1)| ≤ 1) (hB : h0 ≤ 2) (hC : h1 ≤ 2 + h0) :
    h0 + h1 ≤ 2 + 2 * r ∧ (h0 + h1 = 2 + 2 * r → h0 = r ∧ h1 = 2 + r) := by
  have hr1 : 1 < r := by nlinarith
  rcases le_or_gt h0 r with h | h
  · exact ⟨by linarith, fun he => ⟨by linarith, by linarith⟩⟩
  · have hab := (abs_le.1 hA).2
    have hlt : h0 + h1 < 2 + 2 * r := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg (show 0 ≤ h0 - 1 by linarith) (show 0 ≤ h0 + h1 - 2 - 2 * r by linarith),
        mul_pos (sub_pos.2 h) (show 0 < r + 2 - h0 by linarith)]
    exact ⟨hlt.le, fun he => absurd he hlt.ne⟩

/-- **`S₂ = 2 + 2√2`**：两步不扩张块的总步长最大值。 -/
theorem S2_isGreatest :
    IsGreatest {H : ℝ | ∃ h0 h1 : ℝ, 0 ≤ h0 ∧ 0 ≤ h1 ∧ NonExp [h0, h1] ∧ H = h0 + h1}
      (2 + 2 * √2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · exact ⟨√2, 2 + √2, h0.le, by linarith, silverTwo_nonExp, by ring⟩
  · rintro H ⟨a, b, ha, -, hne, rfl⟩
    obtain ⟨hA, hB, hC⟩ := two_necessary ha hne
    exact (two_algebra h2 h0 hA hB hC).1

/-- **唯一性**：达到 `S₂` 的块只有 `(√2, 2 + √2)`。 -/
theorem S2_unique {h0 h1 : ℝ} (hh0 : 0 ≤ h0) (hne : NonExp [h0, h1])
    (hsum : h0 + h1 = 2 + 2 * √2) : h0 = √2 ∧ h1 = 2 + √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨hA, hB, hC⟩ := two_necessary hh0 hne
  exact (two_algebra h2 hpos hA hB hC).2 hsum

end Arcsine.Cert
