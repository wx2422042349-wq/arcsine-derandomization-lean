import Arcsine.Basic

/-!
# 上界版 Fatou 引理（《精确渐近因子的障碍》第 2、5 节所用）

概率空间上，一致上有界的可积函数列 `F n ≤ C`。
* `rf_const`：若几乎处处 `limsup F n ≤ ℓ`，则 `limsup ∫ F n ≤ ℓ`。
* `rf_fun`：把常数 `ℓ` 换成可积函数。
* `exists_bad_point`：若 `∫ F n` 频繁地超过 `∫ ℓ + ε`，则存在**单个**点 `ω`，
  使 `F n ω` 频繁地超过 `ℓ ω + ε'`（“积分超过均衡值 ⇒ 存在单个坏 λ”）。

“`limsup ≤ ℓ`”一律写成 `∀ ε > 0, ∀ᶠ n in atTop, · ≤ ℓ + ε`，以避开实值 `limsup` 在无界时的约定。
证明不经过 `ℝ≥0∞` 的 Fatou：取 `S N = {ω | ∀ n ≥ N, F n ω ≤ ℓ + ε/2}`，`μ (S N) → 1`，
在 `S N` 上用 `ℓ + ε/2`、在补集上用 `C` 估计。
-/

namespace Arcsine

open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **上界版 Fatou（常数界）。** -/
theorem rf_const (F : ℕ → Ω → ℝ) (C ℓ : ℝ) (hmeas : ∀ n, Measurable (F n))
    (hint : ∀ n, Integrable (F n) μ) (hC : ∀ n ω, F n ω ≤ C)
    (hlim : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, F n ω ≤ ℓ + ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∫ ω, F n ω ∂μ ≤ ℓ + ε := by
  intro ε hε
  set S : ℕ → Set Ω := fun N => ⋂ n, ⋂ (_ : N ≤ n), {ω | F n ω ≤ ℓ + ε / 2} with hS
  have hSmeas : ∀ N, MeasurableSet (S N) := fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (hmeas n) measurable_const
  have hSmono : Monotone S := by
    intro N N' hNN' ω hω
    simp only [hS, mem_iInter, mem_ofPred_eq] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  have hSmem : ∀ N ω, ω ∈ S N ↔ ∀ n, N ≤ n → F n ω ≤ ℓ + ε / 2 := by
    intro N ω
    simp [hS]
  have hU : μ (⋃ N, S N) = 1 := by
    have hae : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, S N := by
      filter_upwards [hlim] with ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hω (ε / 2) (by positivity))
      exact mem_iUnion.2 ⟨N, (hSmem N ω).2 hN⟩
    have : μ (⋃ N, S N)ᶜ = 0 := hae
    rw [← prob_add_prob_compl (μ := μ) (MeasurableSet.iUnion hSmeas), this, add_zero]
  have htend : Tendsto (fun N => μ.real (S N)) atTop (𝓝 1) := by
    have h1 : Tendsto (μ ∘ S) atTop (𝓝 (μ (⋃ N, S N))) := tendsto_measure_iUnion_atTop hSmono
    rw [hU] at h1
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
  set p₀ : ℝ := ε / (2 * (|C - ℓ| + 1)) with hp₀
  have hp₀pos : 0 < p₀ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (lt_mem_nhds (by linarith : 1 - p₀ < 1)))
  have hNN := hN N le_rfl
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsplit := integral_add_compl (hSmeas N) (hint n)
  have h1 : ∫ ω in S N, F n ω ∂μ ≤ μ.real (S N) * (ℓ + ε / 2) := by
    have := setIntegral_mono_on (hint n).integrableOn (integrableOn_const (C := ℓ + ε / 2))
      (hSmeas N) (fun ω hω => (hSmem N ω).1 hω n hn)
    rwa [setIntegral_const, smul_eq_mul] at this
  have h2 : ∫ ω in (S N)ᶜ, F n ω ∂μ ≤ μ.real (S N)ᶜ * C := by
    have := setIntegral_mono_on (hint n).integrableOn (integrableOn_const (C := C))
      (hSmeas N).compl (fun ω _ => hC n ω)
    rwa [setIntegral_const, smul_eq_mul] at this
  have hcompl : μ.real (S N)ᶜ = 1 - μ.real (S N) := by
    rw [measureReal_compl (hSmeas N)]
    simp
  have hple : μ.real (S N) ≤ 1 := by
    exact measureReal_le_one
  set p := 1 - μ.real (S N) with hp
  have hp0 : 0 ≤ p := by linarith
  have hplt : p < p₀ := by linarith
  have hprod : p * (|C - ℓ| + 1) ≤ ε / 2 := by
    have h3 : p * (|C - ℓ| + 1) ≤ p₀ * (|C - ℓ| + 1) :=
      mul_le_mul_of_nonneg_right hplt.le (by positivity)
    have h4 : p₀ * (|C - ℓ| + 1) = ε / 2 := by
      rw [hp₀]
      field_simp
    linarith
  have habs := le_abs_self (C - ℓ)
  rw [hcompl] at h2
  have e1 : μ.real (S N) = 1 - p := by rw [hp]; ring
  rw [e1] at h1
  nlinarith [mul_nonneg hp0 (by linarith : 0 ≤ |C - ℓ| - (C - ℓ)), mul_nonneg hp0 hε.le]

/-- **上界版 Fatou（函数界）。** -/
theorem rf_fun (F : ℕ → Ω → ℝ) (C c₀ : ℝ) (ℓ : Ω → ℝ) (hmeas : ∀ n, Measurable (F n))
    (hint : ∀ n, Integrable (F n) μ) (hC : ∀ n ω, F n ω ≤ C)
    (hℓm : Measurable ℓ) (hℓi : Integrable ℓ μ) (hℓ : ∀ ω, c₀ ≤ ℓ ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, F n ω ≤ ℓ ω + ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∫ ω, F n ω ∂μ ≤ ∫ ω, ℓ ω ∂μ + ε := by
  intro ε hε
  have := rf_const (μ := μ) (fun n ω => F n ω - ℓ ω) (C - c₀) 0
    (fun n => (hmeas n).sub hℓm) (fun n => (hint n).sub hℓi)
    (fun n ω => by linarith [hC n ω, hℓ ω])
    (by
      filter_upwards [hlim] with ω hω ε hε
      filter_upwards [hω ε hε] with n hn
      linarith) ε hε
  filter_upwards [this] with n hn
  rw [integral_sub (hint n) hℓi] at hn
  linarith

/-- **积分超过均衡值 ⇒ 存在单个坏点。**
若 `∫ F n` 频繁地至少为 `∫ ℓ + ε`，则存在一个固定的 `ω` 与 `ε' > 0`，
使 `F n ω` 频繁地超过 `ℓ ω + ε'`。 -/
theorem exists_bad_point (F : ℕ → Ω → ℝ) (C c₀ : ℝ) (ℓ : Ω → ℝ) (hmeas : ∀ n, Measurable (F n))
    (hint : ∀ n, Integrable (F n) μ) (hC : ∀ n ω, F n ω ≤ C)
    (hℓm : Measurable ℓ) (hℓi : Integrable ℓ μ) (hℓ : ∀ ω, c₀ ≤ ℓ ω)
    {ε : ℝ} (hε : 0 < ε) (hfreq : ∃ᶠ n in atTop, ∫ ω, ℓ ω ∂μ + ε ≤ ∫ ω, F n ω ∂μ) :
    ∃ ω, ∃ ε' > 0, ∃ᶠ n in atTop, ℓ ω + ε' < F n ω := by
  by_contra hcon
  push Not at hcon
  have hlim : ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, F n ω ≤ ℓ ω + ε := by
    exact Eventually.of_forall fun ω ε' hε' => hcon ω ε' hε'
  have h := rf_fun (μ := μ) F C c₀ ℓ hmeas hint hC hℓm hℓi hℓ hlim (ε / 2) (by positivity)
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually h).exists
  linarith

end Arcsine
