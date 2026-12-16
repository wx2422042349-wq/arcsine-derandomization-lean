import Arcsine.Dual

/-!
# 对偶积分公式（式 (1)）的证明

`K(h) = ∫ log|1 - hλ| dν(λ) = log q + D(h)`。

路线（即原文第 2 节括号中的提示）：
1. Mathlib 的 `circleAverage_log_norm_sub_const_eq_posLog`：
   `(2π)⁻¹ ∫₀^{2π} log ‖e^{iθ} - a‖ dθ = log⁺ ‖a‖`；
2. 若 `z₁ + z₂ = 2u`、`z₁ z₂ = 1`，则在单位圆上 `‖z - z₁‖ ‖z - z₂‖ = |2 (cos θ - u)|`，
   故 `(2π)⁻¹ ∫₀^{2π} log|2 (cos θ - u)| dθ = log⁺‖z₁‖ + log⁺‖z₂‖ = Λ(u)`，
   其中 `Λ(u) = 0`（`|u| ≤ 1`）或 `arcosh |u|`（`|u| > 1`）；
3. `log|1 - hλ(θ)| = log|2(cos θ - u)| - log|2(cos θ - u₀)|`（几乎处处），
   `u = (h - s)/d`、`u₀ = -s/d`，而 `Λ(u₀) = -log q`。
-/

namespace Arcsine

open MeasureTheory Real Set Filter Topology

/-- `Λ(u)`：`|u| ≤ 1` 时为 `0`，否则为 `arcosh |u|`。 -/
noncomputable def Lam (u : ℝ) : ℝ :=
  if |u| ≤ 1 then 0 else log (|u| + √(|u| ^ 2 - 1))

lemma volume_cos_level (u : ℝ) : volume {θ : ℝ | cos θ = u} = 0 := by
  refine Set.Countable.measure_zero ?_ volume
  by_cases hne : ∃ θ₀, cos θ₀ = u
  · obtain ⟨θ₀, hθ₀⟩ := hne
    have hsub : {θ : ℝ | cos θ = u}
        ⊆ (range fun k : ℤ => 2 * k * π + θ₀) ∪ (range fun k : ℤ => 2 * k * π - θ₀) := by
      intro θ hθ
      simp only [mem_ofPred_eq] at hθ
      rw [← hθ₀] at hθ
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hθ.symm
      · exact Or.inl ⟨k, hk.symm⟩
      · exact Or.inr ⟨k, hk.symm⟩
    exact ((countable_range _).union (countable_range _)).mono hsub
  · have : {θ : ℝ | cos θ = u} = ∅ := by
      ext θ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨θ, h⟩
    rw [this]
    exact countable_empty

lemma intervalIntegrable_logNorm (a : ℂ) :
    IntervalIntegrable (fun θ : ℝ => log ‖circleMap 0 1 θ - a‖) volume 0 (2 * π) :=
  circleIntegrable_log_norm_sub_const (c := 0) (a := a) 1

lemma integral_logNorm (a : ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, log ‖circleMap 0 1 θ - a‖ = 2 * π * posLog ‖a‖ := by
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := a)
  rw [circleAverage_def, smul_eq_mul] at h
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]

/-- 单位圆上的因式分解。 -/
lemma norm_factor (u : ℝ) (z₁ z₂ : ℂ) (hs : z₁ + z₂ = 2 * u) (hp : z₁ * z₂ = 1) (θ : ℝ) :
    ‖circleMap 0 1 θ - z₁‖ * ‖circleMap 0 1 θ - z₂‖ = |2 * (cos θ - u)| := by
  set z := circleMap 0 1 θ with hz
  have hnorm : ‖z‖ = 1 := by simp [hz]
  have hconj : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hre : z.re = cos θ := by
    simp [hz, circleMap, Complex.exp_ofReal_mul_I_re]
  have hadd : z + (starRingEnd ℂ) z = ((2 * cos θ : ℝ) : ℂ) := by
    rw [Complex.add_conj, hre]
  have key : (z - z₁) * (z - z₂) = z * ((2 * (cos θ - u) : ℝ) : ℂ) := by
    calc (z - z₁) * (z - z₂) = z * z - (z₁ + z₂) * z + z₁ * z₂ := by ring
      _ = z * z - 2 * u * z + z * (starRingEnd ℂ) z := by rw [hs, hp, hconj]
      _ = z * ((z + (starRingEnd ℂ) z) - 2 * u) := by ring
      _ = z * ((2 * (cos θ - u) : ℝ) : ℂ) := by
          rw [hadd]
          push_cast
          ring
  rw [← norm_mul, key, norm_mul, hnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- `(2π)⁻¹ ∫₀^{2π} log|2(cos θ - u)| dθ = log⁺‖z₁‖ + log⁺‖z₂‖`。 -/
lemma integral_logCos (u : ℝ) (z₁ z₂ : ℂ) (hs : z₁ + z₂ = 2 * u) (hp : z₁ * z₂ = 1) :
    IntervalIntegrable (fun θ : ℝ => log |2 * (cos θ - u)|) volume 0 (2 * π) ∧
    ∫ θ in (0 : ℝ)..2 * π, log |2 * (cos θ - u)| = 2 * π * (posLog ‖z₁‖ + posLog ‖z₂‖) := by
  have hae : (fun θ : ℝ => log ‖circleMap 0 1 θ - z₁‖ + log ‖circleMap 0 1 θ - z₂‖)
      =ᵐ[volume] fun θ : ℝ => log |2 * (cos θ - u)| := by
    have hnull : ∀ᵐ θ : ℝ ∂volume, cos θ ≠ u := ae_iff.2 (by
      simpa only [not_not] using volume_cos_level u)
    filter_upwards [hnull] with θ hθ
    have hf := norm_factor u z₁ z₂ hs hp θ
    have hne : |2 * (cos θ - u)| ≠ 0 := abs_ne_zero.2 (mul_ne_zero two_ne_zero (sub_ne_zero.2 hθ))
    rw [← hf] at hne ⊢
    exact (Real.log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)).symm
  have hint := (intervalIntegrable_logNorm z₁).add (intervalIntegrable_logNorm z₂)
  refine ⟨hint.congr_ae (hae.filter_mono (ae_mono Measure.restrict_le_self)), ?_⟩
  rw [← intervalIntegral.integral_congr_ae (hae.mono fun θ hθ _ => hθ),
    intervalIntegral.integral_add (intervalIntegrable_logNorm z₁) (intervalIntegrable_logNorm z₂),
    integral_logNorm, integral_logNorm]
  ring

/-- 根的选取与 `log⁺‖z₁‖ + log⁺‖z₂‖ = Λ(u)`。 -/
lemma exists_roots (u : ℝ) : ∃ z₁ z₂ : ℂ, z₁ + z₂ = 2 * u ∧ z₁ * z₂ = 1 ∧
    posLog ‖z₁‖ + posLog ‖z₂‖ = Lam u := by
  by_cases hu : |u| ≤ 1
  · have hu2 : 0 ≤ 1 - u ^ 2 := by
      have := (sq_le_one_iff_abs_le_one u).2 hu
      linarith
    set t := √(1 - u ^ 2) with ht
    have htt : t * t = 1 - u ^ 2 := Real.mul_self_sqrt hu2
    refine ⟨⟨u, t⟩, ⟨u, -t⟩, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp; ring
    · apply Complex.ext <;> simp
      · nlinarith
      · ring
    · have h1 : ‖(⟨u, t⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        nlinarith
      have h2 : ‖(⟨u, -t⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
        nlinarith
      rw [h1, h2]
      simp [Lam, hu, posLog]
  · push Not at hu
    have hu2 : 0 ≤ u ^ 2 - 1 := by
      have : 1 < u ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      linarith
    set t := √(u ^ 2 - 1) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have htt : t * t = u ^ 2 - 1 := Real.mul_self_sqrt hu2
    have hAB : (|u| + t) * (|u| - t) = 1 := by
      have := sq_abs u
      nlinarith
    have hA : 1 < |u| + t := by linarith
    have hB0 : 0 < |u| - t := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hB1 : |u| - t ≤ 1 := by nlinarith
    have hLam : Lam u = log (|u| + t) := by
      unfold Lam
      simp only [not_le.2 hu, ite_false]
      rw [ht, sq_abs]
    have hposA : posLog (|u| + t) = log (|u| + t) :=
      posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hA.le)
    have hposB : posLog (|u| - t) = 0 :=
      (posLog_eq_zero_iff _).2 (by rw [abs_of_pos hB0]; exact hB1)
    refine ⟨((u + t : ℝ) : ℂ), ((u - t : ℝ) : ℂ), ?_, ?_, ?_⟩
    · push_cast
      ring
    · rw [← Complex.ofReal_mul]
      have : (u + t) * (u - t) = 1 := by nlinarith
      rw [this]
      simp
    · rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hLam]
      rcases le_total 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at hposA hposB hB0 ⊢
        rw [abs_of_nonneg (by linarith : 0 ≤ u + t), abs_of_pos hB0, hposA, hposB, add_zero]
      · rw [abs_of_nonpos h0] at hposA hposB hB0 ⊢
        have e1 : |u + t| = -u - t := by
          rw [abs_of_neg (by linarith)]
          ring
        have e2 : |u - t| = -u + t := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [e1, e2, hposA, hposB, zero_add]

/-- `(2π)⁻¹ ∫₀^{2π} log|2(cos θ - u)| dθ = Λ(u)`（经典积分 `π⁻¹∫₀^π log|u - cos t| dt`）。 -/
theorem integral_logCos_eq (u : ℝ) :
    IntervalIntegrable (fun θ : ℝ => log |2 * (cos θ - u)|) volume 0 (2 * π) ∧
    ∫ θ in (0 : ℝ)..2 * π, log |2 * (cos θ - u)| = 2 * π * Lam u := by
  obtain ⟨z₁, z₂, hs, hp, hL⟩ := exists_roots u
  obtain ⟨h1, h2⟩ := integral_logCos u z₁ z₂ hs hp
  exact ⟨h1, by rw [h2, hL]⟩


section
variable {m M : ℝ}

/-- `Λ((h - s)/d) = D(h)`。 -/
lemma Lam_eq_Dfun (hm : 0 < m) (hmM : m < M) (h : ℝ) :
    Lam ((h - sI m M) / dI m M) = Dfun m M h := by
  have hd := dI_pos hm hmM
  unfold Lam Dfun
  rw [abs_div, abs_of_pos hd]
  by_cases hc : |h - sI m M| ≤ dI m M
  · have : |h - sI m M| / dI m M ≤ 1 := (div_le_one hd).2 hc
    simp only [this, hc, ite_true]
  · have : ¬ |h - sI m M| / dI m M ≤ 1 := fun h' => hc ((div_le_one hd).1 h')
    simp only [this, hc, ite_false]

lemma arcosh_ratio (m k : ℝ) (hm : 0 < m) (hk : 1 < k) :
    sI m (m * k ^ 2) / dI m (m * k ^ 2)
      + √((sI m (m * k ^ 2) / dI m (m * k ^ 2)) ^ 2 - 1) = (k + 1) / (k - 1) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k ^ 2 - 1 := by nlinarith
  have hk1 : 0 < k - 1 := by linarith
  have hmM : m < m * k ^ 2 := by nlinarith
  have hd := dI_pos hm hmM
  have h1 : sI m (m * k ^ 2) / dI m (m * k ^ 2) = (k ^ 2 + 1) / (k ^ 2 - 1) := by
    rw [div_eq_iff hd.ne']
    unfold sI dI
    field_simp
    ring
  have h2 : ((k ^ 2 + 1) / (k ^ 2 - 1)) ^ 2 - 1 = (2 * k / (k ^ 2 - 1)) ^ 2 := by
    field_simp
    ring
  have h3 : (0 : ℝ) ≤ 2 * k / (k ^ 2 - 1) := by positivity
  rw [h1, h2, Real.sqrt_sq h3]
  have hk2' : k ^ 2 - 1 = (k - 1) * (k + 1) := by ring
  rw [hk2']
  field_simp
  ring

/-- `D(0) = -log q`。 -/
lemma Dfun_zero (hm : 0 < m) (hmM : m < M) : Dfun m M 0 = -log (qRate m M) := by
  have hM : 0 < M := hm.trans hmM
  have hd := dI_pos hm hmM
  have hs := sI_pos hm hmM
  obtain ⟨k, hkdef⟩ : ∃ k, k = √(M / m) := ⟨_, rfl⟩
  have hk1 : 1 < k := by
    rw [hkdef, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ hm, one_mul]
    exact hmM
  have hMk : m * k ^ 2 = M := by
    rw [hkdef, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']
  have key := arcosh_ratio m k hm hk1
  rw [hMk] at key
  have hsd : dI m M < sI m M := by
    have := sI_sub_dI m M
    have : 0 < 1 / M := by positivity
    linarith
  unfold Dfun
  rw [zero_sub, abs_neg, abs_of_pos hs]
  simp only [not_le.2 hsd, ite_false]
  rw [key, qRate, ← hkdef, ← Real.log_inv, inv_div]

/-- 逐点恒等式（`cos θ ≠ u` 时）。 -/
lemma log_factor_eq (hm : 0 < m) (hmM : m < M) (h θ : ℝ)
    (hθ : cos θ ≠ (h - sI m M) / dI m M) :
    log |1 - h * lam m M θ|
      = log |2 * (cos θ - (h - sI m M) / dI m M)| - log |2 * (cos θ - (0 - sI m M) / dI m M)| := by
  have hd := dI_pos hm hmM
  have hY := denom_pos hm hmM θ
  have e1 : 2 * (cos θ - (h - sI m M) / dI m M)
      = 2 * (sI m M + dI m M * cos θ - h) / dI m M := by
    field_simp
    ring
  have e2 : 2 * (cos θ - (0 - sI m M) / dI m M) = 2 * (sI m M + dI m M * cos θ) / dI m M := by
    field_simp
    ring
  have hn : 2 * (cos θ - (h - sI m M) / dI m M) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.2 hθ)
  have hdn : 2 * (cos θ - (0 - sI m M) / dI m M) ≠ 0 := by
    rw [e2]
    positivity
  have e3 : 1 - h * lam m M θ
      = (2 * (cos θ - (h - sI m M) / dI m M)) / (2 * (cos θ - (0 - sI m M) / dI m M)) := by
    rw [e1, e2]
    unfold lam
    field_simp
  rw [e3, abs_div, Real.log_div (abs_ne_zero.2 hn) (abs_ne_zero.2 hdn)]

/-- **式 (1)**：`K(h) = log q + D(h)`。不再需要公理。 -/
theorem dualIntegral (hm : 0 < m) (hmM : m < M) : DualIntegral m M := by
  intro h
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set u := (h - sI m M) / dI m M with hu
  set u₀ := (0 - sI m M) / dI m M with hu₀
  obtain ⟨i1, v1⟩ := integral_logCos_eq u
  obtain ⟨i0, v0⟩ := integral_logCos_eq u₀
  have hae : (fun θ => log |2 * (cos θ - u)| - log |2 * (cos θ - u₀)|)
      =ᵐ[volume] fun θ => log |1 - h * lam m M θ| := by
    have hnull : ∀ᵐ θ : ℝ ∂volume, cos θ ≠ u := ae_iff.2 (by
      simpa only [not_not] using volume_cos_level u)
    filter_upwards [hnull] with θ hθ
    exact (log_factor_eq hm hmM h θ hθ).symm
  have hint : IntervalIntegrable (fun θ => log |1 - h * lam m M θ|) volume 0 (2 * π) :=
    (i1.sub i0).congr_ae (hae.filter_mono (ae_mono Measure.restrict_le_self))
  have hval : ∫ θ in (0 : ℝ)..2 * π, log |1 - h * lam m M θ|
      = 2 * π * (log (qRate m M) + Dfun m M h) := by
    rw [← intervalIntegral.integral_congr_ae (hae.mono fun θ hθ _ => hθ),
      intervalIntegral.integral_sub i1 i0, v1, v0, hu, hu₀, Lam_eq_Dfun hm hmM h,
      Lam_eq_Dfun hm hmM 0, Dfun_zero hm hmM]
    ring
  have hon : IntegrableOn (fun θ => log |1 - h * lam m M θ|) (Ioc 0 (2 * π)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1 hint
  refine ⟨?_, ?_⟩
  · exact Integrable.smul_measure hon ENNReal.ofReal_ne_top
  · rw [muθ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      ← intervalIntegral.integral_of_le hpi.le, hval, smul_eq_mul]
    field_simp

end

end Arcsine
