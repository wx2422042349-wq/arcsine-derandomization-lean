import Arcsine.Basic

/-!
# 对偶测度的参数化与对偶积分公式的陈述（《精确渐近因子的障碍》第 2 节）

`I = [1/M, 1/m]`，中心 `sI`、半径 `dI`。取 `θ` 在 `(0, 2π]` 上均匀（`cos θ` 的分布与
原文中 `Θ` 在 `[0, π]` 上均匀时相同），`lam θ = 1 / (sI + dI cos θ)` 的分布就是对偶测度 `ν`：
`dν/dλ = √(mM) / (π λ √((λ-m)(M-λ)))`。

`DualIntegral m M` 是式 (1)：`K(h) = ∫ log|1 - hλ| dν = log q + D(h)`。
它在 `Arcsine/DualIntegral.lean` 中处理；主定理的其余部分只把它作为假设使用。

注意 Lean 的 `Real.log 0 = 0`；被积函数只在至多两个点上受此影响，不改变积分。
-/

namespace Arcsine

open MeasureTheory Real Set Filter Topology

/-- `I = [1/M, 1/m]` 的中心。 -/
noncomputable def sI (m M : ℝ) : ℝ := (1 / M + 1 / m) / 2

/-- `I = [1/M, 1/m]` 的半径。 -/
noncomputable def dI (m M : ℝ) : ℝ := (1 / m - 1 / M) / 2

/-- 对偶测度的参数化 `λ(θ) = 1 / (s + d cos θ)`。 -/
noncomputable def lam (m M θ : ℝ) : ℝ := 1 / (sI m M + dI m M * cos θ)

/-- `θ` 在 `(0, 2π]` 上的均匀概率测度。 -/
noncomputable def muθ : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * π)) • volume.restrict (Ioc 0 (2 * π))

/-- `D(h) = arcosh(|h - s| / d)`（区间 `I` 外），区间内为 `0`。 -/
noncomputable def Dfun (m M h : ℝ) : ℝ :=
  if |h - sI m M| ≤ dI m M then 0
  else log (|h - sI m M| / dI m M + √((|h - sI m M| / dI m M) ^ 2 - 1))

/-- **式 (1)**：`K(h) = log q + D(h)`，连同被积函数的可积性。 -/
def DualIntegral (m M : ℝ) : Prop :=
  ∀ h : ℝ, Integrable (fun θ => log |1 - h * lam m M θ|) muθ ∧
    ∫ θ, log |1 - h * lam m M θ| ∂muθ = log (qRate m M) + Dfun m M h

/-- U1 中的常数。 -/
noncomputable def C6 (m M : ℝ) : ℝ := log (1 + sI m M * M + dI m M * M)

instance : IsProbabilityMeasure muθ := by
  constructor
  have hpi : (0 : ℝ) < 2 * π := by positivity
  rw [muθ, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity), sub_zero]
  rw [one_div, inv_mul_cancel₀ hpi.ne']
  simp

lemma muθ_null {S : Set ℝ} (h : volume S = 0) : muθ S = 0 := by
  rw [muθ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have : (volume.restrict (Ioc 0 (2 * π))) S = 0 :=
    le_antisymm ((Measure.restrict_le_self S).trans h.le) bot_le
  rw [this, mul_zero]

section
variable {m M : ℝ}

lemma sI_sub_dI (m M : ℝ) : sI m M - dI m M = 1 / M := by unfold sI dI; ring

lemma sI_add_dI (m M : ℝ) : sI m M + dI m M = 1 / m := by unfold sI dI; ring

lemma dI_pos (hm : 0 < m) (hmM : m < M) : 0 < dI m M := by
  have := one_div_lt_one_div_of_lt hm hmM
  unfold dI
  linarith

lemma sI_pos (hm : 0 < m) (hmM : m < M) : 0 < sI m M := by
  have h1 : 0 < 1 / m := by positivity
  have h2 : 0 < 1 / M := by have := hm.trans hmM; positivity
  unfold sI
  linarith

lemma denom_bounds (hm : 0 < m) (hmM : m < M) (θ : ℝ) :
    1 / M ≤ sI m M + dI m M * cos θ ∧ sI m M + dI m M * cos θ ≤ 1 / m := by
  have hd := dI_pos hm hmM
  have h1 := neg_one_le_cos θ
  have h2 := cos_le_one θ
  rw [← sI_sub_dI m M, ← sI_add_dI m M]
  constructor <;> nlinarith

lemma denom_pos (hm : 0 < m) (hmM : m < M) (θ : ℝ) : 0 < sI m M + dI m M * cos θ := by
  have hM : 0 < 1 / M := by have := hm.trans hmM; positivity
  exact hM.trans_le (denom_bounds hm hmM θ).1

/-- `λ(θ) ∈ [m, M]`。 -/
lemma lam_mem (hm : 0 < m) (hmM : m < M) (θ : ℝ) : m ≤ lam m M θ ∧ lam m M θ ≤ M := by
  have hM : 0 < M := hm.trans hmM
  obtain ⟨h1, h2⟩ := denom_bounds hm hmM θ
  have hY := denom_pos hm hmM θ
  unfold lam
  constructor
  · rw [le_div_iff₀ hY]
    have := mul_le_mul_of_nonneg_left h2 hm.le
    rwa [mul_one_div_cancel hm.ne'] at this
  · rw [div_le_iff₀ hY]
    have := mul_le_mul_of_nonneg_left h1 hM.le
    rwa [mul_one_div_cancel hM.ne'] at this

lemma continuous_lam (hm : 0 < m) (hmM : m < M) : Continuous (lam m M) := by
  have hc : Continuous fun θ : ℝ => sI m M + dI m M * cos θ :=
    continuous_const.add (continuous_const.mul Real.continuous_cos)
  exact continuous_const.div hc (fun θ => (denom_pos hm hmM θ).ne')

lemma measurable_lam (hm : 0 < m) (hmM : m < M) : Measurable (lam m M) :=
  (continuous_lam hm hmM).measurable

lemma measurable_logfactor (hm : 0 < m) (hmM : m < M) (h : ℝ) :
    Measurable fun θ => log |1 - h * lam m M θ| :=
  Real.measurable_log.comp
    ((measurable_const.sub ((measurable_lam hm hmM).const_mul h)).abs)

lemma Dfun_nonneg (hm : 0 < m) (hmM : m < M) (h : ℝ) : 0 ≤ Dfun m M h := by
  have hd := dI_pos hm hmM
  unfold Dfun
  split_ifs with hc
  · exact le_rfl
  · push Not at hc
    have hw : 1 < |h - sI m M| / dI m M := by rwa [lt_div_iff₀ hd, one_mul]
    exact Real.log_nonneg (by linarith [Real.sqrt_nonneg ((|h - sI m M| / dI m M) ^ 2 - 1)])

lemma log_le_Dfun_of_lt (hm : 0 < m) (hmM : m < M) {h : ℝ} (hc : dI m M < |h - sI m M|) :
    log (|h - sI m M| / dI m M) ≤ Dfun m M h := by
  have hd := dI_pos hm hmM
  have hw : 1 < |h - sI m M| / dI m M := by rwa [lt_div_iff₀ hd, one_mul]
  unfold Dfun
  simp only [not_le.2 hc, ite_false]
  exact Real.log_le_log (by linarith)
    (by linarith [Real.sqrt_nonneg ((|h - sI m M| / dI m M) ^ 2 - 1)])

lemma C6_nonneg (hm : 0 < m) (hmM : m < M) : 0 ≤ C6 m M := by
  have hM : 0 < M := hm.trans hmM
  have := sI_pos hm hmM
  have := dI_pos hm hmM
  unfold C6
  exact Real.log_nonneg (by nlinarith [mul_pos ‹0 < sI m M› hM, mul_pos ‹0 < dI m M› hM])

/-- `log(1 + M|h|) ≤ C₆ + D(h)`：`D` 在无穷远处与 `log|h|` 同阶。 -/
lemma log_one_add_le (hm : 0 < m) (hmM : m < M) (h : ℝ) :
    log (1 + M * |h|) ≤ C6 m M + Dfun m M h := by
  have hM : 0 < M := hm.trans hmM
  have hs := sI_pos hm hmM
  have hd := dI_pos hm hmM
  have habs : |h| ≤ |h - sI m M| + sI m M := by
    have := abs_add_le (h - sI m M) (sI m M)
    rw [sub_add_cancel, abs_of_pos hs] at this
    exact this
  have hpos : 0 < 1 + M * |h| := by positivity
  have hK : 0 < 1 + sI m M * M + dI m M * M := by positivity
  by_cases hc : |h - sI m M| ≤ dI m M
  · have hD : Dfun m M h = 0 := by unfold Dfun; simp only [hc, ite_true]
    rw [hD, add_zero]
    unfold C6
    exact Real.log_le_log hpos (by nlinarith)
  · push Not at hc
    have hw : 1 < |h - sI m M| / dI m M := by rwa [lt_div_iff₀ hd, one_mul]
    have hw0 : 0 < |h - sI m M| / dI m M := by linarith
    have hle : 1 + M * |h| ≤ (1 + sI m M * M + dI m M * M) * (|h - sI m M| / dI m M) := by
      have e : dI m M * (|h - sI m M| / dI m M) = |h - sI m M| := by field_simp
      nlinarith [mul_pos hs hM]
    calc log (1 + M * |h|)
        ≤ log ((1 + sI m M * M + dI m M * M) * (|h - sI m M| / dI m M)) :=
          Real.log_le_log hpos hle
      _ = C6 m M + log (|h - sI m M| / dI m M) := by
          rw [Real.log_mul hK.ne' hw0.ne']; rfl
      _ ≤ C6 m M + Dfun m M h := by linarith [log_le_Dfun_of_lt hm hmM hc]

/-- **U1**：`log|1 - hλ| ≤ D(h) + C₆` 对所有实数 `h` 与 `λ ∈ [m, M]` 成立。 -/
lemma log_abs_le (hm : 0 < m) (hmM : m < M) (h : ℝ) {l : ℝ} (hl : m ≤ l ∧ l ≤ M) :
    log |1 - h * l| ≤ Dfun m M h + C6 m M := by
  have hM : 0 < M := hm.trans hmM
  by_cases hz : 1 - h * l = 0
  · rw [hz, abs_zero, Real.log_zero]
    linarith [Dfun_nonneg hm hmM h, C6_nonneg hm hmM]
  · have h1 : |1 - h * l| ≤ 1 + M * |h| := by
      have := abs_sub (1 : ℝ) (h * l)
      rw [abs_one, abs_mul, abs_of_pos (hm.trans_le hl.1)] at this
      nlinarith [abs_nonneg h]
    have := Real.log_le_log (abs_pos.2 hz) h1
    linarith [log_one_add_le hm hmM h]

/-- 异常步的 `D` 有正下界。 -/
noncomputable def D0 (m M : ℝ) : ℝ := log (1 + min (1 / (2 * M)) (1 / (20 * m)) / dI m M)

lemma D0_pos (hm : 0 < m) (hmM : m < M) : 0 < D0 m M := by
  have hM : 0 < M := hm.trans hmM
  have hd := dI_pos hm hmM
  have : 0 < min (1 / (2 * M)) (1 / (20 * m)) := lt_min (by positivity) (by positivity)
  unfold D0
  exact Real.log_pos (by linarith [div_pos this hd])

lemma D0_le (hm : 0 < m) (hmM : m < M) {h : ℝ} (hout : h < 1 / (2 * M) ∨ 21 / (20 * m) < h) :
    D0 m M ≤ Dfun m M h := by
  have hM : 0 < M := hm.trans hmM
  have hd := dI_pos hm hmM
  set γ := min (1 / (2 * M)) (1 / (20 * m)) with hγ
  have hγpos : 0 < γ := lt_min (by positivity) (by positivity)
  have hfar : dI m M + γ ≤ |h - sI m M| := by
    rcases hout with h1 | h1
    · have e : sI m M = dI m M + 1 / M := by linarith [sI_sub_dI m M]
      have e2 : 1 / M = 2 * (1 / (2 * M)) := by field_simp
      have : γ ≤ 1 / (2 * M) := min_le_left _ _
      have : dI m M + γ ≤ -(h - sI m M) := by linarith
      exact this.trans (neg_le_abs _)
    · have e : sI m M = 1 / m - dI m M := by linarith [sI_add_dI m M]
      have e2 : 21 / (20 * m) = 1 / m + 1 / (20 * m) := by field_simp; norm_num
      have : γ ≤ 1 / (20 * m) := min_le_right _ _
      have : dI m M + γ ≤ h - sI m M := by linarith
      exact this.trans (le_abs_self _)
  have hc : dI m M < |h - sI m M| := by linarith
  refine le_trans ?_ (log_le_Dfun_of_lt hm hmM hc)
  unfold D0
  refine Real.log_le_log (by linarith [div_pos hγpos hd]) ?_
  rw [le_div_iff₀ hd]
  have : (1 + γ / dI m M) * dI m M = dI m M + γ := by field_simp
  linarith

/-- `0 < q < 1`。 -/
lemma qRate_pos (hm : 0 < m) (hmM : m < M) : 0 < qRate m M ∧ qRate m M < 1 := by
  have hk : 1 < M / m := by rwa [one_lt_div hm]
  have hs : 1 < √(M / m) := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using hk
  unfold qRate
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_one (by linarith)]
    linarith

/-- 水平集是零测集：`ν` 无原子。 -/
lemma null_level (hm : 0 < m) (hmM : m < M) (κ : ℝ) : muθ {θ | lam m M θ = κ} = 0 := by
  apply muθ_null
  have hd := dI_pos hm hmM
  have hsub : {θ | lam m M θ = κ} ⊆ {θ | cos θ = (1 / κ - sI m M) / dI m M} := by
    intro θ hθ
    simp only [mem_ofPred_eq] at hθ ⊢
    have hY : sI m M + dI m M * cos θ = 1 / κ := by
      rw [← hθ]
      unfold lam
      rw [one_div_one_div]
    rw [← hY]
    field_simp
    ring
  refine measure_mono_null hsub (Set.Countable.measure_zero ?_ volume)
  by_cases hne : ∃ θ₀, cos θ₀ = (1 / κ - sI m M) / dI m M
  · obtain ⟨θ₀, hθ₀⟩ := hne
    have hsub2 : {θ | cos θ = (1 / κ - sI m M) / dI m M}
        ⊆ (range fun k : ℤ => 2 * k * π + θ₀) ∪ (range fun k : ℤ => 2 * k * π - θ₀) := by
      intro θ hθ
      simp only [mem_ofPred_eq] at hθ
      rw [← hθ₀] at hθ
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hθ.symm
      · exact Or.inl ⟨k, hk.symm⟩
      · exact Or.inr ⟨k, hk.symm⟩
    exact ((countable_range _).union (countable_range _)).mono hsub2
  · have : {θ | cos θ = (1 / κ - sI m M) / dI m M} = ∅ := by
      ext θ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨θ, h⟩
    rw [this]
    exact countable_empty

/-- `ν` 在 `(m, M)` 内的任何非退化闭区间上有正质量（全支撑）。 -/
lemma mu_pos (hm : 0 < m) (hmM : m < M) {l₁ l₂ : ℝ} (h1 : m < l₁) (h12 : l₁ < l₂)
    (h2 : l₂ < M) : 0 < muθ.real {θ | l₁ ≤ lam m M θ ∧ lam m M θ ≤ l₂} := by
  have hM : 0 < M := hm.trans hmM
  have hd := dI_pos hm hmM
  set l₀ := (l₁ + l₂) / 2 with hl₀
  have hl₀pos : 0 < l₀ := by linarith
  set c₀ := (1 / l₀ - sI m M) / dI m M with hc₀
  have hlt1 : 1 / l₀ < 1 / m := one_div_lt_one_div_of_lt hm (by linarith)
  have hlt2 : 1 / M < 1 / l₀ := one_div_lt_one_div_of_lt hl₀pos (by linarith)
  have hc1 : c₀ < 1 := by
    rw [hc₀, div_lt_one hd]
    linarith [sI_add_dI m M]
  have hc2 : -1 < c₀ := by
    rw [hc₀, lt_div_iff₀ hd]
    linarith [sI_sub_dI m M]
  set θ₀ := arccos c₀ with hθ₀
  have hθpos : 0 < θ₀ := Real.arccos_pos.2 hc1
  have hθlt : θ₀ < π := Real.arccos_lt_pi.2 hc2
  have hlamθ : lam m M θ₀ = l₀ := by
    unfold lam
    rw [hθ₀, Real.cos_arccos hc2.le hc1.le, hc₀]
    have : sI m M + dI m M * ((1 / l₀ - sI m M) / dI m M) = 1 / l₀ := by field_simp; ring
    rw [this, one_div_one_div]
  set U := lam m M ⁻¹' Ioo l₁ l₂ ∩ Ioo 0 (2 * π) with hU
  have hUopen : IsOpen U := (isOpen_Ioo.preimage (continuous_lam hm hmM)).inter isOpen_Ioo
  have hUne : U.Nonempty :=
    ⟨θ₀, ⟨by rw [mem_preimage, hlamθ]; exact ⟨by linarith, by linarith⟩,
      hθpos, by linarith [Real.pi_pos]⟩⟩
  have hvol : 0 < volume U := hUopen.measure_pos volume hUne
  have hUsub : U ⊆ {θ | l₁ ≤ lam m M θ ∧ lam m M θ ≤ l₂} := fun θ hθ =>
    ⟨hθ.1.1.le, hθ.1.2.le⟩
  have hUmeas : MeasurableSet U := hUopen.measurableSet
  have hμU : 0 < muθ U := by
    rw [muθ, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply hUmeas, smul_eq_mul]
    have : U ∩ Ioc 0 (2 * π) = U := inter_eq_left.2 fun θ hθ => Ioo_subset_Ioc_self hθ.2
    rw [this]
    exact ENNReal.mul_pos (by simp [Real.pi_pos]) hvol.ne'
  have hle := measure_mono (μ := muθ) hUsub
  exact ENNReal.toReal_pos (hμU.trans_le hle).ne' (measure_ne_top _ _)

end

end Arcsine
