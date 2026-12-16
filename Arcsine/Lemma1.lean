import Arcsine.Dual
import Arcsine.Fatou

/-!
# 引理 1：对偶积分对异常步长的控制（《精确渐近因子的障碍》第 2 节）

假设式 (1)（`DualIntegral m M`）以及“序列在每个二次函数上都满足逐点上界 `q`”，则
`D̄ n = (1/n) ∑_{i<n} D(h_i) → 0`。

与原文的差别：原文先用一次 Fatou 证明 `sup B_n < ∞`，再用第二次。这里直接对
`F n = A n - D̄ n` 用一次：由 U1（`log|1 - hλ| ≤ D(h) + C₆`）它一致上有界，且 `∫ F n = log q`
恒成立；若 `D̄ n ≥ a > 0` 频繁发生，则在这些 `n` 上逐点 `limsup F n ≤ log q - a`，矛盾。
-/

namespace Arcsine

open MeasureTheory Real Set Filter Topology Finset

/-- 二次函数 `(λ/2) x²` 上的梯度下降。 -/
lemma gd_quadratic (h : ℕ → ℝ) (l : ℝ) (n : ℕ) :
    gd h (fun x => l * x) 1 n = ∏ i ∈ range n, (1 - h i * l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gd_succ, ih, prod_range_succ]
    ring

lemma gradClass_quadratic {m M l : ℝ} (hl : m ≤ l ∧ l ≤ M) :
    GradClass m M (fun x => l * x) := by
  intro x y hxy
  have h0 := sub_nonneg.2 hxy
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hl.1) h0]
  · nlinarith [mul_nonneg (sub_nonneg.2 hl.2) h0]

/-- 平均对数 `A_n(λ) = (1/n) ∑_{i<n} log|1 - h_i λ|`。 -/
noncomputable def Aavg (h : ℕ → ℝ) (n : ℕ) (l : ℝ) : ℝ :=
  (∑ i ∈ range n, log |1 - h i * l|) / n

lemma exp_sum_log (h : ℕ → ℝ) (l : ℝ) (hnz : ∀ i, 1 - h i * l ≠ 0) (n : ℕ) :
    exp (∑ i ∈ range n, log |1 - h i * l|) = ∏ i ∈ range n, |1 - h i * l| := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun i _ => Real.exp_log (abs_pos.2 (hnz i))

/-- 把“乘积意义下 `limsup X_n^{1/n} ≤ q`”转成“`limsup S_n / n ≤ log q`”。 -/
lemma log_bound {q : ℝ} (hq : 0 < q) (S X : ℕ → ℝ) (hX : ∀ n, exp (S n) ≤ X n)
    (hQ : ∀ r, q < r → ∀ᶠ n in atTop, X n < r ^ n) :
    ∀ ε > 0, ∀ᶠ n in atTop, S n / n ≤ log q + ε := by
  intro ε hε
  have hexp : 1 < exp ε := by linarith [Real.add_one_lt_exp hε.ne']
  have hr : q < q * exp ε := by nlinarith
  filter_upwards [hQ _ hr, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : exp (S n) < (q * exp ε) ^ n := (hX n).trans_lt hn
  have h2 := Real.log_lt_log (exp_pos _) h1
  rw [Real.log_exp, Real.log_pow, Real.log_mul hq.ne' (exp_pos _).ne', Real.log_exp] at h2
  rw [div_le_iff₀ hn0']
  linarith [mul_comm (n : ℝ) (log q + ε)]

section
variable {m M : ℝ}

/-- `D̄ n = (1/n) ∑_{i<n} D(h_i)`。 -/
noncomputable def Dbar (m M : ℝ) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, Dfun m M (h i)) / n

/-- `F n θ = A_n(λ(θ)) - D̄ n`。 -/
noncomputable def Fn (m M : ℝ) (h : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Aavg h n (lam m M θ) - Dbar m M h n

lemma Dbar_nonneg (hm : 0 < m) (hmM : m < M) (h : ℕ → ℝ) (n : ℕ) : 0 ≤ Dbar m M h n :=
  div_nonneg (sum_nonneg fun _ _ => Dfun_nonneg hm hmM _) (Nat.cast_nonneg n)

lemma Fn_le (hm : 0 < m) (hmM : m < M) (h : ℕ → ℝ) (n : ℕ) (θ : ℝ) :
    Fn m M h n θ ≤ C6 m M := by
  have hC := C6_nonneg hm hmM
  unfold Fn Aavg Dbar
  rw [← sub_div, ← sum_sub_distrib]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hC
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    calc ∑ i ∈ range n, (log |1 - h i * lam m M θ| - Dfun m M (h i))
        ≤ ∑ _ ∈ range n, C6 m M :=
          sum_le_sum fun j _ => by linarith [log_abs_le hm hmM (h j) (lam_mem hm hmM θ)]
      _ = C6 m M * n := by simp [mul_comm]

lemma measurable_Fn (hm : 0 < m) (hmM : m < M) (h : ℕ → ℝ) (n : ℕ) :
    Measurable (Fn m M h n) := by
  unfold Fn Aavg
  exact ((Finset.measurable_sum _ fun i _ => measurable_logfactor hm hmM (h i)).div_const _).sub
    measurable_const

lemma integrable_Fn (hDI : DualIntegral m M) (h : ℕ → ℝ) (n : ℕ) :
    Integrable (Fn m M h n) muθ := by
  unfold Fn Aavg
  exact ((integrable_finsetSum _ fun i _ => (hDI (h i)).1).div_const _).sub (integrable_const _)

/-- `∫ F n = log q`（`n ≥ 1`）：这就是式 (1) 对 `i < n` 求平均。 -/
lemma integral_Fn (hDI : DualIntegral m M) (h : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∫ θ, Fn m M h n θ ∂muθ = log (qRate m M) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Fn Aavg
  rw [integral_sub ((integrable_finsetSum _ fun i _ => (hDI (h i)).1).div_const _)
    (integrable_const _), integral_div, integral_finsetSum _ fun i _ => (hDI (h i)).1]
  simp only [fun i => (hDI (h i)).2, integral_const, probReal_univ, one_smul, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul]
  unfold Dbar
  field_simp
  ring

/-- 几乎处处没有任何因子为零。 -/
lemma ae_nonzero (hm : 0 < m) (hmM : m < M) (h : ℕ → ℝ) :
    ∀ᵐ θ ∂muθ, ∀ i, 1 - h i * lam m M θ ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hsub : {θ | ¬ (1 - h i * lam m M θ ≠ 0)} ⊆ {θ | lam m M θ = 1 / h i} := by
    intro θ hθ
    simp only [mem_ofPred_eq, not_not] at hθ ⊢
    have hh : h i ≠ 0 := by
      rintro h0
      rw [h0] at hθ
      simp at hθ
    field_simp
    linarith
  exact ae_iff.2 (measure_mono_null hsub (null_level hm hmM _))

/-- **引理 1。** -/
theorem Dbar_tendsto (hm : 0 < m) (hmM : m < M) (hDI : DualIntegral m M) (h : ℕ → ℝ)
    (hQ : ∀ l, m ≤ l → l ≤ M → ∀ r, qRate m M < r →
      ∀ᶠ n in atTop, ∏ i ∈ range n, |1 - h i * l| < r ^ n) :
    Tendsto (Dbar m M h) atTop (𝓝 0) := by
  have hq := (qRate_pos hm hmM).1
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (Dbar_nonneg hm hmM h n), fun a ha => ?_⟩
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, a ≤ Dbar m M h n := by
    rw [not_eventually] at hcon
    exact hcon.mono fun n hn => not_lt.1 hn
  set G : ℕ → ℝ → ℝ := fun n θ =>
    if a ≤ Dbar m M h n then Fn m M h n θ else log (qRate m M) - a with hG
  have hGmeas : ∀ n, Measurable (G n) := by
    intro n
    by_cases hn : a ≤ Dbar m M h n
    · simp only [hG, hn, ite_true]
      exact measurable_Fn hm hmM h n
    · simp only [hG, hn, ite_false]
      exact measurable_const
  have hGint : ∀ n, Integrable (G n) muθ := by
    intro n
    by_cases hn : a ≤ Dbar m M h n
    · simp only [hG, hn, ite_true]
      exact integrable_Fn hDI h n
    · simp only [hG, hn, ite_false]
      exact integrable_const _
  have hGle : ∀ n θ, G n θ ≤ max (C6 m M) (log (qRate m M) - a) := by
    intro n θ
    by_cases hn : a ≤ Dbar m M h n
    · simp only [hG, hn, ite_true]
      exact (Fn_le hm hmM h n θ).trans (le_max_left _ _)
    · simp only [hG, hn, ite_false]
      exact le_max_right _ _
  have hlim : ∀ᵐ θ ∂muθ, ∀ ε > 0, ∀ᶠ n in atTop, G n θ ≤ (log (qRate m M) - a) + ε := by
    filter_upwards [ae_nonzero hm hmM h] with θ hθ ε hε
    have hl := lam_mem hm hmM θ
    have := log_bound hq (fun n => ∑ i ∈ range n, log |1 - h i * lam m M θ|)
      (fun n => ∏ i ∈ range n, |1 - h i * lam m M θ|)
      (fun n => (exp_sum_log h _ hθ n).le) (hQ _ hl.1 hl.2) ε hε
    filter_upwards [this] with n hn
    by_cases hna : a ≤ Dbar m M h n
    · simp only [hG, hna, ite_true]
      unfold Fn Aavg
      linarith
    · simp only [hG, hna, ite_false]
      linarith
  have hrf := rf_const (μ := muθ) G _ _ hGmeas hGint hGle hlim (a / 2) (by positivity)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ :=
    ((hfreq.and_eventually (eventually_gt_atTop 0)).and_eventually hrf).exists
  have : ∫ θ, G n θ ∂muθ = log (qRate m M) := by
    simp only [hG, hn1, ite_true]
    exact integral_Fn hDI h hn2
  linarith

end

end Arcsine
