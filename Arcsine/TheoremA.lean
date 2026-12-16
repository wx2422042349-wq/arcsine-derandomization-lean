import Arcsine.Lemma1
import Arcsine.Trajectory

/-!
# 定理 A 的组装（《精确渐近因子的障碍》第 2–5 节）

`theoremA_of_dual`：假设式 (1)（`DualIntegral m M`），对每个无限实步长序列 `h`，存在固定的
`g ∈ GradClass m M`、`g 0 = 0`，以及 `r > q`，使 `r^n ≤ |x_n|` 对无穷多个 `n` 成立
（即 `limsup |x_n|^{1/n} ≥ r > q`）。

证明按反证法组织：若结论对所有 `g` 都不成立，则
1. 每个二次函数满足逐点上界 `q`（`hQ`），由引理 1 得 `D̄ n → 0`；
2. 异常步的权重 `e_i` 满足 `E_N = o(N)`，引理 2 给出密度一的集合 `T`；
3. 对 `J` 中每个基准曲率 `l`，轨迹由一个固定的 `g_l` 实现，且比二次函数多赚
   `(1 + g₁ δ)^{|T ∩ [0,n)|}`；
4. 于是 `F n = A n - D̄ n` 逐点满足 `limsup ≤ log q - η·1_J`，而 `∫ F n = log q`，
   与上界版 Fatou 矛盾。
-/

namespace Arcsine

open MeasureTheory Real Set Filter Topology Finset

variable {m M : ℝ}

/-- 第 3、4 节的常数：`J = [l₁, l₂]`、扰动 `δ`、收缩率 `e^{-c}`，正常步区间
`G = [1/(2M), 21/(20m)]`。 -/
lemma exists_consts (hm : 0 < m) (hmM : m < M) :
    ∃ l₁ l₂ δ c : ℝ, m < l₁ ∧ l₁ < l₂ ∧ l₂ < M ∧ 0 < δ ∧ 0 < c ∧
      (∀ l, l₁ ≤ l → l ≤ l₂ → m ≤ l - δ ∧ l + δ ≤ M ∧
        exp (-c) * (l - m + δ) ≤ l - m - δ ∧ exp (-c) * (M - l + δ) ≤ M - l - δ) ∧
      (∀ l, l₁ ≤ l → l ≤ l₂ → ∀ hh v, 1 / (2 * M) ≤ hh → hh ≤ 21 / (20 * m) →
        l - δ ≤ v → v ≤ l + δ → |1 - hh * v| ≤ exp (-(2 * c))) := by
  have hM : 0 < M := hm.trans hmM
  obtain ⟨w, hw0, hwm, hwM⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ m ∧ w ≤ M - m :=
    ⟨min (2 * m) M - m, by have := lt_min (by linarith : m < 2 * m) hmM; linarith,
      by linarith [min_le_left (2 * m) M], by linarith [min_le_right (2 * m) M]⟩
  obtain ⟨σ, hσ0, hσ1, hσa, hσb⟩ :
      ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ 89 / 100 ≤ σ ∧ 1 - m / (2 * M) ≤ σ := by
    refine ⟨max (89 / 100) (1 - m / (2 * M)), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) ?_, le_max_left _ _, le_max_right _ _⟩
    have : 0 < m / (2 * M) := by positivity
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = -(log σ) / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by
    have := Real.log_neg hσ0 hσ1
    rw [hcdef]
    linarith
  have hexp2 : exp (-(2 * c)) = σ := by
    rw [show -(2 * c) = log σ by rw [hcdef]; ring, Real.exp_log hσ0]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = exp (-c) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρdef ▸ exp_pos _
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hfrac0 : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
  have hfrac1 : (1 - ρ) / (1 + ρ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = w / 5 * ((1 - ρ) / (1 + ρ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδw : δ ≤ w / 5 := by rw [hδdef]; nlinarith
  have hδρ : δ * (1 + ρ) = w / 5 * (1 - ρ) := by
    rw [hδdef]
    field_simp
  refine ⟨m + 2 * w / 5, m + 3 * w / 5, δ, c, by linarith, by linarith, by linarith, hδ0, hc,
    ?_, ?_⟩
  · intro l h1 h2
    rw [← hρdef]
    have h1ρ : 0 < 1 - ρ := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - m - 2 * w / 5) h1ρ.le, mul_pos hw0 h1ρ]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - l - 2 * w / 5) h1ρ.le, mul_pos hw0 h1ρ]
  · intro l h1 h2 hh v hh1 hh2 hv1 hv2
    rw [hexp2, abs_le]
    have hv1' : m ≤ v := by linarith
    have hv2' : v ≤ 9 * m / 5 := by linarith
    have hg1 : (0 : ℝ) < 1 / (2 * M) := by positivity
    have hh0 : 0 < hh := lt_of_lt_of_le hg1 hh1
    constructor
    · have : hh * v ≤ 21 / (20 * m) * (9 * m / 5) :=
        mul_le_mul hh2 hv2' (by linarith) (by positivity)
      have e : 21 / (20 * m) * (9 * m / 5) = 189 / 100 := by field_simp; norm_num
      linarith
    · have : 1 / (2 * M) * m ≤ hh * v := mul_le_mul hh1 hv1' hm.le hh0.le
      have e : 1 / (2 * M) * m = m / (2 * M) := by ring
      linarith

/-- 异常步的权重 `e_i`：正常步（`h_i ∈ G`）为 `0`，异常步为 `2c + log(1 + M|h_i|)`。 -/
noncomputable def eAnom (m M c : ℝ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 1 / (2 * M) ≤ h i ∧ h i ≤ 21 / (20 * m) then 0 else 2 * c + log (1 + M * |h i|)

lemma eAnom_nonneg (hm : 0 < m) (hmM : m < M) {c : ℝ} (hc : 0 < c) (h : ℕ → ℝ) (i : ℕ) :
    0 ≤ eAnom m M c h i := by
  have hM : 0 < M := hm.trans hmM
  unfold eAnom
  split_ifs
  · exact le_rfl
  · have : 0 ≤ log (1 + M * |h i|) := Real.log_nonneg (by nlinarith [abs_nonneg (h i)])
    linarith

/-- `e_i ≤ C₇ D(h_i)`：区间 `G` 外 `D` 有正下界，且与 `log(1 + M|h|)` 同阶。 -/
lemma eAnom_le (hm : 0 < m) (hmM : m < M) {c : ℝ} (hc : 0 < c) (h : ℕ → ℝ) (i : ℕ) :
    eAnom m M c h i ≤ ((2 * c + C6 m M) / D0 m M + 1) * Dfun m M (h i) := by
  have hD0 := D0_pos hm hmM
  have hC := C6_nonneg hm hmM
  have hDn := Dfun_nonneg hm hmM (h i)
  have hK : 0 ≤ (2 * c + C6 m M) / D0 m M := by positivity
  unfold eAnom
  split_ifs with hcase
  · positivity
  · have hout : h i < 1 / (2 * M) ∨ 21 / (20 * m) < h i := by
      by_contra hno
      push Not at hno
      exact hcase hno
    have h1 := D0_le hm hmM hout
    have h2 := log_one_add_le hm hmM (h i)
    have h3 : 2 * c + C6 m M ≤ (2 * c + C6 m M) / D0 m M * Dfun m M (h i) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

/-- `T` 中的时刻都是正常步。 -/
lemma normal_of_mem (hm : 0 < m) (hmM : m < M) {c : ℝ} (hc : 0 < c) (h : ℕ → ℝ) {i : ℕ}
    (hi : i ∈ RisingSun.Tset (eAnom m M c h) c) :
    1 / (2 * M) ≤ h i ∧ h i ≤ 21 / (20 * m) := by
  have hM : 0 < M := hm.trans hmM
  by_contra hcase
  have hle := RisingSun.le_of_mem_Tset hi
  unfold eAnom at hle
  simp only [hcase, ite_false] at hle
  have : 0 ≤ log (1 + M * |h i|) := Real.log_nonneg (by nlinarith [abs_nonneg (h i)])
  linarith

/-- **定理 A（以式 (1) 为假设）。** -/
theorem theoremA_of_dual (hm : 0 < m) (hmM : m < M) (hDI : DualIntegral m M) (h : ℕ → ℝ) :
    ∃ g : ℝ → ℝ, GradClass m M g ∧ g 0 = 0 ∧
      ∃ r, qRate m M < r ∧ ∃ᶠ n in atTop, r ^ n ≤ |gd h g 1 n| := by
  classical
  by_contra hcon
  have hM : 0 < M := hm.trans hmM
  have hall : ∀ g : ℝ → ℝ, GradClass m M g → g 0 = 0 → ∀ r, qRate m M < r →
      ∀ᶠ n in atTop, |gd h g 1 n| < r ^ n := by
    intro g hg hg0 r hr
    by_contra hne
    rw [not_eventually] at hne
    exact hcon ⟨g, hg, hg0, r, hr, hne.mono fun n hn => not_lt.1 hn⟩
  have hq := qRate_pos hm hmM
  -- 1. 二次函数 ⇒ 引理 1
  have hQ : ∀ l, m ≤ l → l ≤ M → ∀ r, qRate m M < r →
      ∀ᶠ n in atTop, ∏ i ∈ range n, |1 - h i * l| < r ^ n := by
    intro l h1 h2 r hr
    have := hall _ (gradClass_quadratic ⟨h1, h2⟩) (by simp) r hr
    filter_upwards [this] with n hn
    rwa [gd_quadratic, Finset.abs_prod] at hn
  have hD := Dbar_tendsto hm hmM hDI h hQ
  -- 2. 常数、异常步与引理 2
  obtain ⟨l₁, l₂, δ, c, hl₁, hl₁₂, hl₂, hδ, hc, h6, hN⟩ := exists_consts hm hmM
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℝ, e = eAnom m M c h := ⟨_, rfl⟩
  have he0 : ∀ i, 0 ≤ e i := fun i => hedef ▸ eAnom_nonneg hm hmM hc h i
  have hE : Tendsto (fun n : ℕ => RisingSun.E e n / n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => ((2 * c + C6 m M) / D0 m M + 1) * Dbar m M h n)
        atTop (𝓝 0) := by
      simpa using hD.const_mul ((2 * c + C6 m M) / D0 m M + 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => div_nonneg (RisingSun.E_nonneg he0 n) (Nat.cast_nonneg n)) (fun n => ?_)
    unfold Dbar RisingSun.E
    rw [← mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => hedef ▸ eAnom_le hm hmM hc h i) (Nat.cast_nonneg n)
  obtain ⟨T, hTdef⟩ : ∃ T : Set ℕ, T = RisingSun.Tset e c := ⟨_, rfl⟩
  have hdens : Tendsto (fun n : ℕ => (tauT T n : ℝ) / n) atTop (𝓝 1) := by
    have := RisingSun.density_one he0 hc hE
    rw [← hTdef] at this
    exact this
  have hTnormal : ∀ i ∈ T, 1 / (2 * M) ≤ h i ∧ h i ≤ 21 / (20 * m) := by
    intro i hi
    rw [hTdef, hedef] at hi
    exact normal_of_mem hm hmM hc h hi
  have hg₁ : (0 : ℝ) < 1 / (2 * M) := by positivity
  -- 3. 对 J 中每个基准曲率，轨迹由固定的 g 实现并带来增益
  have hJ : ∀ l, l₁ ≤ l → l ≤ l₂ → ∀ r, qRate m M < r → ∀ᶠ n in atTop,
      (1 + 1 / (2 * M) * δ) ^ tauT T n * ∏ i ∈ range n, |1 - h i * l| < r ^ n := by
    intro l hl1 hl2 r hr
    obtain ⟨hlo, hhi, h6a, h6b⟩ := h6 l hl1 hl2
    have hb : ∀ i, |1 - h i * curvT h T l δ i| ≤ exp (e i - 2 * c) := by
      intro i
      obtain ⟨hv1, hv2⟩ := curvT_mem (h := h) (T := T) (l := l) hδ.le i
      by_cases hcase : 1 / (2 * M) ≤ h i ∧ h i ≤ 21 / (20 * m)
      · have he : e i = 0 := by rw [hedef]; unfold eAnom; simp only [hcase, and_self, ite_true]
        rw [he, zero_sub]
        exact hN l hl1 hl2 _ _ hcase.1 hcase.2 hv1 hv2
      · have he : e i = 2 * c + log (1 + M * |h i|) := by
          rw [hedef]; unfold eAnom; simp only [hcase, ite_false]
        have hpos : 0 < 1 + M * |h i| := by nlinarith [abs_nonneg (h i)]
        rw [he, show 2 * c + log (1 + M * |h i|) - 2 * c = log (1 + M * |h i|) by ring,
          Real.exp_log hpos]
        have hv0 : 0 ≤ curvT h T l δ i := by linarith
        have hvM : curvT h T l δ i ≤ M := by linarith
        have := abs_sub (1 : ℝ) (h i * curvT h T l δ i)
        rw [abs_one, abs_mul, abs_of_nonneg hv0] at this
        nlinarith [abs_nonneg (h i)]
    have hρ0 : 0 ≤ exp (-c) := (exp_pos _).le
    have hρ1 : exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨g, hg, hg0, hgd⟩ := exists_grad_traj hmM.le hδ.le hρ0 hρ1 hlo hhi h6a h6b
      (fun i j hij hmem => trajT_sep hc hTdef hb hij hmem)
    have := hall g hg hg0 r hr
    filter_upwards [this] with n hn
    rw [hgd] at hn
    refine lt_of_le_of_lt (trajT_gain hg₁.le hδ.le (fun i hi => ?_) n) hn
    obtain ⟨hn1, hn2⟩ := hTnormal i hi
    refine ⟨hn1, ?_⟩
    have := hN l hl1 hl2 (h i) l hn1 hn2 (by linarith) (by linarith)
    exact this.trans (Real.exp_le_one_iff.2 (by linarith))
  -- 4. 逐点上极限与上界版 Fatou
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = log (1 + 1 / (2 * M) * δ) := ⟨_, rfl⟩
  have hbase : 1 < 1 + 1 / (2 * M) * δ := by
    have : 0 < 1 / (2 * M) * δ := mul_pos hg₁ hδ
    linarith
  have hη : 0 < η := hηdef ▸ Real.log_pos hbase
  obtain ⟨Jset, hJdef⟩ : ∃ Jset : Set ℝ, Jset = {θ | l₁ ≤ lam m M θ ∧ lam m M θ ≤ l₂} :=
    ⟨_, rfl⟩
  have hJmeas : MeasurableSet Jset := by
    rw [hJdef]
    exact measurableSet_le measurable_const (measurable_lam hm hmM) |>.inter
      (measurableSet_le (measurable_lam hm hmM) measurable_const)
  have hp : 0 < muθ.real Jset := hJdef ▸ mu_pos hm hmM hl₁ hl₁₂ hl₂
  set ℓ : ℝ → ℝ := fun θ => log (qRate m M) - η * Jset.indicator (1 : ℝ → ℝ) θ with hℓ
  have hℓmeas : Measurable ℓ :=
    measurable_const.sub ((measurable_const.indicator hJmeas).const_mul η)
  have hind : Integrable (Jset.indicator (1 : ℝ → ℝ)) muθ :=
    (integrable_const (1 : ℝ)).indicator hJmeas
  have hℓint : Integrable ℓ muθ := (integrable_const _).sub (hind.const_mul η)
  have hℓlb : ∀ θ, log (qRate m M) - η ≤ ℓ θ := by
    intro θ
    by_cases hθ : θ ∈ Jset <;> simp [hℓ, hθ, hη.le]
  have hℓval : ∫ θ, ℓ θ ∂muθ = log (qRate m M) - η * muθ.real Jset := by
    simp only [hℓ]
    rw [integral_sub (integrable_const _) (hind.const_mul η), integral_const_mul,
      integral_indicator_one hJmeas]
    simp
  have hlim : ∀ᵐ θ ∂muθ, ∀ ε > 0, ∀ᶠ n in atTop, Fn m M h n θ ≤ ℓ θ + ε := by
    filter_upwards [ae_nonzero hm hmM h] with θ hθ ε hε
    have hlθ := lam_mem hm hmM θ
    have hFA : ∀ n, Fn m M h n θ ≤ Aavg h n (lam m M θ) := fun n => by
      unfold Fn
      linarith [Dbar_nonneg hm hmM h n]
    by_cases hθJ : θ ∈ Jset
    · have hℓθ : ℓ θ = log (qRate m M) - η := by simp [hℓ, hθJ]
      have hθJ' : l₁ ≤ lam m M θ ∧ lam m M θ ≤ l₂ := by rw [hJdef] at hθJ; exact hθJ
      have hlb := log_bound hq.1
        (fun n => tauT T n * η + ∑ i ∈ range n, log |1 - h i * lam m M θ|)
        (fun n => (1 + 1 / (2 * M) * δ) ^ tauT T n * ∏ i ∈ range n, |1 - h i * lam m M θ|)
        (fun n => by
          rw [Real.exp_add, Real.exp_nat_mul, hηdef, Real.exp_log (by linarith),
            exp_sum_log h _ hθ n])
        (hJ _ hθJ'.1 hθJ'.2) (ε / 2) (by positivity)
      have hτ : ∀ᶠ n : ℕ in atTop, 1 - ε / (2 * η) < (tauT T n : ℝ) / n :=
        hdens.eventually (lt_mem_nhds (by have : 0 < ε / (2 * η) := by positivity
                                          linarith))
      filter_upwards [hlb, hτ, eventually_gt_atTop 0] with n hn1 hn2 hn0
      have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hsplit : (tauT T n * η + ∑ i ∈ range n, log |1 - h i * lam m M θ|) / n
          = (tauT T n : ℝ) / n * η + Aavg h n (lam m M θ) := by
        unfold Aavg
        rw [add_div, mul_div_right_comm]
      rw [hsplit] at hn1
      have hprod : (1 - ε / (2 * η)) * η ≤ (tauT T n : ℝ) / n * η :=
        mul_le_mul_of_nonneg_right hn2.le hη.le
      have he : (1 - ε / (2 * η)) * η = η - ε / 2 := by field_simp
      rw [hℓθ]
      linarith [hFA n]
    · have hℓθ : ℓ θ = log (qRate m M) := by simp [hℓ, hθJ]
      have hlb := log_bound hq.1 (fun n => ∑ i ∈ range n, log |1 - h i * lam m M θ|)
        (fun n => ∏ i ∈ range n, |1 - h i * lam m M θ|)
        (fun n => (exp_sum_log h _ hθ n).le) (hQ _ hlθ.1 hlθ.2) ε hε
      filter_upwards [hlb] with n hn
      rw [hℓθ]
      have : Aavg h n (lam m M θ) ≤ log (qRate m M) + ε := hn
      linarith [hFA n]
  have hrf := rf_fun (μ := muθ) (Fn m M h) (C6 m M) (log (qRate m M) - η) ℓ
    (measurable_Fn hm hmM h) (integrable_Fn hDI h) (Fn_le hm hmM h) hℓmeas hℓint hℓlb hlim
    (η * muθ.real Jset / 2) (by positivity)
  obtain ⟨n, hn1, hn2⟩ := (hrf.and (eventually_gt_atTop 0)).exists
  rw [integral_Fn hDI h hn2, hℓval] at hn1
  nlinarith [mul_pos hη hp]

end Arcsine
