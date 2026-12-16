import Arcsine.Lemma1
import Arcsine.DualIntegral
import Arcsine.Cert.GiantsMu

/-!
# 计数界（`fable/breakthrough/main.md` 引理 5 的势不等式部分）

设步长 `h 0, …, h (n-1)` 的二次多项式 `P(λ) = ∏ (1 - h_i λ)` 在 `[m, M]` 上满足 `|P| ≤ Λ`。
对对偶（反正弦）测度积分 `log |P|`，由式 (1)（`dualIntegral`）得

* `potential_bound`：`∑ D(h_i) ≤ log Λ - n log q`；
* `count_bound`：取 `m = 1/U`、`M = 1`，则
  `#{i < n : h_i ≥ 2U - 1} · log (3 + 2√2) ≤ log Λ - n log q(1/U, 1)`，
  其中 `q(1/U, 1) = (√U - 1)/(√U + 1)`（`qRate_inv`），`log (3 + 2√2) = arcosh 3`。
-/

namespace Arcsine

open MeasureTheory Real Set Filter Topology Finset

section
variable {m M : ℝ}

/-- 势不等式：`∑ D(h_i) ≤ log Λ - n log q`。 -/
theorem potential_bound (hm : 0 < m) (hmM : m < M) (h : ℕ → ℝ) (n : ℕ) {Λ : ℝ}
    (hP : ∀ l, m ≤ l → l ≤ M → |∏ i ∈ range n, (1 - h i * l)| ≤ Λ) :
    ∑ i ∈ range n, Dfun m M (h i) ≤ log Λ - n * log (qRate m M) := by
  have hDI := dualIntegral hm hmM
  have hint : ∫ θ, ∑ i ∈ range n, log |1 - h i * lam m M θ| ∂muθ
      = ∑ i ∈ range n, (log (qRate m M) + Dfun m M (h i)) := by
    rw [integral_finsetSum _ fun i _ => (hDI (h i)).1]
    exact sum_congr rfl fun i _ => (hDI (h i)).2
  have hae : ∀ᵐ θ ∂muθ, ∑ i ∈ range n, log |1 - h i * lam m M θ| ≤ log Λ := by
    filter_upwards [ae_nonzero hm hmM h] with θ hθ
    have hl := lam_mem hm hmM θ
    have hprod : ∑ i ∈ range n, log |1 - h i * lam m M θ|
        = log |∏ i ∈ range n, (1 - h i * lam m M θ)| := by
      rw [Finset.abs_prod, Real.log_prod]
      intro i _
      exact abs_ne_zero.2 (hθ i)
    rw [hprod]
    have hpos : 0 < |∏ i ∈ range n, (1 - h i * lam m M θ)| :=
      abs_pos.2 (Finset.prod_ne_zero_iff.2 fun i _ => hθ i)
    exact Real.log_le_log hpos (hP _ hl.1 hl.2)
  have hle : ∫ θ, ∑ i ∈ range n, log |1 - h i * lam m M θ| ∂muθ ≤ ∫ _θ, log Λ ∂muθ :=
    integral_mono_ae (integrable_finsetSum _ fun i _ => (hDI (h i)).1) (integrable_const _) hae
  rw [hint, integral_const, probReal_univ, one_smul, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul] at hle
  linarith

end

/-- `q(1/U, 1) = (√U - 1)/(√U + 1)`。 -/
lemma qRate_inv {U : ℝ} (hU : 0 < U) : qRate (1 / U) 1 = (√U - 1) / (√U + 1) := by
  unfold qRate
  rw [show (1 : ℝ) / (1 / U) = U by field_simp]

/-- `h ≥ 2U - 1` 时 `D(h) ≥ arcosh 3 = log (3 + 2√2)`（`m = 1/U`、`M = 1`）。 -/
lemma Dfun_ge_of_giant {U : ℝ} (hU : 1 < U) {h : ℝ} (hh : 2 * U - 1 ≤ h) :
    log (3 + 2 * √2) ≤ Dfun (1 / U) 1 h := by
  have hU0 : 0 < U := by linarith
  have hs : sI (1 / U) 1 = (1 + U) / 2 := by
    unfold sI
    rw [show (1 : ℝ) / (1 / U) = U by field_simp]
    norm_num
  have hd : dI (1 / U) 1 = (U - 1) / 2 := by
    unfold dI
    rw [show (1 : ℝ) / (1 / U) = U by field_simp]
    norm_num
  have hdpos : 0 < (U - 1) / 2 := by linarith
  have habs : |h - (1 + U) / 2| = h - (1 + U) / 2 := abs_of_nonneg (by linarith)
  have hy : 3 ≤ |h - (1 + U) / 2| / ((U - 1) / 2) := by
    rw [habs, le_div_iff₀ hdpos]
    linarith
  have hnot : ¬ |h - (1 + U) / 2| ≤ (U - 1) / 2 := by
    rw [habs]
    intro hcon
    linarith
  unfold Dfun
  rw [hs, hd]
  simp only [hnot, ite_false]
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : 2 * √2 ≤ √((|h - (1 + U) / 2| / ((U - 1) / 2)) ^ 2 - 1) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  exact Real.log_le_log (by positivity) (by linarith)

/-- 计数界：`#{i < n : h_i ≥ 2U - 1} · arcosh 3 ≤ log Λ - n log q(1/U, 1)`。 -/
theorem count_bound {U : ℝ} (hU : 1 < U) (h : ℕ → ℝ) (n : ℕ) {Λ : ℝ}
    (hP : ∀ l, 1 / U ≤ l → l ≤ 1 → |∏ i ∈ range n, (1 - h i * l)| ≤ Λ) :
    (((range n).filter (fun i => 2 * U - 1 ≤ h i)).card : ℝ) * log (3 + 2 * √2)
      ≤ log Λ - n * log (qRate (1 / U) 1) := by
  have hm : (0 : ℝ) < 1 / U := by positivity
  have hmM : 1 / U < 1 := by
    rw [div_lt_one (by linarith)]
    exact hU
  have h1 := potential_bound hm hmM h n hP
  have h2 : (((range n).filter (fun i => 2 * U - 1 ≤ h i)).card : ℝ) * log (3 + 2 * √2)
      ≤ ∑ i ∈ (range n).filter (fun i => 2 * U - 1 ≤ h i), Dfun (1 / U) 1 (h i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => Dfun_ge_of_giant hU (mem_filter.1 hi).2
  have h3 : ∑ i ∈ (range n).filter (fun i => 2 * U - 1 ≤ h i), Dfun (1 / U) 1 (h i)
      ≤ ∑ i ∈ range n, Dfun (1 / U) 1 (h i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => Dfun_nonneg hm hmM _
  linarith

end Arcsine

/-! ### 接到步长表（`List ℝ`）上的不扩张 / 有界定义 -/

namespace Arcsine.Cert

open Real Finset

lemma gdList_quadratic (l : ℝ) : ∀ (hs : List ℝ) (x : ℝ),
    gdList hs (fun y => l * y) x = x * (hs.map (fun a => 1 - a * l)).prod
  | [], x => by simp
  | a :: t, x => by
    rw [gdList_cons, gdList_quadratic l t]
    simp only [List.map_cons, List.prod_cons]
    ring

lemma list_prod_eq_range (f : ℝ → ℝ) : ∀ hs : List ℝ,
    (hs.map f).prod = ∏ i ∈ range hs.length, f (hs.getD i 0)
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ',
      list_prod_eq_range f t]
    simp [mul_comm]

/-- `F_{μ,1}` 上有界的块的计数界：`1/U ≥ μ`、`U > 1` 时
`#{i : h_i ≥ 2U - 1} · arcosh 3 ≤ log Λ - n log q(1/U, 1)`。 -/
theorem bddBy_count_bound {μ Λ : ℝ} {hs : List ℝ} (hb : BddBy μ Λ hs)
    {U : ℝ} (hU : 1 < U) (hμU : μ ≤ 1 / U) :
    (((range hs.length).filter (fun i => 2 * U - 1 ≤ hs.getD i 0)).card : ℝ)
        * log (3 + 2 * √2)
      ≤ log Λ - hs.length * log (qRate (1 / U) 1) := by
  refine count_bound hU (fun i => hs.getD i 0) hs.length ?_
  intro l hl1 hl2
  have hg : GradClass μ 1 (fun x => l * x) := gradClass_quadratic ⟨hμU.trans hl1, hl2⟩
  have := hb (fun x => l * x) hg (by simp)
  rwa [gdList_quadratic, one_mul, list_prod_eq_range] at this

/-- 不扩张块（`μ = 0`、`Λ = 1`）的计数界。 -/
theorem nonExp_count_bound {hs : List ℝ} (hne : NonExp hs) {U : ℝ} (hU : 1 < U) :
    (((range hs.length).filter (fun i => 2 * U - 1 ≤ hs.getD i 0)).card : ℝ)
        * log (3 + 2 * √2)
      ≤ -(hs.length * log (qRate (1 / U) 1)) := by
  have hN := (nonExp_iff_norm hs).1 hne
  have hb : BddBy 0 1 hs := fun g hg hg0 => hN g hg hg0
  have := bddBy_count_bound hb hU (by positivity)
  rw [Real.log_one, zero_sub] at this
  exact this

end Arcsine.Cert
