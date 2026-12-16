import Arcsine.Basic

/-!
# 到凸集的投影作为梯度

设 `P` 是到集合 `K` 的度量投影（用变分不等式刻画）。则
* `P` 是 1-Lipschitz 的；
* `f x = ⟪P x, x⟫ - ‖P x‖²/2`（即 `max_{v ∈ K} ⟪v, x⟫ - ‖v‖²/2`）处处可微，`∇f = P`；
* `f` 满足一阶凸性不等式 `f y ≥ f x + ⟪∇f x, y - x⟫`。
于是“以 `P` 为梯度做梯度下降”就是对一个凸、1-光滑函数做梯度下降。
-/

namespace Arcsine

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {P : E → E}

/-- `P` 是到 `K` 的度量投影。 -/
def IsProj (K : Set E) (P : E → E) : Prop :=
  ∀ x, P x ∈ K ∧ ∀ v ∈ K, inner ℝ (x - P x) (v - P x) ≤ 0

/-- 投影对应的势函数 `f(x) = ⟪P x, x⟫ - ‖P x‖²/2`。 -/
noncomputable def projPotential (P : E → E) (x : E) : ℝ :=
  inner ℝ (P x) x - ‖P x‖ ^ 2 / 2

/-- 唯一性：满足变分不等式的点就是投影。 -/
lemma IsProj.eq_of_vi (hP : IsProj K P) {x g : E} (hg : g ∈ K)
    (h : ∀ v ∈ K, inner ℝ (x - g) (v - g) ≤ 0) : P x = g := by
  have a := (hP x).2 g hg
  have b := h (P x) (hP x).1
  have key : inner ℝ (g - P x) (g - P x) ≤ 0 := by
    have e : inner ℝ (g - P x) (g - P x)
        = inner ℝ (x - P x) (g - P x) + inner ℝ (x - g) (P x - g) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  have := real_inner_self_nonpos.1 key
  exact (sub_eq_zero.1 this).symm

lemma IsProj.self_of_mem (hP : IsProj K P) {x : E} (hx : x ∈ K) : P x = x :=
  hP.eq_of_vi hx (by simp)

lemma IsProj.inner_le (hP : IsProj K P) (x y : E) :
    ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y) := by
  have a := (hP x).2 (P y) (hP y).1
  have b := (hP y).2 (P x) (hP x).1
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at a b ⊢
  linarith

/-- 投影是 1-Lipschitz 的。 -/
theorem IsProj.norm_sub_le (hP : IsProj K P) (x y : E) : ‖P x - P y‖ ≤ ‖x - y‖ := by
  have h1 := hP.inner_le x y
  have h2 := real_inner_le_norm (x - y) (P x - P y)
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ‖P x - P y‖ := lt_of_le_of_lt (norm_nonneg _) hcon
  nlinarith [mul_lt_mul_of_pos_right hcon hpos]

theorem IsProj.lipschitz (hP : IsProj K P) : LipschitzWith 1 P :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_eq_norm] using hP.norm_sub_le x y

/-- 一阶凸性不等式（下界）。 -/
theorem IsProj.potential_lower (hP : IsProj K P) (x y : E) :
    projPotential P x + inner ℝ (P x) (y - x) ≤ projPotential P y := by
  have a := (hP y).2 (P x) (hP x).1
  have n := sq_nonneg ‖P x - P y‖
  rw [← real_inner_self_eq_norm_sq] at n
  unfold projPotential
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at a n ⊢
  have c1 := real_inner_comm (P x) (P y)
  have c2 := real_inner_comm (P x) y
  have c3 := real_inner_comm (P y) y
  linarith

/-- 二次上界：`f y ≤ f x + ⟪P x, y - x⟫ + ‖y - x‖²`。 -/
theorem IsProj.potential_upper (hP : IsProj K P) (x y : E) :
    projPotential P y ≤ projPotential P x + inner ℝ (P x) (y - x) + ‖y - x‖ ^ 2 := by
  have h1 := hP.potential_lower y x
  have h2 : inner ℝ (P y - P x) (y - x) ≤ ‖y - x‖ ^ 2 := by
    have := real_inner_le_norm (P y - P x) (y - x)
    have := hP.norm_sub_le y x
    nlinarith [norm_nonneg (y - x), norm_nonneg (P y - P x)]
  simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
  linarith

/-- `∇f = P`。 -/
theorem IsProj.hasGradientAt [CompleteSpace E] (hP : IsProj K P) (x : E) :
    HasGradientAt (projPotential P) (P x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
  have hlt : ‖h‖ < c := by simpa using hh
  have lo := hP.potential_lower x (x + h)
  have hi := hP.potential_upper x (x + h)
  simp only [add_sub_cancel_left] at lo hi
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [norm_nonneg h]
  · nlinarith [norm_nonneg h]

/-- 原点属于 `K` 时，原点是 `f` 的一个全局极小点（`∇f(0) = 0`）。 -/
theorem IsProj.zero_isMin (hP : IsProj K P) (h0 : (0 : E) ∈ K) :
    P 0 = 0 ∧ ∀ y, projPotential P 0 ≤ projPotential P y := by
  have hP0 := hP.self_of_mem h0
  refine ⟨hP0, fun y => ?_⟩
  have := hP.potential_lower 0 y
  simpa [hP0] using this

/-- 闭凸非空集上投影存在。 -/
theorem exists_isProj (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ P : E → E, IsProj K P := by
  choose P hPK hP using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  exact ⟨P, fun x => ⟨hPK x, (norm_eq_iInf_iff_real_inner_le_zero hconv (hPK x)).1 (hP x)⟩⟩

/-- 变分不等式只需在生成元上检验。 -/
lemma vi_convexHull {s : Set E} {x g : E} (h : ∀ v ∈ s, inner ℝ (x - g) (v - g) ≤ 0) :
    ∀ v ∈ convexHull ℝ s, inner ℝ (x - g) (v - g) ≤ 0 := by
  have hconv : Convex ℝ {v : E | inner ℝ (x - g) (v - g) ≤ 0} := by
    intro a ha b hb t u ht hu htu
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have e : t • a + u • b - g = t • (a - g) + u • (b - g) := by
      rw [smul_sub, smul_sub]
      have : g = t • g + u • g := by rw [← add_smul, htu, one_smul]
      nth_rewrite 1 [this]
      abel
    rw [e, inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith [mul_nonneg ht (neg_nonneg.2 ha), mul_nonneg hu (neg_nonneg.2 hb)]
  exact fun v hv => convexHull_min (fun v hv => h v hv) hconv hv

/-- 向量形式的梯度下降终点。 -/
def gdVec (hs : List ℝ) (P : E → E) (x0 : E) : E :=
  hs.foldl (fun x h => x - h • P x) x0

end Arcsine
