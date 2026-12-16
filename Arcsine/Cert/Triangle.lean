import Arcsine.Plane

/-!
# 二维三角形反例（《有限块与递推》第 3 节）

**本文件由 `scripts/gen_triangle_cert.py` 自动生成，请勿手改。**

`K = conv{(1,0), (-5,-3), (9/40, 27/200)}`，`∇f = Π_K`（见 `Arcsine/Projection.lean`：
`f` 凸、1-光滑，`∇f = Π_K`）。原点在 `K` 的边 `vB vC` 上，故 `∇f(0) = 0`；零梯度集是一条射线，
极小点不唯一，这里只针对极小点 `x* = 0`。以四步有理块从 `x₀ = (1,0)` 出发，`‖x₄‖² > 5/2`。
-/

namespace Arcsine.Cert

noncomputable def vA : E2 := mk2 1 0
noncomputable def vB : E2 := mk2 (-5) (-3)
noncomputable def vC : E2 := mk2 (9/40) (27/200)

/-- 三角形 `K`。 -/
noncomputable def K : Set E2 := convexHull ℝ {vA, vB, vC}

/-- 第 0 步：`Π_K x_0`。 -/
lemma proj0 (P : E2 → E2) (hP : IsProj K P) :
    P (mk2 1 0) = mk2 1 0 := by
  have hmem : mk2 1 0 ∈ K := by
    have e : mk2 1 0 = (1 - 0 : ℝ) • vA + (0 : ℝ) • vB := by
      rw [vA, vB, smul_mk2, smul_mk2, mk2_add]
      congr 1 <;> norm_num
    rw [e]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  refine hP.eq_of_vi hmem (vi_convexHull ?_)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [vA, mk2_sub, inner_mk2]; norm_num
  · simp only [vB, mk2_sub, inner_mk2]; norm_num
  · simp only [vC, mk2_sub, inner_mk2]; norm_num

lemma upd0 : mk2 1 0 - ((214/125) : ℝ) • mk2 1 0 = mk2 (-89/125) 0 := by
  rw [smul_mk2, mk2_sub]
  congr 1 <;> norm_num

/-- 第 1 步：`Π_K x_1`。 -/
lemma proj1 (P : E2 → E2) (hP : IsProj K P) :
    P (mk2 (-89/125) 0) = mk2 (-89/170) (-267/850) := by
  have hmem : mk2 (-89/170) (-267/850) ∈ K := by
    have e : mk2 (-89/170) (-267/850) = (1 - (3044/3553) : ℝ) • vB + ((3044/3553) : ℝ) • vC := by
      rw [vB, vC, smul_mk2, smul_mk2, mk2_add]
      congr 1 <;> norm_num
    rw [e]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  refine hP.eq_of_vi hmem (vi_convexHull ?_)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [vA, mk2_sub, inner_mk2]; norm_num
  · simp only [vB, mk2_sub, inner_mk2]; norm_num
  · simp only [vC, mk2_sub, inner_mk2]; norm_num

lemma upd1 : mk2 (-89/125) 0 - ((403/200) : ℝ) • mk2 (-89/170) (-267/850) = mk2 (11659/34000) (107601/170000) := by
  rw [smul_mk2, mk2_sub]
  congr 1 <;> norm_num

/-- 第 2 步：`Π_K x_2`。 -/
lemma proj2 (P : E2 → E2) (hP : IsProj K P) :
    P (mk2 (11659/34000) (107601/170000)) = mk2 (107415719/420818000) (272963277/2104090000) := by
  have hmem : mk2 (107415719/420818000) (272963277/2104090000) ∈ K := by
    have e : mk2 (107415719/420818000) (272963277/2104090000) = (1 - (10109751/10520450) : ℝ) • vA + ((10109751/10520450) : ℝ) • vC := by
      rw [vA, vC, smul_mk2, smul_mk2, mk2_add]
      congr 1 <;> norm_num
    rw [e]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  refine hP.eq_of_vi hmem (vi_convexHull ?_)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [vA, mk2_sub, inner_mk2]; norm_num
  · simp only [vB, mk2_sub, inner_mk2]; norm_num
  · simp only [vC, mk2_sub, inner_mk2]; norm_num

lemma upd2 : mk2 (11659/34000) (107601/170000) - ((1231/1000) : ℝ) • mk2 (107415719/420818000) (272963277/2104090000) = mk2 (12074692911/420818000000) (995759783013/2104090000000) := by
  rw [smul_mk2, mk2_sub]
  congr 1 <;> norm_num

/-- 第 3 步：`Π_K x_3`。 -/
lemma proj3 (P : E2 → E2) (hP : IsProj K P) :
    P (mk2 (12074692911/420818000000) (995759783013/2104090000000)) = mk2 (9/40) (27/200) := by
  have hmem : mk2 (9/40) (27/200) ∈ K := by
    have e : mk2 (9/40) (27/200) = (1 - 1 : ℝ) • vA + (1 : ℝ) • vC := by
      rw [vA, vC, smul_mk2, smul_mk2, mk2_add]
      congr 1 <;> norm_num
    rw [e]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  refine hP.eq_of_vi hmem (vi_convexHull ?_)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [vA, mk2_sub, inner_mk2]; norm_num
  · simp only [vB, mk2_sub, inner_mk2]; norm_num
  · simp only [vC, mk2_sub, inner_mk2]; norm_num

lemma upd3 : mk2 (12074692911/420818000000) (995759783013/2104090000000) - ((3479/500) : ℝ) • mk2 (9/40) (27/200) = mk2 (-646736926989/420818000000) (-980675076687/2104090000000) := by
  rw [smul_mk2, mk2_sub]
  congr 1 <;> norm_num

/-- 原点属于 `K`（在边 `vB vC` 上），`Π_K 0 = 0`。 -/
lemma proj_origin (P : E2 → E2) (hP : IsProj K P) :
    P (mk2 0 0) = mk2 0 0 := by
  have hmem : mk2 0 0 ∈ K := by
    have e : mk2 0 0 = (1 - (200/209) : ℝ) • vB + ((200/209) : ℝ) • vC := by
      rw [vB, vC, smul_mk2, smul_mk2, mk2_add]
      congr 1 <;> norm_num
    rw [e]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  refine hP.eq_of_vi hmem (vi_convexHull ?_)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [vA, mk2_sub, inner_mk2]; norm_num
  · simp only [vB, mk2_sub, inner_mk2]; norm_num
  · simp only [vC, mk2_sub, inner_mk2]; norm_num

/-- 四步后的精确终点。 -/
theorem triangle_endpoint (P : E2 → E2) (hP : IsProj K P) :
    gdVec [(214/125), (403/200), (1231/1000), (3479/500)] P (mk2 1 0) = mk2 (-646736926989/420818000000) (-980675076687/2104090000000) := by
  simp only [gdVec, List.foldl]
  rw [proj0 P hP, upd0, proj1 P hP, upd1, proj2 P hP, upd2, proj3 P hP, upd3]

/-- **二维反例**：对极小点 `x* = 0`，四步有理块把距离平方放大到 `5/2` 倍以上。 -/
theorem triangle_expands (P : E2 → E2) (hP : IsProj K P) :
    P 0 = 0 ∧
    5 / 2 * ‖mk2 1 0 - 0‖ ^ 2 < ‖gdVec [(214/125), (403/200), (1231/1000), (3479/500)] P (mk2 1 0) - 0‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have := proj_origin P hP
    rwa [mk2_zero] at this
  · rw [triangle_endpoint P hP, sub_zero, sub_zero, norm_sq_mk2, norm_sq_mk2]
    norm_num

/-- 投影存在（`K` 是紧凸集），所以上面的定理不是空真的。 -/
theorem exists_proj_K : ∃ P : E2 → E2, IsProj K P := by
  have hfin : ({vA, vB, vC} : Set E2).Finite := by simp
  refine exists_isProj ⟨vA, subset_convexHull ℝ _ (by simp)⟩
    (hfin.isCompact_convexHull ℝ).isComplete (convex_convexHull ℝ _)

/-- 合并陈述：存在凸、1-光滑的 `f : ℝ² → ℝ`（`∇f = P`，`P` 为 1-Lipschitz，`∇f(0) = 0` 且原点是
全局极小点），使四步有理块满足 `‖x₄‖² > (5/2) ‖x₀‖²`。 -/
theorem triangle_counterexample :
    ∃ (f : E2 → ℝ) (P : E2 → E2),
      (∀ x, HasGradientAt f (P x) x) ∧ LipschitzWith 1 P ∧
      (∀ x y, f x + inner ℝ (P x) (y - x) ≤ f y) ∧
      P 0 = 0 ∧ (∀ y, f 0 ≤ f y) ∧
      5 / 2 * ‖mk2 1 0 - 0‖ ^ 2 < ‖gdVec [(214/125), (403/200), (1231/1000), (3479/500)] P (mk2 1 0) - 0‖ ^ 2 := by
  obtain ⟨P, hP⟩ := exists_proj_K
  have h0 : (0 : E2) ∈ K := by
    have := (hP 0).1
    rwa [(triangle_expands P hP).1] at this
  exact ⟨projPotential P, P, hP.hasGradientAt, hP.lipschitz, hP.potential_lower,
    (triangle_expands P hP).1, (hP.zero_isMin h0).2, (triangle_expands P hP).2⟩

end Arcsine.Cert
