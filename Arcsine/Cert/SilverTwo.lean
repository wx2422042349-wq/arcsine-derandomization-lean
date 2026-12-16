import Arcsine.Basic

/-!
# 两步块 (√2, 2+√2) 的一维不扩张证书

**本文件由 `scripts/gen_block_cert.py` 自动生成，请勿手改。**
每个叶子只有一条 `linear_combination`，其系数是 Python 端用精确算术（`Fraction` 与 ℚ(√2)）
解线性规划得到的对偶 / Farkas 乘子；Lean 只做环恒等式与数值符号的核对。
-/

set_option maxHeartbeats 400000

namespace Arcsine.Cert

/-- 自动生成：2 个对偶证书叶子、0 个 Farkas 不可行叶子、1 次分支。 -/
theorem silverTwo_upper (r : ℝ) (hr2 : r * r = 2) (hr0 : 0 < r) (g : ℝ → ℝ)
    (hg : GradClass 0 1 g) (hg0 : g 0 = 0)
    (x0 x1 x2 : ℝ) (e0 : x0 = 1) (e1 : x1 = x0 - r * g x0) (e2 : x2 = x1 - (2 + r) * g x1) :
    x2 ≤ 1 := by
  have hrlo : (1.41421356 : ℝ) < r := by nlinarith
  have hrhi : r < (1.41421357 : ℝ) := by nlinarith
  have o0_1 : (0:ℝ) ≤ x0 := by rw [e0]; norm_num
  obtain ⟨p0_1, q0_1⟩ := hg 0 x0 o0_1
  rcases le_total 0 x1 with o0_2 | o2_0
  · obtain ⟨p0_2, q0_2⟩ := hg 0 x1 o0_2
    have t0 := mul_nonneg (show (0:ℝ) ≤ (0 + 1 * r) by linarith) (sub_nonneg.2 p0_1)
    have t1 := mul_nonneg (show (0:ℝ) ≤ (2 + 1 * r) by linarith) (sub_nonneg.2 p0_2)
    linear_combination t0 + t1 + 1 * e2 + 1 * e1 + 1 * e0 + ((-2) + (-2) * r) * hg0 + (0) * hr2
  · obtain ⟨p2_0, q2_0⟩ := hg x1 0 o2_0
    have t0 := mul_nonneg (show (0:ℝ) ≤ (2 + 1 * r) by linarith) (sub_nonneg.2 q0_1)
    have t1 := mul_nonneg (show (0:ℝ) ≤ (2 + 1 * r) by linarith) (sub_nonneg.2 q2_0)
    linear_combination t0 + t1 + 1 * e2 + ((-1) + (-1) * r) * e1 + 1 * e0 + (1 * g x0) * hr2

/-- 自动生成：3 个对偶证书叶子、0 个 Farkas 不可行叶子、2 次分支。 -/
theorem silverTwo_lower (r : ℝ) (hr2 : r * r = 2) (hr0 : 0 < r) (g : ℝ → ℝ)
    (hg : GradClass 0 1 g) (hg0 : g 0 = 0)
    (x0 x1 x2 : ℝ) (e0 : x0 = 1) (e1 : x1 = x0 - r * g x0) (e2 : x2 = x1 - (2 + r) * g x1) :
    -1 ≤ x2 := by
  have hrlo : (1.41421356 : ℝ) < r := by nlinarith
  have hrhi : r < (1.41421357 : ℝ) := by nlinarith
  have o0_1 : (0:ℝ) ≤ x0 := by rw [e0]; norm_num
  obtain ⟨p0_1, q0_1⟩ := hg 0 x0 o0_1
  rcases le_total 0 x1 with o0_2 | o2_0
  · obtain ⟨p0_2, q0_2⟩ := hg 0 x1 o0_2
    rcases le_total x0 x1 with o1_2 | o2_1
    · obtain ⟨p1_2, q1_2⟩ := hg x0 x1 o1_2
      have t0 := mul_nonneg (show (0:ℝ) ≤ (2 + 1 * r) by linarith) (sub_nonneg.2 q1_2)
      have tr : (0:ℝ) ≤ 2 := by linarith
      linear_combination t0 + tr + (-1) * e2 + (1 + 1 * r) * e1 + (-1) * e0 + ((-1) * g x0) * hr2
    · obtain ⟨p2_1, q2_1⟩ := hg x1 x0 o2_1
      have t0 := mul_nonneg (show (0:ℝ) ≤ 2 by linarith) (sub_nonneg.2 q0_2)
      have t1 := mul_nonneg (show (0:ℝ) ≤ (0 + 1 * r) by linarith) (sub_nonneg.2 p2_1)
      linear_combination t0 + t1 + (-1) * e2 + 1 * e1 + 1 * e0 + 2 * hg0 + (0) * hr2
  · obtain ⟨p2_0, q2_0⟩ := hg x1 0 o2_0
    have t0 := mul_nonneg (show (0:ℝ) ≤ (0 + 1 * r) by linarith) (sub_nonneg.2 q0_1)
    have t1 := mul_nonneg (show (0:ℝ) ≤ (2 + 1 * r) by linarith) (sub_nonneg.2 p2_0)
    have tr : (0:ℝ) ≤ (2 + (-1) * r) := by linarith
    linear_combination t0 + t1 + tr + (-1) * e2 + (-1) * e1 + ((-1) + 1 * r) * e0 + (2 + 2 * r) * hg0 + (0) * hr2

end Arcsine.Cert
