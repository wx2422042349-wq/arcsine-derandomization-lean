import Arcsine.Projection

/-!
# 平面 `ℝ²` 的坐标辅助引理

把 `EuclideanSpace ℝ (Fin 2)` 的向量写成 `mk2 a b`，并给出减法、数乘、内积、范数的坐标公式，
使二维证书只剩有理数运算。
-/

namespace Arcsine

/-- 欧氏平面。 -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- 坐标为 `(a, b)` 的向量。 -/
def mk2 (a b : ℝ) : E2 := !₂[a, b]

@[simp] lemma mk2_apply_zero (a b : ℝ) : mk2 a b 0 = a := by simp [mk2]

@[simp] lemma mk2_apply_one (a b : ℝ) : mk2 a b 1 = b := by simp [mk2]

lemma mk2_sub (a b c d : ℝ) : mk2 a b - mk2 c d = mk2 (a - c) (b - d) := by
  ext i; fin_cases i <;> simp

lemma mk2_add (a b c d : ℝ) : mk2 a b + mk2 c d = mk2 (a + c) (b + d) := by
  ext i; fin_cases i <;> simp

lemma smul_mk2 (t a b : ℝ) : t • mk2 a b = mk2 (t * a) (t * b) := by
  ext i; fin_cases i <;> simp

lemma mk2_zero : mk2 0 0 = 0 := by
  ext i; fin_cases i <;> simp

lemma inner_mk2 (a b c d : ℝ) : inner ℝ (mk2 a b) (mk2 c d) = a * c + b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma norm_sq_mk2 (a b : ℝ) : ‖mk2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mk2]
  ring

end Arcsine
