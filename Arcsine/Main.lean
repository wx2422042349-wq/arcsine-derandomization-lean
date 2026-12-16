import Arcsine.TheoremA
import Arcsine.DualIntegral

/-!
# 定理 A 的最终陈述

式 (1)（对偶积分 `K(h) = log q + D(h)`）由 `Arcsine/DualIntegral.lean` 中的 `dualIntegral` 证明
（借助 Mathlib 的 `circleAverage_log_norm_sub_const_eq_posLog`），本项目不含自定义公理。
-/

namespace Arcsine

open Filter

/-- **定理 A。** 对每个预先给定的无限实步长序列 `h`，存在固定的 `f`（`f' = g`，
`g ∈ GradClass m M`，`g 0 = 0`）和 `r > q`，使从 `x₀ = 1` 出发的梯度下降满足
`r^n ≤ |x_n|` 对无穷多个 `n` 成立，即 `limsup |x_n|^{1/n} ≥ r > q`。 -/
theorem theoremA {m M : ℝ} (hm : 0 < m) (hmM : m < M) (h : ℕ → ℝ) :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ GradClass m M g ∧ g 0 = 0 ∧
      ∃ r, qRate m M < r ∧ ∃ᶠ n in atTop, r ^ n ≤ |gd h g 1 n| := by
  obtain ⟨g, hg, hg0, hr⟩ := theoremA_of_dual hm hmM (dualIntegral hm hmM) h
  obtain ⟨f, hf⟩ := hg.exists_primitive
  exact ⟨f, g, hf, hg, hg0, hr⟩

end Arcsine
