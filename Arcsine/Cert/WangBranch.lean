import Arcsine.Cert.NonExp

/-!
# Wang 四块递推的两支：单独一支在一维第 1 层就扩张

Y. Wang（2026-11-29）的随机四块递推用一枚硬币在两组桥系数之间选择：
low `b = (1/4, 88/75, 5/12)`，high `b = (3/5, 247/300, 5/12)`，质量 `R = 146/25`。
对应的确定性四步块是 `(1+b₁, 1+b₂, 1+b₃, 1+R)`。本文件用精确有理数证明：
每一支单独构成的四步块在一维都不是不扩张的（`fable/proxy_T1.md` 的结论 T1-B）。

* high 支：二次函数 `f = x²/2`（`g = id`）给出 `x₄ = 18031/15000 > 1`。
* low 支：`g(x) = min(x, 4/9)` 给出 `x₄ = -12848/10125`，`|x₄| > 1`。
-/

namespace Arcsine.Cert

/-- Wang 的 high 支四步块在一维扩张（见证：`g = id`）。 -/
theorem wangHigh_not_nonExp : ¬ NonExp [8 / 5, 547 / 300, 17 / 12, 171 / 25] := by
  intro h
  have hN := (nonExp_iff_norm _).1 h
  have hg : GradClass 0 1 (fun x : ℝ => x) := by
    intro x y hxy
    constructor <;> linarith
  have key := hN _ hg rfl
  have e : gdList [8 / 5, 547 / 300, 17 / 12, 171 / 25] (fun x : ℝ => x) 1 = 18031 / 15000 := by
    simp only [gdList_cons, gdList_nil]
    norm_num
  rw [e, abs_of_pos (by norm_num)] at key
  norm_num at key

/-- Wang 的 low 支四步块在一维扩张（见证：`g = min(·, 4/9)`）。 -/
theorem wangLow_not_nonExp : ¬ NonExp [5 / 4, 163 / 75, 17 / 12, 171 / 25] := by
  intro h
  have hN := (nonExp_iff_norm _).1 h
  have hg : GradClass 0 1 (fun x : ℝ => min x (4 / 9)) := by
    intro x y hxy
    simp only [min_def]
    split_ifs <;> constructor <;> linarith
  have h0 : (fun x : ℝ => min x (4 / 9)) 0 = 0 := by norm_num
  have key := hN _ hg h0
  have e : gdList [5 / 4, 163 / 75, 17 / 12, 171 / 25] (fun x : ℝ => min x (4 / 9)) 1
      = -12848 / 10125 := by
    simp only [gdList_cons, gdList_nil]
    norm_num [min_def]
  rw [e, abs_of_neg (by norm_num)] at key
  norm_num at key

end Arcsine.Cert
