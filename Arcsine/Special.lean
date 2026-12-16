import Arcsine.Interp

/-!
# 可直接核算的特例（《精确渐近因子的障碍》第 6 节）

`m = 1`、`M = 5/4`，步长 `4/5 ≤ h_i ≤ 1`。每一步在两个曲率 `21/20`、`6/5` 中取较坏者。
结论：存在一个固定的 `f ∈ F_{1,5/4}`，`f'(0) = 0`，使得从 `x₀ = 1` 出发对**所有** `n` 有
`|x_n| ≥ (1/15)^n`，而 `1/15 > q = (√5 - 2)/(√5 + 2)`。
-/

namespace Arcsine.Special

open Real

/-- 每步选的曲率：两个候选中使 `|1 - h v|` 较大者。 -/
noncomputable def curv (h : ℝ) : ℝ :=
  if |1 - h * (21 / 20)| ≤ |1 - h * (6 / 5)| then 6 / 5 else 21 / 20

lemma curv_mem (h : ℝ) : 21 / 20 ≤ curv h ∧ curv h ≤ 6 / 5 := by
  unfold curv
  split_ifs <;> norm_num

/-- 较坏因子至少 `1/15`，且任一选择的因子至多 `1/5 (≤ 1/4)`。 -/
lemma factor_bounds {h : ℝ} (h1 : 4 / 5 ≤ h) (h2 : h ≤ 1) :
    1 / 15 ≤ |1 - h * curv h| ∧ |1 - h * curv h| ≤ 1 / 5 := by
  unfold curv
  split_ifs with hc
  · refine ⟨?_, by rw [abs_le]; constructor <;> linarith⟩
    by_contra hlt
    push Not at hlt
    have ha := lt_of_le_of_lt hc hlt
    rw [abs_lt] at ha hlt
    linarith [ha.2, hlt.1]
  · refine ⟨?_, by rw [abs_le]; constructor <;> linarith⟩
    push Not at hc
    by_contra hlt
    push Not at hlt
    have hb := lt_trans hc hlt
    rw [abs_lt] at hb hlt
    linarith [hb.1, hlt.2]

/-- 对手轨迹：`x_{i+1} = (1 - h_i v_i) x_i`。 -/
noncomputable def traj (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - h n * curv (h n)) * traj h n

section
variable {h : ℕ → ℝ} (hh : ∀ i, 4 / 5 ≤ h i ∧ h i ≤ 1)
include hh

omit hh in
lemma abs_traj_succ (n : ℕ) :
    |traj h (n + 1)| = |1 - h n * curv (h n)| * |traj h n| := by
  simp [traj, abs_mul]

lemma traj_lower (n : ℕ) : (1 / 15 : ℝ) ^ n ≤ |traj h n| := by
  induction n with
  | zero => simp [traj]
  | succ n ih =>
    rw [abs_traj_succ, pow_succ, mul_comm]
    exact mul_le_mul (factor_bounds (hh n).1 (hh n).2).1 ih (by positivity) (abs_nonneg _)

lemma abs_traj_succ_le (n : ℕ) : |traj h (n + 1)| ≤ |traj h n| / 5 := by
  rw [abs_traj_succ]
  have := (factor_bounds (hh n).1 (hh n).2).2
  nlinarith [abs_nonneg (traj h n)]

/-- 同一轨迹上较晚的样本半径至多为较早者的 `1/4`（实际上 `1/5`）。 -/
lemma abs_traj_lt (i k : ℕ) : |traj h (i + k + 1)| ≤ |traj h i| / 4 := by
  induction k with
  | zero =>
    have := abs_traj_succ_le hh i
    have := abs_nonneg (traj h i)
    simp only [Nat.add_zero]
    linarith
  | succ k ih =>
    have := abs_traj_succ_le hh (i + k + 1)
    have := abs_nonneg (traj h (i + k + 1))
    rw [show i + (k + 1) + 1 = i + k + 1 + 1 by ring]
    linarith
end

/-- 跨尺度割线检验（对应 verify.py 的 `shell_checks` 第三条）。 -/
lemma secant_core {p q vp vq : ℝ} (hp : 21 / 20 ≤ vp ∧ vp ≤ 6 / 5)
    (hq : 21 / 20 ≤ vq ∧ vq ≤ 6 / 5) (hsep : |p| ≤ |q| / 4 ∨ |q| ≤ |p| / 4) (hpq : p ≤ q) :
    1 * (q - p) ≤ vq * q - vp * p ∧ vq * q - vp * p ≤ 5 / 4 * (q - p) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rcases le_total 0 p with h0p | hp0 <;> rcases le_total 0 q with h0q | hq0
  · -- 0 ≤ p ≤ q
    have hs : p ≤ q / 4 := by
      rcases hsep with h | h
      · rwa [abs_of_nonneg h0p, abs_of_nonneg h0q] at h
      · rw [abs_of_nonneg h0p, abs_of_nonneg h0q] at h
        linarith
    constructor <;> nlinarith [mul_nonneg h0p (sub_nonneg.2 hp1), mul_nonneg h0p (sub_nonneg.2 hp2),
      mul_nonneg h0q (sub_nonneg.2 hq1), mul_nonneg h0q (sub_nonneg.2 hq2)]
  · -- 0 ≤ p, q ≤ 0 ⇒ p = q = 0
    have hp' : p = 0 := le_antisymm (hpq.trans hq0) h0p
    have hq' : q = 0 := le_antisymm hq0 (hp' ▸ hpq)
    subst hp' hq'
    simp
  · -- p ≤ 0 ≤ q
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hp0) (sub_nonneg.2 hp1),
      mul_nonneg (neg_nonneg.2 hp0) (sub_nonneg.2 hp2),
      mul_nonneg h0q (sub_nonneg.2 hq1), mul_nonneg h0q (sub_nonneg.2 hq2)]
  · -- p ≤ q ≤ 0
    have hs : -q ≤ -p / 4 := by
      rcases hsep with h | h
      · rw [abs_of_nonpos hp0, abs_of_nonpos hq0] at h
        linarith
      · rwa [abs_of_nonpos hp0, abs_of_nonpos hq0] at h
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 hp0) (sub_nonneg.2 hp1),
      mul_nonneg (neg_nonneg.2 hp0) (sub_nonneg.2 hp2),
      mul_nonneg (neg_nonneg.2 hq0) (sub_nonneg.2 hq1),
      mul_nonneg (neg_nonneg.2 hq0) (sub_nonneg.2 hq2)]

/-- 样本：`none ↦ (0, 0)`，`some i ↦ (x_i, v_i x_i)`。 -/
noncomputable def sampleX (h : ℕ → ℝ) : Option ℕ → ℝ
  | none => 0
  | some i => traj h i

noncomputable def sampleG (h : ℕ → ℝ) : Option ℕ → ℝ
  | none => 0
  | some i => curv (h i) * traj h i

lemma secantCond_samples {h : ℕ → ℝ} (hh : ∀ i, 4 / 5 ≤ h i ∧ h i ≤ 1) :
    SecantCond 1 (5 / 4) (sampleX h) (sampleG h) := by
  have hc0 : (21 / 20 : ℝ) ≤ 21 / 20 ∧ (21 / 20 : ℝ) ≤ 6 / 5 := by norm_num
  -- 把原点看成曲率任取（例如 21/20）、半径为 0 的样本
  have key : ∀ a b : Option ℕ, ∃ va vb : ℝ, (21 / 20 ≤ va ∧ va ≤ 6 / 5) ∧
      (21 / 20 ≤ vb ∧ vb ≤ 6 / 5) ∧ sampleG h a = va * sampleX h a ∧
      sampleG h b = vb * sampleX h b ∧
      (a = b ∨ |sampleX h a| ≤ |sampleX h b| / 4 ∨ |sampleX h b| ≤ |sampleX h a| / 4) := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · exact ⟨21 / 20, 21 / 20, hc0, hc0, by simp [sampleG, sampleX], by simp [sampleG, sampleX],
        Or.inl rfl⟩
    · refine ⟨21 / 20, curv (h j), hc0, curv_mem _, by simp [sampleG, sampleX], rfl,
        Or.inr (Or.inl ?_)⟩
      simp only [sampleX, abs_zero]
      positivity
    · refine ⟨curv (h i), 21 / 20, curv_mem _, hc0, rfl, by simp [sampleG, sampleX],
        Or.inr (Or.inr ?_)⟩
      simp only [sampleX, abs_zero]
      positivity
    · refine ⟨curv (h i), curv (h j), curv_mem _, curv_mem _, rfl, rfl, ?_⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
        exact Or.inr (Or.inr (abs_traj_lt hh i k))
      · exact Or.inl (by rw [hij])
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
        exact Or.inr (Or.inl (abs_traj_lt hh j k))
  intro a b hab
  obtain ⟨va, vb, hva, hvb, ea, eb, hsep⟩ := key a b
  rcases hsep with rfl | hsep
  · simp
  · rw [ea, eb]
    exact secant_core hva hvb hsep hab

/-- **第 6 节特例。** 对步长落在 `[4/5, 1]` 的任意无限序列，存在固定的 `f`
（`f' = g ∈ GradClass 1 (5/4)`、`g 0 = 0`），梯度下降从 `1` 出发对所有 `n` 满足
`|x_n| ≥ (1/15)^n`。 -/
theorem special_case (h : ℕ → ℝ) (hh : ∀ i, 4 / 5 ≤ h i ∧ h i ≤ 1) :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ GradClass 1 (5 / 4) g ∧ g 0 = 0 ∧
      ∀ n, (1 / 15 : ℝ) ^ n ≤ |gd h g 1 n| := by
  obtain ⟨f, g, hf, hg, hgi⟩ :=
    exists_function_interp (by norm_num) _ _ (secantCond_samples hh)
  refine ⟨f, g, hf, hg, by simpa [sampleX, sampleG] using hgi none, ?_⟩
  have htraj : ∀ n, gd h g 1 n = traj h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have := hgi (some n)
      simp only [sampleX, sampleG] at this
      rw [gd_succ, ih, this]
      simp only [traj]
      ring
  intro n
  rw [htraj]
  exact traj_lower hh n

/-- `q(1, 5/4) = (√5 - 2)/(√5 + 2)`。 -/
lemma qRate_eq : qRate 1 (5 / 4) = (√5 - 2) / (√5 + 2) := by
  unfold qRate
  have h5 : √(5 / 4 / 1 : ℝ) = √5 / 2 := by
    rw [div_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h5]
  have : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- 严格比较 `1/15 > q`，等价于 `32 > 14√5`。 -/
theorem q_lt : qRate 1 (5 / 4) < 1 / 15 := by
  rw [qRate_eq]
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hsq : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hlt : √5 < 16 / 7 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- 合并陈述：同一个函数满足 `limsup |x_n|^{1/n} ≥ 1/15 > q`，这里以逐 `n` 的下界形式给出。 -/
theorem special_case_beats_q (h : ℕ → ℝ) (hh : ∀ i, 4 / 5 ≤ h i ∧ h i ≤ 1) :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ GradClass 1 (5 / 4) g ∧ g 0 = 0 ∧
      ∃ r : ℝ, qRate 1 (5 / 4) < r ∧ ∀ n, r ^ n ≤ |gd h g 1 n| := by
  obtain ⟨f, g, hf, hg, h0, hn⟩ := special_case h hh
  exact ⟨f, g, hf, hg, h0, 1 / 15, q_lt, hn⟩

end Arcsine.Special
