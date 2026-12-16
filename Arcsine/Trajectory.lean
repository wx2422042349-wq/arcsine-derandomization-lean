import Arcsine.Interp
import Arcsine.RisingSun

/-!
# 逐步选择的轨迹及其插值（《精确渐近因子的障碍》第 3–5 节的确定性部分）

固定基准曲率 `l`、扰动 `δ`、时刻集合 `T`。在 `i ∈ T` 时从 `l ± δ` 中选使 `|1 - h_i v|` 较大者，
其余时刻用 `l`。本文件证明：
* `trajT_sep`：若每步因子有界 `|1 - h_i v_i| ≤ exp(e_i - 2c)` 且 `T` 是引理 2 的集合，
  则 `i < j`、至少一端属于 `T` 时 `|x_j| ≤ e^{-c} |x_i|`（式 (5)）；
* `exists_grad_traj`：在式 (6) 之下，所有样本 `(x_i, v_i x_i)` 与 `(0, 0)` 可由同一个
  `g ∈ GradClass m M` 插值，且梯度下降恰好走出这条轨迹；
* `trajT_gain`：与二次函数 `l` 相比，轨迹在 `T` 的每个时刻多赚一个因子 `1 + g₁ δ`（第 5 节）。
-/

namespace Arcsine

open Finset

section defs
variable (h : ℕ → ℝ) (T : Set ℕ) (l δ : ℝ)

open Classical in
/-- 逐步选择的曲率。 -/
noncomputable def curvT (i : ℕ) : ℝ :=
  if i ∈ T then (if |1 - h i * (l - δ)| ≤ |1 - h i * (l + δ)| then l + δ else l - δ) else l

/-- 对应的轨迹 `x_{i+1} = (1 - h_i v_i) x_i`，`x_0 = 1`。 -/
noncomputable def trajT : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - h n * curvT h T l δ n) * trajT n

open Classical in
/-- `[0, n)` 内属于 `T` 的时刻数。 -/
noncomputable def tauT (n : ℕ) : ℕ := ((range n).filter fun i => i ∈ T).card

end defs

variable {h : ℕ → ℝ} {T : Set ℕ} {l δ : ℝ}

lemma curvT_mem (hδ : 0 ≤ δ) (i : ℕ) :
    l - δ ≤ curvT h T l δ i ∧ curvT h T l δ i ≤ l + δ := by
  unfold curvT
  split_ifs <;> constructor <;> linarith

lemma curvT_of_notMem {i : ℕ} (hi : i ∉ T) : curvT h T l δ i = l := by
  unfold curvT
  simp [hi]

lemma abs_trajT_succ (n : ℕ) :
    |trajT h T l δ (n + 1)| = |1 - h n * curvT h T l δ n| * |trajT h T l δ n| := by
  simp [trajT, abs_mul]

/-- 沿区间 `[i, j)` 累乘每步因子的上界。 -/
lemma abs_trajT_Ico (b : ℕ → ℝ) (hb : ∀ i, |1 - h i * curvT h T l δ i| ≤ Real.exp (b i))
    (i j : ℕ) (hij : i ≤ j) :
    |trajT h T l δ j| ≤ Real.exp (∑ k ∈ Ico i j, b k) * |trajT h T l δ i| := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [abs_trajT_succ, sum_Ico_succ_top hij, Real.exp_add]
    calc |1 - h j * curvT h T l δ j| * |trajT h T l δ j|
        ≤ Real.exp (b j) * (Real.exp (∑ k ∈ Ico i j, b k) * |trajT h T l δ i|) :=
          mul_le_mul (hb j) ih (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (∑ k ∈ Ico i j, b k) * Real.exp (b j) * |trajT h T l δ i| := by ring

/-- **式 (5)**：至少一端属于引理 2 的集合时，较晚的半径至多是较早者的 `e^{-c}` 倍。 -/
lemma trajT_sep {e : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hT : T = RisingSun.Tset e c)
    (hb : ∀ i, |1 - h i * curvT h T l δ i| ≤ Real.exp (e i - 2 * c))
    {i j : ℕ} (hij : i < j) (hmem : i ∈ T ∨ j ∈ T) :
    |trajT h T l δ j| ≤ Real.exp (-c) * |trajT h T l δ i| := by
  have h1 := abs_trajT_Ico (fun k => e k - 2 * c) hb i j hij.le
  have hsum : ∑ k ∈ Ico i j, e k ≤ c * ((j : ℝ) - i) := by
    have hji : (i : ℝ) ≤ j := by exact_mod_cast hij.le
    rcases hmem with hi | hj
    · have := RisingSun.sum_Ico_le (hT ▸ hi) j
      rwa [min_eq_right hij.le, max_eq_left hij.le, abs_of_nonneg (sub_nonneg.2 hji)] at this
    · have := RisingSun.sum_Ico_le (hT ▸ hj) i
      rwa [min_eq_left hij.le, max_eq_right hij.le, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hji)] at this
  have hone : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  have hexp : ∑ k ∈ Ico i j, (e k - 2 * c) ≤ -c := by
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij.le]
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) (abs_nonneg _))

/-- 单调性核心：系数在 `[A - δ, A + δ]` 内、半径相隔比例 `ρ`，且 `ρ (A + δ) ≤ A - δ`。 -/
lemma mono_core {A δ ρ p q αp αq : ℝ} (hA : 0 ≤ A - δ) (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h6 : ρ * (A + δ) ≤ A - δ) (hαp : A - δ ≤ αp ∧ αp ≤ A + δ) (hαq : A - δ ≤ αq ∧ αq ≤ A + δ)
    (hsep : |p| ≤ ρ * |q| ∨ |q| ≤ ρ * |p|) (hpq : p ≤ q) : αp * p ≤ αq * q := by
  have hAd : 0 ≤ A + δ := by linarith
  rcases le_total 0 p with h0p | hp0 <;> rcases le_total 0 q with h0q | hq0
  · have hs : p ≤ ρ * q := by
      rcases hsep with hs | hs
      · rwa [abs_of_nonneg h0p, abs_of_nonneg h0q] at hs
      · rw [abs_of_nonneg h0p, abs_of_nonneg h0q] at hs
        have hp : p ≤ 0 := by nlinarith
        nlinarith [mul_nonneg hρ0 h0q]
    calc αp * p ≤ (A + δ) * p := mul_le_mul_of_nonneg_right hαp.2 h0p
      _ ≤ (A + δ) * (ρ * q) := mul_le_mul_of_nonneg_left hs hAd
      _ = ρ * (A + δ) * q := by ring
      _ ≤ (A - δ) * q := mul_le_mul_of_nonneg_right h6 h0q
      _ ≤ αq * q := mul_le_mul_of_nonneg_right hαq.1 h0q
  · have hp' : p = 0 := le_antisymm (hpq.trans hq0) h0p
    have hq' : q = 0 := le_antisymm hq0 (hp' ▸ hpq)
    rw [hp', hq']
    simp
  · nlinarith [mul_nonneg (neg_nonneg.2 hp0) (hA.trans hαp.1), mul_nonneg h0q (hA.trans hαq.1)]
  · have hs : ρ * p ≤ q := by
      rcases hsep with hs | hs
      · rw [abs_of_nonpos hp0, abs_of_nonpos hq0] at hs
        have hq : 0 ≤ q := by nlinarith
        nlinarith [mul_nonneg hρ0 (neg_nonneg.2 hp0)]
      · rw [abs_of_nonpos hp0, abs_of_nonpos hq0] at hs
        linarith
    calc αp * p ≤ (A - δ) * p := mul_le_mul_of_nonpos_right hαp.1 hp0
      _ ≤ ρ * (A + δ) * p := mul_le_mul_of_nonpos_right h6 hp0
      _ = (A + δ) * (ρ * p) := by ring
      _ ≤ (A + δ) * q := mul_le_mul_of_nonneg_left hs hAd
      _ ≤ αq * q := mul_le_mul_of_nonpos_right hαq.2 hq0

/-- 跨尺度割线检验（式 (6) 的用法）。 -/
lemma secant_of_sep {m M l δ ρ p q vp vq : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlo : m ≤ l - δ) (hhi : l + δ ≤ M)
    (h6a : ρ * (l - m + δ) ≤ l - m - δ) (h6b : ρ * (M - l + δ) ≤ M - l - δ)
    (hvp : l - δ ≤ vp ∧ vp ≤ l + δ) (hvq : l - δ ≤ vq ∧ vq ≤ l + δ)
    (hsep : |p| ≤ ρ * |q| ∨ |q| ≤ ρ * |p|) (hpq : p ≤ q) :
    m * (q - p) ≤ vq * q - vp * p ∧ vq * q - vp * p ≤ M * (q - p) := by
  have h1 := mono_core (A := l - m) (αp := vp - m) (αq := vq - m) (by linarith) hδ hρ0 hρ1 h6a
    ⟨by linarith [hvp.1], by linarith [hvp.2]⟩ ⟨by linarith [hvq.1], by linarith [hvq.2]⟩ hsep hpq
  have h2 := mono_core (A := M - l) (αp := M - vp) (αq := M - vq) (by linarith) hδ hρ0 hρ1 h6b
    ⟨by linarith [hvp.2], by linarith [hvp.1]⟩ ⟨by linarith [hvq.2], by linarith [hvq.1]⟩ hsep hpq
  constructor <;> nlinarith

section interp
variable (h T l δ)

/-- 样本横坐标：`none ↦ 0`，`some i ↦ x_i`。 -/
noncomputable def smpX : Option ℕ → ℝ
  | none => 0
  | some i => trajT h T l δ i

/-- 样本梯度：`none ↦ 0`，`some i ↦ v_i x_i`。 -/
noncomputable def smpG : Option ℕ → ℝ
  | none => 0
  | some i => curvT h T l δ i * trajT h T l δ i

end interp

lemma secantCond_traj {m M ρ : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlo : m ≤ l - δ) (hhi : l + δ ≤ M)
    (h6a : ρ * (l - m + δ) ≤ l - m - δ) (h6b : ρ * (M - l + δ) ≤ M - l - δ)
    (hsep : ∀ i j, i < j → (i ∈ T ∨ j ∈ T) →
      |trajT h T l δ j| ≤ ρ * |trajT h T l δ i|) :
    SecantCond m M (smpX h T l δ) (smpG h T l δ) := by
  have hl0 : l - δ ≤ l ∧ l ≤ l + δ := ⟨by linarith, by linarith⟩
  have key : ∀ a b : Option ℕ, ∃ va vb : ℝ, (l - δ ≤ va ∧ va ≤ l + δ) ∧
      (l - δ ≤ vb ∧ vb ≤ l + δ) ∧ smpG h T l δ a = va * smpX h T l δ a ∧
      smpG h T l δ b = vb * smpX h T l δ b ∧
      (va = vb ∨ |smpX h T l δ a| ≤ ρ * |smpX h T l δ b| ∨
        |smpX h T l δ b| ≤ ρ * |smpX h T l δ a|) := by
    intro a b
    rcases a with _ | i <;> rcases b with _ | j
    · exact ⟨l, l, hl0, hl0, by simp [smpG, smpX], by simp [smpG, smpX], Or.inl rfl⟩
    · refine ⟨l, curvT h T l δ j, hl0, curvT_mem hδ j, by simp [smpG, smpX], rfl,
        Or.inr (Or.inl ?_)⟩
      simp only [smpX, abs_zero]
      positivity
    · refine ⟨curvT h T l δ i, l, curvT_mem hδ i, hl0, rfl, by simp [smpG, smpX],
        Or.inr (Or.inr ?_)⟩
      simp only [smpX, abs_zero]
      positivity
    · refine ⟨curvT h T l δ i, curvT h T l δ j, curvT_mem hδ i, curvT_mem hδ j, rfl, rfl, ?_⟩
      by_cases hmem : i ∈ T ∨ j ∈ T
      · rcases lt_trichotomy i j with hij | hij | hij
        · exact Or.inr (Or.inr (hsep i j hij hmem))
        · exact Or.inl (by rw [hij])
        · exact Or.inr (Or.inl (hsep j i hij hmem.symm))
      · push Not at hmem
        exact Or.inl (by rw [curvT_of_notMem hmem.1, curvT_of_notMem hmem.2])
  intro a b hab
  obtain ⟨va, vb, hva, hvb, ea, eb, hcase⟩ := key a b
  rw [ea, eb]
  rcases hcase with hv | hs
  · -- 同一曲率：线性
    rw [hv]
    have hd := sub_nonneg.2 hab
    have h1 : m ≤ vb := hlo.trans hvb.1
    have h2 : vb ≤ M := hvb.2.trans hhi
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) hd]
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) hd]
  · exact secant_of_sep hδ hρ0 hρ1 hlo hhi h6a h6b hva hvb hs hab

/-- **第 4 节**：逐步选择可由一个固定的 `g ∈ GradClass m M` 实现。 -/
theorem exists_grad_traj {m M ρ : ℝ} (hmM : m ≤ M) (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlo : m ≤ l - δ) (hhi : l + δ ≤ M)
    (h6a : ρ * (l - m + δ) ≤ l - m - δ) (h6b : ρ * (M - l + δ) ≤ M - l - δ)
    (hsep : ∀ i j, i < j → (i ∈ T ∨ j ∈ T) →
      |trajT h T l δ j| ≤ ρ * |trajT h T l δ i|) :
    ∃ g : ℝ → ℝ, GradClass m M g ∧ g 0 = 0 ∧ ∀ n, gd h g 1 n = trajT h T l δ n := by
  obtain ⟨g, hg, hgi⟩ := exists_gradClass_interp hmM _ _
    (secantCond_traj hδ hρ0 hρ1 hlo hhi h6a h6b hsep)
  refine ⟨g, hg, by simpa [smpX, smpG] using hgi none, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    have := hgi (some n)
    simp only [smpX, smpG] at this
    rw [gd_succ, ih, this]
    simp only [trajT]
    ring

/-- 单步增益：`max_± |1 - h (l ± δ)| = |1 - h l| + h δ`。 -/
lemma step_gain {g₁ hi : ℝ} (hδ : 0 ≤ δ) (hg : g₁ ≤ hi) (hg₁ : 0 ≤ g₁) (hle : |1 - hi * l| ≤ 1) :
    (1 + g₁ * δ) * |1 - hi * l|
      ≤ if |1 - hi * (l - δ)| ≤ |1 - hi * (l + δ)| then |1 - hi * (l + δ)|
        else |1 - hi * (l - δ)| := by
  have hmax : |1 - hi * l| + hi * δ ≤ max |1 - hi * (l - δ)| |1 - hi * (l + δ)| := by
    rcases le_total 0 (1 - hi * l) with h0 | h0
    · refine le_trans ?_ (le_max_left _ _)
      rw [abs_of_nonneg h0]
      have : 1 - hi * l + hi * δ = 1 - hi * (l - δ) := by ring
      rw [this]
      exact le_abs_self _
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_of_nonpos h0]
      have : -(1 - hi * l) + hi * δ = -(1 - hi * (l + δ)) := by ring
      rw [this]
      exact neg_le_abs _
  have h1 : (1 + g₁ * δ) * |1 - hi * l| ≤ |1 - hi * l| + hi * δ := by
    have := mul_le_mul_of_nonneg_right hg hδ
    nlinarith [abs_nonneg (1 - hi * l), mul_nonneg hg₁ hδ,
      mul_nonneg (mul_nonneg hg₁ hδ) (sub_nonneg.2 hle)]
  split_ifs with hc
  · rw [max_eq_right hc] at hmax
    linarith
  · rw [max_eq_left (not_le.1 hc).le] at hmax
    linarith

open Classical in
lemma tauT_succ (n : ℕ) :
    tauT T (n + 1) = if n ∈ T then tauT T n + 1 else tauT T n := by
  unfold tauT
  rw [range_add_one, filter_insert]
  split_ifs with hn
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- **第 5 节的增益**：`(1 + g₁ δ)^{|T ∩ [0,n)|} ∏_{i<n} |1 - h_i l| ≤ |x_n|`。 -/
theorem trajT_gain {g₁ : ℝ} (hg₁ : 0 ≤ g₁) (hδ : 0 ≤ δ)
    (hT : ∀ i ∈ T, g₁ ≤ h i ∧ |1 - h i * l| ≤ 1) (n : ℕ) :
    (1 + g₁ * δ) ^ tauT T n * ∏ i ∈ range n, |1 - h i * l| ≤ |trajT h T l δ n| := by
  induction n with
  | zero => simp [tauT, trajT]
  | succ n ih =>
    have h0 : 0 ≤ 1 + g₁ * δ := by positivity
    rw [abs_trajT_succ, prod_range_succ, tauT_succ]
    by_cases hn : n ∈ T
    · have hstep : (1 + g₁ * δ) * |1 - h n * l| ≤ |1 - h n * curvT h T l δ n| := by
        have := step_gain (l := l) hδ (hT n hn).1 hg₁ (hT n hn).2
        unfold curvT
        simp only [hn, ite_true]
        split_ifs at this ⊢ <;> exact this
      simp only [hn, ite_true, pow_succ]
      calc (1 + g₁ * δ) ^ tauT T n * (1 + g₁ * δ) * ((∏ i ∈ range n, |1 - h i * l|) * |1 - h n * l|)
          = ((1 + g₁ * δ) * |1 - h n * l|)
              * ((1 + g₁ * δ) ^ tauT T n * ∏ i ∈ range n, |1 - h i * l|) := by ring
        _ ≤ |1 - h n * curvT h T l δ n| * |trajT h T l δ n| :=
            mul_le_mul hstep ih (by positivity) (abs_nonneg _)
    · simp only [hn, ite_false, curvT_of_notMem hn]
      calc (1 + g₁ * δ) ^ tauT T n * ((∏ i ∈ range n, |1 - h i * l|) * |1 - h n * l|)
          = |1 - h n * l| * ((1 + g₁ * δ) ^ tauT T n * ∏ i ∈ range n, |1 - h i * l|) := by ring
        _ ≤ |1 - h n * l| * |trajT h T l δ n| :=
            mul_le_mul_of_nonneg_left ih (abs_nonneg _)

end Arcsine
