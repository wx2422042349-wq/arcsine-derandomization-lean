import Arcsine.Main

/-!
# 推论：统一最优因子有严格间隙 `v(κ) > q`（《精确渐近因子的障碍》第 7 节）

`BlockBound m M B c`：有限块 `B` 的统一最坏情形因子 `W(B) ≤ c`（以 `x* = 0`、`x₀ = 1` 归一化）。
`v_gt_q`：存在 `r > q`，使每个非空有限块 `B` 都有 `W(B) ≥ r^{|B|}`，即
`v = inf_n V_n^{1/n} ≥ r > q`。

证明：若不然，对每个 `j` 取块 `B_j`，`W(B_j) ≤ exp(|B_j| (log q + 1/(j+1)))`。
按阶段依次重复 `B_0, B_1, …`（第 `j` 阶段重复 `Nrep j` 次，次数显式给出），得到一条确定性无限序列，
它对所有实例同时满足 `limsup |x_n|^{1/n} ≤ q`，与定理 A 矛盾。
-/

namespace Arcsine

open Real Filter

/-- 块 `B` 的统一最坏情形因子不超过 `c`（`x* = 0`、`x₀ = 1`）。 -/
def BlockBound (m M : ℝ) (B : List ℝ) (c : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, GradClass m M g → g 0 = 0 → |gdList B g 1| ≤ c

/-- 对数形式、对所有起点成立的放大界。 -/
def LAmp (m M : ℝ) (B : List ℝ) (u : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, GradClass m M g → g 0 = 0 → ∀ x, |gdList B g x| ≤ exp u * |x|

section basics
variable {m M : ℝ}

lemma gdList_append (A B : List ℝ) (g : ℝ → ℝ) (x : ℝ) :
    gdList (A ++ B) g x = gdList B g (gdList A g x) := by
  unfold gdList
  rw [List.foldl_append]

lemma gdList_zero (B : List ℝ) (g : ℝ → ℝ) (hg0 : g 0 = 0) : gdList B g 0 = 0 := by
  induction B with
  | nil => rfl
  | cons h t ih => rw [gdList_cons, hg0, mul_zero, sub_zero, ih]

/-- 尺度不变性：`x₀ = 1` 处的界给出所有起点处的界。 -/
lemma BlockBound.all {B : List ℝ} {c : ℝ} (hB : BlockBound m M B c) (g : ℝ → ℝ)
    (hg : GradClass m M g) (hg0 : g 0 = 0) (x : ℝ) : |gdList B g x| ≤ c * |x| := by
  by_cases hx : x = 0
  · subst hx
    rw [gdList_zero B g hg0]
    simp
  · have h1 := hB (fun y => g (0 + x * y) / x) (hg.rescale 0 x hx) (by simp [hg0])
    rw [gdList_rescale B g 0 x hx 1, zero_add, mul_one, sub_zero, abs_div,
      div_le_iff₀ (abs_pos.2 hx)] at h1
    exact h1

lemma LAmp.nil : LAmp m M [] 0 := by
  intro g _ _ x
  simp

lemma LAmp.mono {B : List ℝ} {u v : ℝ} (h : LAmp m M B u) (huv : u ≤ v) : LAmp m M B v := by
  intro g hg hg0 x
  exact (h g hg hg0 x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 huv) (abs_nonneg x))

lemma LAmp.append {A B : List ℝ} {u v : ℝ} (h1 : LAmp m M A u) (h2 : LAmp m M B v) :
    LAmp m M (A ++ B) (u + v) := by
  intro g hg hg0 x
  rw [gdList_append, Real.exp_add]
  calc |gdList B g (gdList A g x)| ≤ exp v * |gdList A g x| := h2 g hg hg0 _
    _ ≤ exp v * (exp u * |x|) := mul_le_mul_of_nonneg_left (h1 g hg hg0 x) (exp_pos v).le
    _ = exp u * exp v * |x| := by ring

lemma LAmp.rep {B : List ℝ} {u : ℝ} (h : LAmp m M B u) (N : ℕ) :
    LAmp m M (List.replicate N B).flatten (N * u) := by
  induction N with
  | zero => simpa using (LAmp.nil : LAmp m M [] 0)
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons]
    refine (h.append ih).mono (le_of_eq ?_)
    push_cast
    ring

/-- 粗放大界：每步至多放大 `1 + M|h|`。 -/
noncomputable def crude (M : ℝ) (B : List ℝ) : ℝ := (B.map fun h => log (1 + M * |h|)).sum

lemma crude_cons (M h : ℝ) (t : List ℝ) : crude M (h :: t) = log (1 + M * |h|) + crude M t := by
  simp [crude]

lemma crude_nonneg (hM : 0 ≤ M) (B : List ℝ) : 0 ≤ crude M B := by
  induction B with
  | nil => simp [crude]
  | cons h t ih =>
    rw [crude_cons]
    have : 0 ≤ log (1 + M * |h|) := log_nonneg (by nlinarith [mul_nonneg hM (abs_nonneg h)])
    linarith

lemma crude_take_le (hM : 0 ≤ M) (B : List ℝ) (i : ℕ) : crude M (B.take i) ≤ crude M B := by
  induction B generalizing i with
  | nil => simp
  | cons h t ih =>
    cases i with
    | zero =>
      rw [List.take_zero, show crude M [] = 0 from by simp [crude]]
      exact crude_nonneg hM (h :: t)
    | succ i =>
      rw [List.take_succ_cons, crude_cons, crude_cons]
      linarith [ih i]

lemma step_bound (hm : 0 ≤ m) {g : ℝ → ℝ} (hg : GradClass m M g) (hg0 : g 0 = 0) (h x : ℝ) :
    |x - h * g x| ≤ (1 + M * |h|) * |x| := by
  have hgx : |g x| ≤ M * |x| := by
    rcases le_total 0 x with hx | hx
    · obtain ⟨h1, h2⟩ := hg 0 x hx
      simp only [hg0, sub_zero] at h1 h2
      rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [mul_nonneg hm hx])]
      exact h2
    · obtain ⟨h1, h2⟩ := hg x 0 hx
      simp only [hg0, zero_sub] at h1 h2
      rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [mul_nonneg hm (neg_nonneg.2 hx)])]
      exact h2
  calc |x - h * g x| ≤ |x| + |h * g x| := abs_sub _ _
    _ = |x| + |h| * |g x| := by rw [abs_mul]
    _ ≤ |x| + |h| * (M * |x|) := by
        have := mul_le_mul_of_nonneg_left hgx (abs_nonneg h)
        linarith
    _ = (1 + M * |h|) * |x| := by ring

lemma LAmp.crude (hm : 0 ≤ m) (hmM : m ≤ M) (B : List ℝ) : LAmp m M B (crude M B) := by
  have hM : 0 ≤ M := hm.trans hmM
  induction B with
  | nil =>
    rw [show Arcsine.crude M [] = 0 from by simp [Arcsine.crude]]
    exact LAmp.nil
  | cons h t ih =>
    intro g hg hg0 x
    have hpos : 0 < 1 + M * |h| := by nlinarith [mul_nonneg hM (abs_nonneg h)]
    rw [gdList_cons, crude_cons, Real.exp_add, Real.exp_log hpos]
    calc |gdList t g (x - h * g x)| ≤ exp (Arcsine.crude M t) * |x - h * g x| := ih g hg hg0 _
      _ ≤ exp (Arcsine.crude M t) * ((1 + M * |h|) * |x|) :=
          mul_le_mul_of_nonneg_left (step_bound hm hg hg0 h x) (exp_pos _).le
      _ = (1 + M * |h|) * exp (Arcsine.crude M t) * |x| := by ring

/-- 重复块的任意前缀的放大界。 -/
lemma LAmp.take_rep (hm : 0 ≤ m) (hmM : m ≤ M) {B : List ℝ} {ρ : ℝ}
    (hB : LAmp m M B (B.length * ρ)) :
    ∀ N n : ℕ, n ≤ N * B.length →
      LAmp m M (((List.replicate N B).flatten).take n)
        (n * ρ + B.length * |ρ| + Arcsine.crude M B) := by
  have hM : 0 ≤ M := hm.trans hmM
  have hc := crude_nonneg hM B
  have hlen : (0 : ℝ) ≤ B.length := Nat.cast_nonneg _
  have hlρ : 0 ≤ (B.length : ℝ) * |ρ| := mul_nonneg hlen (abs_nonneg ρ)
  intro N
  induction N with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    rw [List.take_zero]
    refine LAmp.nil.mono ?_
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  | succ N ih =>
    intro n hn
    rw [List.replicate_succ, List.flatten_cons]
    rcases le_or_gt n B.length with hle | hgt
    · rw [List.take_append_of_le_length hle]
      refine (LAmp.crude hm hmM (B.take n)).mono ?_
      have h1 := crude_take_le hM B n
      have hn' : (n : ℝ) ≤ B.length := by exact_mod_cast hle
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2 : 0 ≤ (n : ℝ) * (ρ + |ρ|) := mul_nonneg hn0 (by linarith [neg_abs_le ρ])
      have h3 : 0 ≤ ((B.length : ℝ) - n) * |ρ| := mul_nonneg (sub_nonneg.2 hn') (abs_nonneg ρ)
      nlinarith
    · have hle' : n - B.length ≤ N * B.length := by
        have : (N + 1) * B.length = N * B.length + B.length := by ring
        omega
      rw [List.take_append, List.take_of_length_le hgt.le]
      refine (hB.append (ih (n - B.length) hle')).mono (le_of_eq ?_)
      rw [Nat.cast_sub hgt.le]
      ring

lemma gd_eq_gdList (h : ℕ → ℝ) (L : List ℝ) (hL : ∀ i < L.length, h i = L.getD i 0)
    (g : ℝ → ℝ) (x : ℝ) : ∀ n ≤ L.length, gd h g x n = gdList (L.take n) g x := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hn' : n < L.length := hn
    rw [gd_succ, ih hn'.le, ← List.take_append_getElem hn', gdList_append, hL n hn',
      List.getD_eq_getElem _ _ hn']
    rfl

end basics

/-! ### 分阶段构造 -/

noncomputable def epsS (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

noncomputable def delS : ℕ → ℝ
  | 0 => 2
  | j + 1 => 2 / ((j : ℝ) + 1)

lemma epsS_pos (j : ℕ) : 0 < epsS j := by unfold epsS; positivity

lemma delS_succ (j : ℕ) : delS (j + 1) = 2 / ((j : ℝ) + 1) := rfl

lemma delS_pos (j : ℕ) : 0 < delS j := by
  cases j with
  | zero => show (0 : ℝ) < 2; norm_num
  | succ j => rw [delS_succ]; positivity

lemma delS_le_two (j : ℕ) : delS j ≤ 2 := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    rw [delS_succ]
    exact div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

lemma delS_succ_eq (j : ℕ) : delS (j + 1) = 2 * epsS j := by
  rw [delS_succ]; unfold epsS; ring

lemma eps_le_del (j : ℕ) : epsS (j + 1) ≤ delS (j + 1) := by
  rw [delS_succ]
  unfold epsS
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma delS_anti (J k : ℕ) : delS (J + k + 1) ≤ delS (J + 1) := by
  rw [delS_succ, delS_succ]
  push_cast
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

section stages
variable (M lq : ℝ) (B : ℕ → List ℝ)

/-- 第 `j` 块的“单块代价”：未走完一块时多出的对数放大上界。 -/
noncomputable def Kc (j : ℕ) : ℝ := (B j).length * |lq + epsS j| + crude M (B j)

/-- 第 `j` 阶段的重复次数（`T` 为阶段开始前的总步数）。 -/
noncomputable def Nrep (j T : ℕ) : ℕ :=
  2 * T * (j + 1) + ⌈Kc M lq B (j + 1) * ((j : ℝ) + 1) / 2⌉₊ + 1

/-- 前 `j` 个阶段拼成的有限序列。 -/
noncomputable def Lst : ℕ → List ℝ
  | 0 => []
  | j + 1 => Lst j ++ (List.replicate (Nrep M lq B j (Lst j).length) (B j)).flatten

/-- 最终的确定性无限步长序列。 -/
noncomputable def hseq (n : ℕ) : ℝ := (Lst M lq B (n + 1)).getD n 0

lemma Lst_succ (j : ℕ) : Lst M lq B (j + 1)
    = Lst M lq B j ++ (List.replicate (Nrep M lq B j (Lst M lq B j).length) (B j)).flatten := rfl

lemma len_succ (j : ℕ) : (Lst M lq B (j + 1)).length
    = (Lst M lq B j).length + Nrep M lq B j (Lst M lq B j).length * (B j).length := by
  rw [Lst_succ, List.length_append]
  simp

variable {M lq B}

lemma one_le_Nrep (j T : ℕ) : 1 ≤ Nrep M lq B j T := by unfold Nrep; omega

lemma len_lt_succ (hBne : ∀ j, B j ≠ []) (j : ℕ) :
    (Lst M lq B j).length < (Lst M lq B (j + 1)).length := by
  rw [len_succ]
  have h1 := one_le_Nrep (M := M) (lq := lq) (B := B) j (Lst M lq B j).length
  have h2 : 0 < (B j).length := List.length_pos_iff.2 (hBne j)
  have : 0 < Nrep M lq B j (Lst M lq B j).length * (B j).length := Nat.mul_pos h1 h2
  omega

lemma len_ge (hBne : ∀ j, B j ≠ []) (j : ℕ) : j ≤ (Lst M lq B j).length := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => have := len_lt_succ (M := M) (lq := lq) hBne j; omega

lemma len_mono (hBne : ∀ j, B j ≠ []) {j k : ℕ} (hjk : j ≤ k) :
    (Lst M lq B j).length ≤ (Lst M lq B k).length :=
  monotone_nat_of_le_succ (fun j => (len_lt_succ (M := M) (lq := lq) hBne j).le) hjk

lemma Lst_getD (hBne : ∀ j, B j ≠ []) (i j k : ℕ) (hi : i < (Lst M lq B j).length)
    (hjk : j ≤ k) : (Lst M lq B k).getD i 0 = (Lst M lq B j).getD i 0 := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    rw [Lst_succ, List.getD_append _ _ _ _ (lt_of_lt_of_le hi (len_mono hBne hjk)), ih]

lemma hseq_eq (hBne : ∀ j, B j ≠ []) (i j : ℕ) (hi : i < (Lst M lq B j).length) :
    hseq M lq B i = (Lst M lq B j).getD i 0 := by
  unfold hseq
  rcases le_total j (i + 1) with h | h
  · exact Lst_getD hBne i j (i + 1) hi h
  · exact (Lst_getD hBne i (i + 1) j (len_ge hBne (i + 1)) h).symm

variable {m : ℝ}

/-- 阶段终点处的不变量。 -/
lemma Lst_inv (hBne : ∀ j, B j ≠ [])
    (hBamp : ∀ j, LAmp m M (B j) ((B j).length * (lq + epsS j))) :
    ∀ j, LAmp m M (Lst M lq B j) ((Lst M lq B j).length * (lq + delS j)) := by
  intro j
  induction j with
  | zero =>
    have h0 : Lst M lq B 0 = [] := rfl
    rw [h0]
    exact LAmp.nil.mono (by simp)
  | succ j ih =>
    have hR := (hBamp j).rep (Nrep M lq B j (Lst M lq B j).length)
    refine (ih.append hR).mono ?_
    rw [len_succ, delS_succ_eq]
    push_cast
    have hn1 : (1 : ℝ) ≤ ((B j).length : ℝ) := by
      have : 1 ≤ (B j).length := List.length_pos_iff.2 (hBne j)
      exact_mod_cast this
    have hNge : 2 * ((Lst M lq B j).length : ℝ) * ((j : ℝ) + 1)
        ≤ (Nrep M lq B j (Lst M lq B j).length : ℝ) := by
      have : 2 * (Lst M lq B j).length * (j + 1) ≤ Nrep M lq B j (Lst M lq B j).length := by
        unfold Nrep
        exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      exact_mod_cast this
    set T : ℝ := ((Lst M lq B j).length : ℝ) with hT
    set N : ℝ := (Nrep M lq B j (Lst M lq B j).length : ℝ) with hN
    set n : ℝ := ((B j).length : ℝ) with hn
    have hT0 : 0 ≤ T := Nat.cast_nonneg _
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hε := epsS_pos j
    have hεeq : ((j : ℝ) + 1) * epsS j = 1 := by unfold epsS; field_simp
    have h1 : 2 * T ≤ N * epsS j := by
      have := mul_le_mul_of_nonneg_right hNge hε.le
      have e : 2 * T * ((j : ℝ) + 1) * epsS j = 2 * T := by rw [mul_assoc, hεeq, mul_one]
      linarith
    have h2 : 0 ≤ N * epsS j * (n - 1) := mul_nonneg (mul_nonneg hN0 hε.le) (by linarith)
    have h3 : T * delS j ≤ T * 2 := mul_le_mul_of_nonneg_left (delS_le_two j) hT0
    have h4 : 0 ≤ T * epsS j := mul_nonneg hT0 hε.le
    nlinarith

lemma len_Kc (hBne : ∀ j, B j ≠ []) (j : ℕ) :
    Kc M lq B (j + 1) ≤ (Lst M lq B (j + 1)).length * delS (j + 1) := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hceil : Kc M lq B (j + 1) * ((j : ℝ) + 1) / 2
      ≤ (Nrep M lq B j (Lst M lq B j).length : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    have : ⌈Kc M lq B (j + 1) * ((j : ℝ) + 1) / 2⌉₊ ≤ Nrep M lq B j (Lst M lq B j).length := by
      unfold Nrep
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    exact_mod_cast this
  have hNT : (Nrep M lq B j (Lst M lq B j).length : ℝ) ≤ (Lst M lq B (j + 1)).length := by
    have h2 : 0 < (B j).length := List.length_pos_iff.2 (hBne j)
    have : Nrep M lq B j (Lst M lq B j).length ≤ (Lst M lq B (j + 1)).length := by
      rw [len_succ]
      exact le_trans (Nat.le_mul_of_pos_right _ h2) (Nat.le_add_left _ _)
    exact_mod_cast this
  rw [delS_succ, ← mul_div_assoc, le_div_iff₀ hj1]
  linarith

/-- 第 `j+1` 阶段内任意时刻的放大界。 -/
lemma stage_bound (hm : 0 ≤ m) (hmM : m ≤ M) (hBne : ∀ j, B j ≠ [])
    (hBamp : ∀ j, LAmp m M (B j) ((B j).length * (lq + epsS j))) (j n : ℕ)
    (h1 : (Lst M lq B (j + 1)).length ≤ n) (h2 : n ≤ (Lst M lq B (j + 2)).length) :
    LAmp m M ((Lst M lq B (j + 2)).take n) (n * (lq + 2 * delS (j + 1))) := by
  have h2' : n - (Lst M lq B (j + 1)).length
      ≤ Nrep M lq B (j + 1) (Lst M lq B (j + 1)).length * (B (j + 1)).length := by
    rw [len_succ] at h2
    exact Nat.sub_le_iff_le_add'.2 h2
  rw [Lst_succ, List.take_append, List.take_of_length_le h1]
  have hinv := Lst_inv hBne hBamp (j + 1)
  have htr := LAmp.take_rep hm hmM (hBamp (j + 1)) _ _ h2'
  refine (hinv.append htr).mono ?_
  have hK := len_Kc (M := M) (lq := lq) hBne j
  unfold Kc at hK
  rw [Nat.cast_sub h1]
  have hTn : ((Lst M lq B (j + 1)).length : ℝ) ≤ n := by exact_mod_cast h1
  set T : ℝ := ((Lst M lq B (j + 1)).length : ℝ) with hT
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hδ := delS_pos (j + 1)
  have h3 : ((n : ℝ) - T) * epsS (j + 1) ≤ ((n : ℝ) - T) * delS (j + 1) :=
    mul_le_mul_of_nonneg_left (eps_le_del j) (by linarith)
  have h4 : T * delS (j + 1) ≤ n * delS (j + 1) := mul_le_mul_of_nonneg_right hTn hδ.le
  nlinarith

end stages

/-- **推论（第 7 节）。** 存在 `r > q`，使每个非空有限块 `B` 的统一最坏情形因子都至少为
`r^{|B|}`；即 `v = inf_n V_n^{1/n} ≥ r > q`。 -/
theorem v_gt_q {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    ∃ r, qRate m M < r ∧
      ∀ B : List ℝ, B ≠ [] → ∀ c : ℝ, BlockBound m M B c → r ^ B.length ≤ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hq0, -⟩ := qRate_pos hm hmM
  obtain ⟨lq, hlq⟩ : ∃ lq, lq = log (qRate m M) := ⟨_, rfl⟩
  have hsel : ∀ j : ℕ, ∃ B : List ℝ, B ≠ [] ∧ LAmp m M B (B.length * (lq + epsS j)) := by
    intro j
    have hr : qRate m M < exp (lq + epsS j) := by
      rw [Real.exp_add, hlq, Real.exp_log hq0]
      have : 1 < exp (epsS j) := Real.one_lt_exp_iff.2 (epsS_pos j)
      nlinarith
    obtain ⟨B, hB, c, hBB, hc⟩ := hcon _ hr
    refine ⟨B, hB, fun g hg hg0 x => ?_⟩
    rw [Real.exp_nat_mul]
    exact (hBB.all g hg hg0 x).trans (mul_le_mul_of_nonneg_right hc.le (abs_nonneg x))
  choose B hBne hBamp using hsel
  obtain ⟨-, g, -, hg, hg0, r, hr, hfreq⟩ := theoremA hm hmM (hseq M lq B)
  have hr0 : 0 < r := hq0.trans hr
  have hgap : 0 < log r - lq := by
    rw [hlq]
    exact sub_pos.2 (Real.log_lt_log hq0 hr)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * delS (J + 1) < log r - lq := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (4 / (log r - lq))
    refine ⟨J, ?_⟩
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hgap] at hJ
    rw [delS_succ, ← mul_div_assoc, div_lt_iff₀ hJ1]
    nlinarith
  have hbound : ∀ k n : ℕ, (Lst M lq B (J + 1)).length ≤ n →
      n ≤ (Lst M lq B (J + 1 + k)).length →
      |gd (hseq M lq B) g 1 n| ≤ exp (n * (lq + 2 * delS (J + 1))) := by
    intro k
    induction k with
    | zero =>
      intro n h1 h2
      have h3 : n ≤ (Lst M lq B (J + 2)).length :=
        h2.trans (len_mono hBne (by omega))
      have hs := stage_bound hm.le hmM.le hBne hBamp J n h1 h3 g hg hg0 1
      rw [abs_one, mul_one] at hs
      rwa [gd_eq_gdList _ (Lst M lq B (J + 2)) (fun i hi => hseq_eq hBne i (J + 2) hi) g 1 n h3]
    | succ k ih =>
      intro n h1 h2
      rcases le_or_gt n (Lst M lq B (J + 1 + k)).length with h | h
      · exact ih n h1 h
      · have e1 : J + 1 + k = J + k + 1 := by omega
        have e2 : J + 1 + (k + 1) = J + k + 2 := by omega
        rw [e1] at h
        rw [e2] at h2
        have hs := stage_bound hm.le hmM.le hBne hBamp (J + k) n h.le h2 g hg hg0 1
        rw [abs_one, mul_one] at hs
        rw [gd_eq_gdList _ (Lst M lq B (J + k + 2))
          (fun i hi => hseq_eq hBne i (J + k + 2) hi) g 1 n h2]
        refine hs.trans (exp_le_exp.2 ?_)
        have hd := delS_anti J k
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
  have hlast : ∀ᶠ n in atTop, |gd (hseq M lq B) g 1 n| < r ^ n := by
    filter_upwards [eventually_ge_atTop (Lst M lq B (J + 1)).length, eventually_gt_atTop 0]
      with n hn hn0
    have h2 : n ≤ (Lst M lq B (J + 1 + n)).length := by
      have := len_ge (M := M) (lq := lq) hBne (J + 1 + n)
      omega
    refine lt_of_le_of_lt (hbound n n hn h2) ?_
    have hrn : r ^ n = exp (n * log r) := by rw [Real.exp_nat_mul, Real.exp_log hr0]
    rw [hrn]
    apply Real.exp_lt_exp.2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    nlinarith
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hlast).exists
  exact absurd hn1 (not_le.2 hn2)

end Arcsine
