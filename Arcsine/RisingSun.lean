import Arcsine.Basic

/-!
# 离散 rising-sun 计数引理（《精确渐近因子的障碍》第 3 节引理 2）

设 `e i ≥ 0`、`c > 0`、`E n = ∑_{i<n} e i = o(n)`。则存在自然密度为一的时刻集合 `T`，
使得对每个 `t ∈ T` 与每个 `j ≠ t`，介于二者之间的 `e` 之和不超过 `c |j - t|`。

证明思路（与原文的 Vitali 三倍覆盖等价，但常数更好）：令 `f n = E n - c n`。
`t` 向左违例 ⇔ `t` 不是 `f` 的（弱）纪录低点；`t` 向右违例 ⇔ 将来有更高的 `f`。
`f` 每步至多下降 `c`，所以要从 `f 0 = 0` 降到 `f N = E N - c N`，至少需要
`N - E N / c` 个纪录低点。向右的情形对时间反演后的序列用同一计数。
最终 `#{t < N : t ∉ T} ≤ (E N + E (2N)) / c`。
-/

namespace Arcsine.RisingSun

open Finset Filter Topology

/-- `t` 是 `u` 的（弱）纪录低点。 -/
def GoodL (u : ℕ → ℝ) (t : ℕ) : Prop := ∀ j < t, u t ≤ u j

open Classical in
/-- `[1, N]` 内纪录低点的个数。 -/
noncomputable def cntL (u : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((range N).filter fun s => GoodL u (s + 1)).card

/-- **纪录点计数**：每步至多下降 `c` 的序列，下降总量至多为 `c ×` 纪录低点个数。 -/
lemma record_count {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hstep : ∀ i, u i - c ≤ u (i + 1)) :
    ∀ N, ∀ j ≤ N, u 0 - u j ≤ c * cntL u N := by
  classical
  intro N
  induction N with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [cntL]
  | succ N ih =>
    intro j hj
    have hmono : (cntL u N : ℝ) ≤ cntL u (N + 1) := by
      unfold cntL
      exact_mod_cast card_le_card (filter_subset_filter _ (range_mono (Nat.le_succ N)))
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · have := ih j (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hmono hc]
    · obtain rfl : j = N + 1 := by omega
      by_cases hg : GoodL u (N + 1)
      · have hcnt : cntL u (N + 1) = cntL u N + 1 := by
          unfold cntL
          rw [range_add_one, filter_insert]
          simp [hg]
        have h1 := ih N le_rfl
        have h2 := hstep N
        rw [hcnt]
        push_cast
        nlinarith
      · unfold GoodL at hg
        push Not at hg
        obtain ⟨i, hi, hlt⟩ := hg
        have := ih i (by omega)
        nlinarith [mul_le_mul_of_nonneg_left hmono hc]

open Classical in
/-- 非纪录点的个数。 -/
lemma card_not_good {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hstep : ∀ i, u i - c ≤ u (i + 1))
    (N : ℕ) :
    (((range N).filter fun s => ¬ GoodL u (s + 1)).card : ℝ) ≤ N - (u 0 - u N) / c := by
  have h1 := record_count hc.le hstep N N le_rfl
  have h2 : ((range N).filter fun s => GoodL u (s + 1)).card
      + ((range N).filter fun s => ¬ GoodL u (s + 1)).card = N := by
    rw [card_filter_add_card_filter_not, card_range]
  have h3 : (cntL u N : ℝ) + ((range N).filter fun s => ¬ GoodL u (s + 1)).card = N := by
    unfold cntL
    exact_mod_cast h2
  have h4 : (u 0 - u N) / c ≤ cntL u N := by
    rw [div_le_iff₀ hc]
    linarith
  linarith

/-- 部分和。 -/
def E (e : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, e i

lemma E_succ (e : ℕ → ℝ) (n : ℕ) : E e (n + 1) = E e n + e n := by
  simp [E, sum_range_succ]

lemma E_nonneg {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (n : ℕ) : 0 ≤ E e n :=
  sum_nonneg fun i _ => he i

lemma E_mono {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) : Monotone (E e) :=
  monotone_nat_of_le_succ fun n => by rw [E_succ]; linarith [he n]

/-- 引理 2 的时刻集合：从 `t` 出发向左、向右的任何区间上，`e` 之和都不超过 `c ×` 长度。 -/
def Tset (e : ℕ → ℝ) (c : ℝ) : Set ℕ :=
  {t | (∀ j, t < j → E e j - E e t ≤ c * ((j : ℝ) - t)) ∧
       (∀ j, j < t → E e t - E e j ≤ c * ((t : ℝ) - j))}

/-- 式 (4)：`t ∈ T`、`j ≠ t` 时，`∑_{i=min(j,t)}^{max(j,t)-1} e_i ≤ c |j - t|`。 -/
lemma sum_Ico_le {e : ℕ → ℝ} {c : ℝ} {t : ℕ} (ht : t ∈ Tset e c) (j : ℕ) :
    ∑ i ∈ Ico (min j t) (max j t), e i ≤ c * |(j : ℝ) - t| := by
  have hsum : ∀ a b : ℕ, a ≤ b → ∑ i ∈ Ico a b, e i = E e b - E e a := fun a b hab => by
    simp [E, sum_Ico_eq_sub _ hab]
  rcases lt_trichotomy j t with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le, hsum _ _ h.le,
      abs_of_nonpos (by exact_mod_cast (sub_nonpos.2 (Nat.cast_le.2 h.le) : (j : ℝ) - t ≤ 0))]
    have := ht.2 j h
    linarith
  · subst h
    simp
  · rw [min_eq_right h.le, max_eq_left h.le, hsum _ _ h.le,
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h.le))]
    exact ht.1 j h

/-- `t ∈ T` 蕴含 `e t ≤ c`；特别地，`e t > c` 的“异常步”不在 `T` 中。 -/
lemma le_of_mem_Tset {e : ℕ → ℝ} {c : ℝ} {t : ℕ} (ht : t ∈ Tset e c) : e t ≤ c := by
  have := ht.1 (t + 1) (Nat.lt_succ_self t)
  rw [E_succ] at this
  push_cast at this
  linarith

open Classical in
/-- **有限计数**：只要 `2N` 之后 `E k < c k / 2`，`[0, N)` 内不属于 `T` 的时刻至多
`(E N + E (2N)) / c` 个。 -/
theorem bad_card_le {e : ℕ → ℝ} {c : ℝ} (he : ∀ i, 0 ≤ e i) (hc : 0 < c) (N : ℕ)
    (hfar : ∀ k, 2 * N < k → E e k < c * k / 2) :
    (((range N).filter fun t => t ∉ Tset e c).card : ℝ) ≤ (E e N + E e (2 * N)) / c := by
  set f : ℕ → ℝ := fun n => E e n - c * n with hf
  have hstep : ∀ i, f i - c ≤ f (i + 1) := by
    intro i
    simp only [hf, E_succ]
    push_cast
    linarith [he i]
  -- 向左违例
  set A := (range N).filter fun t => ¬ GoodL f t with hA
  have hAcard : (A.card : ℝ) ≤ E e N / c := by
    have hsub : A ⊆ ((range N).filter fun s => ¬ GoodL f (s + 1)).image (· + 1) := by
      intro t ht
      rw [hA, mem_filter] at ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact ht.2 (fun j hj => absurd hj (Nat.not_lt_zero j))
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      exact mem_image.2 ⟨s, mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 ht.1; omega),
        ht.2⟩, rfl⟩
    have h1 : (A.card : ℝ) ≤ ((range N).filter fun s => ¬ GoodL f (s + 1)).card := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    have h2 := card_not_good hc hstep N
    have h3 : (N : ℝ) - (f 0 - f N) / c = E e N / c := by
      simp only [hf, E, range_zero, sum_empty]
      field_simp
      ring
    linarith
  -- 向右违例：对时间反演的序列计数
  set W := 2 * N with hW
  set u : ℕ → ℝ := fun i => -f (W - i) with hu
  have hustep : ∀ i, u i - c ≤ u (i + 1) := by
    intro i
    simp only [hu]
    rcases Nat.lt_or_ge i W with h | h
    · have := hstep (W - (i + 1))
      rw [show W - (i + 1) + 1 = W - i by omega] at this
      linarith
    · rw [show W - i = 0 by omega, show W - (i + 1) = 0 by omega]
      linarith
  set B := (range N).filter fun t => ∃ j, t < j ∧ f t < f j with hB
  have hBcard : (B.card : ℝ) ≤ E e W / c := by
    have hsub : B ⊆ ((range W).filter fun s => ¬ GoodL u (s + 1)).image
        (fun s => W - (s + 1)) := by
      intro t ht
      rw [hB, mem_filter] at ht
      obtain ⟨htN, j, htj, hlt⟩ := ht
      have htN' := mem_range.1 htN
      have hjW : j ≤ W := by
        by_contra hcon
        push Not at hcon
        have h1 := hfar j hcon
        have h2 : (W : ℝ) < j := by exact_mod_cast hcon
        have h3 : (t : ℝ) < N := by exact_mod_cast htN'
        have h4 : (W : ℝ) = 2 * N := by simp [hW]
        have h5 := E_nonneg he t
        simp only [hf] at hlt
        nlinarith
      refine mem_image.2 ⟨W - t - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
      intro hgood
      have := hgood (W - j) (by omega)
      simp only [hu] at this
      rw [show W - (W - t - 1 + 1) = t by omega, show W - (W - j) = j by omega] at this
      linarith
    have h1 : (B.card : ℝ) ≤ ((range W).filter fun s => ¬ GoodL u (s + 1)).card := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    have h2 := card_not_good hc hustep W
    have h3 : (W : ℝ) - (u 0 - u W) / c = E e W / c := by
      simp only [hu, hf, Nat.sub_zero, Nat.sub_self, E, range_zero, sum_empty]
      field_simp
      ring
    linarith
  have hsub : ((range N).filter fun t => t ∉ Tset e c) ⊆ A ∪ B := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htN, hbad⟩ := ht
    rw [mem_union]
    by_contra hcon
    push Not at hcon
    apply hbad
    constructor
    · intro j hj
      by_contra hlt
      push Not at hlt
      refine hcon.2 (mem_filter.2 ⟨htN, j, hj, ?_⟩)
      simp only [hf]
      linarith
    · intro j hj
      by_contra hlt
      push Not at hlt
      refine hcon.1 (mem_filter.2 ⟨htN, fun hgood => ?_⟩)
      have := hgood j hj
      simp only [hf] at this
      linarith
  have hcard : ((filter (fun t => t ∉ Tset e c) (range N)).card : ℝ) ≤ A.card + B.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le A B)
  have : (E e N + E e W) / c = E e N / c + E e W / c := by ring
  linarith

open Classical in
/-- **引理 2（密度一）**：若 `E n / n → 0`，则 `T` 的自然密度为一。 -/
theorem density_one {e : ℕ → ℝ} {c : ℝ} (he : ∀ i, 0 ≤ e i) (hc : 0 < c)
    (hE : Tendsto (fun n : ℕ => E e n / n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((range N).filter fun t => t ∈ Tset e c).card : ℝ) / N)
      atTop (𝓝 1) := by
  have hfar : ∀ᶠ k : ℕ in atTop, E e k < c * k / 2 := by
    have h1 : ∀ᶠ k : ℕ in atTop, E e k / k < c / 2 :=
      hE.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1, eventually_gt_atTop 0] with k hk hk0
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [div_lt_iff₀ hk0'] at hk
    linarith
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hfar
  have h2N : Tendsto (fun N : ℕ => E e (2 * N) / ((2 * N : ℕ) : ℝ)) atTop (𝓝 0) :=
    hE.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hφ : Tendsto (fun N : ℕ =>
      1 - (E e N / N + 2 * (E e (2 * N) / ((2 * N : ℕ) : ℝ))) / c) atTop (𝓝 1) := by
    have := ((hE.add (h2N.const_mul 2)).div_const c).const_sub 1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hφ tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k0, eventually_gt_atTop 0] with N hN hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hbad := bad_card_le he hc N (fun k hk => hk0 k (by omega))
    have hsplit : ((range N).filter fun t => t ∈ Tset e c).card
        + ((range N).filter fun t => t ∉ Tset e c).card = N := by
      rw [card_filter_add_card_filter_not, card_range]
    have hsplit' : (((range N).filter fun t => t ∈ Tset e c).card : ℝ)
        + ((range N).filter fun t => t ∉ Tset e c).card = N := by exact_mod_cast hsplit
    rw [le_div_iff₀ hN0']
    have e1 : (1 - (E e N / N + 2 * (E e (2 * N) / ((2 * N : ℕ) : ℝ))) / c) * N
        = N - (E e N + E e (2 * N)) / c := by
      push_cast
      field_simp
    rw [e1]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [div_le_one hN0']
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le

end Arcsine.RisingSun
