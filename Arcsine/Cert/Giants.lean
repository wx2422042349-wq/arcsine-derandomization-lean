import Arcsine.Cert.NonExp

/-!
# 一维不扩张块的“大步”结构（代理模型 `μ = 0`）

对任意非负步长表（`List ℝ`），在 `NonExp`（一维凸、1-光滑函数类上不扩张）的假设下证明：

* `nonExp_one_hit`：一次命中边界的必要条件 `a ≤ 2 + Σ pre`（单侧 Huber）；
* `nonExp_two_hit`：两次命中边界的必要条件
  `(a - 1)(b - 1) ≤ (1 + Σ mid)(1 + Σ pre + Σ suf)`（非对称截断梯度 `clip(x, -v, u)`）；
* `nonExp_adjacent_min_sq`：相邻两步中较小者的平方不超过总步长；
* `nonExp_sum_le_giants`：倍增界 `2 + H ≤ 2^K (2 + 小步总和)`，`K` 为超过阈值 `w` 的步数。

见 `fable/breakthrough/main.md` 的引理 2、3、4 与引理 6。
-/

namespace Arcsine.Cert

open Real

/-- 非对称截断梯度 `clip(x, -v, u)`。 -/
noncomputable def clipAsym (v u x : ℝ) : ℝ := max (-v) (min x u)

lemma gradClass_clipAsym (v u : ℝ) : GradClass 0 1 (clipAsym v u) := by
  intro x y hxy
  unfold clipAsym
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

lemma clipAsym_zero {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) : clipAsym v u 0 = 0 := by
  unfold clipAsym
  rw [min_eq_left hu, max_eq_right (by linarith)]

lemma clipAsym_of_ge {v u x : ℝ} (hvu : -v ≤ u) (hx : u ≤ x) : clipAsym v u x = u := by
  unfold clipAsym
  rw [min_eq_right hx, max_eq_right hvu]

lemma clipAsym_of_le {v u x : ℝ} (hx : x ≤ -v) : clipAsym v u x = -v := by
  unfold clipAsym
  exact max_eq_left ((min_le_left _ _).trans hx)

lemma clipAsym_le {v u : ℝ} (hvu : -v ≤ u) (x : ℝ) : clipAsym v u x ≤ u := by
  unfold clipAsym
  exact max_le hvu (min_le_right _ _)

lemma gdList_append (l₁ l₂ : List ℝ) (g : ℝ → ℝ) (x : ℝ) :
    gdList (l₁ ++ l₂) g x = gdList l₂ g (gdList l₁ g x) := by
  unfold gdList
  rw [List.foldl_append]

/-- 右侧平台上的飞行：梯度恒为 `u`，从 `u (1 + Σ pre)` 出发恰好落在 `u`。 -/
lemma gdList_flight_right {g : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hg : ∀ x, u ≤ x → g x = u) :
    ∀ pre : List ℝ, (∀ h ∈ pre, 0 ≤ h) → gdList pre g (u * (1 + pre.sum)) = u := by
  intro pre
  induction pre with
  | nil => intro _; simp
  | cons a t ih =>
    intro hpos
    have ha : 0 ≤ a := hpos a (by simp)
    have ht : ∀ h ∈ t, 0 ≤ h := fun h hh => hpos h (List.mem_cons_of_mem _ hh)
    have hts : 0 ≤ t.sum := List.sum_nonneg ht
    have hx : u ≤ u * (1 + (a :: t).sum) := by
      rw [List.sum_cons]
      nlinarith [mul_nonneg hu ha, mul_nonneg hu hts]
    rw [gdList_cons, hg _ hx, List.sum_cons]
    have e : u * (1 + (a + t.sum)) - a * u = u * (1 + t.sum) := by ring
    rw [e]
    exact ih ht

/-- 左侧平台上的飞行：梯度恒为 `-v`，从 `-v (1 + Σ mid)` 出发恰好落在 `-v`。 -/
lemma gdList_flight_left {g : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v) (hg : ∀ x, x ≤ -v → g x = -v) :
    ∀ mid : List ℝ, (∀ h ∈ mid, 0 ≤ h) → gdList mid g (-(v * (1 + mid.sum))) = -v := by
  intro mid
  induction mid with
  | nil => intro _; simp
  | cons a t ih =>
    intro hpos
    have ha : 0 ≤ a := hpos a (by simp)
    have ht : ∀ h ∈ t, 0 ≤ h := fun h hh => hpos h (List.mem_cons_of_mem _ hh)
    have hts : 0 ≤ t.sum := List.sum_nonneg ht
    have hx : -(v * (1 + (a :: t).sum)) ≤ -v := by
      rw [List.sum_cons]
      nlinarith [mul_nonneg hv ha, mul_nonneg hv hts]
    rw [gdList_cons, hg _ hx, List.sum_cons]
    have e : -(v * (1 + (a + t.sum))) - a * -v = -(v * (1 + t.sum)) := by ring
    rw [e]
    exact ih ht

/-- 尾段的带号下界：梯度处处 `≤ u` 时，`x_n ≥ x - u Σ suf`。 -/
lemma gdList_ge_sub {g : ℝ → ℝ} {u : ℝ} (hg : ∀ x, g x ≤ u) :
    ∀ suf : List ℝ, (∀ h ∈ suf, 0 ≤ h) → ∀ x, x - u * suf.sum ≤ gdList suf g x := by
  intro suf
  induction suf with
  | nil => intro _ x; simp
  | cons a t ih =>
    intro hpos x
    have ha : 0 ≤ a := hpos a (by simp)
    have ht : ∀ h ∈ t, 0 ≤ h := fun h hh => hpos h (List.mem_cons_of_mem _ hh)
    rw [gdList_cons, List.sum_cons]
    have h1 := ih ht (x - a * g x)
    have h2 : a * g x ≤ a * u := mul_le_mul_of_nonneg_left (hg x) ha
    have e : u * (a + t.sum) = a * u + u * t.sum := by ring
    rw [e]
    linarith

/-- 一次命中（单侧 Huber）：不扩张块的每一步都满足 `a ≤ 2 + Σ pre`。 -/
theorem nonExp_one_hit {pre suf : List ℝ} {a : ℝ} (hpre : ∀ h ∈ pre, 0 ≤ h)
    (hne : NonExp (pre ++ a :: suf)) : a ≤ 2 + pre.sum := by
  have hB : 0 ≤ pre.sum := List.sum_nonneg hpre
  rcases le_or_gt a 1 with h1 | h1
  · linarith
  have hN := (nonExp_iff_norm _).1 hne
  set u : ℝ := 1 / (1 + pre.sum) with hu
  have hupos : 0 < u := by positivity
  have hu1 : u * (1 + pre.sum) = 1 := by
    rw [hu]
    field_simp
  have hvu : -(0 : ℝ) ≤ u := by linarith
  have key := hN (clipAsym 0 u) (gradClass_clipAsym 0 u) (clipAsym_zero le_rfl hupos.le)
  rw [gdList_append, gdList_cons] at key
  have e1 : gdList pre (clipAsym 0 u) 1 = u := by
    have := gdList_flight_right hupos.le (fun x hx => clipAsym_of_ge hvu hx) pre hpre
    rwa [hu1] at this
  rw [e1, clipAsym_of_ge hvu le_rfl] at key
  have hneg : u - a * u ≤ -(0 : ℝ) := by nlinarith
  have hfix : clipAsym 0 u (u - a * u) = 0 := by
    rw [clipAsym_of_le hneg]
    simp
  rw [gdList_fixed suf _ _ hfix] at key
  have hlow := (abs_le.1 key).1
  have h3 : (a - 1) * u ≤ 1 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 + pre.sum by linarith)
  have e : (a - 1) * u * (1 + pre.sum) = (a - 1) * (u * (1 + pre.sum)) := by ring
  rw [e, hu1] at h4
  linarith

/-- 两次命中（式 (8)）：`(a-1)(b-1) ≤ (1 + Σ mid)(1 + Σ pre + Σ suf)`。 -/
theorem nonExp_two_hit {pre mid suf : List ℝ} {a b : ℝ}
    (hpre : ∀ h ∈ pre, 0 ≤ h) (hmid : ∀ h ∈ mid, 0 ≤ h) (hsuf : ∀ h ∈ suf, 0 ≤ h)
    (ha : 1 < a) (hne : NonExp (pre ++ a :: (mid ++ b :: suf))) :
    (a - 1) * (b - 1) ≤ (1 + mid.sum) * (1 + pre.sum + suf.sum) := by
  have hN := (nonExp_iff_norm _).1 hne
  have hB : 0 ≤ pre.sum := List.sum_nonneg hpre
  have hA : 0 ≤ mid.sum := List.sum_nonneg hmid
  have hC : 0 ≤ suf.sum := List.sum_nonneg hsuf
  set u : ℝ := 1 / (1 + pre.sum) with hu
  have hupos : 0 < u := by positivity
  have hu1 : u * (1 + pre.sum) = 1 := by
    rw [hu]
    field_simp
  have ha1 : 0 < a - 1 := by linarith
  set v : ℝ := u * (a - 1) / (1 + mid.sum) with hv
  have hvpos : 0 < v := by positivity
  have hv1 : v * (1 + mid.sum) = u * (a - 1) := by
    rw [hv]
    field_simp
  have hvu : -v ≤ u := by linarith
  have key := hN (clipAsym v u) (gradClass_clipAsym v u) (clipAsym_zero hvpos.le hupos.le)
  rw [gdList_append, gdList_cons, gdList_append, gdList_cons] at key
  have e1 : gdList pre (clipAsym v u) 1 = u := by
    have := gdList_flight_right hupos.le (fun x hx => clipAsym_of_ge hvu hx) pre hpre
    rwa [hu1] at this
  rw [e1, clipAsym_of_ge hvu le_rfl] at key
  have e2 : u - a * u = -(v * (1 + mid.sum)) := by
    rw [hv1]
    ring
  rw [e2, gdList_flight_left hvpos.le (fun x hx => clipAsym_of_le hx) mid hmid,
    clipAsym_of_le le_rfl] at key
  have hlow := gdList_ge_sub (clipAsym_le hvu) suf hsuf (-v - b * -v)
  have hup := (abs_le.1 key).2
  have h3 : v * (b - 1) - u * suf.sum ≤ 1 := by
    have e : -v - b * -v = v * (b - 1) := by ring
    rw [e] at hlow hup
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3
    (show (0 : ℝ) ≤ (1 + mid.sum) * (1 + pre.sum) by positivity)
  have h5 : (v * (b - 1) - u * suf.sum) * ((1 + mid.sum) * (1 + pre.sum))
      = (a - 1) * (b - 1) - suf.sum * (1 + mid.sum) := by
    calc (v * (b - 1) - u * suf.sum) * ((1 + mid.sum) * (1 + pre.sum))
        = (v * (1 + mid.sum)) * (b - 1) * (1 + pre.sum)
          - (u * (1 + pre.sum)) * suf.sum * (1 + mid.sum) := by ring
      _ = (u * (a - 1)) * (b - 1) * (1 + pre.sum) - 1 * suf.sum * (1 + mid.sum) := by
          rw [hv1, hu1]
      _ = (u * (1 + pre.sum)) * ((a - 1) * (b - 1)) - suf.sum * (1 + mid.sum) := by ring
      _ = (a - 1) * (b - 1) - suf.sum * (1 + mid.sum) := by
          rw [hu1]
          ring
  rw [h5] at h4
  nlinarith

/-- 相邻两步（`mid = []`）。 -/
theorem nonExp_adjacent {pre suf : List ℝ} {a b : ℝ}
    (hpre : ∀ h ∈ pre, 0 ≤ h) (hsuf : ∀ h ∈ suf, 0 ≤ h)
    (ha : 1 < a) (hne : NonExp (pre ++ a :: b :: suf)) :
    (a - 1) * (b - 1) ≤ 1 + pre.sum + suf.sum := by
  have h := nonExp_two_hit (mid := []) hpre (by simp) hsuf ha (by simpa using hne)
  simpa using h

/-- 相邻两步中较小者的平方不超过总步长：两个超过 `√H` 的步不能相邻。 -/
theorem nonExp_adjacent_min_sq {pre suf : List ℝ} {a b : ℝ}
    (hpre : ∀ h ∈ pre, 0 ≤ h) (hsuf : ∀ h ∈ suf, 0 ≤ h) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hne : NonExp (pre ++ a :: b :: suf)) :
    (min a b) ^ 2 ≤ (pre ++ a :: b :: suf).sum := by
  have hB : 0 ≤ pre.sum := List.sum_nonneg hpre
  have hC : 0 ≤ suf.sum := List.sum_nonneg hsuf
  have hsum : (pre ++ a :: b :: suf).sum = pre.sum + (a + (b + suf.sum)) := by
    simp [List.sum_append]
  rw [hsum]
  have hm0 : 0 ≤ min a b := le_min ha0 hb0
  have hma : min a b ≤ a := min_le_left _ _
  have hmb : min a b ≤ b := min_le_right _ _
  rcases le_or_gt (min a b) 1 with h1 | h1
  · nlinarith [mul_le_mul_of_nonneg_right h1 hm0]
  · have ha1 : 1 < a := lt_of_lt_of_le h1 hma
    have h := nonExp_adjacent hpre hsuf ha1 hne
    have hprod : (min a b - 1) * (min a b - 1) ≤ (a - 1) * (b - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith

/-- 倍增引理：若每个超过 `w` 的步都不超过 `c +` 它之前的总和，则
`c + Σ l ≤ 2^K (c + Σ 小步)`，`K` 为超过 `w` 的步数。 -/
lemma sum_le_two_pow_giants (w : ℝ) :
    ∀ (l : List ℝ) (c : ℝ), 0 ≤ c → (∀ h ∈ l, 0 ≤ h) →
      (∀ p s h, l = p ++ h :: s → w < h → h ≤ c + p.sum) →
      c + l.sum ≤ 2 ^ (l.countP (fun h => decide (w < h))) *
        (c + (l.filter (fun h => decide (h ≤ w))).sum) := by
  intro l
  induction l with
  | nil => intro c _ _ _; simp
  | cons a t ih =>
    intro c hc hpos hstep
    have ha : 0 ≤ a := hpos a (by simp)
    have ht : ∀ h ∈ t, 0 ≤ h := fun h hh => hpos h (List.mem_cons_of_mem _ hh)
    have hstep' : ∀ p s h, t = p ++ h :: s → w < h → h ≤ (c + a) + p.sum := by
      intro p s h hts hw
      have := hstep (a :: p) s h (by rw [hts]; rfl) hw
      rw [List.sum_cons] at this
      linarith
    have IH := ih (c + a) (by linarith) ht hstep'
    have hfs : 0 ≤ (t.filter (fun h => decide (h ≤ w))).sum :=
      List.sum_nonneg (fun h hh => ht h (List.mem_filter.1 hh).1)
    have hpow : (0 : ℝ) < 2 ^ (t.countP (fun h => decide (w < h))) := by positivity
    by_cases haw : w < a
    · have hac : a ≤ c := by simpa using hstep [] t a rfl haw
      rw [List.sum_cons, List.countP_cons_of_pos (by simpa using haw),
        List.filter_cons_of_neg (by simpa using haw), pow_succ]
      have h1 : 2 ^ (t.countP (fun h => decide (w < h))) *
          ((c + a) + (t.filter (fun h => decide (h ≤ w))).sum)
          ≤ 2 ^ (t.countP (fun h => decide (w < h))) *
            (2 * (c + (t.filter (fun h => decide (h ≤ w))).sum)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpow.le
      nlinarith
    · have haw' : a ≤ w := not_lt.1 haw
      rw [List.sum_cons, List.countP_cons_of_neg (by simpa using haw),
        List.filter_cons_of_pos (by simpa using haw'), List.sum_cons]
      have e : c + a + (t.filter (fun h => decide (h ≤ w))).sum
          = c + (a + (t.filter (fun h => decide (h ≤ w))).sum) := by ring
      rw [e] at IH
      linarith

/-- 不扩张块的倍增界：`2 + H ≤ 2^K (2 + 不超过 w 的步的总和)`。 -/
theorem nonExp_sum_le_giants {hs : List ℝ} (hpos : ∀ h ∈ hs, 0 ≤ h) (hne : NonExp hs)
    (w : ℝ) :
    2 + hs.sum ≤ 2 ^ (hs.countP (fun h => decide (w < h))) *
      (2 + (hs.filter (fun h => decide (h ≤ w))).sum) := by
  refine sum_le_two_pow_giants w hs 2 (by norm_num) hpos ?_
  intro p s h hsplit _
  subst hsplit
  exact nonExp_one_hit (fun x hx => hpos x (List.mem_append_left _ hx)) hne

end Arcsine.Cert
