import Arcsine.Cert.Giants

/-!
# 强凸类 `F_{μ,1}` 上的“大步”引理（`0 ≤ μ < 1`，容许界 `Λ`）

见证函数 `gMu μ v u x = μ x + (1-μ) clip(x, -v, u)`。对步长表 `hs`（每步 `0 ≤ h`、`μ h < 1`）：

* `piMu μ l = ∏ (1 - μ h)`，`sMu μ l = Σ_i h_i ∏_{j>i} (1 - μ h_j)`，恒等式 `μ·sMu = 1 - piMu`；
* `bddBy_one_hit`：`(a-1) π_pre π_suf ≤ Λ (π_pre + S_pre)`；
* `bddBy_adjacent`：`(a-1)(b-1) π_pre π_suf ≤ Λ (π_pre + S_pre) + (1-μ) π_pre S_suf`；
* `bddBy_one_hit'`、`bddBy_adjacent'`：用 `p = piMu μ hs` 与前后缀和表达的推论；
* `bddBy_sum_le_giants`：`2 + H ≤ (1 + Λ/p)^K (2 + 小步总和)`。

`bddBy_one_hit`、`bddBy_adjacent` 只要求 `pre`、`suf` 合法（命中步本身任意），
取 `suf = []` 即前缀（逐点）版本；取 `μ = 0`、`Λ = 1` 回到 `Giants.lean`。
见 `fable/breakthrough/main.md` 引理 1–4、6。
-/

namespace Arcsine.Cert

open Real

/-- 归一化有界性：对 `F_{μ,1}` 中一切以 `0` 为极小点的函数，从 `x₀ = 1` 出发终点绝对值 `≤ Λ`。 -/
def BddBy (μ Λ : ℝ) (hs : List ℝ) : Prop :=
  ∀ g : ℝ → ℝ, GradClass μ 1 g → g 0 = 0 → |gdList hs g 1| ≤ Λ

/-- `∏ (1 - μ h)`。 -/
noncomputable def piMu (μ : ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: t => (1 - μ * a) * piMu μ t

/-- `Σ_i h_i ∏_{j>i} (1 - μ h_j)`。 -/
noncomputable def sMu (μ : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: t => a * piMu μ t + sMu μ t

@[simp] lemma piMu_nil (μ : ℝ) : piMu μ [] = 1 := rfl
@[simp] lemma piMu_cons (μ a : ℝ) (t : List ℝ) : piMu μ (a :: t) = (1 - μ * a) * piMu μ t := rfl
@[simp] lemma sMu_nil (μ : ℝ) : sMu μ [] = 0 := rfl
@[simp] lemma sMu_cons (μ a : ℝ) (t : List ℝ) : sMu μ (a :: t) = a * piMu μ t + sMu μ t := rfl

/-- 步长表的合法性：每步非负且 `μ h < 1`。 -/
def Adm (μ : ℝ) (l : List ℝ) : Prop := ∀ h ∈ l, 0 ≤ h ∧ μ * h < 1

lemma Adm.tail {μ a : ℝ} {t : List ℝ} (h : Adm μ (a :: t)) : Adm μ t :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

lemma Adm.head {μ a : ℝ} {t : List ℝ} (h : Adm μ (a :: t)) : 0 ≤ a ∧ μ * a < 1 :=
  h a (by simp)

lemma Adm.left {μ : ℝ} {l₁ l₂ : List ℝ} (h : Adm μ (l₁ ++ l₂)) : Adm μ l₁ :=
  fun x hx => h x (List.mem_append_left _ hx)

lemma Adm.right {μ : ℝ} {l₁ l₂ : List ℝ} (h : Adm μ (l₁ ++ l₂)) : Adm μ l₂ :=
  fun x hx => h x (List.mem_append_right _ hx)

lemma piMu_pos {μ : ℝ} : ∀ {l : List ℝ}, Adm μ l → 0 < piMu μ l
  | [], _ => by simp
  | a :: t, h => by
    have := piMu_pos h.tail
    have ha := h.head
    simp only [piMu_cons]
    exact mul_pos (by linarith) this

lemma piMu_le_one {μ : ℝ} (hμ : 0 ≤ μ) : ∀ {l : List ℝ}, Adm μ l → piMu μ l ≤ 1
  | [], _ => by simp
  | a :: t, h => by
    have h1 := piMu_le_one hμ h.tail
    have h0 := piMu_pos h.tail
    have ha := h.head
    simp only [piMu_cons]
    have : 0 ≤ μ * a := mul_nonneg hμ ha.1
    nlinarith

lemma sMu_nonneg {μ : ℝ} : ∀ {l : List ℝ}, Adm μ l → 0 ≤ sMu μ l
  | [], _ => by simp
  | a :: t, h => by
    have h1 := sMu_nonneg h.tail
    have h0 := piMu_pos h.tail
    have ha := h.head
    simp only [sMu_cons]
    have : 0 ≤ a * piMu μ t := mul_nonneg ha.1 h0.le
    linarith

lemma sMu_le_sum {μ : ℝ} (hμ : 0 ≤ μ) : ∀ {l : List ℝ}, Adm μ l → sMu μ l ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
    have h1 := sMu_le_sum hμ h.tail
    have h0 := piMu_le_one hμ h.tail
    have ha := h.head
    simp only [sMu_cons, List.sum_cons]
    have : a * piMu μ t ≤ a * 1 := mul_le_mul_of_nonneg_left h0 ha.1
    linarith

/-- 恒等式 `μ S = 1 - π`。 -/
lemma mu_sMu (μ : ℝ) : ∀ l : List ℝ, μ * sMu μ l = 1 - piMu μ l
  | [] => by simp
  | a :: t => by
    have := mu_sMu μ t
    simp only [sMu_cons, piMu_cons]
    linear_combination this

lemma piMu_append (μ : ℝ) : ∀ l₁ l₂ : List ℝ, piMu μ (l₁ ++ l₂) = piMu μ l₁ * piMu μ l₂
  | [], l₂ => by simp
  | a :: t, l₂ => by
    have := piMu_append μ t l₂
    simp only [List.cons_append, piMu_cons, this]
    ring

/-- 见证函数 `μ x + (1-μ) clip(x, -v, u)`。 -/
noncomputable def gMu (μ v u x : ℝ) : ℝ := μ * x + (1 - μ) * clipAsym v u x

lemma gradClass_gMu {μ : ℝ} (hμ1 : μ ≤ 1) (v u : ℝ) :
    GradClass μ 1 (gMu μ v u) := by
  intro x y hxy
  have h := gradClass_clipAsym v u x y hxy
  have h1 : 0 ≤ 1 - μ := by linarith
  unfold gMu
  constructor
  · nlinarith [mul_nonneg h1 (show 0 ≤ clipAsym v u y - clipAsym v u x by linarith [h.1])]
  · nlinarith [mul_nonneg h1 (show 0 ≤ (y - x) - (clipAsym v u y - clipAsym v u x) by
      linarith [h.2])]

lemma gMu_zero (μ : ℝ) {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) : gMu μ v u 0 = 0 := by
  unfold gMu
  rw [clipAsym_zero hv hu]
  ring

/-- 右平台上的飞行：只要仿射终值 `≥ u`，轨道全程在平台上且终点等于仿射终值。 -/
lemma gdList_gMu_flight {μ v u : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hu : 0 < u) (hvu : -v ≤ u) :
    ∀ (pre : List ℝ), Adm μ pre → ∀ x : ℝ,
      u ≤ piMu μ pre * x - (1 - μ) * u * sMu μ pre →
      gdList pre (gMu μ v u) x = piMu μ pre * x - (1 - μ) * u * sMu μ pre := by
  intro pre
  induction pre with
  | nil => intro _ x _; simp
  | cons a t ih =>
    intro hadm x hx
    have ha := hadm.head
    have hπ := piMu_pos hadm.tail
    have hS := sMu_nonneg hadm.tail
    have h1μ : 0 ≤ 1 - μ := by linarith
    set x1 : ℝ := (1 - μ * a) * x - (1 - μ) * a * u with hx1
    have e : piMu μ (a :: t) * x - (1 - μ) * u * sMu μ (a :: t)
        = piMu μ t * x1 - (1 - μ) * u * sMu μ t := by
      simp only [piMu_cons, sMu_cons, hx1]
      ring
    rw [e] at hx ⊢
    -- 先证 `u ≤ x1`，再证 `u ≤ x`
    have hx1u : u ≤ x1 := by
      by_contra hcon
      push Not at hcon
      have hπ1 := piMu_le_one hμ0 hadm.tail
      have h2 : 0 ≤ (1 - μ) * u * sMu μ t := mul_nonneg (mul_nonneg h1μ hu.le) hS
      have h3 : piMu μ t * x1 ≤ piMu μ t * u := mul_le_mul_of_nonneg_left hcon.le hπ.le
      have h4 : piMu μ t * u ≤ 1 * u := mul_le_mul_of_nonneg_right hπ1 hu.le
      -- `u ≤ π x1 - … ≤ π x1`；若 `x1 < u` 则 `π x1 < u`（`π ≤ 1` 且需 `x1 < u`）
      rcases le_or_gt x1 0 with hneg | hposx
      · have : piMu μ t * x1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hπ.le hneg
        linarith
      · have h5 : piMu μ t * x1 ≤ 1 * x1 := mul_le_mul_of_nonneg_right hπ1 hposx.le
        linarith
    have hxu : u ≤ x := by
      have h2 : 0 ≤ (1 - μ) * a * u := mul_nonneg (mul_nonneg h1μ ha.1) hu.le
      have h3 : u ≤ (1 - μ * a) * x := by rw [hx1] at hx1u; linarith
      have h4 : 0 < 1 - μ * a := by linarith [ha.2]
      have hxpos : 0 < x := by
        by_contra hcon
        push Not at hcon
        have : (1 - μ * a) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4.le hcon
        linarith
      have h5 : (1 - μ * a) * x ≤ 1 * x :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hμ0 ha.1]) hxpos.le
      linarith
    have hg : gMu μ v u x = μ * x + (1 - μ) * u := by
      unfold gMu
      rw [clipAsym_of_ge hvu hxu]
    have estep : x - a * gMu μ v u x = x1 := by
      rw [hg, hx1]
      ring
    rw [gdList_cons, estep]
    exact ih hadm.tail x1 hx

/-- 尾段带号下界：`g ≤ μ x + (1-μ) u` 处处成立，故 `x_n ≥ π x - (1-μ) u S`。 -/
lemma gdList_gMu_ge {μ v u : ℝ} (hμ1 : μ ≤ 1) (hvu : -v ≤ u) :
    ∀ (suf : List ℝ), Adm μ suf → ∀ x : ℝ,
      piMu μ suf * x - (1 - μ) * u * sMu μ suf ≤ gdList suf (gMu μ v u) x := by
  intro suf
  induction suf with
  | nil => intro _ x; simp
  | cons a t ih =>
    intro hadm x
    have ha := hadm.head
    have hπ := piMu_pos hadm.tail
    have h1μ : 0 ≤ 1 - μ := by linarith
    have hgle : gMu μ v u x ≤ μ * x + (1 - μ) * u := by
      unfold gMu
      have := mul_le_mul_of_nonneg_left (clipAsym_le hvu x) h1μ
      linarith
    have hstep : (1 - μ * a) * x - (1 - μ) * a * u ≤ x - a * gMu μ v u x := by
      have := mul_le_mul_of_nonneg_left hgle ha.1
      nlinarith
    have h1 := ih hadm.tail (x - a * gMu μ v u x)
    have h2 := mul_le_mul_of_nonneg_left hstep hπ.le
    rw [gdList_cons]
    simp only [piMu_cons, sMu_cons]
    nlinarith

/-- `v = 0` 时左侧是线性的：`x ≤ 0` 时终点为 `π x`。 -/
lemma gdList_gMu_left_linear {μ u : ℝ} :
    ∀ (suf : List ℝ), Adm μ suf → ∀ x : ℝ, x ≤ 0 →
      gdList suf (gMu μ 0 u) x = piMu μ suf * x := by
  intro suf
  induction suf with
  | nil => intro _ x _; simp
  | cons a t ih =>
    intro hadm x hx
    have ha := hadm.head
    have hg : gMu μ 0 u x = μ * x := by
      unfold gMu
      rw [clipAsym_of_le (by simpa using hx)]
      ring
    have hx' : x - a * (μ * x) ≤ 0 := by
      have : (1 - μ * a) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [ha.2]) hx
      linarith
    rw [gdList_cons, hg, ih hadm.tail _ hx']
    simp only [piMu_cons]
    ring

/-- 命中阈值 `u = π/(π+S)` 的基本性质。 -/
lemma hit_threshold {μ : ℝ} {pre : List ℝ} (hadm : Adm μ pre) :
    0 < piMu μ pre + sMu μ pre ∧
    0 < piMu μ pre / (piMu μ pre + sMu μ pre) ∧
    piMu μ pre / (piMu μ pre + sMu μ pre) * (piMu μ pre + sMu μ pre) = piMu μ pre ∧
    piMu μ pre * 1 - (1 - μ) * (piMu μ pre / (piMu μ pre + sMu μ pre)) * sMu μ pre
      = piMu μ pre / (piMu μ pre + sMu μ pre) := by
  have hπ := piMu_pos hadm
  have hS := sMu_nonneg hadm
  have hsum : 0 < piMu μ pre + sMu μ pre := by linarith
  have hmu := mu_sMu μ pre
  have hmul : piMu μ pre / (piMu μ pre + sMu μ pre) * (piMu μ pre + sMu μ pre) = piMu μ pre :=
    div_mul_cancel₀ _ hsum.ne'
  refine ⟨hsum, by positivity, hmul, ?_⟩
  linear_combination (-1 : ℝ) * hmul + piMu μ pre / (piMu μ pre + sMu μ pre) * hmu

/-- 一次命中（块层面，`F_{μ,1}`）。 -/
theorem bddBy_one_hit {μ Λ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {pre suf : List ℝ} {a : ℝ}
    (hpre : Adm μ pre) (hsuf : Adm μ suf) (ha : 1 ≤ a) (hb : BddBy μ Λ (pre ++ a :: suf)) :
    (a - 1) * piMu μ pre * piMu μ suf ≤ Λ * (piMu μ pre + sMu μ pre) := by
  obtain ⟨hsum, hupos, humul, hhit⟩ := hit_threshold hpre
  set u : ℝ := piMu μ pre / (piMu μ pre + sMu μ pre) with hu
  have hvu : -(0 : ℝ) ≤ u := by linarith
  have key := hb (gMu μ 0 u) (gradClass_gMu hμ1 0 u) (gMu_zero μ le_rfl hupos.le)
  rw [gdList_append, gdList_cons,
    gdList_gMu_flight hμ0 hμ1 hupos hvu pre hpre 1 (by rw [hhit]), hhit] at key
  have hgu : gMu μ 0 u u = u := by
    unfold gMu
    rw [clipAsym_of_ge hvu le_rfl]
    ring
  rw [hgu] at key
  have hneg : u - a * u ≤ 0 := by nlinarith
  rw [gdList_gMu_left_linear suf hsuf _ hneg] at key
  have hlow := (abs_le.1 key).1
  have h3 : (a - 1) * u * piMu μ suf ≤ Λ := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hsum.le
  have e : (a - 1) * u * piMu μ suf * (piMu μ pre + sMu μ pre)
      = (a - 1) * (u * (piMu μ pre + sMu μ pre)) * piMu μ suf := by ring
  rw [e, humul] at h4
  exact h4

/-- 相邻两次命中（块层面，`F_{μ,1}`）。 -/
theorem bddBy_adjacent {μ Λ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {pre suf : List ℝ} {a b : ℝ}
    (hpre : Adm μ pre) (hsuf : Adm μ suf) (ha : 1 < a)
    (hb : BddBy μ Λ (pre ++ a :: b :: suf)) :
    (a - 1) * (b - 1) * piMu μ pre * piMu μ suf
      ≤ Λ * (piMu μ pre + sMu μ pre) + (1 - μ) * piMu μ pre * sMu μ suf := by
  obtain ⟨hsum, hupos, humul, hhit⟩ := hit_threshold hpre
  set u : ℝ := piMu μ pre / (piMu μ pre + sMu μ pre) with hu
  set v : ℝ := (a - 1) * u with hv
  have hvpos : 0 < v := mul_pos (by linarith) hupos
  have hvu : -v ≤ u := by linarith
  have key := hb (gMu μ v u) (gradClass_gMu hμ1 v u) (gMu_zero μ hvpos.le hupos.le)
  rw [gdList_append, gdList_cons, gdList_cons,
    gdList_gMu_flight hμ0 hμ1 hupos hvu pre hpre 1 (by rw [hhit]), hhit] at key
  have hgu : gMu μ v u u = u := by
    unfold gMu
    rw [clipAsym_of_ge hvu le_rfl]
    ring
  have e1 : u - a * u = -v := by rw [hv]; ring
  have hgv : gMu μ v u (-v) = -v := by
    unfold gMu
    rw [clipAsym_of_le le_rfl]
    ring
  rw [hgu, e1, hgv] at key
  have hlow := gdList_gMu_ge hμ1 hvu suf hsuf (-v - b * -v)
  have hup := (abs_le.1 key).2
  have h3 : piMu μ suf * ((b - 1) * v) - (1 - μ) * u * sMu μ suf ≤ Λ := by
    have e : -v - b * -v = (b - 1) * v := by ring
    rw [e] at hlow hup
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hsum.le
  have e : (piMu μ suf * ((b - 1) * v) - (1 - μ) * u * sMu μ suf) * (piMu μ pre + sMu μ pre)
      = (a - 1) * (b - 1) * (u * (piMu μ pre + sMu μ pre)) * piMu μ suf
        - (1 - μ) * (u * (piMu μ pre + sMu μ pre)) * sMu μ suf := by
    rw [hv]; ring
  rw [e, humul] at h4
  linarith

/-- 一次命中的推论：`(a-1) p ≤ Λ (1 - μ a)(1 + Σ pre)`，`p = ∏ (1 - μ h)` 取遍整个块。 -/
theorem bddBy_one_hit' {μ Λ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hΛ : 0 ≤ Λ)
    {pre suf : List ℝ} {a : ℝ}
    (hadm : Adm μ (pre ++ a :: suf)) (ha : 1 ≤ a) (hb : BddBy μ Λ (pre ++ a :: suf)) :
    (a - 1) * piMu μ (pre ++ a :: suf) ≤ Λ * (1 - μ * a) * (1 + pre.sum) := by
  have hpre : Adm μ pre := hadm.left
  have haa := (Adm.right hadm).head
  have h := bddBy_one_hit hμ0 hμ1 hpre (Adm.right hadm).tail ha hb
  have h1 : piMu μ pre + sMu μ pre ≤ 1 + pre.sum := by
    linarith [piMu_le_one hμ0 hpre, sMu_le_sum hμ0 hpre]
  have h2 : Λ * (piMu μ pre + sMu μ pre) ≤ Λ * (1 + pre.sum) :=
    mul_le_mul_of_nonneg_left h1 hΛ
  have h3 := mul_le_mul_of_nonneg_left (h.trans h2) (show 0 ≤ 1 - μ * a by linarith [haa.2])
  rw [piMu_append, piMu_cons]
  nlinarith

/-- 相邻两次命中的推论：`(a-1)(b-1) p ≤ Λ (1 + Σ pre) + Σ suf`（`Λ ≥ 0`）。 -/
theorem bddBy_adjacent' {μ Λ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hΛ : 0 ≤ Λ)
    {pre suf : List ℝ} {a b : ℝ}
    (hadm : Adm μ (pre ++ a :: b :: suf)) (ha : 1 < a) (hb1 : 1 ≤ b)
    (hb : BddBy μ Λ (pre ++ a :: b :: suf)) :
    (a - 1) * (b - 1) * piMu μ (pre ++ a :: b :: suf) ≤ Λ * (1 + pre.sum) + suf.sum := by
  have hpre : Adm μ pre := hadm.left
  have haa := (Adm.right hadm).head
  have hbb := ((Adm.right hadm).tail).head
  have hsuf : Adm μ suf := ((Adm.right hadm).tail).tail
  have h := bddBy_adjacent hμ0 hμ1 hpre hsuf ha hb
  have hπ1 := piMu_le_one hμ0 hpre
  have hπ0 := piMu_pos hpre
  have hS := sMu_le_sum hμ0 hpre
  have hSs := sMu_le_sum hμ0 hsuf
  have hSs0 := sMu_nonneg hsuf
  have h1μ : 0 ≤ 1 - μ := by linarith
  -- 右端 `≤ Λ (1 + Σ pre) + Σ suf`
  have hR : Λ * (piMu μ pre + sMu μ pre) + (1 - μ) * piMu μ pre * sMu μ suf
      ≤ Λ * (1 + pre.sum) + suf.sum := by
    have t1 : Λ * (piMu μ pre + sMu μ pre) ≤ Λ * (1 + pre.sum) :=
      mul_le_mul_of_nonneg_left (by linarith) hΛ
    have t2 : (1 - μ) * piMu μ pre ≤ 1 := by
      have : (1 - μ) * piMu μ pre ≤ 1 * 1 :=
        mul_le_mul (by linarith) hπ1 hπ0.le (by norm_num)
      linarith
    have t3 : (1 - μ) * piMu μ pre * sMu μ suf ≤ 1 * sMu μ suf :=
      mul_le_mul_of_nonneg_right t2 hSs0
    linarith
  have hRnn : 0 ≤ Λ * (1 + pre.sum) + suf.sum := by
    have : 0 ≤ (a - 1) * (b - 1) * piMu μ pre * piMu μ suf :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hπ0.le)
        (piMu_pos hsuf).le
    linarith
  -- `p = π_pre (1-μa)(1-μb) π_suf`，其中 `(1-μa)(1-μb) ≤ 1`
  have hfa : 0 < 1 - μ * a := by linarith [haa.2]
  have hfb : 0 < 1 - μ * b := by linarith [hbb.2]
  have hfa1 : 1 - μ * a ≤ 1 := by linarith [mul_nonneg hμ0 haa.1]
  have hfb1 : 1 - μ * b ≤ 1 := by linarith [mul_nonneg hμ0 hbb.1]
  have hff : (1 - μ * a) * (1 - μ * b) ≤ 1 := by
    have : (1 - μ * a) * (1 - μ * b) ≤ 1 * 1 := mul_le_mul hfa1 hfb1 hfb.le (by norm_num)
    linarith
  have hff0 : 0 ≤ (1 - μ * a) * (1 - μ * b) := (mul_pos hfa hfb).le
  rw [piMu_append, piMu_cons, piMu_cons]
  have hX := h.trans hR
  have e : (a - 1) * (b - 1) * (piMu μ pre * ((1 - μ * a) * ((1 - μ * b) * piMu μ suf)))
      = ((1 - μ * a) * (1 - μ * b)) * ((a - 1) * (b - 1) * piMu μ pre * piMu μ suf) := by ring
  rw [e]
  calc ((1 - μ * a) * (1 - μ * b)) * ((a - 1) * (b - 1) * piMu μ pre * piMu μ suf)
      ≤ ((1 - μ * a) * (1 - μ * b)) * (Λ * (1 + pre.sum) + suf.sum) :=
        mul_le_mul_of_nonneg_left hX hff0
    _ ≤ 1 * (Λ * (1 + pre.sum) + suf.sum) := mul_le_mul_of_nonneg_right hff hRnn
    _ = Λ * (1 + pre.sum) + suf.sum := one_mul _

/-- 一般倍增引理：若每个超过 `w` 的步都满足 `h ≤ R (c + 它之前的总和)`，则
`c + Σ l ≤ (1+R)^K (c + Σ 小步)`。 -/
lemma sum_le_pow_giants (R w : ℝ) (hR : 0 ≤ R) :
    ∀ (l : List ℝ) (c : ℝ), 0 ≤ c → (∀ h ∈ l, 0 ≤ h) →
      (∀ p s h, l = p ++ h :: s → w < h → h ≤ R * (c + p.sum)) →
      c + l.sum ≤ (1 + R) ^ (l.countP (fun h => decide (w < h))) *
        (c + (l.filter (fun h => decide (h ≤ w))).sum) := by
  intro l
  induction l with
  | nil => intro c _ _ _; simp
  | cons a t ih =>
    intro c hc hpos hstep
    have ha : 0 ≤ a := hpos a (by simp)
    have ht : ∀ h ∈ t, 0 ≤ h := fun h hh => hpos h (List.mem_cons_of_mem _ hh)
    have hstep' : ∀ p s h, t = p ++ h :: s → w < h → h ≤ R * ((c + a) + p.sum) := by
      intro p s h hts hw
      have := hstep (a :: p) s h (by rw [hts]; rfl) hw
      rw [List.sum_cons] at this
      have e : c + (a + p.sum) = c + a + p.sum := by ring
      rwa [e] at this
    have IH := ih (c + a) (by linarith) ht hstep'
    have hfs : 0 ≤ (t.filter (fun h => decide (h ≤ w))).sum :=
      List.sum_nonneg (fun h hh => ht h (List.mem_filter.1 hh).1)
    have hpow : (0 : ℝ) < (1 + R) ^ (t.countP (fun h => decide (w < h))) := by positivity
    by_cases haw : w < a
    · have hac : a ≤ R * c := by simpa using hstep [] t a rfl haw
      rw [List.sum_cons, List.countP_cons_of_pos (by simpa using haw),
        List.filter_cons_of_neg (by simpa using haw), pow_succ]
      have h1 : (1 + R) ^ (t.countP (fun h => decide (w < h))) *
          ((c + a) + (t.filter (fun h => decide (h ≤ w))).sum)
          ≤ (1 + R) ^ (t.countP (fun h => decide (w < h))) *
            ((1 + R) * (c + (t.filter (fun h => decide (h ≤ w))).sum)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpow.le
        nlinarith [mul_nonneg hR hfs]
      have e : c + (a + t.sum) = c + a + t.sum := by ring
      rw [e]
      calc c + a + t.sum
          ≤ (1 + R) ^ (t.countP (fun h => decide (w < h))) *
            ((c + a) + (t.filter (fun h => decide (h ≤ w))).sum) := IH
        _ ≤ (1 + R) ^ (t.countP (fun h => decide (w < h))) *
            ((1 + R) * (c + (t.filter (fun h => decide (h ≤ w))).sum)) := h1
        _ = (1 + R) ^ (t.countP (fun h => decide (w < h))) * (1 + R) *
            (c + (t.filter (fun h => decide (h ≤ w))).sum) := by ring
    · have haw' : a ≤ w := not_lt.1 haw
      rw [List.sum_cons, List.countP_cons_of_neg (by simpa using haw),
        List.filter_cons_of_pos (by simpa using haw'), List.sum_cons]
      have e : c + a + (t.filter (fun h => decide (h ≤ w))).sum
          = c + (a + (t.filter (fun h => decide (h ≤ w))).sum) := by ring
      rw [e] at IH
      linarith

/-- 强凸类上的倍增界：`2 + H ≤ (1 + Λ/p)^K (2 + 小步总和)`，`p = ∏ (1 - μ h)`，`Λ ≥ p`。 -/
theorem bddBy_sum_le_giants {μ Λ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {hs : List ℝ}
    (hadm : Adm μ hs) (hΛ : piMu μ hs ≤ Λ) (hb : BddBy μ Λ hs) (w : ℝ) :
    2 + hs.sum ≤ (1 + Λ / piMu μ hs) ^ (hs.countP (fun h => decide (w < h))) *
      (2 + (hs.filter (fun h => decide (h ≤ w))).sum) := by
  have hp := piMu_pos hadm
  have hΛ0 : 0 ≤ Λ := hp.le.trans hΛ
  have hR1 : 1 ≤ Λ / piMu μ hs := by rw [le_div_iff₀ hp]; linarith
  refine sum_le_pow_giants (Λ / piMu μ hs) w (by linarith) hs 2 (by norm_num)
    (fun h hh => (hadm h hh).1) ?_
  intro pre suf a hsplit _
  subst hsplit
  have hpre : Adm μ pre := hadm.left
  have haa := (Adm.right hadm).head
  have hB : 0 ≤ pre.sum := List.sum_nonneg (fun x hx => (hpre x hx).1)
  rcases le_or_gt a 1 with h1 | h1
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ Λ / piMu μ (pre ++ a :: suf) - 1 by linarith) hB]
  · have h := bddBy_one_hit' hμ0 hμ1 hΛ0 hadm h1.le hb
    have hfa1 : 1 - μ * a ≤ 1 := by linarith [mul_nonneg hμ0 haa.1]
    have hfa0 : 0 < 1 - μ * a := by linarith [haa.2]
    have h2 : Λ * (1 - μ * a) * (1 + pre.sum) ≤ Λ * (1 + pre.sum) := by
      have : Λ * (1 - μ * a) ≤ Λ * 1 := mul_le_mul_of_nonneg_left hfa1 hΛ0
      nlinarith
    have h3 : a - 1 ≤ Λ / piMu μ (pre ++ a :: suf) * (1 + pre.sum) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith
    nlinarith [mul_nonneg (show (0:ℝ) ≤ Λ / piMu μ (pre ++ a :: suf) - 1 by linarith) hB]

end Arcsine.Cert
