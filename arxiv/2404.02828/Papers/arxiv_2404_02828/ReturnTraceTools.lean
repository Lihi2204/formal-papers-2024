module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02828.PrefixBounds

/-!
# Return-Trip Level-Sum and Trace-Invariant Infrastructure

This module develops two shared tools for the round-trip upper bound (Section 2, Theorem 2.2) in
Michiel de Bondt, *"A camel with a less strict diet"*:

* `round_trip_level_sum`: Abel summation over integer level sets of bananas along a return trace to
  position $0$, bounding $\frac{B}{2} p_B(\mathrm{pos}(s_z))$ by the truncated banana potential
  plus $1 + \frac{B}{2}$.
* `TraceAll` and `CamelTrace.allBananas_mapDomain_of_traceAll`: tracking uniform position bounds
  along a trace and mapping remaining plus eaten bananas onto `[min · L]` with prefix visit
  witnesses.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Abel summation level-set bound along a return trace -/

private lemma sum_Icc_telescope (f : ℕ → ℝ) (k : ℕ) :
    ∀ (j : ℕ), ∑ i ∈ Finset.Icc j (j + k),
      (if i = j + k then f (j + k) else f i - f (i + 1)) = f j := by
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    have hsp : Finset.Icc j (j + (k + 1)) = insert j (Finset.Icc (j + 1) (j + (k + 1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : j ∉ Finset.Icc (j + 1) (j + (k + 1)) := by simp
    rw [hsp, Finset.sum_insert hnm]
    have hne : j ≠ j + (k + 1) := by omega
    have hrest :
        ∑ i ∈ Finset.Icc (j + 1) (j + (k + 1)),
          (if i = j + (k + 1) then f (j + (k + 1)) else f i - f (i + 1)) =
        ∑ i ∈ Finset.Icc (j + 1) ((j + 1) + k),
          (if i = (j + 1) + k then f ((j + 1) + k) else f i - f (i + 1)) := by
      have hset : Finset.Icc (j + 1) (j + (k + 1)) = Finset.Icc (j + 1) ((j + 1) + k) := by
        congr 1; omega
      rw [hset]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [show j + (k + 1) = (j + 1) + k by omega]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), hrest, ih (j + 1)]
    ring

private lemma abel_sum_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (if i = m then f m else f i - f (i + 1)) * (i : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, f j := by
  let w : ℕ → ℝ := fun i ↦ if i = m then f m else f i - f (i + 1)
  have hL :
      ∑ i ∈ Finset.Icc 1 m, w i * (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, (if j ≤ i then w i else 0) := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hfilt : (Finset.Icc 1 m).filter (fun j ↦ j ≤ i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_comm]
  have hR :
      ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, (if j ≤ i then w i else 0) =
      ∑ j ∈ Finset.Icc 1 m, f j := by
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have h1j : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt : (Finset.Icc 1 m).filter (fun i ↦ j ≤ i) = Finset.Icc j m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt]
    have hm_eq : m = j + (m - j) := by omega
    have heq := sum_Icc_telescope f (m - j) j
    simp only [← hm_eq] at heq
    exact heq
  rw [hL, Finset.sum_comm, hR]

/-- Along a valid return trace from unit-stomach state `sz` (`1 < sz.pos`) to position `0`,
Abel summation over the banana level-set lower bounds yields
`((B : ℝ) / 2) * p_B(sz.pos) ≤ ∑ x k, k * p_B(min x (sz.pos - 1)) + (1 + B / 2)`. -/
lemma round_trip_level_sum {B : ℕ} (hB : 0 < B) {sz s : CamelState}
    (hv_sz : sz.Valid B) (hs_pos : s.pos = 0) (t_zs : CamelTrace B sz s)
    (hsz1 : sz.stomach = 1) (hsz_gt1 : 1 < sz.pos) :
    ((B : ℝ) / 2) * potential B sz.pos ≤
      (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) +
        (1 + (B : ℝ) / 2) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let m : ℕ := ⌈sz.pos - 1⌉₊
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hm_lt : (m : ℝ) < sz.pos := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ sz.pos - 1)
    linarith
  have hm_ge : sz.pos - 1 ≤ (m : ℝ) := Nat.le_ceil (sz.pos - 1)
  let f : ℕ → ℝ := fun i ↦ potential B (sz.pos - (i : ℝ))
  let w : ℕ → ℝ := fun i ↦ if i = m then f m else f i - f (i + 1)
  have hcnt : ∀ i ∈ Finset.Icc 1 m,
      (i : ℝ) ≤ sz.allBananas.sum (fun x k ↦ if sz.pos - (i : ℝ) ≤ x then (k : ℝ) else 0) := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨_, him⟩
    have hilt : (i : ℝ) + max 0 (sz.stomach - 1) < sz.pos := by
      rw [hsz1, sub_self, max_self, add_zero]
      exact lt_of_le_of_lt (Nat.cast_le.mpr him) hm_lt
    have hc := countGe_bound_of_reach_zero hs_pos i t_zs hv_sz (by linarith) hilt
    rw [hsz1, sub_self, max_self, sub_zero] at hc
    have hcR : (i : ℝ) ≤ (countGe (sz.pos - (i : ℝ)) sz.allBananas : ℝ) := Nat.cast_le.mpr hc
    simpa [countGe_def] using hcR
  have hw_nonneg : ∀ i ∈ Finset.Icc 1 m, 0 ≤ w i := by
    intro i _
    simp only [w, f]
    split_ifs with him
    · exact potential_nonneg hB_pos _
    · have hle : sz.pos - ((i + 1 : ℕ) : ℝ) ≤ sz.pos - (i : ℝ) := by push_cast; linarith
      exact sub_nonneg.mpr (potential_mono hB_pos hle)
  have habel_lhs : ∑ i ∈ Finset.Icc 1 m, w i * (i : ℝ) = ∑ i ∈ Finset.Icc 1 m, f i :=
    abel_sum_Icc f m
  have habel_rhs :
      ∑ i ∈ Finset.Icc 1 m, w i *
        (sz.allBananas.sum fun x k ↦ if sz.pos - (i : ℝ) ≤ x then (k : ℝ) else 0) ≤
      sz.allBananas.sum (fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) := by
    simp_rw [Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    have hfactor :
        ∑ i ∈ Finset.Icc 1 m,
          w i * (if sz.pos - (i : ℝ) ≤ x then (sz.allBananas x : ℝ) else 0) =
        (sz.allBananas x : ℝ) *
          ∑ i ∈ Finset.Icc 1 m, (if sz.pos - (i : ℝ) ≤ x then w i else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      split_ifs <;> ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases hx1 : x < sz.pos - (m : ℝ)
    · have hzero : ∑ i ∈ Finset.Icc 1 m, (if sz.pos - (i : ℝ) ≤ x then w i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
        rw [ite_eq_right_iff]
        intro hle; linarith
      rw [hzero]
      exact potential_nonneg hB_pos _
    · push Not at hx1
      let S_j : Finset ℕ := (Finset.Icc (1 : ℕ) m).filter (fun (i : ℕ) ↦ sz.pos - (i : ℝ) ≤ x)
      have hSj_ne : S_j.Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩, hx1⟩⟩
      let j := S_j.min' hSj_ne
      have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S_j hSj_ne)
      rcases Finset.mem_Icc.mp hj_mem.1 with ⟨hj1, hjm⟩
      have hfilt :
          ∑ i ∈ Finset.Icc 1 m, (if sz.pos - (i : ℝ) ≤ x then w i else 0) =
          ∑ i ∈ Finset.Icc j m, w i := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨_, him⟩, hle⟩ ↦ ⟨?_, him⟩, fun ⟨hji, him⟩ ↦ ⟨⟨le_trans hj1 hji, him⟩, ?_⟩⟩
        · exact Finset.min'_le S_j i
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, him⟩, hle⟩)
        · have : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji
          linarith [hj_mem.2]
      have hsum_j : ∑ i ∈ Finset.Icc j m, w i = f j := by
        have hm_eq : m = j + (m - j) := by omega
        have heq := sum_Icc_telescope f (m - j) j
        simp only [← hm_eq] at heq
        exact heq
      rw [hfilt, hsum_j]
      apply potential_mono hB_pos
      apply le_min hj_mem.2
      have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
      linarith
  have hweighted :
      ∑ i ∈ Finset.Icc 1 m, w i * (i : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 m, w i *
        (sz.allBananas.sum fun x k ↦ if sz.pos - (i : ℝ) ≤ x then (k : ℝ) else 0) :=
    Finset.sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hcnt i hi) (hw_nonneg i hi))
  have hlevel_sum :
      ∑ i ∈ Finset.Icc 1 m, f i ≤
      sz.allBananas.sum (fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) := by
    linarith [habel_lhs, habel_rhs, hweighted]
  have hstep : ∀ (d : ℕ), 1 ≤ d →
      ((B : ℝ) / 2) * potential B sz.pos ≤
        (∑ i ∈ Finset.Icc 1 d, f i) + ((B : ℝ) / 2) * potential B (sz.pos - (d : ℝ)) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, f]
      have hadd1 : potential B sz.pos = (1 + 2 / (B : ℝ)) * potential B (sz.pos - 1) := by
        have : sz.pos = (sz.pos - 1) + 1 := by ring
        conv_lhs => rw [this]
        exact potential_add_one hB_pos (sz.pos - 1)
      rw [hadd1]
      field_simp [ne_of_gt hB_pos]
      linarith
    | succ d hd ihd =>
      have hsp : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : d + 1 ∉ Finset.Icc 1 d := by simp
      rw [hsp, Finset.sum_insert hnm]
      have hadd1 : potential B (sz.pos - (d : ℝ)) =
          (1 + 2 / (B : ℝ)) * potential B (sz.pos - ((d + 1 : ℕ) : ℝ)) := by
        have : sz.pos - (d : ℝ) = (sz.pos - ((d + 1 : ℕ) : ℝ)) + 1 := by push_cast; ring
        conv_lhs => rw [this]
        exact potential_add_one hB_pos _
      have hstep1 : ((B : ℝ) / 2) * potential B (sz.pos - (d : ℝ)) =
          f (d + 1) + ((B : ℝ) / 2) * potential B (sz.pos - ((d + 1 : ℕ) : ℝ)) := by
        simp only [f]
        rw [hadd1]; field_simp [ne_of_gt hB_pos]; ring
      linarith
  have hc := hstep m hm_pos
  have hp_m : potential B (sz.pos - (m : ℝ)) ≤ 1 + 2 / (B : ℝ) := by
    have h1 : potential B (sz.pos - (m : ℝ)) ≤ potential B 1 :=
      potential_mono hB_pos (by linarith)
    rw [potential_one (B : ℝ)] at h1
    exact h1
  have hsimp : ((B : ℝ) / 2) * (1 + 2 / (B : ℝ)) = 1 + (B : ℝ) / 2 := by
    field_simp [ne_of_gt hB_pos]; ring
  have hmul := mul_le_mul_of_nonneg_left hp_m (by positivity : 0 ≤ (B : ℝ) / 2)
  linarith [hlevel_sum, hc, hsimp, hmul]

/-! ### Uniform invariants along a trace and `mapDomain` accounting -/

/-- `TraceAll P t` asserts that predicate `P` holds at every intermediate state along `t`
(including both endpoints). -/
inductive TraceAll {B : ℕ} (P : CamelState → Prop) :
    {a b : CamelState} → CamelTrace B a b → Prop where
  | nil (a : CamelState) : P a → TraceAll P (.nil a)
  | cons {a b c : CamelState} (h : CamelStep B a b) {tr : CamelTrace B b c} :
      P a → TraceAll P tr → TraceAll P (.cons h tr)

lemma TraceAll.start {B : ℕ} {P : CamelState → Prop} {a b : CamelState}
    {t : CamelTrace B a b} (ht : TraceAll P t) : P a := by
  cases ht with
  | nil _ ha => exact ha
  | cons _ ha _ => exact ha

lemma TraceAll.mono {B : ℕ} {P Q : CamelState → Prop} (hPQ : ∀ s, P s → Q s)
    {a b : CamelState} {t : CamelTrace B a b} (ht : TraceAll P t) : TraceAll Q t := by
  induction ht with
  | nil s hs => exact .nil s (hPQ s hs)
  | cons h hs _ ih => exact .cons h (hPQ _ hs) ih

lemma TraceAll.append {B : ℕ} {P : CamelState → Prop} {a b c : CamelState}
    {t₁ : CamelTrace B a b} {t₂ : CamelTrace B b c}
    (h₁ : TraceAll P t₁) (h₂ : TraceAll P t₂) : TraceAll P (t₁.append t₂) := by
  induction h₁ with
  | nil _ _ => simpa only [CamelTrace.append_nil] using h₂
  | cons h hs _ ih => simpa only [CamelTrace.append_cons] using .cons h hs (ih h₂)

lemma TraceAll.of_isTracePrefix {B : ℕ} {P : CamelState → Prop} {a b₁ b₂ : CamelState}
    {t₁ : CamelTrace B a b₁} {t₂ : CamelTrace B a b₂}
    (hP : TraceAll P t₂) (hp : IsTracePrefix t₁ t₂) : P b₁ := by
  induction hp with
  | nil _ => exact hP.start
  | cons _ _ ih =>
    cases hP with
    | cons _ _ htr => exact ih htr

lemma CamelTrace.traceAll_of_splits {B : ℕ} {P : CamelState → Prop} {a b : CamelState}
    (t : CamelTrace B a b)
    (h : ∀ (q : CamelState) (ta : CamelTrace B a q) (tb : CamelTrace B q b),
      t.walkDist = ta.walkDist + tb.walkDist → P q) :
    TraceAll P t := by
  induction t with
  | nil s => exact .nil s (h s (.nil s) (.nil s) (by simp [CamelTrace.walkDist_nil]))
  | @cons s₁ s₂ s₃ hs tr ih =>
    refine .cons hs (h s₁ (.nil s₁) (.cons hs tr) (by simp [CamelTrace.walkDist_nil])) ?_
    exact ih (fun q ta tb hwd ↦
      h q (.cons hs ta) tb (by simp only [CamelTrace.walkDist_cons, hwd]; ring))

lemma CamelTrace.traceAll_of_end_walkDist_le {B : ℕ} {L : ℝ} {a b : CamelState}
    (t : CamelTrace B a b) (hwd : t.walkDist ≤ b.pos - L) :
    TraceAll (fun q ↦ L ≤ q.pos) t := by
  apply t.traceAll_of_splits
  intro q ta tb hsplit
  have hdb := tb.end_sub_start_le_walkDist
  have hqb : b.pos - q.pos ≤ tb.walkDist := le_trans (le_abs_self _) hdb
  linarith [ta.walkDist_nonneg]

lemma CamelTrace.traceAll_midpoint_gt {B : ℕ} {L : ℝ} {a b : CamelState}
    (t : CamelTrace B a b) (ha : L ≤ a.pos) (hb : L < b.pos) (hwd : t.walkDist ≤ 1) :
    TraceAll (fun q ↦ L - 1 / 2 < q.pos) t := by
  apply t.traceAll_of_splits
  intro q ta tb hsplit
  have hda := ta.end_sub_start_le_walkDist
  have hdb := tb.end_sub_start_le_walkDist
  have hqa : a.pos - q.pos ≤ ta.walkDist := by
    rw [abs_sub_comm] at hda
    exact le_trans (le_abs_self _) hda
  have hqb : b.pos - q.pos ≤ tb.walkDist := le_trans (le_abs_self _) hdb
  linarith

/-- If every state along `tr` has position `≥ L`, then there is a sub-multiset `e0 ≤ a.allBananas`
accounting for the `tr.eatenCount` eaten bananas, with prefix visit witnesses for each position
in `e0.support` and conservation of `(allBananas + e0).mapDomain (min · L)`. -/
lemma CamelTrace.allBananas_mapDomain_of_traceAll {B : ℕ} (L : ℝ) {a b : CamelState}
    (tr : CamelTrace B a b) (hall : TraceAll (fun q ↦ L ≤ q.pos) tr) :
    ∃ (e0 : ℝ →₀ ℕ), e0 ≤ a.allBananas ∧ e0.sum (fun _ m ↦ m) = tr.eatenCount ∧
      (∀ q ∈ e0.support, ∃ (sm : CamelState) (t₁ : CamelTrace B a sm),
        sm.pos = q ∧ IsTracePrefix t₁ tr) ∧
      (b.allBananas + e0).mapDomain (fun v ↦ min v L) =
        a.allBananas.mapDomain (fun v ↦ min v L) := by
  induction tr with
  | nil s =>
    exact ⟨0, bot_le, by simp [CamelTrace.eatenCount_nil], fun _ h ↦ by simp at h, by simp⟩
  | @cons a' b' c' hs tr' ihr =>
    cases hall with
    | cons _ ha htr' =>
      have hb'_ge : L ≤ b'.pos := htr'.start
      rcases ihr htr' with ⟨e0', he0'_le, hsum', hsup', hmap'⟩
      cases hs with
      | drop j hj =>
        have hall_b :
            CamelState.allBananas
              { a' with back := a'.back - j, stocks := a'.stocks + Finsupp.single a'.pos j } =
            a'.allBananas := by
          ext y
          simp only [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply]
          by_cases hy : y = a'.pos
          · subst hy; simp; omega
          · simp [hy]
        refine ⟨e0', hall_b ▸ he0'_le, by simpa using hsum', fun q hq ↦ ?_, hall_b ▸ hmap'⟩
        rcases hsup' q hq with ⟨sm, t₁, hsm, hpfx⟩
        exact ⟨sm, .cons (.drop a' j hj) t₁, hsm, .cons _ hpfx⟩
      | pickUp j hj hs' =>
        have hall_b :
            CamelState.allBananas
              { a' with back := a'.back + j, stocks := a'.stocks - Finsupp.single a'.pos j } =
            a'.allBananas := by
          ext y
          simp only [CamelState.allBananas_def, Finsupp.coe_add, Finsupp.coe_tsub,
            Pi.add_apply, Pi.sub_apply]
          by_cases hy : y = a'.pos
          · subst hy; simp; omega
          · simp [hy]
        refine ⟨e0', hall_b ▸ he0'_le, by simpa using hsum', fun q hq ↦ ?_, hall_b ▸ hmap'⟩
        rcases hsup' q hq with ⟨sm, t₁, hsm, hpfx⟩
        exact ⟨sm, .cons (.pickUp a' j hj hs') t₁, hsm, .cons _ hpfx⟩
      | eatFromBack hst hb_pos =>
        have hall_b :
            CamelState.allBananas
              { a' with back := a'.back - 1, stomach := a'.stomach + 1 } +
              Finsupp.single a'.pos 1 = a'.allBananas := by
          ext y
          simp only [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply]
          by_cases hy : y = a'.pos
          · subst hy; simp; omega
          · simp [hy]
        refine ⟨Finsupp.single a'.pos 1 + e0', ?_, ?_, ?_, ?_⟩
        · intro y
          have hy := he0'_le y
          simp only [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply] at hy ⊢
          by_cases hya : y = a'.pos
          · subst hya; simp at hy ⊢; omega
          · simp [hya] at hy ⊢; omega
        · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, hsum', CamelTrace.eatenCount_cons,
            CamelStep.eaten_eatFromBack]
        · intro q hq
          rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
          · exact ⟨a', .nil a',
              (Finset.mem_singleton.mp (Finsupp.support_single_subset hq1)).symm, .nil _⟩
          · rcases hsup' q hq2 with ⟨sm, t₁, hsm, hpfx⟩
            exact ⟨sm, .cons (.eatFromBack a' hst hb_pos) t₁, hsm, .cons _ hpfx⟩
        · rw [show c'.allBananas + (Finsupp.single a'.pos 1 + e0') =
              (c'.allBananas + e0') + Finsupp.single a'.pos 1 by ac_rfl,
            Finsupp.mapDomain_add, hmap', ← Finsupp.mapDomain_add, hall_b]
      | eatFromStock hst hs_pos' =>
        have hall_b :
            CamelState.allBananas
              { a' with stocks := a'.stocks - Finsupp.single a'.pos 1,
                        stomach := a'.stomach + 1 } +
              Finsupp.single a'.pos 1 = a'.allBananas := by
          ext y
          simp only [CamelState.allBananas_def, Finsupp.coe_add, Finsupp.coe_tsub,
            Pi.add_apply, Pi.sub_apply]
          by_cases hy : y = a'.pos
          · subst hy; simp; omega
          · simp [hy]
        refine ⟨Finsupp.single a'.pos 1 + e0', ?_, ?_, ?_, ?_⟩
        · intro y
          have hy := he0'_le y
          simp only [CamelState.allBananas_def, Finsupp.coe_add, Finsupp.coe_tsub,
            Pi.add_apply, Pi.sub_apply] at hy ⊢
          by_cases hya : y = a'.pos
          · subst hya; simp at hy ⊢; omega
          · simp [hya] at hy ⊢; omega
        · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, hsum', CamelTrace.eatenCount_cons,
            CamelStep.eaten_eatFromStock]
        · intro q hq
          rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
          · exact ⟨a', .nil a',
              (Finset.mem_singleton.mp (Finsupp.support_single_subset hq1)).symm, .nil _⟩
          · rcases hsup' q hq2 with ⟨sm, t₁, hsm, hpfx⟩
            exact ⟨sm, .cons (.eatFromStock a' hst hs_pos') t₁, hsm, .cons _ hpfx⟩
        · rw [show c'.allBananas + (Finsupp.single a'.pos 1 + e0') =
              (c'.allBananas + e0') + Finsupp.single a'.pos 1 by ac_rfl,
            Finsupp.mapDomain_add, hmap', ← Finsupp.mapDomain_add, hall_b]
      | walk x' hx' hd =>
        by_cases hxeq : x' = a'.pos
        · have hall_b :
              CamelState.allBananas
                { a' with pos := x', stomach := a'.stomach - |x' - a'.pos| } =
              a'.allBananas := by simp [CamelState.allBananas_def, hxeq]
          refine ⟨e0', hall_b ▸ he0'_le, by simpa using hsum', fun q hq ↦ ?_, hall_b ▸ hmap'⟩
          rcases hsup' q hq with ⟨sm, t₁, hsm, hpfx⟩
          exact ⟨sm, .cons (.walk a' x' hx' hd) t₁, hsm, .cons _ hpfx⟩
        · let m : ℕ := e0' x' - a'.stocks x'
          have hm_le_e : m ≤ e0' x' := Nat.sub_le _ _
          have he0'_x' : e0' x' ≤ a'.back + a'.stocks x' := by
            simpa [CamelState.allBananas_def] using he0'_le x'
          have hm_le_back : m ≤ a'.back := by omega
          let e0 : ℝ →₀ ℕ := (e0' - Finsupp.single x' m) + Finsupp.single a'.pos m
          refine ⟨e0, ?_, ?_, ?_, ?_⟩
          · intro y
            have hy_le := he0'_le y
            simp only [e0, CamelState.allBananas_def, Finsupp.coe_add, Finsupp.coe_tsub,
              Pi.add_apply, Pi.sub_apply] at hy_le ⊢
            by_cases hy1 : y = a'.pos
            · subst hy1; simp [Ne.symm hxeq] at hy_le ⊢; omega
            · by_cases hy2 : y = x'
              · subst hy2; simp [hy1] at hy_le ⊢; omega
              · simp [hy1, hy2] at hy_le ⊢; omega
          · have hsplit : e0' = (e0' - Finsupp.single x' m) + Finsupp.single x' m := by
              ext y; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
              by_cases hy : y = x'
              · subst hy; simp [Nat.sub_add_cancel hm_le_e]
              · simp [hy]
            have hs1 := congrArg (Finsupp.sum · (fun _ j ↦ j)) hsplit
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl, hsum'] at hs1
            simp only [e0, CamelTrace.eatenCount_cons, CamelStep.eaten_walk]
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl]
            omega
          · intro q hq
            rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
            · rcases hsup' q (Finsupp.support_tsub hq1) with ⟨sm, t₁, hsm, hpfx⟩
              exact ⟨sm, .cons (.walk a' x' hx' hd) t₁, hsm, .cons _ hpfx⟩
            · exact ⟨a', .nil a',
                (Finset.mem_singleton.mp (Finsupp.support_single_subset hq2)).symm, .nil _⟩
          · have hmin_eq : min x' L = min a'.pos L := by
              rw [min_eq_right hb'_ge, min_eq_right ha]
            have hsplit : e0' = (e0' - Finsupp.single x' m) + Finsupp.single x' m := by
              ext y; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
              by_cases hy : y = x'
              · subst hy; simp [Nat.sub_add_cancel hm_le_e]
              · simp [hy]
            have he0_eq :
                c'.allBananas + e0 = (c'.allBananas + (e0' - Finsupp.single x' m)) +
                  Finsupp.single a'.pos m := by
              simp only [e0]; ac_rfl
            have he0'_eq :
                c'.allBananas + e0' = (c'.allBananas + (e0' - Finsupp.single x' m)) +
                  Finsupp.single x' m := by
              conv_lhs => rw [hsplit]
              ac_rfl
            have hmap_next :
                (CamelState.allBananas
                  { a' with pos := x', stomach := a'.stomach - |x' - a'.pos| }).mapDomain
                  (fun v ↦ min v L) =
                a'.allBananas.mapDomain (fun v ↦ min v L) := by
              simp only [CamelState.allBananas_def, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
                hmin_eq]
            have hback :
                Finsupp.mapDomain (fun v ↦ min v L) (c'.allBananas + (e0' - Finsupp.single x' m)) +
                  Finsupp.single (min x' L) m =
                Finsupp.mapDomain (fun v ↦ min v L) (c'.allBananas + e0') := by
              rw [he0'_eq]; simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
            rw [he0_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← hmin_eq, hback, hmap',
              hmap_next]

end Papers.arxiv_2404_02828
