module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v6), https://arxiv.org/abs/2401.06662v6,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.PopStack
public import Papers.arxiv_2401_06662.GeneralizedPopStackEnum
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Ring

/-!
# Bounded-Depth Stacks and Pop Stacks on Words and Inversion Sequences

Formalizes the bounded-depth stack and pop-stack machines, pattern-avoidance characterizations,
closed-form enumerations in Section 3.1, and `(1, 1)`-machine reductions in Section 3.2 of
Mansour, Skogman, and Smith, *Sorting inversion sequences* (`arXiv:2401.06662v6`), under standard
Lean axioms:
1. Depth-`k` stacks and depth-`k` pop stacks where the capacity bound `k` restricts the number of
   *distinct* values `s.toFinset.card ≤ k` simultaneously held in the container.
2. Pattern-avoidance characterizations of depth-`k` stack-sortable words (`120` and
   `k(k-1)⋯10`) and depth-`k` pop-stack-sortable words and inversion sequences (`120, 201, 1010`,
   and `k(k-1)⋯10`).
3. Martinez–Savage Catalan enumeration `C_n = \binom{2n}{n}/(n + 1)` of inversion sequences
   avoiding `10` (equivalently sortable by a pop stack of depth `1`), proved via the bijection with
   `213`-avoiding permutations.
4. Enumeration `\binom{n + k - 1}{k - 1}` of `[k]`-ary words of length `n` sortable by a stack of
   depth `1`, and Burstein's closed-form enumeration of `[k]`-ary words of length `n` sortable by a
   stack of depth `2` (avoiding `120` and `210`).
5. Exact equivalence between `(1, 1)`-stacks / `(1, 1)`-pop stacks of depth `d` and the
   depth-`d` stacks / depth-`d` pop stacks of Section 3.1.

The layered weakly decreasing decomposition `WD_k` / `LDI_k` from the middle of Section 3.1 is
formalized in `BoundedDepthLayers.lean`.

## Main declarations

- **Decreasing patterns and bounded-depth machines**: `decPat`, `DepthStackStep`,
  `IsDepthStackSortableWord`, `DepthPopStackStep`, `IsDepthPopStackSortableWord`.
- **Pattern characterizations**: `isDepthStackSortableWord_iff_avoids`,
  `canonicalInvSeq_isDepthStackSortableWord_iff`,
  `filter_isDepthStackSortableWord_canonicalInvSeqs`, `isDepthPopStackSortableWord_iff_avoids`,
  `invSeq_isDepthPopStackSortableWord_iff`, `filter_isDepthPopStackSortableWord_inversionSeqs`,
  `canonicalInvSeq_isDepthPopStackSortableWord_iff`,
  `filter_isDepthPopStackSortableWord_canonicalInvSeqs`.
- **Catalan enumeration at depth `1`**: `perm_avoidsPattern_perm213_iff_wordAvoids_10`,
  `card_invSeqsAvoiding_10_eq_catalan`, `card_canonicalInvSeqsAvoiding_10_eq_catalan`,
  `card_depthOnePopStackInvSeqs_eq_catalan`, `card_depthOnePopStackInvSeqs_eq_choose_div`,
  `card_depthOnePopStackCanonicalInvSeqs_eq_catalan`,
  `card_depthOnePopStackCanonicalInvSeqs_eq_choose_div`.
- **Bounded-depth stack words over `[k]`**: `depthStackWords`,
  `depthStackWords_eq_exactOccSetWords`, `card_exactOccSetWords_depthStack_Icc_eq`,
  `card_depthOneStackWords`, `card_depthTwoStackWords`, `card_depthTwoStackWords_icc`.
- **`(1, 1)`-machine reductions to bounded-depth machines**:
  `isGenStackSortableWord_one_iff_isDepthStackSortableWord`,
  `isGenPopStackSortableWord_one_iff_isDepthPopStackSortableWord`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6), Sections 3.1
and 3.2:
- Depth definition (lines 451–452): `DepthStackStep`, `DepthPopStackStep`.
- Depth-`k` pop-stack characterization and inversion-sequence Corollary 3.11 (lines 456–465):
  `isDepthPopStackSortableWord_iff_avoids`, `invSeq_isDepthPopStackSortableWord_iff`,
  `filter_isDepthPopStackSortableWord_inversionSeqs`,
  `canonicalInvSeq_isDepthPopStackSortableWord_iff`,
  `filter_isDepthPopStackSortableWord_canonicalInvSeqs`.
- Martinez–Savage Catalan Theorem 3.12 (lines 469–470):
  `perm_avoidsPattern_perm213_iff_wordAvoids_10`, `card_invSeqsAvoiding_10_eq_catalan`,
  `card_canonicalInvSeqsAvoiding_10_eq_catalan`, `card_depthOnePopStackInvSeqs_eq_catalan`,
  `card_depthOnePopStackInvSeqs_eq_choose_div`,
  `card_depthOnePopStackCanonicalInvSeqs_eq_catalan`,
  `card_depthOnePopStackCanonicalInvSeqs_eq_choose_div`.
- Depth-`k` stack characterization and `[k]`-ary enumerations (lines 517–531):
  `isDepthStackSortableWord_iff_avoids`, `canonicalInvSeq_isDepthStackSortableWord_iff`,
  `filter_isDepthStackSortableWord_canonicalInvSeqs`, `depthStackWords_eq_exactOccSetWords`,
  `card_exactOccSetWords_depthStack_Icc_eq`, `card_depthOneStackWords`,
  `card_depthTwoStackWords`, `card_depthTwoStackWords_icc`.
- `(1, 1)`-stack and `(1, 1)`-pop-stack reductions to depth-`d` machines (line 539):
  `isGenStackSortableWord_one_iff_isDepthStackSortableWord`,
  `isGenPopStackSortableWord_one_iff_isDepthPopStackSortableWord`.

See `BoundedDepthLayers.lean`, `BoundedDepthRecursion.lean`, and `Papers/arxiv_2401_06662/README.md`
for the `LDI_k` statements in `InvSeqFinal.tex:488–511`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Decreasing pattern `k(k-1)⋯10` and bounded-depth stack / pop-stack machines -/

/-- The strictly decreasing pattern word `[k, k - 1, ..., 1, 0]` of length `k + 1`. -/
def decPat (k : ℕ) : List ℕ :=
  (List.range (k + 1)).reverse

theorem decPat_def (k : ℕ) : decPat k = (List.range (k + 1)).reverse := rfl

@[simp, grind =] theorem length_decPat (k : ℕ) : (decPat k).length = k + 1 := by
  simp [decPat]

@[simp] theorem decPat_zero : decPat 0 = [0] := rfl
@[simp] theorem decPat_one : decPat 1 = [1, 0] := rfl
@[simp] theorem decPat_two : decPat 2 = [2, 1, 0] := rfl

/-- Nondeterministic transition `(input, stack, output) → (input', stack', output')` of a stack of
depth `k`, allowing a push only when the resulting stack holds at most `k` distinct values. -/
inductive DepthStackStep {α : Type*} [DecidableEq α] (k : ℕ) :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (inp s out : List α) (hcap : (x :: s).toFinset.card ≤ k) :
    DepthStackStep k (x :: inp, s, out) (inp, x :: s, out)
  | pop (top : α) (inp s out : List α) :
    DepthStackStep k (inp, top :: s, out) (inp, s, out ++ [top])

/-- A word `w` is sortable by a stack of depth `k` when some sequence of `DepthStackStep k`
transitions maps `(w, [], [])` to `([], [], out)` for a weakly increasing output word `out`. -/
def IsDepthStackSortableWord {α : Type*} [LinearOrder α] (k : ℕ) (w : List α) : Prop :=
  ∃ out : List α, Relation.ReflTransGen (DepthStackStep k) (w, [], []) ([], [], out) ∧
    IsSortedWord out

theorem isDepthStackSortableWord_def {α : Type*} [LinearOrder α] (k : ℕ) (w : List α) :
    IsDepthStackSortableWord k w ↔
      ∃ out : List α, Relation.ReflTransGen (DepthStackStep k) (w, [], []) ([], [], out) ∧
        IsSortedWord out := Iff.rfl

@[simp] theorem isDepthStackSortableWord_nil {α : Type*} [LinearOrder α] (k : ℕ) :
    IsDepthStackSortableWord k ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

/-- Nondeterministic transition `(input, stack, output) → (input', stack', output')` of a pop stack
of depth `k`, allowing a push only when the resulting stack holds at most `k` distinct values, and
requiring pops to empty the entire stack onto the output. -/
inductive DepthPopStackStep {α : Type*} [DecidableEq α] (k : ℕ) :
    List α × List α × List α → List α × List α × List α → Prop
  | push (x : α) (inp s out : List α) (hcap : (x :: s).toFinset.card ≤ k) :
    DepthPopStackStep k (x :: inp, s, out) (inp, x :: s, out)
  | popAll (top : α) (inp s out : List α) :
    DepthPopStackStep k (inp, top :: s, out) (inp, [], out ++ top :: s)

/-- A word `w` is sortable by a pop stack of depth `k` when some sequence of `DepthPopStackStep k`
transitions maps `(w, [], [])` to `([], [], out)` for a weakly increasing output word `out`. -/
def IsDepthPopStackSortableWord {α : Type*} [LinearOrder α] (k : ℕ) (w : List α) : Prop :=
  ∃ out : List α, Relation.ReflTransGen (DepthPopStackStep k) (w, [], []) ([], [], out) ∧
    IsSortedWord out

theorem isDepthPopStackSortableWord_def {α : Type*} [LinearOrder α] (k : ℕ) (w : List α) :
    IsDepthPopStackSortableWord k w ↔
      ∃ out : List α, Relation.ReflTransGen (DepthPopStackStep k) (w, [], []) ([], [], out) ∧
        IsSortedWord out := Iff.rfl

@[simp] theorem isDepthPopStackSortableWord_nil {α : Type*} [LinearOrder α] (k : ℕ) :
    IsDepthPopStackSortableWord k ([] : List α) :=
  ⟨[], .refl, isSortedWord_nil⟩

/-! ### 2. Pattern characterizations for depth-`k` stacks and depth-`k` pop stacks -/

/-- Forgetting the depth constraint embeds `IsDepthStackSortableWord k` into
`IsStackSortableWord`. -/
theorem IsDepthStackSortableWord.to_stack {α : Type*} [LinearOrder α] {k : ℕ} {w : List α}
    (hw : IsDepthStackSortableWord k w) : IsStackSortableWord w := by
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen (DepthStackStep k) c₁ c₂ →
      Relation.ReflTransGen StackStep c₁ c₂ := by
    intro c₁ c₂ hr; induction hr with
    | refl => exact .refl
    | tail _ hst ih =>
      cases hst with
      | push x inp s o _ => exact ih.tail (.push x inp s o)
      | pop top inp s o => exact ih.tail (.pop top inp s o)
  rcases hw with ⟨out, hr, hsort⟩
  exact ⟨out, hsim hr, hsort⟩

/-- Depth-`k` stack-sortability is hereditary on sublists. -/
theorem IsDepthStackSortableWord.sublist {α : Type*} [LinearOrder α] {k : ℕ} {u w : List α}
    (hsub : u <+ w) (hw : IsDepthStackSortableWord k w) : IsDepthStackSortableWord k u := by
  rcases hw with ⟨out, hsteps, hsort⟩
  have hstep : ∀ {c₁ c₂ : List α × List α × List α}, DepthStackStep k c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen (DepthStackStep k) (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hst i₀ s₀ o₀ hi hs ho
    cases hst with
    | push x inp s o hcap =>
      cases hi with
      | cons _ hi' => exact ⟨i₀, s₀, o₀, .refl, hi', hs.cons x, ho⟩
      | cons_cons _ hi' =>
        have hsub_fs : (x :: s₀).toFinset ⊆ (x :: s).toFinset := fun z hz ↦
          List.mem_toFinset.mpr ((hs.cons_cons x).subset (List.mem_toFinset.mp hz))
        exact ⟨_, x :: s₀, o₀,
          .single (.push x _ s₀ o₀ ((Finset.card_le_card hsub_fs).trans hcap)),
          hi', hs.cons_cons x, ho⟩
    | pop top inp s o =>
      cases hs with
      | cons _ hs' =>
        exact ⟨i₀, s₀, o₀, .refl, hi, hs', ho.trans (List.sublist_append_left o [top])⟩
      | cons_cons _ hs' =>
        exact ⟨i₀, _, o₀ ++ [top], .single (.pop top i₀ _ o₀), hi, hs', ho.append (.refl [top])⟩
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen (DepthStackStep k) c₁ c₂ →
      ∀ {i₀ s₀ o₀ : List α}, i₀ <+ c₁.1 → s₀ <+ c₁.2.1 → o₀ <+ c₁.2.2 →
      ∃ i₁ s₁ o₁, Relation.ReflTransGen (DepthStackStep k) (i₀, s₀, o₀) (i₁, s₁, o₁) ∧
        i₁ <+ c₂.1 ∧ s₁ <+ c₂.2.1 ∧ o₁ <+ c₂.2.2 := by
    intro c₁ c₂ hr; induction hr with
    | refl => exact fun hi hs ho ↦ ⟨_, _, _, .refl, hi, hs, ho⟩
    | tail _ hst ih =>
      intro i₀ s₀ o₀ hi hs ho
      obtain ⟨i₁, s₁, o₁, hr₁, hi₁, hs₁, ho₁⟩ := ih hi hs ho
      obtain ⟨i₂, s₂, o₂, hr₂, hi₂, hs₂, ho₂⟩ := hstep hst hi₁ hs₁ ho₁
      exact ⟨i₂, s₂, o₂, hr₁.trans hr₂, hi₂, hs₂, ho₂⟩
  obtain ⟨i', s', out', hr, hi', hs', ho'⟩ := hsim hsteps hsub (.refl []) (.refl [])
  cases List.eq_nil_of_sublist_nil hi'; cases List.eq_nil_of_sublist_nil hs'
  exact ⟨out', hr, hsort.sublist ho'⟩

private lemma depthStack_reach_tail {α : Type*} [LinearOrder α] {k : ℕ}
    {c : List α × List α × List α} {finalOut : List α}
    (hr : Relation.ReflTransGen (DepthStackStep k) c ([], [], finalOut)) :
    ∃ tail : List α, finalOut = c.2.2 ++ tail ∧ tail.Perm (c.2.1 ++ c.1) := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, .refl []⟩
  | head hst _ ih =>
    obtain ⟨tail, hcat, hperm⟩ := ih
    cases hst with
    | push x inp s out _ =>
      have hm : (x :: s) ++ inp ~ s ++ x :: inp := by
        simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := s)).append_right inp
      exact ⟨tail, hcat, hperm.trans hm⟩
    | pop top inp s out =>
      exact ⟨top :: tail, by simpa [List.append_assoc] using hcat, hperm.cons top⟩

private lemma not_isDepthStackSortableWord_strictAnti {α : Type*} [LinearOrder α] {k : ℕ}
    {u : List α} (hlen : u.length = k + 1) (hpw : u.Pairwise (· > ·)) :
    ¬ IsDepthStackSortableWord k u := by
  rcases u.eq_nil_or_concat with rfl | ⟨init, m, hcat⟩
  · simp at hlen
  · rw [List.concat_eq_append] at hcat; subst hcat
    have hnodup : (init ++ [m]).Nodup := hpw.imp ne_of_gt
    have hm_lt : ∀ x ∈ init, m < x := fun x hx ↦
      (List.pairwise_append.mp hpw).2.2 x hx m (by simp)
    rintro ⟨finalOut, hr₀, hsort⟩
    have hpush_all : ∀ (rem s : List α),
        (∀ x ∈ s ++ rem, m < x) → (s ++ rem).Perm init →
        Relation.ReflTransGen (DepthStackStep k) (rem ++ [m], s, []) ([], [], finalOut) →
        False := by
      intro rem
      induction rem with
      | nil =>
        intro s hgt hperm hr
        rw [List.nil_append] at hr; rw [List.append_nil] at hgt hperm
        rcases hr.cases_head with h0 | ⟨_, hst, hr'⟩
        · simp at h0
        · cases hst with
          | pop top _ s' _ =>
            obtain ⟨tail, hcat, hpm⟩ := depthStack_reach_tail hr'
            rw [List.nil_append] at hcat
            have hsub : top :: tail <+ finalOut := by simp [hcat]
            have hle : top ≤ m := (List.pairwise_cons.mp (hsort.sublist hsub)).1 m
              (hpm.mem_iff.mpr (by simp))
            exact not_lt_of_ge hle (hgt top List.mem_cons_self)
          | push _ _ _ _ hcap =>
            have hperm_all : (m :: s).Perm (init ++ [m]) :=
              (hperm.cons m).trans (List.perm_append_singleton m init).symm
            have hfs : (m :: s).toFinset = (init ++ [m]).toFinset := by
              ext z; simp only [List.mem_toFinset, hperm_all.mem_iff]
            have hcard : (init ++ [m]).toFinset.card = k + 1 := by
              rw [List.toFinset_card_of_nodup hnodup, hlen]
            rw [hfs, hcard] at hcap; omega
      | cons x rem' ih =>
        intro s hgt hperm hr
        rw [List.cons_append] at hr
        rcases hr.cases_head with h0 | ⟨_, hst, hr'⟩
        · simp at h0
        · cases hst with
          | pop top _ s' _ =>
            obtain ⟨tail, hcat, hpm⟩ := depthStack_reach_tail hr'
            rw [List.nil_append] at hcat
            have hsub : top :: tail <+ finalOut := by simp [hcat]
            have hle : top ≤ m := (List.pairwise_cons.mp (hsort.sublist hsub)).1 m
              (hpm.mem_iff.mpr (by simp))
            exact not_lt_of_ge hle (hgt top (List.mem_append_left _ List.mem_cons_self))
          | push _ _ _ _ _ =>
            have hperm' : ((x :: s) ++ rem').Perm init := by
              have hsw : (x :: s) ++ rem' ~ s ++ x :: rem' := by
                simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := s)).append_right rem'
              exact hsw.trans hperm
            exact ih (x :: s) (fun z hz ↦ hgt z (by
              have hsw : (x :: s) ++ rem' ~ s ++ x :: rem' := by
                simpa using (List.perm_append_comm (l₁ := [x]) (l₂ := s)).append_right rem'
              exact hsw.mem_iff.mp hz)) hperm' hr'
    exact hpush_all init [] (by simpa using hm_lt) (.refl init) hr₀

private lemma card_toFinset_le_of_pairwise_le_reverse_sublist {α : Type*} [LinearOrder α]
    {k : ℕ} {w t : List α} (hav : WordAvoids w (decPat k))
    (hpw : t.Pairwise (· ≤ ·)) (hsub : t.reverse <+ w) :
    t.toFinset.card ≤ k := by
  by_contra hgt
  have hge : k + 1 ≤ t.dedup.length := by
    have htf : t.toFinset = t.dedup.toFinset := by ext z; simp
    have hc : t.toFinset.card = t.dedup.length := by
      rw [htf, List.toFinset_card_of_nodup (List.nodup_dedup t)]
    omega
  let d := (t.dedup.reverse).take (k + 1)
  have hd_len : d.length = k + 1 := List.length_take_of_le (by simp [hge])
  have hd_sub_w : d <+ w :=
    (List.take_sublist (k + 1) _).trans
      ((List.reverse_sublist.mpr (List.dedup_sublist t)).trans hsub)
  have ht_lt : t.dedup.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun _ _ hne hle ↦ lt_of_le_of_ne hle hne)
      (List.nodup_dedup t) (hpw.sublist (List.dedup_sublist t))
  have hd_gt : d.Pairwise (· > ·) :=
    (List.pairwise_reverse.mpr ht_lt).sublist (List.take_sublist (k + 1) _)
  apply hav
  rw [wordContains_iff_sublist_or_indices]
  refine ⟨d, hd_sub_w, hd_len.trans (length_decPat k).symm, fun i j ↦ ?_⟩
  have hi : i.1 < k + 1 := by simpa using i.isLt
  have hj : j.1 < k + 1 := by simpa using j.isLt
  have hd_anti : StrictAnti (fun r : Fin (k + 1) ↦ d[r.1]'(by rw [hd_len]; exact r.isLt)) :=
    fun r s hrs ↦ (List.pairwise_iff_getElem.mp hd_gt) r.1 s.1
      (by rw [hd_len]; exact r.isLt) (by rw [hd_len]; exact s.isLt) hrs
  change d[(⟨i.1, hi⟩ : Fin (k + 1)).1] < d[(⟨j.1, hj⟩ : Fin (k + 1)).1] ↔ _
  rw [hd_anti.lt_iff_gt]
  simp only [decPat, List.getElem_reverse, List.length_range, List.getElem_range, Fin.lt_def]
  omega

/-- A word `w` is sortable by a stack of depth `k` if and only if `w` avoids `120` and
`k(k-1)⋯10`. -/
theorem isDepthStackSortableWord_iff_avoids {α : Type*} [LinearOrder α] {k : ℕ} {w : List α} :
    IsDepthStackSortableWord k w ↔ WordAvoids w ([1, 2, 0] : List ℕ) ∧ WordAvoids w (decPat k) := by
  constructor
  · intro hw
    refine ⟨isStackSortableWord_iff_avoids_120.mp hw.to_stack, fun hc ↦ ?_⟩
    rw [wordContains_iff_sublist_or_indices] at hc
    rcases hc with ⟨u, hu_sub, hlen, hord⟩
    have hu_len : u.length = k + 1 := hlen.trans (length_decPat k)
    have hu_pw : u.Pairwise (· > ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hlen_p : (decPat k).length = k + 1 := length_decPat k
      have hi' : i < (decPat k).length := by omega
      have hj' : j < (decPat k).length := by omega
      exact (hord ⟨j, hj'⟩ ⟨i, hi'⟩).mpr (by
        simp only [decPat, List.getElem_reverse, List.length_range, List.getElem_range]; omega)
    exact not_isDepthStackSortableWord_strictAnti hu_len hu_pw (hw.sublist hu_sub)
  · rintro ⟨h120, hdec⟩
    have hpush : ∀ (x : α) (pref inp s out : List α),
        pref ++ x :: inp = w → s.Pairwise (· ≤ ·) → s.reverse <+ pref →
        Relation.ReflTransGen (DepthStackStep k) (x :: inp, s, out)
          (inp, (stackPushGreedy x s out).1, (stackPushGreedy x s out).2) ∧
        (stackPushGreedy x s out).1.Pairwise (· ≤ ·) ∧
        (stackPushGreedy x s out).1.reverse <+ pref ++ [x] := by
      intro x pref inp s
      induction s with
      | nil =>
        intro out hw _ _
        have hsub : [x].reverse <+ w := by
          rw [← hw]
          exact (List.sublist_append_right pref [x]).trans
            (List.Sublist.append_left (.cons_cons x (List.nil_sublist inp)) pref)
        have hcap := card_toFinset_le_of_pairwise_le_reverse_sublist hdec
          (List.pairwise_singleton _ x) hsub
        exact ⟨.single (.push x inp [] out hcap), List.pairwise_singleton _ x, by simp⟩
      | cons top rest ih =>
        intro out hw hpw hs_sub
        rw [stackPushGreedy_cons]; split_ifs with hxt
        · have hpw' : (x :: top :: rest).Pairwise (· ≤ ·) :=
            List.pairwise_cons.mpr ⟨fun z hz ↦ by
              rcases List.mem_cons.mp hz with rfl | hzr
              · exact hxt
              · exact hxt.trans ((List.pairwise_cons.mp hpw).1 z hzr), hpw⟩
          have hsub_pref : (x :: top :: rest).reverse <+ pref ++ [x] := by
            simpa [List.reverse_cons] using hs_sub.append (List.Sublist.refl [x])
          have hsub_w : (x :: top :: rest).reverse <+ w := by
            rw [← hw]
            exact hsub_pref.trans (List.Sublist.append_left (.cons_cons x (List.nil_sublist inp)) _)
          have hcap := card_toFinset_le_of_pairwise_le_reverse_sublist hdec hpw' hsub_w
          exact ⟨.single (.push x inp (top :: rest) out hcap), hpw', hsub_pref⟩
        · have hs_sub' : rest.reverse <+ pref := by
            rw [List.reverse_cons] at hs_sub
            exact (List.sublist_append_left rest.reverse [top]).trans hs_sub
          obtain ⟨hr, hpw', hsub'⟩ := ih (out ++ [top]) hw (List.pairwise_cons.mp hpw).2 hs_sub'
          exact ⟨.head (.pop top (x :: inp) rest out) hr, hpw', hsub'⟩
    have hflush : ∀ s out : List α,
        Relation.ReflTransGen (DepthStackStep k) ([], s, out) ([], [], out ++ s) := by
      intro s; induction s with
      | nil => intro out; rw [List.append_nil]
      | cons top rest ih =>
        intro out
        simpa only [List.append_assoc, List.singleton_append] using
          Relation.ReflTransGen.head (DepthStackStep.pop top [] rest out) (ih (out ++ [top]))
    have hrun : ∀ (inp pref s out : List α),
        pref ++ inp = w → s.Pairwise (· ≤ ·) → s.reverse <+ pref →
        Relation.ReflTransGen (DepthStackStep k) (inp, s, out)
          ([], [], (stackSortState inp s out).2 ++ (stackSortState inp s out).1) := by
      intro inp; induction inp with
      | nil => intro _ s out _ _ _; exact hflush s out
      | cons x inp ih =>
        intro pref s out hw hpw hs_sub
        obtain ⟨hr1, hpw1, hsub1⟩ := hpush x pref inp s out hw hpw hs_sub
        exact hr1.trans (ih (pref ++ [x]) _ _ (by simpa [List.append_assoc] using hw) hpw1 hsub1)
    exact ⟨stackSortAlg w, hrun w [] [] [] (by simp) .nil (.refl []),
      isSortedWord_stackSortAlg_iff_avoids_120.mpr h120⟩

instance instDecidablePredIsDepthStackSortableWord {α : Type*} [LinearOrder α] (k : ℕ) :
    DecidablePred (@IsDepthStackSortableWord α _ k) :=
  fun w ↦ decidable_of_iff (WordAvoids w ([1, 2, 0] : List ℕ) ∧ WordAvoids w (decPat k))
    isDepthStackSortableWord_iff_avoids.symm

/-- A canonical inversion sequence `ρ` is sortable by a stack of depth `d` if and only if
it belongs to `canonicalInvSeqsAvoiding n {[1, 2, 0], decPat d}`. -/
theorem canonicalInvSeq_isDepthStackSortableWord_iff (d : ℕ) {n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    IsDepthStackSortableWord d (inversionSeqToList ρ) ↔
      ρ ∈ canonicalInvSeqsAvoiding n {[1, 2, 0], decPat d} := by
  simp [isDepthStackSortableWord_iff_avoids]

/-- The canonical inversion sequences of length `n` sortable by a stack of depth `d` are
precisely `canonicalInvSeqsAvoiding n {[1, 2, 0], decPat d}`. -/
theorem filter_isDepthStackSortableWord_canonicalInvSeqs (d n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsDepthStackSortableWord d (inversionSeqToList ρ)) =
      canonicalInvSeqsAvoiding n {[1, 2, 0], decPat d} := by
  ext ρ
  simp [canonicalInvSeq_isDepthStackSortableWord_iff]

/-- Every word sortable by a pop stack of depth `k` is sortable by a stack of depth `k`. -/
theorem IsDepthPopStackSortableWord.to_depthStack {α : Type*} [LinearOrder α] {k : ℕ} {w : List α}
    (hw : IsDepthPopStackSortableWord k w) : IsDepthStackSortableWord k w := by
  have hflush : ∀ (inp t out : List α),
      Relation.ReflTransGen (DepthStackStep k) (inp, t, out) (inp, [], out ++ t) := by
    intro inp t; induction t with
    | nil => intro out; rw [List.append_nil]
    | cons top rest ih =>
      intro out
      simpa only [List.append_assoc, List.singleton_append] using
        Relation.ReflTransGen.head (DepthStackStep.pop top inp rest out) (ih (out ++ [top]))
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen (DepthPopStackStep k) c₁ c₂ →
      Relation.ReflTransGen (DepthStackStep k) c₁ c₂ := by
    intro c₁ c₂ hr; induction hr with
    | refl => exact .refl
    | tail _ hst ih =>
      cases hst with
      | push x inp s o hcap => exact ih.tail (.push x inp s o hcap)
      | popAll top inp s o => exact ih.trans (hflush inp (top :: s) o)
  rcases hw with ⟨out, hr, hsort⟩
  exact ⟨out, hsim hr, hsort⟩

/-- Forgetting the depth constraint embeds `IsDepthPopStackSortableWord k` into
`IsPopStackSortableWord`. -/
theorem IsDepthPopStackSortableWord.to_popStack {α : Type*} [LinearOrder α] {k : ℕ} {w : List α}
    (hw : IsDepthPopStackSortableWord k w) : IsPopStackSortableWord w := by
  have hsim : ∀ {c₁ c₂ : List α × List α × List α},
      Relation.ReflTransGen (DepthPopStackStep k) c₁ c₂ →
      Relation.ReflTransGen PopStackStep c₁ c₂ := by
    intro c₁ c₂ hr; induction hr with
    | refl => exact .refl
    | tail _ hst ih =>
      cases hst with
      | push x inp s o _ => exact ih.tail (.push x inp s o)
      | popAll top inp s o => exact ih.tail (.popAll top inp s o)
  rcases hw with ⟨out, hr, hsort⟩
  exact ⟨out, hsim hr, hsort⟩

/-- A word `w` is sortable by a pop stack of depth `k` if and only if `w` avoids `120`, `201`,
`1010`, and `k(k-1)⋯10`. -/
theorem isDepthPopStackSortableWord_iff_avoids {α : Type*} [LinearOrder α] {k : ℕ} {w : List α} :
    IsDepthPopStackSortableWord k w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧ WordAvoids w ([2, 0, 1] : List ℕ) ∧
        WordAvoids w ([1, 0, 1, 0] : List ℕ) ∧ WordAvoids w (decPat k) := by
  constructor
  · intro hw
    obtain ⟨h120, h201, h1010⟩ := isPopStackSortableWord_iff_avoids.mp hw.to_popStack
    exact ⟨h120, h201, h1010, (isDepthStackSortableWord_iff_avoids.mp hw.to_depthStack).2⟩
  · rintro ⟨h120, h201, h1010, hdec⟩
    have hps : IsPopStackSortableWord w :=
      isPopStackSortableWord_iff_avoids.mpr ⟨h120, h201, h1010⟩
    have hsort : IsSortedWord (popStackSortAlg w) :=
      isSortedWord_popStackSortAlg_iff_isLayeredWord.mpr
        (isLayeredWord_iff_avoids.mpr ⟨h120, h201, h1010⟩)
    have hflush : ∀ s out : List α,
        Relation.ReflTransGen (DepthPopStackStep k) ([], s, out) ([], [], out ++ s) :=
      fun s out ↦ by
        cases s with
        | nil => rw [List.append_nil]
        | cons top rest => exact .single (.popAll top [] rest out)
    have hsingle_cap : ∀ (x : α) (pref inp : List α), pref ++ x :: inp = w →
        ([x] : List α).toFinset.card ≤ k := fun x pref inp hw ↦ by
      have hsub : ([x] : List α).reverse <+ w := by
        rw [← hw]
        exact (List.sublist_append_right pref [x]).trans
          (List.Sublist.append_left (.cons_cons x (List.nil_sublist inp)) pref)
      exact card_toFinset_le_of_pairwise_le_reverse_sublist hdec (List.pairwise_singleton _ x) hsub
    have hrun : ∀ (inp pref s out : List α),
        pref ++ inp = w → s.Pairwise (· ≤ ·) → s.reverse <+ pref →
        Relation.ReflTransGen (DepthPopStackStep k) (inp, s, out)
          ([], [], (popStackSortState inp s out).2 ++ (popStackSortState inp s out).1) := by
      intro inp; induction inp with
      | nil => intro _ s out _ _ _; exact hflush s out
      | cons x inp ih =>
        intro pref s out hw hpw hs_sub
        cases s with
        | nil =>
          exact .head (.push x inp [] out (hsingle_cap x pref inp hw))
            (ih (pref ++ [x]) [x] out (by simpa [List.append_assoc] using hw)
              (List.pairwise_singleton _ x) (by simp))
        | cons top rest =>
          rw [popStackSortState_cons_cons]; split_ifs with hxt
          · have hpw' : (x :: top :: rest).Pairwise (· ≤ ·) :=
              List.pairwise_cons.mpr ⟨fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact hxt
                · exact hxt.trans ((List.pairwise_cons.mp hpw).1 z hzr), hpw⟩
            have hsub_pref : (x :: top :: rest).reverse <+ pref ++ [x] := by
              simpa [List.reverse_cons] using hs_sub.append (List.Sublist.refl [x])
            have hsub_w : (x :: top :: rest).reverse <+ w := by
              rw [← hw]
              exact hsub_pref.trans
                (List.Sublist.append_left (.cons_cons x (List.nil_sublist inp)) _)
            have hcap := card_toFinset_le_of_pairwise_le_reverse_sublist hdec hpw' hsub_w
            exact .head (.push x inp (top :: rest) out hcap)
              (ih (pref ++ [x]) (x :: top :: rest) out
                (by simpa [List.append_assoc] using hw) hpw' hsub_pref)
          · exact .head (.popAll top (x :: inp) rest out)
              (.head (.push x inp [] (out ++ top :: rest) (hsingle_cap x pref inp hw))
                (ih (pref ++ [x]) [x] (out ++ top :: rest)
                  (by simpa [List.append_assoc] using hw)
                  (List.pairwise_singleton _ x) (by simp)))
    exact ⟨popStackSortAlg w, hrun w [] [] [] (by simp) .nil (.refl []), hsort⟩

/-- Depth-`k` pop-stack sortability is hereditary on sublists. -/
theorem IsDepthPopStackSortableWord.sublist {α : Type*} [LinearOrder α] {k : ℕ} {u w : List α}
    (hsub : u <+ w) (hw : IsDepthPopStackSortableWord k w) : IsDepthPopStackSortableWord k u := by
  rw [isDepthPopStackSortableWord_iff_avoids] at hw ⊢
  exact ⟨hw.1.sublist hsub, hw.2.1.sublist hsub, hw.2.2.1.sublist hsub, hw.2.2.2.sublist hsub⟩

instance instDecidablePredIsDepthPopStackSortableWord {α : Type*} [LinearOrder α] (k : ℕ) :
    DecidablePred (@IsDepthPopStackSortableWord α _ k) :=
  fun w ↦ decidable_of_iff
    (WordAvoids w ([1, 2, 0] : List ℕ) ∧ WordAvoids w ([2, 0, 1] : List ℕ) ∧
      WordAvoids w ([1, 0, 1, 0] : List ℕ) ∧ WordAvoids w (decPat k))
    isDepthPopStackSortableWord_iff_avoids.symm

/-- An inversion sequence `e` is sortable by a pop stack of depth `k` if and only if `e` belongs
to `𝐈(120, 201, 1010, k(k-1)⋯10)`. -/
theorem invSeq_isDepthPopStackSortableWord_iff {k : ℕ} {e : List ℕ} (he : IsInversionSeq e) :
    IsDepthPopStackSortableWord k e ↔
      e ∈ invSeqClass {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0], decPat k} := by
  rw [isDepthPopStackSortableWord_iff_avoids, mem_invSeqClass]
  simp [he]

/-- The inversion sequences of length `n` sortable by a pop stack of depth `k` are precisely
`𝐈_n(120, 201, 1010, k(k-1)⋯10)`. -/
theorem filter_isDepthPopStackSortableWord_inversionSeqs (n k : ℕ) :
    (inversionSeqs n).filter (IsDepthPopStackSortableWord k) =
      invSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0], decPat k} := by
  ext e
  simp [isDepthPopStackSortableWord_iff_avoids, and_assoc]

/-- A canonical inversion sequence `ρ` is sortable by a pop stack of depth `k` if and only if
it belongs to `canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0], decPat k}`. -/
theorem canonicalInvSeq_isDepthPopStackSortableWord_iff {k n : ℕ}
    (ρ : Combinatorics.InversionSequence n) :
    IsDepthPopStackSortableWord k (inversionSeqToList ρ) ↔
      ρ ∈ canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0], decPat k} := by
  simp [isDepthPopStackSortableWord_iff_avoids]

/-- The canonical inversion sequences of length `n` sortable by a pop stack of depth `k` are
precisely `canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0], decPat k}`. -/
theorem filter_isDepthPopStackSortableWord_canonicalInvSeqs (n k : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsDepthPopStackSortableWord k (inversionSeqToList ρ)) =
      canonicalInvSeqsAvoiding n {[1, 2, 0], [2, 0, 1], [1, 0, 1, 0], decPat k} := by
  ext ρ
  simp [canonicalInvSeq_isDepthPopStackSortableWord_iff]

/-! ### 3. Martinez–Savage Catalan enumeration at depth `1` -/

/-- A word `w` is sortable by a pop stack of depth `1` if and only if `w` avoids `10`
(i.e. `w` is weakly increasing). -/
theorem isDepthPopStackSortableWord_one_iff_avoids_10 {α : Type*} [LinearOrder α] {w : List α} :
    IsDepthPopStackSortableWord 1 w ↔ WordAvoids w ([1, 0] : List ℕ) := by
  rw [isDepthPopStackSortableWord_iff_avoids, decPat_one]
  refine ⟨fun h ↦ h.2.2.2, fun h10 ↦ ?_⟩
  have hpw := wordAvoids_10_iff_pairwise_le.mp h10
  have hle : ∀ {i j : ℕ} (hij : i < j) (hj : j < w.length), w[i]'(hij.trans hj) ≤ w[j]'hj :=
    fun hij hj ↦ (List.pairwise_iff_getElem.mp hpw) _ _ (hij.trans hj) hj hij
  refine ⟨wordAvoids_120_iff.mpr fun i j r hij hjr hr ⟨hri, _⟩ ↦
      not_lt_of_ge (hle (hij.trans hjr) hr) hri,
    wordAvoids_201_iff.mpr fun i j r hij hjr hr ⟨_, hri⟩ ↦
      not_lt_of_ge (hle (hij.trans hjr) hr) hri,
    wordAvoids_1010_iff.mpr fun i j r l hij hjr hrl hl ⟨hji, _, _⟩ ↦
      not_lt_of_ge (hle hij (hjr.trans (hrl.trans hl))) hji,
    h10⟩

/-- A permutation `π : Equiv.Perm (Fin n)` avoids `213` if and only if its Lehmer-variant inversion
sequence `permToInversionSeq π` avoids `10`. -/
theorem perm_avoidsPattern_perm213_iff_wordAvoids_10 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.AvoidsPattern PatternPerm.perm213 ↔ WordAvoids (permToInversionSeq π) ([1, 0] : List ℕ) := by
  rw [perm_avoidsPattern_perm213_iff_wordAvoids_102, wordAvoids_def, wordContains_102_iff,
    wordAvoids_10_iff_pairwise_le, List.pairwise_iff_getElem]
  constructor
  · intro hav j k hj hk hjk
    rw [length_permToInversionSeq] at hj hk
    rw [getElem_permToInversionSeq, getElem_permToInversionSeq]
    let j' : Fin n := ⟨j, hj⟩
    let k' : Fin n := ⟨k, hk⟩
    have hjk' : j' < k' := Fin.lt_def.mpr hjk
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hij, hπji⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij.trans hjk', ?_⟩
    by_contra hnot
    have hik : π i < π k' := lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦
      (hij.trans hjk').ne (π.injective heq)
    apply hav ⟨i.1, j, k, hij, hjk, by simpa using hk, ?_, ?_⟩
    · simpa [j'] using hπji
    · simpa [k'] using hik
  · intro hmono ⟨i, j, k, hij, hjk, hk, hji, hik⟩
    rw [List.length_ofFn] at hk
    simp only [List.getElem_ofFn] at hji hik
    have hmono' : ∀ (a b : Fin n), a < b → permInversionEntry π a ≤ permInversionEntry π b :=
      fun a b hab ↦ by
        simpa using hmono a.1 b.1 (by simp [a.isLt]) (by simp [b.isLt]) hab
    have hind : ∀ (d : ℕ) (a b c : Fin n),
        c.1 - b.1 = d → a < b → b < c → π b < π a → π a < π c → False := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        intro a b c hd hab hbc hba hac
        by_cases hadj : b.1 + 1 = c.1
        · let Sb := Finset.univ.filter fun r : Fin n ↦ r < b ∧ π b < π r
          let Sc := Finset.univ.filter fun r : Fin n ↦ r < c ∧ π c < π r
          have hsub : Sc ⊆ Sb := fun r hr ↦ by
            obtain ⟨hrc, hπcr⟩ := (Finset.mem_filter.mp hr).2
            have hrb_le : r.1 ≤ b.1 := by have : r.1 < c.1 := hrc; omega
            have hrb_ne : r ≠ b := fun heq ↦ by
              rw [heq] at hπcr; exact not_lt_of_gt (hba.trans hac) hπcr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              lt_of_le_of_ne (Fin.le_def.mpr hrb_le) hrb_ne, (hba.trans hac).trans hπcr⟩
          have ha_b : a ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, hba⟩
          have ha_c : a ∉ Sc := fun hc_mem ↦
            not_lt_of_gt hac (Finset.mem_filter.mp hc_mem).2.2
          have hlt_card : Sc.card < Sb.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub, fun heq ↦ ha_c (heq ▸ ha_b)⟩)
          exact not_le_of_gt hlt_card (hmono' b c hbc)
        · have hlt_bc : b.1 + 1 < c.1 := by have : b.1 < c.1 := hbc; omega
          let m : Fin n := ⟨b.1 + 1, lt_trans hlt_bc c.isLt⟩
          have hbm : b < m := Fin.lt_def.mpr (Nat.lt_succ_self b.1)
          have hmc : m < c := Fin.lt_def.mpr hlt_bc
          rcases lt_or_ge (π m) (π a) with hma | ham
          · exact ih (c.1 - m.1) (by omega) a m c rfl (hab.trans hbm) hmc hma hac
          · have ham' : π a < π m := lt_of_le_of_ne ham fun heq ↦
              (hab.trans hbm).ne (π.injective heq)
            exact ih (m.1 - b.1) (by simp [m]; omega) a b m rfl hab hbm hba ham'
    exact hind (k - j) ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ rfl
      (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjk) hji hik

/-- Martinez–Savage Theorem: the number of inversion sequences of length `n` avoiding `10` equals
the `n`-th Catalan number `catalan n`. -/
theorem card_invSeqsAvoiding_10_eq_catalan (n : ℕ) :
    (invSeqsAvoiding n {[1, 0]}).card = catalan n := by
  rw [← Equiv.Perm.card_avoidsFinset_perm213 n]
  refine (Finset.card_nbij' permToInversionSeq
    (fun e ↦ if h : e ∈ inversionSeqs n then (permEquivInversionSeq n).symm ⟨e, h⟩ else 1)
    (fun π hπ ↦ ?_) (fun e he ↦ ?_) (fun π _ ↦ ?_) (fun e he ↦ ?_)).symm
  · obtain ⟨hl, his⟩ := mem_inversionSeqs.mp (permToInversionSeq_mem_inversionSeqs π)
    exact mem_invSeqsAvoiding.mpr ⟨hl, his, fun p hp ↦ by
      rw [Finset.mem_singleton.mp hp]
      exact (perm_avoidsPattern_perm213_iff_wordAvoids_10 π).mp (Equiv.Perm.mem_avoidsFinset.mp hπ)⟩
  · obtain ⟨hl, his, hav⟩ := mem_invSeqsAvoiding.mp he
    have hmem : e ∈ inversionSeqs n := mem_inversionSeqs.mpr ⟨hl, his⟩
    dsimp only; split_ifs
    rw [Finset.mem_coe, Equiv.Perm.mem_avoidsFinset, perm_avoidsPattern_perm213_iff_wordAvoids_10]
    have hval : permToInversionSeq ((permEquivInversionSeq n).symm ⟨e, hmem⟩) = e :=
      congrArg Subtype.val ((permEquivInversionSeq n).apply_symm_apply ⟨e, hmem⟩)
    rw [hval]
    exact hav [1, 0] (Finset.mem_singleton_self _)
  · have hmem := permToInversionSeq_mem_inversionSeqs π
    dsimp only; split_ifs
    exact (permEquivInversionSeq n).symm_apply_apply π
  · obtain ⟨hl, his, _⟩ := mem_invSeqsAvoiding.mp he
    have hmem : e ∈ inversionSeqs n := mem_inversionSeqs.mpr ⟨hl, his⟩
    dsimp only; split_ifs
    exact congrArg Subtype.val ((permEquivInversionSeq n).apply_symm_apply ⟨e, hmem⟩)

/-- Martinez–Savage Theorem on canonical inversion sequences: the number of canonical inversion
sequences of length `n` avoiding `10` equals the `n`-th Catalan number `catalan n`. -/
theorem card_canonicalInvSeqsAvoiding_10_eq_catalan (n : ℕ) :
    (canonicalInvSeqsAvoiding n {[1, 0]}).card = catalan n := by
  rw [card_canonicalInvSeqsAvoiding, card_invSeqsAvoiding_10_eq_catalan]

/-- The number of inversion sequences of length `n` sortable by a pop stack of depth `1` equals
the `n`-th Catalan number `catalan n`. -/
theorem card_depthOnePopStackInvSeqs_eq_catalan (n : ℕ) :
    ((inversionSeqs n).filter (IsDepthPopStackSortableWord 1)).card = catalan n := by
  have heq : (inversionSeqs n).filter (IsDepthPopStackSortableWord 1) =
      invSeqsAvoiding n {[1, 0]} := by
    ext e
    simp [isDepthPopStackSortableWord_one_iff_avoids_10, and_assoc]
  rw [heq, card_invSeqsAvoiding_10_eq_catalan]

/-- Explicit binomial Catalan formula `\binom{2n}{n}/(n + 1)` for inversion sequences of length `n`
sortable by a pop stack of depth `1`. -/
theorem card_depthOnePopStackInvSeqs_eq_choose_div (n : ℕ) :
    ((inversionSeqs n).filter (IsDepthPopStackSortableWord 1)).card =
      (2 * n).choose n / (n + 1) := by
  rw [card_depthOnePopStackInvSeqs_eq_catalan, catalan_eq_centralBinom_div]; rfl

/-- The number of canonical inversion sequences of length `n` sortable by a pop stack of depth `1`
equals the `n`-th Catalan number `catalan n`. -/
theorem card_depthOnePopStackCanonicalInvSeqs_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsDepthPopStackSortableWord 1 (inversionSeqToList ρ)).card = catalan n := by
  have heq : (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsDepthPopStackSortableWord 1 (inversionSeqToList ρ)) =
      canonicalInvSeqsAvoiding n {[1, 0]} := by
    ext ρ
    simp [isDepthPopStackSortableWord_one_iff_avoids_10]
  rw [heq, card_canonicalInvSeqsAvoiding_10_eq_catalan]

/-- Explicit binomial Catalan formula `\binom{2n}{n}/(n + 1)` for canonical inversion sequences of
length `n` sortable by a pop stack of depth `1`. -/
theorem card_depthOnePopStackCanonicalInvSeqs_eq_choose_div (n : ℕ) :
    (Finset.univ.filter fun ρ : Combinatorics.InversionSequence n ↦
      IsDepthPopStackSortableWord 1 (inversionSeqToList ρ)).card =
      (2 * n).choose n / (n + 1) := by
  rw [card_depthOnePopStackCanonicalInvSeqs_eq_catalan, catalan_eq_centralBinom_div]; rfl

/-! ### 4. Bounded-depth stack words over `[k]` (depth `1` and Burstein's depth-`2` theorem) -/

/-- Words of length `n` over `{0, ..., k - 1}` sortable by a stack of depth `d`. -/
def depthStackWords (d n k : ℕ) : Finset (List ℕ) :=
  (List.wordsOn (Finset.range k) n).filter (IsDepthStackSortableWord d)

theorem depthStackWords_def (d n k : ℕ) :
    depthStackWords d n k =
      (List.wordsOn (Finset.range k) n).filter (IsDepthStackSortableWord d) := rfl

@[simp, grind =] theorem mem_depthStackWords {d n k : ℕ} {w : List ℕ} :
    w ∈ depthStackWords d n k ↔
      w.length = n ∧ (∀ x ∈ w, x < k) ∧ IsDepthStackSortableWord d w := by
  simp only [depthStackWords, Finset.mem_filter, List.mem_wordsOn, Finset.mem_range, and_assoc]

/-- Canonical pattern-avoidance expression for `depthStackWords d n k` as zero-occurrence words
over `Finset.range k` avoiding `{120, d(d-1)⋯10}`. -/
theorem depthStackWords_eq_exactOccSetWords (d n k : ℕ) :
    depthStackWords d n k =
      List.exactOccSetWords ({[1, 2, 0], decPat d} : Finset (List ℕ)) 0
        (Finset.range k) n := by
  ext w
  simp only [depthStackWords_def, Finset.mem_filter, List.mem_exactOccSetWords,
    List.patternSetOccCount_eq_zero_iff, ← forall_wordAvoids_iff_avoidsWordPatternSet,
    isDepthStackSortableWord_iff_avoids, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]

/-- Over the 1-based alphabet `{1, ..., k}` (`Finset.Icc 1 k`), the number of length-`n` words
avoiding `{120, d(d-1)⋯10}` equals `(depthStackWords d n k).card`. -/
theorem card_exactOccSetWords_depthStack_Icc_eq (d n k : ℕ) :
    (List.exactOccSetWords ({[1, 2, 0], decPat d} : Finset (List ℕ)) 0
        (Finset.Icc 1 k) n).card =
      (depthStackWords d n k).card := by
  rw [depthStackWords_eq_exactOccSetWords]
  refine List.card_exactOccSetWords_eq_of_card_eq _ 0 ?_ n
  rw [Nat.card_Icc, Finset.card_range]
  omega

/-- A word `w` is sortable by a stack of depth `1` if and only if `w` avoids `10`. -/
theorem isDepthStackSortableWord_one_iff_avoids_10 {α : Type*} [LinearOrder α] {w : List α} :
    IsDepthStackSortableWord 1 w ↔ WordAvoids w ([1, 0] : List ℕ) := by
  rw [isDepthStackSortableWord_iff_avoids, decPat_one]
  refine ⟨fun h ↦ h.2, fun h10 ↦ ⟨?_, h10⟩⟩
  have hpw := wordAvoids_10_iff_pairwise_le.mp h10
  exact wordAvoids_120_iff.mpr fun i j r hij hjr hr ⟨hri, _⟩ ↦
    not_lt_of_ge ((List.pairwise_iff_getElem.mp hpw) _ _ (hij.trans (hjr.trans hr)) hr
      (hij.trans hjr)) hri

/-- The number of words of length `n` over an alphabet `[k]` (`1 ≤ k`) sortable by a stack of
depth `1` (avoiding `10`) equals `\binom{n + k - 1}{k - 1}`. -/
theorem card_depthOneStackWords (n k : ℕ) (hk : 1 ≤ k) :
    (depthStackWords 1 n k).card = (n + k - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing n with
  | zero =>
    have heq : depthStackWords 1 n 1 = {List.replicate n 0} := by
      ext w
      simp only [mem_depthStackWords, isDepthStackSortableWord_one_iff_avoids_10,
        wordAvoids_10_iff_pairwise_le, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hlt, _⟩
        exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
          have := hlt w[i] (List.getElem_mem hi); simp; omega
      · rintro rfl
        exact ⟨by simp, fun x hx ↦ by simp [List.eq_of_mem_replicate hx],
          List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp⟩
    rw [heq, Finset.card_singleton]; simp
  | succ m ih =>
    induction n with
    | zero =>
      have heq : depthStackWords 1 0 (m + 2) = {[]} := by
        ext w
        simp only [mem_depthStackWords, List.length_eq_zero_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h], h ▸ isDepthStackSortableWord_nil 1⟩⟩
      rw [heq, Finset.card_singleton]; simp
    | succ n ihn =>
      let S := depthStackWords 1 (n + 1) (m + 2)
      let S₀ := S.filter (fun w ↦ w.head? = some 0)
      let S₁ := S.filter (fun w ↦ w.head? ≠ some 0)
      have hcard_split : S.card = S₀.card + S₁.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hS₀ : S₀.card = (depthStackWords 1 n (m + 2)).card := by
        refine Finset.card_nbij' (fun w ↦ w.tail) (fun u ↦ 0 :: u)
          (fun w hw ↦ ?_) (fun u hu ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
        · obtain ⟨hmem, hhd⟩ := Finset.mem_filter.mp hw
          obtain ⟨hlen, hlt, hsort⟩ := mem_depthStackWords.mp hmem
          rcases w with _ | ⟨x, u⟩
          · simp at hlen
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            exact mem_depthStackWords.mpr ⟨by simpa using hlen,
              fun z hz ↦ hlt z (List.mem_cons_of_mem 0 hz),
              hsort.sublist (List.sublist_cons_self 0 u)⟩
        · obtain ⟨hlen, hlt, hsort⟩ := mem_depthStackWords.mp hu
          have hpw := wordAvoids_10_iff_pairwise_le.mp
            (isDepthStackSortableWord_one_iff_avoids_10.mp hsort)
          refine Finset.mem_filter.mpr ⟨mem_depthStackWords.mpr ⟨by simp [hlen],
            fun z hz ↦ by
              rcases List.mem_cons.mp hz with rfl | hzu
              · omega
              · exact hlt z hzu,
            isDepthStackSortableWord_one_iff_avoids_10.mpr
              (wordAvoids_10_iff_pairwise_le.mpr
                (List.pairwise_cons.mpr ⟨fun _ _ ↦ Nat.zero_le _, hpw⟩))⟩, rfl⟩
        · obtain ⟨hmem, hhd⟩ := Finset.mem_filter.mp hw
          obtain ⟨hlen, _, _⟩ := mem_depthStackWords.mp hmem
          rcases w with _ | ⟨x, u⟩
          · simp at hlen
          · simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
      have hS₁ : S₁.card = (depthStackWords 1 (n + 1) (m + 1)).card := by
        refine Finset.card_nbij' (fun w ↦ w.map (· - 1)) (fun u ↦ u.map (· + 1))
          (fun w hw ↦ ?_) (fun u hu ↦ ?_) (fun w hw ↦ ?_) (fun u _ ↦ ?_)
        · obtain ⟨hmem, hhd⟩ := Finset.mem_filter.mp hw
          obtain ⟨hlen, hlt, hsort⟩ := mem_depthStackWords.mp hmem
          have hpw := wordAvoids_10_iff_pairwise_le.mp
            (isDepthStackSortableWord_one_iff_avoids_10.mp hsort)
          have hpos : ∀ z ∈ w, 1 ≤ z := by
            rcases w with _ | ⟨x, t⟩
            · simp at hlen
            · simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhd
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hzt
              · omega
              · have := (List.pairwise_cons.mp hpw).1 z hzt; omega
          refine mem_depthStackWords.mpr ⟨by simp [hlen], fun y hy ↦ ?_,
            isDepthStackSortableWord_one_iff_avoids_10.mpr ?_⟩
          · rcases List.mem_map.mp hy with ⟨z, hzw, rfl⟩
            have := hlt z hzw; have := hpos z hzw; omega
          · exact (wordAvoids_map_iff_of_strictMonoOn (fun a ha b hb hab ↦ by
              have := hpos a ha; have := hpos b hb; omega) [1, 0]).mpr
              (isDepthStackSortableWord_one_iff_avoids_10.mp hsort)
        · obtain ⟨hlen, hlt, hsort⟩ := mem_depthStackWords.mp hu
          refine Finset.mem_filter.mpr ⟨mem_depthStackWords.mpr ⟨by simp [hlen],
            fun y hy ↦ by
              rcases List.mem_map.mp hy with ⟨z, hzu, rfl⟩
              have := hlt z hzu; omega,
            isDepthStackSortableWord_one_iff_avoids_10.mpr
              ((wordAvoids_map_iff (fun _ _ hab ↦ Nat.add_lt_add_right hab 1) u [1, 0]).mpr
                (isDepthStackSortableWord_one_iff_avoids_10.mp hsort))⟩, ?_⟩
          rcases u with _ | ⟨x, t⟩
          · simp at hlen
          · simp
        · obtain ⟨hmem, hhd⟩ := Finset.mem_filter.mp hw
          obtain ⟨hlen, _, hsort⟩ := mem_depthStackWords.mp hmem
          have hpw := wordAvoids_10_iff_pairwise_le.mp
            (isDepthStackSortableWord_one_iff_avoids_10.mp hsort)
          have hpos : ∀ z ∈ w, 1 ≤ z := by
            rcases w with _ | ⟨x, t⟩
            · simp at hlen
            · simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhd
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hzt
              · omega
              · have := (List.pairwise_cons.mp hpw).1 z hzt; omega
          dsimp only
          exact List.ext_getElem (by simp) fun i hi _ ↦ by
            have hi' : i < w.length := by simpa using hi
            have := hpos w[i] (List.getElem_mem hi')
            simp only [List.getElem_map]; omega
        · dsimp only
          exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      change S.card = _
      rw [hcard_split, hS₀, hS₁, ihn, ih (n + 1)]
      rw [show n + (m + 2) - 1 = n + m + 1 by omega,
        show m + 2 - 1 = m + 1 by omega,
        show n + 1 + (m + 1) - 1 = n + m + 1 by omega,
        show m + 1 - 1 = m by omega,
        show n + 1 + (m + 2) - 1 = n + m + 2 by omega,
        Nat.add_comm ((n + m + 1).choose (m + 1)), ← Nat.choose_succ_succ]

/-- A word `w` is sortable by a stack of depth `2` if and only if `w` avoids `120` and `210`. -/
theorem isDepthStackSortableWord_two_iff_avoids_120_210 {α : Type*} [LinearOrder α] {w : List α} :
    IsDepthStackSortableWord 2 w ↔
      WordAvoids w ([1, 2, 0] : List ℕ) ∧ WordAvoids w ([2, 1, 0] : List ℕ) := by
  rw [isDepthStackSortableWord_iff_avoids, decPat_two]

private lemma avoids_120_210_append_singleton_iff {u : List ℕ} {a : ℕ} :
    IsDepthStackSortableWord 2 (u ++ [a]) ↔
      IsDepthStackSortableWord 2 u ∧ ∀ x ∈ u, ∀ y ∈ u, a < x → a < y → x = y := by
  rw [isDepthStackSortableWord_two_iff_avoids_120_210,
    isDepthStackSortableWord_two_iff_avoids_120_210]
  constructor
  · rintro ⟨h120, h210⟩
    refine ⟨⟨h120.of_append_left, h210.of_append_left⟩, fun x hx y hy hax hay ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    by_contra hne
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_or_gt_of_ne hne with hxy | hyx
      · apply wordAvoids_120_iff.mp h120 i j u.length hij hj (by simp)
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using ⟨hax, hxy⟩
      · apply wordAvoids_210_iff.mp h210 i j u.length hij hj (by simp)
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using ⟨hay, hyx⟩
    · exact hne rfl
    · rcases lt_or_gt_of_ne hne with hxy | hyx
      · apply wordAvoids_210_iff.mp h210 j i u.length hji hi (by simp)
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using ⟨hax, hxy⟩
      · apply wordAvoids_120_iff.mp h120 j i u.length hji hi (by simp)
        simpa [List.getElem_append_left hi, List.getElem_append_left hj] using ⟨hay, hyx⟩
  · rintro ⟨⟨h120, h210⟩, huniq⟩
    refine ⟨wordAvoids_120_iff.mpr fun i j r hij hjr hr ⟨hri, hij_v⟩ ↦ ?_,
      wordAvoids_210_iff.mpr fun i j r hij hjr hr ⟨hrj, hji_v⟩ ↦ ?_⟩
    · simp only [List.length_append, List.length_singleton] at hr
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hru | rfl
      · rw [List.getElem_append_left (hij.trans (hjr.trans hru)),
          List.getElem_append_left hru] at hri
        rw [List.getElem_append_left (hij.trans (hjr.trans hru)),
          List.getElem_append_left (hjr.trans hru)] at hij_v
        exact wordAvoids_120_iff.mp h120 i j r hij hjr hru ⟨hri, hij_v⟩
      · have hi : i < u.length := hij.trans hjr
        simp only [List.getElem_append_left hi, List.getElem_append_left hjr,
          List.getElem_append_right (le_refl u.length), Nat.sub_self,
          List.getElem_singleton] at hri hij_v
        exact (ne_of_lt hij_v)
          (huniq u[i] (List.getElem_mem hi) u[j] (List.getElem_mem hjr) hri (hri.trans hij_v))
    · simp only [List.length_append, List.length_singleton] at hr
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hru | rfl
      · rw [List.getElem_append_left (hjr.trans hru),
          List.getElem_append_left hru] at hrj
        rw [List.getElem_append_left (hij.trans (hjr.trans hru)),
          List.getElem_append_left (hjr.trans hru)] at hji_v
        exact wordAvoids_210_iff.mp h210 i j r hij hjr hru ⟨hrj, hji_v⟩
      · have hi : i < u.length := hij.trans hjr
        simp only [List.getElem_append_left hi, List.getElem_append_left hjr,
          List.getElem_append_right (le_refl u.length), Nat.sub_self,
          List.getElem_singleton] at hrj hji_v
        exact (ne_of_gt hji_v)
          (huniq u[i] (List.getElem_mem hi) u[j] (List.getElem_mem hjr) (hrj.trans hji_v) hrj)

private lemma card_depthTwoStackWords_one_right (n : ℕ) :
    (depthStackWords 2 n 1).card = 1 := by
  have heq : depthStackWords 2 n 1 = {List.replicate n 0} := by
    ext w
    simp only [mem_depthStackWords, isDepthStackSortableWord_two_iff_avoids_120_210,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hlt, _⟩
      exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
        have := hlt w[i] (List.getElem_mem hi); simp; omega
    · rintro rfl
      exact ⟨by simp, fun x hx ↦ by simp [List.eq_of_mem_replicate hx],
        wordAvoids_120_iff.mpr (by simp), wordAvoids_210_iff.mpr (by simp)⟩
  rw [heq, Finset.card_singleton]

private lemma card_depthTwoStackWords_two_right (n : ℕ) :
    (depthStackWords 2 n 2).card = 2 ^ n := by
  have heq : depthStackWords 2 n 2 = List.wordsOn (Finset.range 2) n := by
    ext w
    simp only [mem_depthStackWords, List.mem_wordsOn, Finset.mem_range,
      isDepthStackSortableWord_two_iff_avoids_120_210]
    refine ⟨fun ⟨hl, hb, _⟩ ↦ ⟨hl, hb⟩, fun ⟨hl, hb⟩ ↦ ⟨hl, hb, ?_, ?_⟩⟩
    · refine wordAvoids_120_iff.mpr fun i j r hij hjr hr ⟨hri, hij_v⟩ ↦ ?_
      have := hb w[i] (List.getElem_mem (hij.trans (hjr.trans hr)))
      have := hb w[j] (List.getElem_mem (hjr.trans hr))
      have := hb w[r] (List.getElem_mem hr)
      omega
    · refine wordAvoids_210_iff.mpr fun i j r hij hjr hr ⟨hrj, hji_v⟩ ↦ ?_
      have := hb w[i] (List.getElem_mem (hij.trans (hjr.trans hr)))
      have := hb w[j] (List.getElem_mem (hjr.trans hr))
      have := hb w[r] (List.getElem_mem hr)
      omega
  rw [heq, List.card_wordsOn, Finset.card_range]

private lemma card_depthTwoStackWords_one_left (k : ℕ) :
    (depthStackWords 2 1 k).card = k := by
  refine (Finset.card_nbij' (fun w ↦ w.headD 0) (fun a ↦ [a])
    (fun w hw ↦ ?_) (fun a ha ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)).trans (Finset.card_range k)
  · obtain ⟨hlen, hlt, _⟩ := mem_depthStackWords.mp hw
    rcases w with _ | ⟨x, _ | _⟩
    · simp at hlen
    · simp only [Finset.coe_range, List.headD_eq_head?_getD, List.head?_cons, Option.getD_some,
        Set.mem_Iio]
      exact hlt x List.mem_cons_self
    · simp at hlen
  · dsimp only
    exact mem_depthStackWords.mpr ⟨rfl, fun x hx ↦ by
      rw [List.mem_singleton.mp hx]; exact Finset.mem_range.mp ha,
      isDepthStackSortableWord_two_iff_avoids_120_210.mpr
        ⟨wordAvoids_of_length_lt (by simp), wordAvoids_of_length_lt (by simp)⟩⟩
  · obtain ⟨hlen, _, _⟩ := mem_depthStackWords.mp hw
    rcases w with _ | ⟨x, _ | _⟩ <;> simp at hlen ⊢

private lemma depthTwoStackWords_subset_mono (n : ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    depthStackWords 2 n k₁ ⊆ depthStackWords 2 n k₂ := fun _ hw ↦ by
  obtain ⟨hl, hb, hs⟩ := mem_depthStackWords.mp hw
  exact mem_depthStackWords.mpr ⟨hl, fun x hx ↦ (hb x hx).trans_le hle, hs⟩

private lemma card_depthTwoStackWords_succ_sum (n k : ℕ) :
    (depthStackWords 2 (n + 1) k).card =
      ∑ a ∈ Finset.range k,
        ((depthStackWords 2 n (a + 1)).card +
          (k - 1 - a) *
            ((depthStackWords 2 n (a + 2)).card - (depthStackWords 2 n (a + 1)).card)) := by
  let fiber (a : ℕ) : Finset (List ℕ) :=
    (depthStackWords 2 n k).filter fun u ↦ ∀ x ∈ u, ∀ y ∈ u, a < x → a < y → x = y
  have hbij : (depthStackWords 2 (n + 1) k).card =
      ((Finset.range k).biUnion fun a ↦ (fiber a).image (fun u ↦ u ++ [a])).card := by
    congr 1; ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨hlen, hlt, hsort⟩ := mem_depthStackWords.mp hw
      rcases w.eq_nil_or_concat with rfl | ⟨u, a, hcat⟩
      · simp at hlen
      · rw [List.concat_eq_append] at hcat; subst hcat
        obtain ⟨hsu, huniq⟩ := avoids_120_210_append_singleton_iff.mp hsort
        exact ⟨a, hlt a (by simp), u, Finset.mem_filter.mpr
          ⟨mem_depthStackWords.mpr ⟨by simpa using hlen,
            fun x hx ↦ hlt x (List.mem_append_left _ hx), hsu⟩, huniq⟩, rfl⟩
    · rintro ⟨a, ha, u, hu, rfl⟩
      obtain ⟨hu_mem, huniq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hlen, hlt, hsu⟩ := mem_depthStackWords.mp hu_mem
      exact mem_depthStackWords.mpr ⟨by simp [hlen], fun x hx ↦ by
        rcases List.mem_append.mp hx with hxu | hxa
        · exact hlt x hxu
        · rw [List.mem_singleton.mp hxa]; exact ha,
        avoids_120_210_append_singleton_iff.mpr ⟨hsu, huniq⟩⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    rw [Finset.card_image_of_injective _ fun u₁ u₂ h ↦ by simpa using congrArg List.dropLast h]
    let F₀ := (fiber a).filter fun u ↦ ∀ x ∈ u, x ≤ a
    let F₁ := (fiber a).filter fun u ↦ ¬ ∀ x ∈ u, x ≤ a
    have hsplit : (fiber a).card = F₀.card + F₁.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hF₀ : F₀ = depthStackWords 2 n (a + 1) := by
      ext u
      simp only [F₀, fiber, Finset.mem_filter, mem_depthStackWords]
      refine ⟨fun ⟨⟨⟨hl, _, hs⟩, _⟩, hle⟩ ↦ ⟨hl, fun x hx ↦ Nat.lt_succ_of_le (hle x hx), hs⟩,
        fun ⟨hl, hlt, hs⟩ ↦ ⟨⟨⟨hl, fun x hx ↦ (Nat.le_of_lt_succ (hlt x hx)).trans_lt ha, hs⟩,
          fun x hx _ _ hax _ ↦ absurd (Nat.le_of_lt_succ (hlt x hx)) (not_le_of_gt hax)⟩,
          fun x hx ↦ Nat.le_of_lt_succ (hlt x hx)⟩⟩
    let G (b : ℕ) : Finset (List ℕ) :=
      (fiber a).filter fun u ↦ b ∈ u ∧ ∀ x ∈ u, x ≤ a ∨ x = b
    have hF₁_eq : F₁ = (Finset.Ico (a + 1) k).biUnion G := by
      ext u
      simp only [F₁, G, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨hu_fib, hnot⟩
        push Not at hnot
        rcases hnot with ⟨b, hbu, hab⟩
        obtain ⟨hu_ds, huniq⟩ := Finset.mem_filter.mp hu_fib
        have hbk : b < k := (mem_depthStackWords.mp hu_ds).2.1 b hbu
        exact ⟨b, ⟨hab, hbk⟩, hu_fib, hbu, fun x hx ↦
          le_or_gt x a |>.imp id fun hax ↦ huniq x hx b hbu hax hab⟩
      · rintro ⟨b, ⟨hab, _⟩, hu_fib, hbu, _⟩
        exact ⟨hu_fib, fun hle ↦ not_le_of_gt hab (hle b hbu)⟩
    have hG_card : ∀ b ∈ Finset.Ico (a + 1) k,
        (G b).card = (depthStackWords 2 n (a + 2)).card - (depthStackWords 2 n (a + 1)).card := by
      intro b hb
      obtain ⟨hab, hbk⟩ := Finset.mem_Ico.mp hb
      have hsub_ds := depthTwoStackWords_subset_mono n (Nat.le_succ (a + 1))
      rw [← Finset.card_sdiff_of_subset hsub_ds]
      refine (Finset.card_nbij' (fun v ↦ v.map fun x ↦ if x ≤ a then x else b)
        (fun u ↦ u.map fun x ↦ if x ≤ a then x else a + 1)
        (fun v hv ↦ ?_) (fun u hu ↦ ?_) (fun v hv ↦ ?_) (fun u hu ↦ ?_)).symm
      · obtain ⟨hv2, hv1⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨hl, hlt2, hs2⟩ := mem_depthStackWords.mp hv2
        have hex : a + 1 ∈ v := by
          by_contra hno
          apply hv1
          refine mem_depthStackWords.mpr ⟨hl, fun x hx ↦ ?_, hs2⟩
          have := hlt2 x hx; have : x ≠ a + 1 := fun h ↦ hno (h ▸ hx); omega
        have hsm : ∀ x ∈ v, ∀ y ∈ v, x < y →
            (if x ≤ a then x else b) < (if y ≤ a then y else b) := fun x hxv y hyv hxy ↦ by
          have hx2 := hlt2 x hxv; have hy2 := hlt2 y hyv
          split_ifs <;> omega
        have hs_map : IsDepthStackSortableWord 2 (v.map fun x ↦ if x ≤ a then x else b) := by
          rw [isDepthStackSortableWord_two_iff_avoids_120_210] at hs2 ⊢
          exact ⟨(wordAvoids_map_iff_of_strictMonoOn hsm [1, 2, 0]).mpr hs2.1,
            (wordAvoids_map_iff_of_strictMonoOn hsm [2, 1, 0]).mpr hs2.2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_depthStackWords.mpr
          ⟨by simp [hl], fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨x, hxv, rfl⟩
            split_ifs <;> omega, hs_map⟩, fun z₁ hz₁ z₂ hz₂ hz₁a hz₂a ↦ ?_⟩,
          List.mem_map.mpr ⟨a + 1, hex, by simp [show ¬ a + 1 ≤ a by omega]⟩,
          fun z hz ↦ ?_⟩
        · rcases List.mem_map.mp hz₁ with ⟨x₁, _, rfl⟩
          rcases List.mem_map.mp hz₂ with ⟨x₂, _, rfl⟩
          split_ifs at hz₁a hz₂a ⊢ <;> omega
        · rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
          split_ifs with hxa
          · exact Or.inl hxa
          · exact Or.inr rfl
      · obtain ⟨hu_fib, hbu, hor⟩ := Finset.mem_filter.mp hu
        obtain ⟨hl, hltk, hsu⟩ := mem_depthStackWords.mp (Finset.mem_filter.mp hu_fib).1
        have hsm : ∀ x ∈ u, ∀ y ∈ u, x < y →
            (if x ≤ a then x else a + 1) < (if y ≤ a then y else a + 1) := fun x hxu y hyu hxy ↦ by
          rcases hor x hxu with hxa | rfl <;> rcases hor y hyu with hya | rfl <;>
            split_ifs <;> omega
        have hs_map : IsDepthStackSortableWord 2 (u.map fun x ↦ if x ≤ a then x else a + 1) := by
          rw [isDepthStackSortableWord_two_iff_avoids_120_210] at hsu ⊢
          exact ⟨(wordAvoids_map_iff_of_strictMonoOn hsm [1, 2, 0]).mpr hsu.1,
            (wordAvoids_map_iff_of_strictMonoOn hsm [2, 1, 0]).mpr hsu.2⟩
        refine Finset.mem_sdiff.mpr ⟨mem_depthStackWords.mpr ⟨by simp [hl], fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨x, _, rfl⟩; split_ifs <;> omega, hs_map⟩, fun hmem1 ↦ ?_⟩
        have hlt1 := (mem_depthStackWords.mp hmem1).2.1 (a + 1)
          (List.mem_map.mpr ⟨b, hbu, by simp [show ¬ b ≤ a by omega]⟩)
        omega
      · obtain ⟨hv2, _⟩ := Finset.mem_sdiff.mp hv
        have hlt2 := (mem_depthStackWords.mp hv2).2.1
        dsimp only
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hi' : i < v.length := by simpa using hi
        have := hlt2 v[i] (List.getElem_mem hi')
        simp only [List.getElem_map]; split_ifs <;> omega
      · obtain ⟨_, _, hor⟩ := Finset.mem_filter.mp hu
        dsimp only
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        have hi' : i < u.length := by simpa using hi
        simp only [List.getElem_map]
        rcases hor u[i] (List.getElem_mem hi') with hxa | rfl <;> split_ifs <;> omega
    have hF₁ : F₁.card = (k - 1 - a) *
        ((depthStackWords 2 n (a + 2)).card - (depthStackWords 2 n (a + 1)).card) := by
      rw [hF₁_eq, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl hG_card, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        exact congrArg₂ (· * ·) (by omega) rfl
      · intro b₁ hb₁ b₂ hb₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        obtain ⟨_, hb₁u, _⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨_, _, hor₂⟩ := Finset.mem_filter.mp hu₂
        rcases hor₂ b₁ hb₁u with hle | heq
        · have := (Finset.mem_Ico.mp hb₁).1; omega
        · exact hne heq
    rw [hsplit, hF₀, hF₁]
  · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hw₁ hw₂; simp only [Finset.mem_image] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, _, rfl⟩; rcases hw₂ with ⟨u₂, _, heq⟩
    exact hne (by simpa using (congrArg List.getLast? heq).symm)

private lemma card_depthTwoStackWords_step_one (n k : ℕ) :
    ((depthStackWords 2 (n + 1) (k + 1)).card : ℤ) - ((depthStackWords 2 (n + 1) k).card : ℤ) =
      2 * ((depthStackWords 2 n (k + 1)).card : ℤ) - 1 := by
  let F : ℕ → ℤ := fun m ↦ ((depthStackWords 2 n m).card : ℤ)
  have hcast : ∀ m : ℕ,
      (((depthStackWords 2 n (m + 2)).card - (depthStackWords 2 n (m + 1)).card : ℕ) : ℤ) =
        F (m + 2) - F (m + 1) := fun m ↦
    Nat.cast_sub (Finset.card_le_card (depthTwoStackWords_subset_mono n (Nat.le_succ (m + 1))))
  have hsum_eq : ∀ K : ℕ, ((depthStackWords 2 (n + 1) K).card : ℤ) =
      ∑ a ∈ Finset.range K, (F (a + 1) + ((K : ℤ) - 1 - a) * (F (a + 2) - F (a + 1))) := by
    intro K
    rw [card_depthTwoStackWords_succ_sum n K, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    rw [Nat.cast_add, Nat.cast_mul, hcast a]
    have hka : ((K - 1 - a : ℕ) : ℤ) = (K : ℤ) - 1 - a := by omega
    rw [hka]
  rw [hsum_eq (k + 1), hsum_eq k, Finset.sum_range_succ]
  have hlast : F (k + 1) + (((k + 1 : ℕ) : ℤ) - 1 - k) * (F (k + 2) - F (k + 1)) = F (k + 1) := by
    push_cast; ring
  have hdiff : (∑ a ∈ Finset.range k,
        (F (a + 1) + (((k + 1 : ℕ) : ℤ) - 1 - a) * (F (a + 2) - F (a + 1)))) -
      (∑ a ∈ Finset.range k, (F (a + 1) + ((k : ℤ) - 1 - a) * (F (a + 2) - F (a + 1)))) =
      ∑ a ∈ Finset.range k, (F (a + 2) - F (a + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast; ring
  have htel : ∑ a ∈ Finset.range k, (F (a + 2) - F (a + 1)) = F (k + 1) - F 1 := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub (fun a ↦ F (a + 1)) k
  have hF1 : F 1 = 1 := by simp [F, card_depthTwoStackWords_one_right]
  linarith

private lemma card_depthTwoStackWords_step_two (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((depthStackWords 2 n (k + 2)).card : ℤ) - ((depthStackWords 2 n k).card : ℤ) =
      2 ^ n * ((n + k - 1).choose (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hn hk
  induction m generalizing j with
  | zero =>
    simp [card_depthTwoStackWords_one_left]
  | succ m ihm =>
    induction j with
    | zero =>
      have hs1 := card_depthTwoStackWords_step_one (m + 1) 2
      have hs0 := card_depthTwoStackWords_step_one (m + 1) 1
      have h2_succ : ((depthStackWords 2 (m + 2) 2).card : ℤ) = 2 ^ (m + 1) * 2 := by
        simp [card_depthTwoStackWords_two_right, pow_succ]
      have h2_prev : ((depthStackWords 2 (m + 1) 2).card : ℤ) = 2 ^ (m + 1) := by
        simp [card_depthTwoStackWords_two_right]
      have h1_succ : ((depthStackWords 2 (m + 2) 1).card : ℤ) = 1 := by
        simp [card_depthTwoStackWords_one_right]
      have h1_prev : ((depthStackWords 2 (m + 1) 1).card : ℤ) = 1 := by
        simp [card_depthTwoStackWords_one_right]
      have ih1 := ihm 0
      simp only [Nat.reduceAdd, Nat.add_sub_cancel] at hs1 hs0 ih1 ⊢
      rw [show m + 1 + 1 = m + 2 by rfl] at hs1 hs0 ⊢
      have hch1 : ((m + 1).choose m : ℤ) = m + 1 := by
        rw [Nat.choose_succ_self_right]; simp
      have hch2 : ((m + 2).choose (m + 1) : ℤ) = m + 2 := by
        rw [show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_self_right]; simp [Nat.add_assoc]
      rw [hch1] at ih1
      rw [hch2, pow_succ]
      linarith
    | succ j ihj =>
      have hs_hi := card_depthTwoStackWords_step_one (m + 1) (j + 3)
      have hs_lo := card_depthTwoStackWords_step_one (m + 1) (j + 1)
      have ih_vert := ihm (j + 1)
      have hpascal : ((m + 2 + (j + 2) - 1).choose (m + 1) : ℤ) =
          ((m + 2 + (j + 1) - 1).choose (m + 1) : ℤ) +
            ((m + 1 + (j + 2) - 1).choose m : ℤ) := by
        rw [show m + 2 + (j + 2) - 1 = (m + j + 2) + 1 by omega,
          show m + 2 + (j + 1) - 1 = m + j + 2 by omega,
          show m + 1 + (j + 2) - 1 = m + j + 2 by omega,
          Nat.choose_succ_succ, Nat.cast_add, add_comm]
      simp only [Nat.add_sub_cancel] at ih_vert ihj hpascal ⊢
      rw [show m + 1 + 1 = m + 2 by rfl] at hs_hi hs_lo ihj ⊢
      rw [show j + 3 + 1 = j + 4 by omega] at hs_hi
      rw [show j + 1 + 1 + 2 = j + 4 by omega, show j + 1 + 1 = j + 2 by omega] at ih_vert ⊢
      rw [show j + 1 + 1 = j + 2 by omega] at hs_lo
      rw [show j + 1 + 2 = j + 3 by omega, pow_succ (2 : ℤ) (m + 1)] at ihj
      rw [hpascal, mul_add, pow_succ (2 : ℤ) (m + 1)]
      linarith

/-- Burstein's Theorem: the number of words of length `n` (`1 ≤ n`) on an alphabet `[k]` (`1 ≤ k`)
avoiding `120` and `210` (equivalently sortable by a stack of depth `2`) equals
`(1 - (-1)^k)/2 + 2^n ∑_{i=0}^{\lfloor (k - 2)/2 \rfloor} \binom{n + k - 3 - 2i}{n - 1}`. -/
theorem card_depthTwoStackWords (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((depthStackWords 2 n k).card : ℤ) =
      (1 - (-1 : ℤ) ^ k) / 2 +
        2 ^ n * ∑ i ∈ Finset.range (k / 2), ((n + k - 3 - 2 * i).choose (n - 1) : ℤ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · simp [card_depthTwoStackWords_one_right]
    · simp [card_depthTwoStackWords_two_right, show n + 2 - 3 = n - 1 by omega]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have ih_m := ih m (by omega) hm1
      have hstep := card_depthTwoStackWords_step_two n m hn hm1
      have hdiv : (m + 2) / 2 = m / 2 + 1 := Nat.add_div_right m (by omega)
      have hpow : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by rw [pow_add]; ring
      rw [hdiv, hpow, Finset.sum_range_succ']
      have h0 : n + (m + 2) - 3 - 2 * 0 = n + m - 1 := by omega
      have hsum_eq : (∑ i ∈ Finset.range (m / 2),
          ((n + (m + 2) - 3 - 2 * (i + 1)).choose (n - 1) : ℤ)) =
          ∑ i ∈ Finset.range (m / 2), ((n + m - 3 - 2 * i).choose (n - 1) : ℤ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show n + (m + 2) - 3 - 2 * (i + 1) = n + m - 3 - 2 * i by omega]
      rw [h0, hsum_eq, mul_add]
      linarith

/-- Integer-interval formulation of Burstein's formula summing directly over
`i ∈ Finset.Icc (0 : ℤ) (((k : ℤ) - 2) / 2)`. -/
theorem card_depthTwoStackWords_icc (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((depthStackWords 2 n k).card : ℤ) =
      (1 - (-1 : ℤ) ^ k) / 2 +
        2 ^ n * ∑ i ∈ Finset.Icc (0 : ℤ) (((k : ℤ) - 2) / 2),
          ((((n : ℤ) + k - 3 - 2 * i).toNat).choose (n - 1) : ℤ) := by
  rw [card_depthTwoStackWords n k hn hk]
  congr 2
  refine Finset.sum_nbij' (fun i : ℕ ↦ (i : ℤ)) Int.toNat
    (fun i hi ↦ ?_) (fun z hz ↦ ?_) (fun i _ ↦ Int.toNat_natCast i)
    (fun z hz ↦ Int.toNat_of_nonneg (Finset.mem_Icc.mp hz).1)
    (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · obtain ⟨hz0, hzhi⟩ := Finset.mem_Icc.mp hz; rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hi
    have hnat : ((n : ℤ) + k - 3 - 2 * (i : ℤ)).toNat = n + k - 3 - 2 * i := by omega
    rw [hnat]

/-! ### 5. Reduction from `(1, 1)`-stacks and `(1, 1)`-pop stacks -/

private lemma genStackStep_one_iff_depthStackStep {α : Type*} [DecidableEq α] {d : ℕ}
    {c₁ c₂ : List α × List α × List α} :
    GenStackStep 1 d c₁ c₂ ↔ DepthStackStep d c₁ c₂ := by
  constructor
  · intro h
    cases h with
    | push x k inp s out hkr _ hdepth =>
      obtain rfl : k = 0 := Nat.lt_one_iff.mp hkr
      rw [insertAtValuePos_zero] at hdepth ⊢
      exact .push x inp s out hdepth
    | pop top inp s out => exact .pop top inp s out
  · intro h
    cases h with
    | push x inp s out hcap =>
      have h' : GenStackStep 1 d (x :: inp, s, out) (inp, insertAtValuePos x 0 s, out) :=
        .push x 0 inp s out Nat.zero_lt_one (Nat.zero_le _) (by simpa using hcap)
      simpa using h'
    | pop top inp s out => exact .pop top inp s out

/-- A `(1, 1)`-stack of depth `d` sorts the exact same words as a depth-`d` stack. -/
theorem isGenStackSortableWord_one_iff_isDepthStackSortableWord {α : Type*} [LinearOrder α]
    (d : ℕ) (w : List α) :
    IsGenStackSortableWord 1 d w ↔ IsDepthStackSortableWord d w := by
  refine ⟨fun ⟨out, hr, hsort⟩ ↦ ?_, fun ⟨out, hr, hsort⟩ ↦ ?_⟩
  · exact ⟨out,
      Relation.ReflTransGen.mono (fun _ _ h ↦ genStackStep_one_iff_depthStackStep.mp h)
        (w, [], []) ([], [], out) hr,
      hsort⟩
  · exact ⟨out,
      Relation.ReflTransGen.mono (fun _ _ h ↦ genStackStep_one_iff_depthStackStep.mpr h)
        (w, [], []) ([], [], out) hr,
      hsort⟩

/-- A `(1, 1)`-pop stack of depth `d` sorts the exact same words as a depth-`d` pop stack. -/
theorem isGenPopStackSortableWord_one_iff_isDepthPopStackSortableWord {α : Type*} [LinearOrder α]
    (d : ℕ) (w : List α) :
    IsGenPopStackSortableWord 1 d w ↔ IsDepthPopStackSortableWord d w := by
  refine ⟨fun ⟨out, hr, hsort⟩ ↦ ?_, fun ⟨out, hr, hsort⟩ ↦ ?_⟩
  · have hsim : ∀ {c₁ c₂ : List α × List α × List α},
        Relation.ReflTransGen (GenPopStackStep 1 d) c₁ c₂ →
        Relation.ReflTransGen (DepthPopStackStep d) c₁ c₂ := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hst ih =>
        cases hst with
        | push x k inp s o hkr _ hdepth =>
          obtain rfl : k = 0 := Nat.lt_one_iff.mp hkr
          rw [insertAtValuePos_zero] at hdepth ⊢
          exact ih.tail (.push x inp s o hdepth)
        | pop inp s o =>
          cases s with
          | nil => simpa only [List.append_nil] using ih
          | cons top rest => exact ih.tail (.popAll top inp rest o)
    exact ⟨out, hsim hr, hsort⟩
  · have hstep : ∀ {c₁ c₂ : List α × List α × List α},
        DepthPopStackStep d c₁ c₂ → GenPopStackStep 1 d c₁ c₂ := by
      intro c₁ c₂ h
      cases h with
      | push x inp s o hcap =>
        have h' : GenPopStackStep 1 d (x :: inp, s, o) (inp, insertAtValuePos x 0 s, o) :=
          .push x 0 inp s o Nat.zero_lt_one (Nat.zero_le _) (by simpa using hcap)
        simpa using h'
      | popAll top inp s o => exact .pop inp (top :: s) o
    exact ⟨out, Relation.ReflTransGen.mono (fun _ _ h ↦ hstep h) (w, [], []) ([], [], out) hr,
      hsort⟩

end Papers.arxiv_2401_06662
