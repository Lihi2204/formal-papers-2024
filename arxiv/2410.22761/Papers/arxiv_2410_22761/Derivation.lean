module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22761.TrackingDFA
public import Papers.arxiv_2410_22761.SuffixTracking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Useless Transitions, DFA-to-DSA Derivation, and Surjectivity (Sections 5 & 6)

This module formalizes the second half of Section 5 and Proposition 1 of Section 6 of
`arXiv:2410.22761`:

- Definition 10 (`def:useless-transitions`): bigger-suffix-transitions, useless
  bigger-suffix-transitions, and useless self-loops.
- Lemma 5 (`lem:bigger-suffix-transitions-useless`): removing a useless bigger-suffix-transition
  preserves the accepted language.
- Lemma 6 (`lem:removable-self-loop-useless`): removing a useless self-loop from a well-formed
  DSA preserves the accepted language.
- Definition 11 (`def:derived-dsa`): DFA-to-DSA derivation (`DSA.UselessReduction`,
  `IsDerivedDSA`).
- Theorem 3 (`main.tex:1547-1550`): every DSA derived from a complete DFA is language-equivalent
  to it.
- Proposition 1 (`prop:dsa-derivable-from-tracking-dfa`, `main.tex:1624-1628`): every well-formed
  DSA with no useless transitions can be derived from its tracking DFA.
-/

public section

namespace Papers.arxiv_2410_22761

universe u v w

namespace DSA

variable {α : Type u} {σ : Type v} {σ' : Type w}

/-! ### Removing a transition and Definition 10 (`def:useless-transitions`) -/

/-- Remove a single transition `t` from a DSA `A`. -/
def removeTransition [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (t : σ × List α × σ) : DSA α σ where
  start := A.start
  accept := A.accept
  transitions := A.transitions.erase t
  nonempty_label := fun t' ht' => A.nonempty_label t' (Finset.mem_of_mem_erase ht')
  deterministic := fun q l q₁ q₂ h₁ h₂ =>
    A.deterministic q l q₁ q₂ (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)

theorem mem_transitions_removeTransition [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    {t t' : σ × List α × σ} :
    t' ∈ (A.removeTransition t).transitions ↔ t' ≠ t ∧ t' ∈ A.transitions :=
  Finset.mem_erase

theorem removeTransition_start [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (t : σ × List α × σ) : (A.removeTransition t).start = A.start := by
  rfl

theorem removeTransition_accept [DecidableEq α] [DecidableEq σ] (A : DSA α σ)
    (t : σ × List α × σ) : (A.removeTransition t).accept = A.accept := by
  rfl

/-- Removing any transition from a well-formed DSA preserves well-formedness. -/
theorem removeTransition_isWellFormed [DecidableEq α] [DecidableEq σ] {A : DSA α σ}
    (hwf : A.IsWellFormed) (t : σ × List α × σ) :
    (A.removeTransition t).IsWellFormed := by
  rw [isWellFormed_iff] at hwf ⊢
  intro q l₁ q₁ l₂ q₂ h₁ h₂ p hp hne
  exact hwf q l₁ q₁ l₂ q₂
    ((mem_transitions_removeTransition A).mp h₁).2
    ((mem_transitions_removeTransition A).mp h₂).2 p hp hne

/-- Removing an existing transition strictly decreases the total size of a DSA. -/
theorem removeTransition_size_lt [DecidableEq α] [DecidableEq σ] [Fintype σ] {A : DSA α σ}
    {t : σ × List α × σ} (ht : t ∈ A.transitions) :
    (A.removeTransition t).size < A.size := by
  rw [size_eq, size_eq]
  have hsub : (A.removeTransition t).transitions ⊆ A.transitions :=
    fun t' ht' => ((mem_transitions_removeTransition A).mp ht').2
  have hcard : (A.removeTransition t).transitions.card < A.transitions.card :=
    Finset.card_erase_lt_of_mem ht
  have hsum : (A.removeTransition t).transitions.sum (fun x => x.2.1.length) ≤
      A.transitions.sum (fun x => x.2.1.length) :=
    Finset.sum_le_sum_of_subset hsub
  omega

/-- A transition `t = (q, l, q')` is a bigger-suffix-transition (Definition 10) if there exists
another transition `(q, b, q')` (`b ≠ l`) with `b <:+ l`. -/
def IsBiggerSuffixTransition (A : DSA α σ) (q : σ) (l : List α) (q' : σ) : Prop :=
  (q, l, q') ∈ A.transitions ∧
  ∃ b, b ≠ l ∧ (q, b, q') ∈ A.transitions ∧ b <:+ l

/-- A bigger-suffix-transition `(q, l, q')` is useless (Definition 10) if there exists a proper
suffix transition `(q, b, q')` (`b ≠ l`, `b <:+ l`) with no intervening transition
`(q, g, q'')` (`q'' ≠ q'`) satisfying `b <:+ g` and `g <:+ l`. -/
def IsUselessBiggerSuffixTransition (A : DSA α σ) (q : σ) (l : List α) (q' : σ) : Prop :=
  (q, l, q') ∈ A.transitions ∧
  ∃ b, b ≠ l ∧ (q, b, q') ∈ A.transitions ∧ b <:+ l ∧
    ∀ g q'', (q, g, q'') ∈ A.transitions → b <:+ g → g <:+ l → q'' = q'

theorem isUselessBiggerSuffixTransition_iff {A : DSA α σ} {q q' : σ} {l : List α} :
    A.IsUselessBiggerSuffixTransition q l q' ↔
      (q, l, q') ∈ A.transitions ∧
      ∃ b, b ≠ l ∧ (q, b, q') ∈ A.transitions ∧ b <:+ l ∧
        ∀ g q'', (q, g, q'') ∈ A.transitions → b <:+ g → g <:+ l → q'' = q' :=
  Iff.rfl

/-- A self-loop `(q, l, q)` is a useless self-loop (Definition 10) if `q ∉ F` and no nonempty
suffix of `l` is a prefix of any other outgoing label `b ∈ Out(q) \ {l}`. -/
def IsUselessSelfLoop (A : DSA α σ) (q : σ) (l : List α) : Prop :=
  (q, l, q) ∈ A.transitions ∧
  q ∉ A.accept ∧
  ∀ v, v ≠ [] → v <:+ l → ∀ b q', (q, b, q') ∈ A.transitions → b ≠ l → ¬ v <+: b

theorem isUselessSelfLoop_iff {A : DSA α σ} {q : σ} {l : List α} :
    A.IsUselessSelfLoop q l ↔
      (q, l, q) ∈ A.transitions ∧
      q ∉ A.accept ∧
      ∀ v, v ≠ [] → v <:+ l → ∀ b q', (q, b, q') ∈ A.transitions → b ≠ l → ¬ v <+: b :=
  Iff.rfl

/-- A transition `t` is useless if it is either a useless bigger-suffix-transition or a useless
self-loop (Definition 10). -/
def IsUselessTransition (A : DSA α σ) (t : σ × List α × σ) : Prop :=
  A.IsUselessBiggerSuffixTransition t.1 t.2.1 t.2.2 ∨
  (t.1 = t.2.2 ∧ A.IsUselessSelfLoop t.1 t.2.1)

theorem isUselessTransition_iff {A : DSA α σ} {t : σ × List α × σ} :
    A.IsUselessTransition t ↔
      A.IsUselessBiggerSuffixTransition t.1 t.2.1 t.2.2 ∨
      (t.1 = t.2.2 ∧ A.IsUselessSelfLoop t.1 t.2.1) :=
  Iff.rfl

/-- A DSA has no useless transitions. -/
def HasNoUselessTransitions (A : DSA α σ) : Prop :=
  ∀ t ∈ A.transitions, ¬ A.IsUselessTransition t

theorem hasNoUselessTransitions_iff {A : DSA α σ} :
    A.HasNoUselessTransitions ↔ ∀ t ∈ A.transitions, ¬ A.IsUselessTransition t :=
  Iff.rfl

theorem hasNoUselessTransitions_reindex [DecidableEq α] [DecidableEq σ'] (e : σ ≃ σ')
    {A : DSA α σ} :
    (A.reindex e).HasNoUselessTransitions ↔ A.HasNoUselessTransitions := by
  have htr : ∀ q l q', (q, l, q') ∈ (A.reindex e).transitions ↔
      (e.symm q, l, e.symm q') ∈ A.transitions := fun q l q' => by
    have := A.mem_transitions_reindex e (q := e.symm q) (l := l) (q' := e.symm q')
    simpa using this
  constructor
  · intro h ⟨q, l, q'⟩ ht hu
    apply h (e q, l, e q') ((A.mem_transitions_reindex e).mpr ht)
    rcases hu with ⟨_, b, hne, htb, hsuf, hno⟩ | ⟨hqeq, _, hnotacc, hloop⟩
    · left
      refine ⟨(A.mem_transitions_reindex e).mpr ht, b, hne, (A.mem_transitions_reindex e).mpr htb,
        hsuf, fun g q'' htg hbg hgl => ?_⟩
      have htg' := (htr (e q) g q'').mp htg
      simp only [Equiv.symm_apply_apply] at htg'
      have := hno g (e.symm q'') htg' hbg hgl
      rw [← Equiv.apply_symm_apply e q'', this]
    · right
      dsimp only at hqeq
      subst hqeq
      refine ⟨rfl, (A.mem_transitions_reindex e).mpr ht,
        fun hacc => hnotacc ((A.mem_reindex_accept_apply e q).mp hacc),
        fun v hv hvl b q'' htb hne => ?_⟩
      have htb' := (htr (e q) b q'').mp htb
      simp only [Equiv.symm_apply_apply] at htb'
      exact hloop v hv hvl b (e.symm q'') htb' hne
  · intro h ⟨q, l, q'⟩ ht hu
    have ht' := (htr q l q').mp ht
    apply h (e.symm q, l, e.symm q') ht'
    rcases hu with ⟨_, b, hne, htb, hsuf, hno⟩ | ⟨hqeq, _, hnotacc, hloop⟩
    · left
      refine ⟨ht', b, hne, (htr q b q').mp htb, hsuf, fun g q'' htg hbg hgl => ?_⟩
      have htg' : (q, g, e q'') ∈ (A.reindex e).transitions := by
        rw [htr, Equiv.symm_apply_apply]; exact htg
      have := hno g (e q'') htg' hbg hgl
      exact e.injective (by simpa using this)
    · right
      dsimp only at hqeq
      subst hqeq
      refine ⟨rfl, ht', fun hacc => hnotacc ((A.mem_reindex_accept e q).mpr hacc),
        fun v hv hvl b q'' htb hne => ?_⟩
      have htb' : (q, b, e q'') ∈ (A.reindex e).transitions := by
        rw [htr, Equiv.symm_apply_apply]; exact htb
      exact hloop v hv hvl b (e q'') htb' hne

/-! ### Lemma 5 (`lem:bigger-suffix-transitions-useless`, `main.tex:1425-1463`) -/

/-- **Lemma 5 (`lem:bigger-suffix-transitions-useless`)**: removing a useless
bigger-suffix-transition preserves the accepted language of any DSA. -/
theorem bigger_suffix_transitions_useless [DecidableEq α] [DecidableEq σ]
    {A : DSA α σ} {q q' : σ} {l : List α}
    (hu : A.IsUselessBiggerSuffixTransition q l q') :
    (A.removeTransition (q, l, q')).accepts = A.accepts := by
  classical
  let A' := A.removeTransition (q, l, q')
  obtain ⟨ht, b, hbl, htb, hbsuf, hno⟩ := hu
  have htb' : (q, b, q') ∈ A'.transitions :=
    (mem_transitions_removeTransition A).mpr ⟨fun h => hbl ((Prod.mk.inj (Prod.mk.inj h).2).1), htb⟩
  -- Every move in `A` has a move in `A'` on the exact same word and endpoints.
  have hmove_to : ∀ s m w s', A.IsMove s m w s' → ∃ m', A'.IsMove s m' w s' := by
    intro s m w s' hmove
    by_cases heq : (s, m, s') = (q, l, q')
    · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      -- Pick the longest suffix of `w` among outgoing transitions of `s` in `A'`.
      let S := A'.transitions.filter fun t => t.1 = s ∧ t.2.1 <:+ w
      have hSne : S.Nonempty :=
        ⟨(s, b, s'), Finset.mem_filter.mpr ⟨htb', rfl, hbsuf.trans hmove.isSuffix⟩⟩
      obtain ⟨⟨s₀, g, s''⟩, hmem, hmax⟩ := S.exists_max_image (fun t => t.2.1.length) hSne
      simp only [S, Finset.mem_filter] at hmem
      rcases hmem with ⟨htg', rfl, hgsuf⟩
      have htgA : (s₀, g, s'') ∈ A.transitions := ((mem_transitions_removeTransition A).mp htg').2
      have hbg_len : b.length ≤ g.length :=
        hmax (s₀, b, s') (Finset.mem_filter.mpr ⟨htb', rfl, hbsuf.trans hmove.isSuffix⟩)
      have hgl_len : g.length ≤ m.length := hmove.longest g s'' htgA hgsuf
      have hbg : b <:+ g :=
        isSuffix_of_isSuffix_of_length_le (hbsuf.trans hmove.isSuffix) hgsuf hbg_len
      have hgl : g <:+ m := isSuffix_of_isSuffix_of_length_le hgsuf hmove.isSuffix hgl_len
      have hs'' : s'' = s' := hno g s'' htgA hbg hgl
      subst hs''
      refine ⟨g, isMove_iff.mpr ⟨htg', hgsuf, ?_, ?_⟩⟩
      · intro l' q'' ht' hsuf'
        exact hmax (s₀, l', q'') (Finset.mem_filter.mpr ⟨ht', rfl, hsuf'⟩)
      · intro u hu hne l' q'' ht'
        exact hmove.no_proper_prefix u hu hne l' q'' ((mem_transitions_removeTransition A).mp ht').2
    · refine ⟨m, isMove_iff.mpr
        ⟨(mem_transitions_removeTransition A).mpr ⟨heq, hmove.mem_transitions⟩,
          hmove.isSuffix, ?_, ?_⟩⟩
      · intro l' q'' ht' hsuf'
        exact hmove.longest l' q'' ((mem_transitions_removeTransition A).mp ht').2 hsuf'
      · intro u hu hne l' q'' ht'
        exact hmove.no_proper_prefix u hu hne l' q'' ((mem_transitions_removeTransition A).mp ht').2
  -- Conversely, every move in `A'` has a move in `A` on the exact same word and endpoints.
  have hmove_from : ∀ s m w s', A'.IsMove s m w s' → ∃ m', A.IsMove s m' w s' := by
    intro s m w s' hmove
    have htmA : (s, m, s') ∈ A.transitions :=
      ((mem_transitions_removeTransition A).mp hmove.mem_transitions).2
    -- First show no proper prefix of `w` has any suffix in `A.out s`.
    have hno_preA : ∀ u, u <+: w → u ≠ w → ∀ l' q'', (s, l', q'') ∈ A.transitions → ¬ l' <:+ u := by
      intro u hu hne l' q'' ht' hsuf'
      by_cases heq : (s, l', q'') = (q, l, q')
      · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hmove.no_proper_prefix u hu hne b q'' htb' (hbsuf.trans hsuf')
      · exact hmove.no_proper_prefix u hu hne l' q''
          ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
    by_cases hcond : s = q ∧ l <:+ w ∧ m.length < l.length
    · rcases hcond with ⟨rfl, hlsuf, hml⟩
      -- Since `b <:+ l <:+ w` and `b ∈ Out_{A'}(s)`, we have `b.length ≤ m.length < l.length`.
      have hbm_len : b.length ≤ m.length := hmove.longest b q' htb' (hbsuf.trans hlsuf)
      have hbm : b <:+ m :=
        isSuffix_of_isSuffix_of_length_le (hbsuf.trans hlsuf) hmove.isSuffix hbm_len
      have hml_suf : m <:+ l := isSuffix_of_isSuffix_of_length_le hmove.isSuffix hlsuf hml.le
      have hs' : s' = q' := hno m s' htmA hbm hml_suf
      subst hs'
      refine ⟨l, isMove_iff.mpr ⟨ht, hlsuf, ?_, hno_preA⟩⟩
      intro l' q'' ht' hsuf'
      by_cases heq : (s, l', q'') = (s, l, s')
      · rw [(Prod.mk.inj (Prod.mk.inj heq).2).1]
      · have hle := hmove.longest l' q'' ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
        omega
    · refine ⟨m, isMove_iff.mpr ⟨htmA, hmove.isSuffix, ?_, hno_preA⟩⟩
      intro l' q'' ht' hsuf'
      by_cases heq : (s, l', q'') = (q, l, q')
      · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        by_contra hgt
        exact hcond ⟨rfl, hsuf', Nat.lt_of_not_ge hgt⟩
      · exact hmove.longest l' q'' ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
  -- Transfer accepting runs in both directions.
  have hrun_to : ∀ s w r, A.RunFrom s w r [] → A'.RunFrom s w r [] := by
    intro s w r h
    generalize hrem : ([] : List α) = rem at h
    induction h with
    | stop s rem _ =>
      subst hrem
      exact RunFrom.stop s [] (A'.noMovePrefix_nil s)
    | step hmove _ ih =>
      obtain ⟨m', hmove'⟩ := hmove_to _ _ _ _ hmove
      exact RunFrom.step hmove' (ih hrem)
  have hrun_from : ∀ s w r, A'.RunFrom s w r [] → A.RunFrom s w r [] := by
    intro s w r h
    generalize hrem : ([] : List α) = rem at h
    induction h with
    | stop s rem _ =>
      subst hrem
      exact RunFrom.stop s [] (A.noMovePrefix_nil s)
    | step hmove _ ih =>
      obtain ⟨m', hmove'⟩ := hmove_from _ _ _ _ hmove
      exact RunFrom.step hmove' (ih hrem)
  ext w
  rw [mem_accepts, mem_accepts, removeTransition_start, removeTransition_accept]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, hrun_from _ _ _ h⟩,
    fun ⟨r, hr, h⟩ => ⟨r, hr, hrun_to _ _ _ h⟩⟩

/-! ### Lemma 6 (`lem:removable-self-loop-useless`, `main.tex:1473-1531`) -/

/-- **Lemma 6 (`lem:removable-self-loop-useless`)**: removing a useless self-loop `(q, l, q)`
from a well-formed DSA preserves the accepted language. (This generalizes the paper statement by
not even requiring the absence of removable bigger-suffix-transitions.) -/
theorem removable_self_loop_useless [DecidableEq α] [DecidableEq σ]
    {A : DSA α σ} (hwf : A.IsWellFormed) {q : σ} {l : List α}
    (hloop : A.IsUselessSelfLoop q l) :
    (A.removeTransition (q, l, q)).accepts = A.accepts := by
  classical
  let A' := A.removeTransition (q, l, q)
  obtain ⟨ht, hqnotacc, hno_ov⟩ := hloop
  -- Helper: any other transition `(q, b, q')` in `A'` has `b ≠ l`.
  have hne_l : ∀ b q', (q, b, q') ∈ A'.transitions → b ≠ l := by
    intro b q' htb hb
    subst hb
    have htbA := ((mem_transitions_removeTransition A).mp htb).2
    have hq' := A.deterministic q b q' q htbA ht
    subst hq'
    exact ((mem_transitions_removeTransition A).mp htb).1 rfl
  -- Helper (merging): a self-loop move `q --[l / w₁]--> q` in `A` followed by a move
  -- `q --[b / w₂]--> q'` in `A'` merges into a single move `q --[b / w₁ ++ w₂]--> q'` in `A'`.
  have hmerge : ∀ w₁ w₂ b q', A.IsMove q l w₁ q → A'.IsMove q b w₂ q' →
      A'.IsMove q b (w₁ ++ w₂) q' := by
    intro w₁ w₂ b q' hm₁ hm₂
    refine isMove_iff.mpr
      ⟨hm₂.mem_transitions, hm₂.isSuffix.trans (List.suffix_append w₁ w₂), ?_, ?_⟩
    · -- Longest suffix of `w₁ ++ w₂` in `A'.out q`: cannot cross into `w₁`.
      intro g q'' htg' hgsuf
      by_cases hle : g.length ≤ w₂.length
      · exact hm₂.longest g q'' htg' (isSuffix_of_isSuffix_append_of_length_le hgsuf hle)
      · exfalso
        obtain ⟨v, hvne, rfl, hvsuf⟩ :=
          exists_split_of_isSuffix_append_of_length_gt hgsuf (Nat.lt_of_not_ge hle)
        have htgA : (q, v ++ w₂, q'') ∈ A.transitions :=
          ((mem_transitions_removeTransition A).mp htg').2
        have hgne : v ++ w₂ ≠ l := hne_l (v ++ w₂) q'' htg'
        by_cases hvl : v.length ≤ l.length
        · have hvsufl : v <:+ l := isSuffix_of_isSuffix_of_length_le hvsuf hm₁.isSuffix hvl
          exact hno_ov v hvne hvsufl (v ++ w₂) q'' htgA hgne (List.prefix_append v w₂)
        · have hlsufv : l <:+ v :=
            isSuffix_of_isSuffix_of_length_le hm₁.isSuffix hvsuf (Nat.lt_of_not_ge hvl).le
          have hvne_g : v ≠ v ++ w₂ := by
            intro h
            have := congrArg List.length h
            have hw₂pos := List.length_pos_of_ne_nil hm₂.word_ne_nil
            simp only [List.length_append] at this
            omega
          exact (isWellFormed_iff.mp hwf) q l q (v ++ w₂) q'' ht htgA v (List.prefix_append v w₂)
            hvne_g hlsufv
    · -- No proper prefix `u` of `w₁ ++ w₂` has a suffix `g ∈ A'.out q`.
      intro u hu hne g q'' htg' hgsuf
      have htgA : (q, g, q'') ∈ A.transitions := ((mem_transitions_removeTransition A).mp htg').2
      have hgne : g ≠ l := hne_l g q'' htg'
      by_cases hule : u.length ≤ w₁.length
      · have huw₁ : u <+: w₁ := by
          obtain ⟨r, hr⟩ := hu
          have h1 := List.prefix_or_prefix_of_prefix (⟨r, hr⟩ : u <+: w₁ ++ w₂)
            (List.prefix_append w₁ w₂)
          rcases h1 with h | h
          · exact h
          · rw [h.eq_of_length (le_antisymm h.length_le hule)]
        by_cases hueq : u = w₁
        · subst hueq
          have hgl : g.length ≤ l.length := hm₁.longest g q'' htgA hgsuf
          have hgsufl : g <:+ l := isSuffix_of_isSuffix_of_length_le hgsuf hm₁.isSuffix hgl
          exact hno_ov g (A.nonempty_label _ htgA) hgsufl g q'' htgA hgne (List.prefix_refl g)
        · exact hm₁.no_proper_prefix u huw₁ hueq g q'' htgA hgsuf
      · -- `u = w₁ ++ u₂` for a nonempty proper prefix `u₂` of `w₂`.
        have hw₁pre : w₁ <+: u := by
          rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append w₁ w₂) with h | h
          · exact absurd h.length_le hule
          · exact h
        obtain ⟨u₂, rfl⟩ := hw₁pre
        have hu₂pre : u₂ <+: w₂ := by
          obtain ⟨r, hr⟩ := hu
          rw [List.append_assoc] at hr
          exact ⟨r, List.append_cancel_left hr⟩
        have hu₂ne : u₂ ≠ w₂ := fun h => hne (by rw [h])
        have hu₂nonempty : u₂ ≠ [] := by
          intro h
          rw [h, List.append_nil] at hule
          exact hule le_rfl
        by_cases hgu₂ : g.length ≤ u₂.length
        · exact hm₂.no_proper_prefix u₂ hu₂pre hu₂ne g q'' htg'
            (isSuffix_of_isSuffix_append_of_length_le hgsuf hgu₂)
        · obtain ⟨v, hvne, rfl, hvsuf⟩ :=
            exists_split_of_isSuffix_append_of_length_gt hgsuf (Nat.lt_of_not_ge hgu₂)
          by_cases hvl : v.length ≤ l.length
          · have hvsufl : v <:+ l := isSuffix_of_isSuffix_of_length_le hvsuf hm₁.isSuffix hvl
            exact hno_ov v hvne hvsufl (v ++ u₂) q'' htgA hgne (List.prefix_append v u₂)
          · have hlsufv : l <:+ v :=
              isSuffix_of_isSuffix_of_length_le hm₁.isSuffix hvsuf (Nat.lt_of_not_ge hvl).le
            have hvne_g : v ≠ v ++ u₂ := by
              intro h
              have := congrArg List.length h
              have hu₂pos := List.length_pos_of_ne_nil hu₂nonempty
              simp only [List.length_append] at this
              omega
            exact (isWellFormed_iff.mp hwf) q l q (v ++ u₂) q'' ht htgA v (List.prefix_append v u₂)
              hvne_g hlsufv
  -- Direction 1: `L(A) ⊆ L(A')`.
  have hrun_to : ∀ s w r rem, rem = [] → r ∈ A.accept → A.RunFrom s w r rem →
      A'.RunFrom s w r [] := by
    intro s w r rem hrem hr h
    induction h with
    | stop s rem _ =>
      subst hrem
      exact RunFrom.stop s [] (A'.noMovePrefix_nil s)
    | @step s s₁ r m w₁ w₂ rem hmove hrest ih =>
      have hrest' : A'.RunFrom s₁ w₂ r [] := ih hrem hr
      by_cases heq : (s, m, s₁) = (q, l, q)
      · rcases Prod.mk.inj heq with ⟨hs, h2⟩
        rcases Prod.mk.inj h2 with ⟨hm, hs₁⟩
        cases hs
        cases hm
        cases hs₁
        -- Since `q ∉ A.accept` and `r ∈ A.accept`, `hrest'` cannot be `stop q []`.
        cases hrest' with
        | stop _ _ _ =>
          exact absurd hr hqnotacc
        | @step _ s₂ _ b w₂₁ w₂₂ _ hm₂ hrest₂ =>
          have hm_merged : A'.IsMove q b (w₁ ++ w₂₁) s₂ := hmerge w₁ w₂₁ b s₂ hmove hm₂
          rw [← List.append_assoc]
          exact RunFrom.step hm_merged hrest₂
      · have hmove' : A'.IsMove s m w₁ s₁ := by
          refine isMove_iff.mpr
            ⟨(mem_transitions_removeTransition A).mpr ⟨heq, hmove.mem_transitions⟩,
              hmove.isSuffix, ?_, ?_⟩
          · intro l' q'' ht' hsuf'
            exact hmove.longest l' q'' ((mem_transitions_removeTransition A).mp ht').2 hsuf'
          · intro u hu hne l' q'' ht'
            exact hmove.no_proper_prefix u hu hne l' q''
              ((mem_transitions_removeTransition A).mp ht').2
        exact RunFrom.step hmove' hrest'
  -- Direction 2: `L(A') ⊆ L(A)`. Every single move `s --[b / w]--> s'` in `A'` can be simulated
  -- by a sequence of moves in `A` (zero or more `(q, l, q)` loops followed by `(q, b, s')`).
  have hsim_move : ∀ s b w s', A'.IsMove s b w s' →
      ∀ v r, A.RunFrom s' v r [] → A.RunFrom s (w ++ v) r [] := by
    intro s b w s' hmove
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      intro v r hrest
      have htbA : (s, b, s') ∈ A.transitions :=
        ((mem_transitions_removeTransition A).mp hmove.mem_transitions).2
      by_cases hsq : s = q
      · subst hsq
        have hne : b ≠ l := hne_l b s' hmove.mem_transitions
        by_cases hhas : ∃ u, u <+: w ∧ u ≠ w ∧ l <:+ u
        · -- Pick the shortest proper prefix `u` of `w` ending in `l`.
          have hex : ∃ k : ℕ, ∃ u, u <+: w ∧ u ≠ w ∧ l <:+ u ∧ u.length = k := by
            obtain ⟨u, hu, hne_u, hsuf_u⟩ := hhas
            exact ⟨u.length, u, hu, hne_u, hsuf_u, rfl⟩
          obtain ⟨u, hu, hne_u, hsuf_u, hulen⟩ := Nat.find_spec hex
          obtain ⟨w₂, hw_eq⟩ := hu
          have hw₂_ne : w₂ ≠ [] := fun h => hne_u (by simpa [h] using hw_eq)
          have hmove_loop : A.IsMove s l u s := by
            refine isMove_iff.mpr ⟨ht, hsuf_u, ?_, ?_⟩
            · intro l' q'' ht' hsuf'
              by_cases heq : (s, l', q'') = (s, l, s)
              · rw [(Prod.mk.inj (Prod.mk.inj heq).2).1]
              · exfalso
                exact hmove.no_proper_prefix u ⟨w₂, hw_eq⟩ hne_u l' q''
                  ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
            · intro x hx hxne l' q'' ht' hsuf'
              by_cases heq : (s, l', q'') = (s, l, s)
              · rcases Prod.mk.inj heq with ⟨_, h2⟩
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                have hxlt : x.length < Nat.find hex := hulen ▸ length_lt_of_isPrefix_ne hx hxne
                have hxpre_w : x <+: w := hx.trans ⟨w₂, hw_eq⟩
                have hxne_w : x ≠ w := by
                  intro h
                  have h1 := length_lt_of_isPrefix_ne hx hxne
                  have h2 := List.IsPrefix.length_le ⟨w₂, hw_eq⟩
                  rw [h] at h1
                  omega
                exact Nat.find_min hex hxlt ⟨x, hxpre_w, hxne_w, hsuf', rfl⟩
              · have hxpre_w : x <+: w := hx.trans ⟨w₂, hw_eq⟩
                have hxne_w : x ≠ w := by
                  intro h
                  have h1 := length_lt_of_isPrefix_ne hx hxne
                  have h2 := List.IsPrefix.length_le ⟨w₂, hw_eq⟩
                  rw [h] at h1
                  omega
                exact hmove.no_proper_prefix x hxpre_w hxne_w l' q''
                  ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
          -- Show `b <:+ w₂` and `A'.IsMove s b w₂ s'`.
          have hbsuf_w₂ : b <:+ w₂ := by
            by_cases hbw₂ : b.length ≤ w₂.length
            · exact isSuffix_of_isSuffix_append_of_length_le (hw_eq.symm ▸ hmove.isSuffix) hbw₂
            · exfalso
              obtain ⟨x, hxne, rfl, hxsuf⟩ := exists_split_of_isSuffix_append_of_length_gt
                (hw_eq.symm ▸ hmove.isSuffix) (Nat.lt_of_not_ge hbw₂)
              by_cases hxl : x.length ≤ l.length
              · exact hno_ov x hxne (isSuffix_of_isSuffix_of_length_le hxsuf hsuf_u hxl)
                  (x ++ w₂) s' htbA hne (List.prefix_append x w₂)
              · have hlsufx : l <:+ x :=
                  isSuffix_of_isSuffix_of_length_le hsuf_u hxsuf (Nat.lt_of_not_ge hxl).le
                have hxne_b : x ≠ x ++ w₂ := by
                  intro h
                  have hlen := congrArg List.length h
                  have hpos := List.length_pos_of_ne_nil hw₂_ne
                  simp only [List.length_append] at hlen
                  omega
                exact (isWellFormed_iff.mp hwf) s l s (x ++ w₂) s' ht htbA x
                  (List.prefix_append x w₂) hxne_b hlsufx
          have hmove₂ : A'.IsMove s b w₂ s' := by
            refine isMove_iff.mpr ⟨hmove.mem_transitions, hbsuf_w₂, ?_, ?_⟩
            · intro l' q'' ht' hsuf'
              exact hmove.longest l' q'' ht' (hw_eq ▸ hsuf'.trans (List.suffix_append u w₂))
            · intro x hx hxne l' q'' ht' hsuf'
              have hux_pre : u ++ x <+: w := by
                obtain ⟨y, hy⟩ := hx
                exact ⟨y, by rw [List.append_assoc, hy, hw_eq]⟩
              have hux_ne : u ++ x ≠ w :=
                fun h => hxne (List.append_cancel_left (h.trans hw_eq.symm))
              exact hmove.no_proper_prefix (u ++ x) hux_pre hux_ne l' q'' ht'
                (hsuf'.trans (List.suffix_append u x))
          have hw₂lt : w₂.length < n := by
            have hupos := List.length_pos_of_ne_nil hmove_loop.word_ne_nil
            have := congrArg List.length hw_eq
            simp only [List.length_append] at this
            omega
          rw [← hw_eq, List.append_assoc]
          exact RunFrom.step hmove_loop (ih w₂.length hw₂lt w₂ hmove₂ rfl v r hrest)
        · -- No proper prefix of `w` ends in `l`: `s --[b / w]--> s'` is directly a move in `A`.
          push Not at hhas
          have hmoveA : A.IsMove s b w s' := by
            refine isMove_iff.mpr ⟨htbA, hmove.isSuffix, ?_, ?_⟩
            · intro l' q'' ht' hsuf'
              by_cases heq : (s, l', q'') = (s, l, s)
              · rcases Prod.mk.inj heq with ⟨_, h2⟩
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                by_contra hgt
                have hbl : b <:+ l' :=
                  isSuffix_of_isSuffix_of_length_le hmove.isSuffix hsuf' (Nat.lt_of_not_ge hgt).le
                exact hno_ov b (A.nonempty_label _ htbA) hbl b s' htbA hne (List.prefix_refl b)
              · exact hmove.longest l' q''
                  ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
            · intro x hx hxne l' q'' ht' hsuf'
              by_cases heq : (s, l', q'') = (s, l, s)
              · rcases Prod.mk.inj heq with ⟨_, h2⟩
                rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                exact hhas x hx hxne hsuf'
              · exact hmove.no_proper_prefix x hx hxne l' q''
                  ((mem_transitions_removeTransition A).mpr ⟨heq, ht'⟩) hsuf'
          exact RunFrom.step hmoveA hrest
      · -- `s ≠ q`: the outgoing transitions of `s` are identical in `A` and `A'`.
        have hmoveA : A.IsMove s b w s' := by
          refine isMove_iff.mpr ⟨htbA, hmove.isSuffix, ?_, ?_⟩
          · intro l' q'' ht' hsuf'
            have hne_t : (s, l', q'') ≠ (q, l, q) := fun h => hsq (Prod.mk.inj h).1
            exact hmove.longest l' q'' ((mem_transitions_removeTransition A).mpr ⟨hne_t, ht'⟩) hsuf'
          · intro x hx hxne l' q'' ht'
            have hne_t : (s, l', q'') ≠ (q, l, q) := fun h => hsq (Prod.mk.inj h).1
            exact hmove.no_proper_prefix x hx hxne l' q''
              ((mem_transitions_removeTransition A).mpr ⟨hne_t, ht'⟩)
        exact RunFrom.step hmoveA hrest
  have hrun_from : ∀ s w r rem, rem = [] → A'.RunFrom s w r rem → A.RunFrom s w r [] := by
    intro s w r rem hrem h
    induction h with
    | stop s rem _ =>
      subst hrem
      exact RunFrom.stop s [] (A.noMovePrefix_nil s)
    | step hmove _ ih =>
      exact hsim_move _ _ _ _ hmove _ _ (ih hrem)
  ext w
  rw [mem_accepts, mem_accepts, removeTransition_start, removeTransition_accept]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, hrun_from _ _ _ [] rfl h⟩,
    fun ⟨r, hr, h⟩ => ⟨r, hr, hrun_to _ _ _ [] rfl hr h⟩⟩

/-! ### Iterative useless-transition removal and Definition 11 (`def:derived-dsa`) -/

/-- Reflexive-transitive closure of removing one useless transition (useless bigger-suffix
transition or useless self-loop) at a time. -/
inductive UselessReduction [DecidableEq α] [DecidableEq σ] : DSA α σ → DSA α σ → Prop
  | refl (A : DSA α σ) : UselessReduction A A
  | step {A B : DSA α σ} {t : σ × List α × σ}
      (hu : A.IsUselessTransition t) (hrest : UselessReduction (A.removeTransition t) B) :
      UselessReduction A B

theorem UselessReduction.trans [DecidableEq α] [DecidableEq σ] {A B C : DSA α σ}
    (h₁ : UselessReduction A B) (h₂ : UselessReduction B C) : UselessReduction A C := by
  induction h₁ with
  | refl _ => exact h₂
  | step hu _ ih => exact UselessReduction.step hu (ih h₂)

/-- Every `UselessReduction` from a well-formed DSA preserves well-formedness, preserves the
accepted language, and does not increase size. -/
theorem UselessReduction.accepts_eq [DecidableEq α] [DecidableEq σ] {A B : DSA α σ}
    (hwf : A.IsWellFormed) (hred : UselessReduction A B) :
    B.accepts = A.accepts ∧ B.IsWellFormed := by
  induction hred with
  | refl A => exact ⟨rfl, hwf⟩
  | @step A B t hu _ ih =>
    have hwf' : (A.removeTransition t).IsWellFormed := A.removeTransition_isWellFormed hwf t
    obtain ⟨hacc, hwfB⟩ := ih hwf'
    refine ⟨hacc.trans ?_, hwfB⟩
    rcases t with ⟨q, l, q'⟩
    rcases hu with hbig | ⟨hqeq, hloop⟩
    · exact bigger_suffix_transitions_useless hbig
    · dsimp only at hqeq
      subst hqeq
      exact removable_self_loop_useless hwf hloop

theorem UselessReduction.size_le [DecidableEq α] [DecidableEq σ] [Fintype σ] {A B : DSA α σ}
    (hred : UselessReduction A B) : B.size ≤ A.size := by
  induction hred with
  | refl _ => exact le_rfl
  | @step A B t hu _ ih =>
    have ht : t ∈ A.transitions := by
      rcases t with ⟨q, l, q'⟩
      rcases hu with h | ⟨hqeq, h⟩
      · exact h.1
      · dsimp only at hqeq
        subst hqeq
        exact h.1
    exact ih.trans (A.removeTransition_size_lt ht).le

/-- Every DSA can be reduced by `UselessReduction` to a DSA with no useless transitions. -/
theorem exists_uselessReduction_no_useless [DecidableEq α] [DecidableEq σ] (A : DSA α σ) :
    ∃ B : DSA α σ, UselessReduction A B ∧ B.HasNoUselessTransitions := by
  classical
  induction hcard : A.transitions.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hno : A.HasNoUselessTransitions
    · exact ⟨A, UselessReduction.refl A, hno⟩
    · unfold HasNoUselessTransitions at hno
      push Not at hno
      obtain ⟨t, ht, hu⟩ := hno
      have hlt : (A.removeTransition t).transitions.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem ht
      obtain ⟨B, hred, hBno⟩ := ih _ hlt (A.removeTransition t) rfl
      exact ⟨B, UselessReduction.step hu hred, hBno⟩

/-- Every DSA admits a language-equivalent well-formed DSA with no useless transitions and at
most the same total size (Section 6). -/
theorem exists_wellFormed_no_useless_le [Fintype σ] (A : DSA α σ) :
    ∃ B : DSA α σ, B.accepts = A.accepts ∧ B.IsWellFormed ∧
      B.HasNoUselessTransitions ∧ B.size ≤ A.size := by
  classical
  obtain ⟨B, hred, hno⟩ := A.toWellFormed.exists_uselessReduction_no_useless
  obtain ⟨hacc, hwf⟩ := hred.accepts_eq A.isWellFormed_toWellFormed
  exact ⟨B, hacc.trans A.accepts_toWellFormed, hwf, hno,
    hred.size_le.trans A.size_toWellFormed_le⟩

end DSA

/-- **Definition 11 (`def:derived-dsa`)**: a DSA `A` (on states `S`) is *derived from* complete
DFA `M` using suffix-tracking set `S` if `A` is obtained from the induced DSA `A_S` by removing
all useless transitions until none remain. -/
def IsDerivedDSA {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    (M : DFA α σ) (S : Set σ) (hst : IsSuffixTrackingSet M S)
    (A : DSA α { q // q ∈ S }) : Prop :=
  DSA.UselessReduction (inducedDSA M S hst.start_mem) A ∧ A.HasNoUselessTransitions

theorem isDerivedDSA_iff {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    {M : DFA α σ} {S : Set σ} {hst : IsSuffixTrackingSet M S}
    {A : DSA α { q // q ∈ S }} :
    IsDerivedDSA M S hst A ↔
      DSA.UselessReduction (inducedDSA M S hst.start_mem) A ∧ A.HasNoUselessTransitions :=
  Iff.rfl

theorem IsDerivedDSA.reduction {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    {M : DFA α σ} {S : Set σ} {hst : IsSuffixTrackingSet M S}
    {A : DSA α { q // q ∈ S }} (h : IsDerivedDSA M S hst A) :
    DSA.UselessReduction (inducedDSA M S hst.start_mem) A :=
  h.1

theorem IsDerivedDSA.no_useless {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    {M : DFA α σ} {S : Set σ} {hst : IsSuffixTrackingSet M S}
    {A : DSA α { q // q ∈ S }} (h : IsDerivedDSA M S hst A) :
    A.HasNoUselessTransitions :=
  h.2

/-- **Theorem 3 (`main.tex:1547-1550`)**: every DSA derived from a complete DFA `M` (via a
suffix-tracking set `S`) is language-equivalent to `M`. -/
theorem derived_dsa_language_equivalent {α : Type u} {σ : Type v} [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ]
    {M : DFA α σ} {S : Set σ} {hst : IsSuffixTrackingSet M S}
    {A : DSA α { q // q ∈ S }} (hder : IsDerivedDSA M S hst A) :
    A.accepts = M.accepts := by
  have hwf : (inducedDSA M S hst.start_mem).IsWellFormed :=
    inducedDSA_isWellFormed hst.start_mem hst.well_formed
  exact (hder.1.accepts_eq hwf).1.trans (suffix_tracking_is_correct hst)

/-! ### Proposition 1 (`prop:dsa-derivable-from-tracking-dfa`, `main.tex:1624-1628`) -/

section Proposition1

variable {α : Type u} {σ : Type v} [DecidableEq α] [DecidableEq σ]

/-- The set `S_A = {(q, ε) | q ∈ Q^A}` of main states in the tracking DFA `M_A`. -/
def trackingMainSet (A : DSA α σ) : Set (DSA.TrackingState A) :=
  Set.range A.trackingMainNil

theorem mem_trackingMainSet (A : DSA α σ) (s : DSA.TrackingState A) :
    s ∈ trackingMainSet A ↔ ∃ q : σ, A.trackingMainNil q = s :=
  Iff.rfl

/-- Canonical equivalence `σ ≃ { s // s ∈ trackingMainSet A }` sending `q` to `(q, ε)`. -/
noncomputable def trackingMainEquiv (A : DSA α σ) : σ ≃ { s // s ∈ trackingMainSet A } where
  toFun q := ⟨A.trackingMainNil q, ⟨q, rfl⟩⟩
  invFun s := s.2.choose
  left_inv q := by
    have h : A.trackingMainNil (⟨q, rfl⟩ : ∃ r, A.trackingMainNil r = A.trackingMainNil q).choose =
        A.trackingMainNil q :=
      (⟨q, rfl⟩ : ∃ r, A.trackingMainNil r = A.trackingMainNil q).choose_spec
    exact A.trackingMainNil_injective h
  right_inv s := Subtype.ext s.2.choose_spec

/-- If `w ≠ []` has no intermediate states in `trackingMainSet A` when run on `M_A` from `(q, ε)`,
then no proper prefix of `w` has a suffix in `A.out q`. -/
private theorem no_proper_prefix_out_of_trackingDFA_mid {A : DSA α σ} (hwf : A.IsWellFormed)
    {q : σ} {w : List α} (hmid : ∀ i, 0 < i → i < w.length →
      A.trackingDFA.evalFrom (A.trackingMainNil q) (w.take i) ∉ trackingMainSet A) :
    ∀ u, u <+: w → u ≠ w → ∀ l q', (q, l, q') ∈ A.transitions → ¬ l <:+ u := by
  intro u hu hne l q' ht hsuf
  have hnot : ¬ A.NoMovePrefix q u := by
    intro hno
    exact (DSA.noMovePrefix_iff.mp hno) u (List.prefix_refl u) l q' ht hsuf
  obtain ⟨u₀, v₀, l₀, q₀, hu_eq, hmove⟩ := A.exists_isMove_prefix_of_not_noMovePrefix hnot
  have hu₀_pre_u : u₀ <+: u := ⟨v₀, hu_eq.symm⟩
  have hu₀_pre : u₀ <+: w := hu₀_pre_u.trans hu
  have hu₀_pos : 0 < u₀.length := List.length_pos_of_ne_nil hmove.word_ne_nil
  have hu₀_lt : u₀.length < w.length :=
    lt_of_le_of_lt hu₀_pre_u.length_le (length_lt_of_isPrefix_ne hu hne)
  have htake : w.take u₀.length = u₀ := by
    obtain ⟨r, rfl⟩ := hu₀_pre
    exact List.take_left
  have heval : A.trackingDFA.evalFrom (A.trackingMainNil q) (w.take u₀.length) =
      A.trackingMainNil q₀ := by
    rw [htake]
    exact A.trackingDFA_evalFrom_of_isMove hwf hmove
  exact hmid u₀.length hu₀_pos hu₀_lt ⟨q₀, heval.symm⟩

/-- Characterization of the endpoint of `M_A` on a word `w ≠ []` from `(q, ε)` with no
intermediate states in `trackingMainSet A`. -/
private theorem trackingDFA_evalFrom_of_mid {A : DSA α σ} (hwf : A.IsWellFormed)
    {q : σ} {w : List α} (hw : w ≠ [])
    (hmid : ∀ i, 0 < i → i < w.length →
      A.trackingDFA.evalFrom (A.trackingMainNil q) (w.take i) ∉ trackingMainSet A) :
    let β := A.longestPrefixSuffix q w
    (∀ q', (q, β, q') ∈ A.transitions →
      A.trackingDFA.evalFrom (A.trackingMainNil q) w = A.trackingMainNil q') ∧
    (∀ hnot : β ∉ A.out q, β ≠ [] →
      A.trackingDFA.evalFrom (A.trackingMainNil q) w =
        .main q ⟨β, (A.mem_outProperPrefixes).mpr ⟨A.longestPrefixSuffix_mem q w, hnot⟩⟩) ∧
    (β = [] → A.trackingDFA.evalFrom (A.trackingMainNil q) w = .copy q) := by
  have hno_pre := no_proper_prefix_out_of_trackingDFA_mid hwf hmid
  refine ⟨?_, ?_, ?_⟩
  · intro q' ht
    have hmove : A.IsMove q (A.longestPrefixSuffix q w) w q' := by
      refine DSA.isMove_iff.mpr ⟨ht, A.longestPrefixSuffix_isSuffix q w, ?_, hno_pre⟩
      intro l' q'' ht' hsuf'
      exact A.longestPrefixSuffix_max q w
        (A.mem_outPrefixes_of_mem_out ((A.mem_out).mpr ⟨q'', ht'⟩)) hsuf'
    exact A.trackingDFA_evalFrom_of_isMove hwf hmove
  · intro hnot hne
    have hno : A.NoMovePrefix q w := DSA.noMovePrefix_iff.mpr fun u hu l q' ht hsuf => by
      by_cases heq : u = w
      · subst heq
        exact hnot (A.longestPrefixSuffix_mem_out_of_isWellFormed hwf ht hsuf)
      · exact hno_pre u hu heq l q' ht hsuf
    rw [A.trackingDFA_evalFrom_of_noMovePrefix hw hno, dite_eq_right hne]
  · intro h0
    have hno : A.NoMovePrefix q w := DSA.noMovePrefix_iff.mpr fun u hu l q' ht hsuf => by
      by_cases heq : u = w
      · subst heq
        have hmem := A.longestPrefixSuffix_mem_out_of_isWellFormed hwf ht hsuf
        rw [h0] at hmem
        obtain ⟨q'', ht''⟩ := (A.mem_out).mp hmem
        exact A.nonempty_label _ ht'' rfl
      · exact hno_pre u hu heq l q' ht hsuf
    rw [A.trackingDFA_evalFrom_of_noMovePrefix hw hno, dite_eq_left h0]

/-- Every nonempty `β ∈ outPrefixes q` of a well-formed DSA `A` is a simple word in `M_A` from
`(q, ε)` modulo `trackingMainSet A`. -/
private theorem isSimpleWord_trackingDFA_of_mem_outPrefixes {A : DSA α σ} (hwf : A.IsWellFormed)
    {q : σ} {β : List α} (hβmem : β ∈ A.outPrefixes q) (hβne : β ≠ []) :
    IsSimpleWord A.trackingDFA (trackingMainSet A)
      (A.trackingMainNil q) (A.trackingDFA.evalFrom (A.trackingMainNil q) β) β := by
  have hno_pre : ∀ u, u <+: β → u ≠ β → ∀ l q', (q, l, q') ∈ A.transitions → ¬ l <:+ u := by
    intro u hu hne l q' ht hsuf
    rcases (A.mem_outPrefixes).mp hβmem with hnil | ⟨l₂, hl₂, hpre₂⟩
    · exact hβne hnil
    · obtain ⟨q₂, ht₂⟩ := (A.mem_out).mp hl₂
      have hu_pre : u <+: l₂ := hu.trans hpre₂
      have hu_ne : u ≠ l₂ := by
        intro h
        have h1 := length_lt_of_isPrefix_ne hu hne
        have h2 := hpre₂.length_le
        rw [h] at h1
        omega
      exact (DSA.isWellFormed_iff.mp hwf) q l q' l₂ q₂ ht ht₂ u hu_pre hu_ne hsuf
  have hstep_i : ∀ i, 0 < i → i < β.length →
      ∃ hmem : β.take i ∈ A.outProperPrefixes q,
        A.trackingDFA.evalFrom (A.trackingMainNil q) (β.take i) = .main q ⟨β.take i, hmem⟩ := by
    intro i hi hilt
    have htake_ne : β.take i ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_take_of_le hilt.le, List.length_nil] at this
      omega
    have htake_pre : β.take i <+: β := List.take_prefix i β
    have htake_ne_β : β.take i ≠ β := by
      intro h
      have := congrArg List.length h
      rw [List.length_take_of_le hilt.le] at this
      omega
    have hno_i : A.NoMovePrefix q (β.take i) := DSA.noMovePrefix_iff.mpr fun u hu l q' ht hsuf => by
      have hu_pre : u <+: β := hu.trans htake_pre
      have hu_ne : u ≠ β := by
        intro h
        have h1 := hu.length_le
        have h2 := List.length_take_of_le hilt.le
        rw [h] at h1
        omega
      exact hno_pre u hu_pre hu_ne l q' ht hsuf
    have hlps_i : A.longestPrefixSuffix q (β.take i) = β.take i :=
      A.longestPrefixSuffix_eq_of_spec q (β.take i) (β.take i)
        (A.mem_outPrefixes_of_isPrefix htake_pre hβmem) (List.suffix_refl _)
        (fun b' _ hsuf' => hsuf'.length_le)
    have hnot_out_i : β.take i ∉ A.out q := by
      intro hm
      obtain ⟨q', ht'⟩ := (A.mem_out).mp hm
      exact hno_pre (β.take i) htake_pre htake_ne_β (β.take i) q' ht' (List.suffix_refl _)
    have hprop : β.take i ∈ A.outProperPrefixes q :=
      (A.mem_outProperPrefixes).mpr ⟨A.mem_outPrefixes_of_isPrefix htake_pre hβmem, hnot_out_i⟩
    refine ⟨hprop, ?_⟩
    rw [A.trackingDFA_evalFrom_of_noMovePrefix htake_ne hno_i,
      dite_eq_right (hlps_i.symm ▸ htake_ne)]
    congr 1
    exact Subtype.ext hlps_i
  have hmid : ∀ i, 0 < i → i < β.length →
      A.trackingDFA.evalFrom (A.trackingMainNil q) (β.take i) ∉ trackingMainSet A := by
    intro i hi hilt ⟨r, hr⟩
    obtain ⟨hprop, heq⟩ := hstep_i i hi hilt
    rw [heq] at hr
    have htw := congrArg DSA.TrackingState.trackedWord hr
    simp only [DSA.trackedWord_trackingMainNil, DSA.trackedWord_main] at htw
    have hlen : (β.take i).length = i := List.length_take_of_le hilt.le
    rw [← htw, List.length_nil] at hlen
    omega
  refine isSimpleWord_iff.mpr ⟨hβne, rfl, hmid, fun i j hij hj heq => ?_⟩
  -- For `0 < i < j < β.length`, the tracked words have distinct lengths `i ≠ j`.
  -- For `i = 0, j < β.length`, `trackedWord` is `[]` vs `β.take j` (length `j > 0`).
  -- For `j = β.length, 0 < i < β.length`, `β.take i` has length `i < β.length`, while
  -- `evalFrom β` has either `isMainNil` (trackedWord `[]`), `copy` (trackedWord `[]`), or
  -- `main q β` (trackedWord `β` of length `β.length ≠ i`).
  by_cases hjlt : j < β.length
  · obtain ⟨_, heqj⟩ := hstep_i j (by omega) hjlt
    rw [heqj] at heq
    by_cases hi0 : i = 0
    · subst hi0
      rw [List.take_zero, DFA.evalFrom_nil] at heq
      have htw := congrArg DSA.TrackingState.trackedWord heq
      simp only [DSA.trackedWord_trackingMainNil, DSA.trackedWord_main] at htw
      have hlen : (β.take j).length = j := List.length_take_of_le hjlt.le
      rw [← htw, List.length_nil] at hlen
      omega
    · obtain ⟨_, heqi⟩ := hstep_i i (Nat.pos_of_ne_zero hi0) (hij.trans hjlt)
      rw [heqi] at heq
      have htw := congrArg DSA.TrackingState.trackedWord heq
      simp only [DSA.trackedWord_main] at htw
      have hlen := congrArg List.length htw
      rw [List.length_take_of_le (hij.trans hjlt).le, List.length_take_of_le hjlt.le] at hlen
      omega
  · have hj_eq : j = β.length := by omega
    subst hj_eq
    refine ⟨?_, rfl⟩
    by_contra hi0
    have hipos : 0 < i := Nat.pos_of_ne_zero hi0
    obtain ⟨_, heqi⟩ := hstep_i i hipos hij
    rw [heqi, List.take_length] at heq
    have hlps_β : A.longestPrefixSuffix q β = β :=
      A.longestPrefixSuffix_eq_of_spec q β β hβmem (List.suffix_refl _)
        (fun b' _ hsuf' => hsuf'.length_le)
    obtain ⟨h_tr, h_not, _⟩ := trackingDFA_evalFrom_of_mid hwf hβne hmid
    by_cases hβout : β ∈ A.out q
    · obtain ⟨q', ht'⟩ := (A.mem_out).mp hβout
      have hβev := h_tr q' (hlps_β.symm ▸ ht')
      rw [hβev] at heq
      have htw := congrArg DSA.TrackingState.trackedWord heq
      simp only [DSA.trackedWord_main, DSA.trackedWord_trackingMainNil] at htw
      have hlen : (β.take i).length = i := List.length_take_of_le hij.le
      rw [htw, List.length_nil] at hlen
      omega
    · have hβev := h_not (hlps_β.symm ▸ hβout) (hlps_β.symm ▸ hβne)
      rw [hβev] at heq
      have htw := congrArg DSA.TrackingState.trackedWord heq
      simp only [DSA.trackedWord_main] at htw
      have hlen := congrArg List.length htw
      rw [List.length_take_of_le hij.le, hlps_β] at hlen
      omega

/-- The set `trackingMainSet A = {(q, ε) | q ∈ Q^A}` is a suffix-tracking set of `A.trackingDFA`
for every well-formed DSA `A`. -/
theorem trackingDFA_isSuffixTrackingSet {A : DSA α σ} (hwf : A.IsWellFormed) :
    IsSuffixTrackingSet A.trackingDFA (trackingMainSet A) where
  start_mem := ⟨A.start, A.trackingDFA_start.symm⟩
  accept_subset := fun s hs => by
    obtain ⟨q, _, hq⟩ := (A.mem_trackingDFA_accept s).mp hs
    exact ⟨q, hq.symm⟩
  suffix_compatible := by
    classical
    rw [allTransitionsSuffixCompatible_iff]
    intro s₁ a
    rw [isSuffixCompatibleTransition_iff]
    by_cases hs₁ : s₁ ∈ trackingMainSet A
    · exact Or.inl hs₁
    by_cases hs₂ : A.trackingDFA.step s₁ a ∈ trackingMainSet A
    · exact Or.inr (Or.inl hs₂)
    right; right
    intro p hp s hsim
    obtain ⟨q, rfl⟩ := hp
    -- Every intermediate state of `s ++ [a]` from `(q, ε)` is outside `S`, and endpoint `s₂ ∉ S`.
    have hmid_sa : ∀ i, 0 < i → i < (s ++ [a]).length →
        A.trackingDFA.evalFrom (A.trackingMainNil q) ((s ++ [a]).take i) ∉ trackingMainSet A := by
      intro i hi hilt
      simp only [List.length_append, List.length_singleton] at hilt
      rw [List.take_append_of_le_length (by omega)]
      by_cases his : i < s.length
      · exact hsim.mid_not_mem i hi his
      · have his_eq : i = s.length := by omega
        subst his_eq
        rw [List.take_length, hsim.evalFrom_eq]
        exact hs₁
    have hsa_ne : s ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil a [])
    have hev_sa : A.trackingDFA.evalFrom (A.trackingMainNil q) (s ++ [a]) =
        A.trackingDFA.step s₁ a := by
      rw [DFA.evalFrom_append_singleton, hsim.evalFrom_eq]
    -- Choose the longest suffix `g` of `s ++ [a]` in `SP((q, ε), S)`.
    let sufs : Finset (List α) :=
      (Finset.range ((s ++ [a]).length + 1)).image fun k => (s ++ [a]).drop k
    have mem_sufs_iff : ∀ u, u ∈ sufs ↔ u <:+ s ++ [a] := by
      intro u
      simp only [sufs, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, _, rfl⟩
        exact List.drop_suffix k (s ++ [a])
      · rintro ⟨p, hp⟩
        refine ⟨p.length, ?_, ?_⟩
        · have := congrArg List.length hp
          simp only [List.length_append] at this ⊢
          omega
        · rw [← hp, List.drop_left]
    let cand : Finset (List α) :=
      sufs.filter fun g =>
        g ∈ simpleWordsFrom A.trackingDFA (trackingMainSet A) (A.trackingMainNil q)
    have hcand_ne : cand.Nonempty := by
      refine ⟨[a], Finset.mem_filter.mpr ⟨(mem_sufs_iff [a]).mpr (List.suffix_append s [a]),
        mem_simpleWordsFrom.mpr ⟨_, isSimpleWord_singleton _ _ _ a⟩⟩⟩
    obtain ⟨g, hgmem, hgmax⟩ := cand.exists_max_image List.length hcand_ne
    simp only [cand, Finset.mem_filter, mem_sufs_iff] at hgmem
    rcases hgmem with ⟨hgsuf, hg_mem⟩
    obtain ⟨qg, hg_sim⟩ := mem_simpleWordsFrom.mp hg_mem
    -- Show `qg = A.trackingDFA.step s₁ a` by comparing `longestPrefixSuffix`.
    set β := A.longestPrefixSuffix q (s ++ [a])
    set βg := A.longestPrefixSuffix q g
    obtain ⟨h_tr_sa, h_not_sa, h_nil_sa⟩ := trackingDFA_evalFrom_of_mid hwf hsa_ne hmid_sa
    obtain ⟨h_tr_g, h_not_g, h_nil_g⟩ := trackingDFA_evalFrom_of_mid hwf hg_sim.ne_nil
      hg_sim.mid_not_mem
    have hβ_not_out : β ∉ A.out q := by
      intro hm
      obtain ⟨r, ht⟩ := (A.mem_out).mp hm
      have := h_tr_sa r ht
      rw [hev_sa] at this
      exact hs₂ ⟨r, this.symm⟩
    have hβg_eq : βg = β := by
      have hle1 : βg.length ≤ β.length :=
        A.longestPrefixSuffix_max q (s ++ [a]) (A.longestPrefixSuffix_mem q g)
          ((A.longestPrefixSuffix_isSuffix q g).trans hgsuf)
      by_cases hβ0 : β = []
      · exact List.eq_nil_of_length_eq_zero (by rw [hβ0, List.length_nil] at hle1; omega) |>.trans
          hβ0.symm
      · have hβ_sim := isSimpleWord_trackingDFA_of_mem_outPrefixes hwf
          (A.longestPrefixSuffix_mem q (s ++ [a])) hβ0
        have hβ_in_cand : β ∈ cand := Finset.mem_filter.mpr
          ⟨(mem_sufs_iff β).mpr (A.longestPrefixSuffix_isSuffix q (s ++ [a])),
            mem_simpleWordsFrom.mpr ⟨_, hβ_sim⟩⟩
        have hβ_le_g : β.length ≤ g.length := hgmax β hβ_in_cand
        have hβ_suf_g : β <:+ g :=
          isSuffix_of_isSuffix_of_length_le (A.longestPrefixSuffix_isSuffix q (s ++ [a])) hgsuf
            hβ_le_g
        have hle2 : β.length ≤ βg.length :=
          A.longestPrefixSuffix_max q g (A.longestPrefixSuffix_mem q (s ++ [a])) hβ_suf_g
        exact eq_of_isSuffix_of_length_eq ((A.longestPrefixSuffix_isSuffix q g).trans hgsuf)
          (A.longestPrefixSuffix_isSuffix q (s ++ [a])) (le_antisymm hle1 hle2)
    have hqg_eq : qg = A.trackingDFA.step s₁ a := by
      rw [← hg_sim.evalFrom_eq, ← hev_sa]
      by_cases hβ0 : β = []
      · rw [h_nil_g (hβg_eq.trans hβ0), h_nil_sa hβ0]
      · have hβg_not_out : A.longestPrefixSuffix q g ∉ A.out q := by
          change βg ∉ A.out q; rw [hβg_eq]; exact hβ_not_out
        have hβg_ne : A.longestPrefixSuffix q g ≠ [] := by
          change βg ≠ []; rw [hβg_eq]; exact hβ0
        rw [h_not_g hβg_not_out hβg_ne, h_not_sa hβ_not_out hβ0]
        congr 1
        exact Subtype.ext hβg_eq
    subst hqg_eq
    refine ⟨g, hg_sim, hgsuf, fun g' hg' hg'suf => ?_⟩
    exact hgmax g' (Finset.mem_filter.mpr ⟨(mem_sufs_iff g').mpr hg'suf, hg'⟩)
  well_formed := by
    rw [isWellFormedSet_iff]
    intro p hp r hr s hsNot l b hl_sim hb_sim hlb
    obtain ⟨q, rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hr
    obtain ⟨h_tr_l, h_not_l, h_nil_l⟩ := trackingDFA_evalFrom_of_mid hwf hl_sim.ne_nil
      hl_sim.mid_not_mem
    obtain ⟨h_tr_b, _, _⟩ := trackingDFA_evalFrom_of_mid hwf hb_sim.ne_nil hb_sim.mid_not_mem
    have hl_out : A.longestPrefixSuffix q l ∈ A.out q := by
      by_contra hnot
      by_cases h0 : A.longestPrefixSuffix q l = []
      · have h1 := h_nil_l h0
        rw [hl_sim.evalFrom_eq, DSA.trackingMainNil_eq] at h1
        cases h1
      · have h1 := h_not_l hnot h0
        rw [hl_sim.evalFrom_eq] at h1
        have htw := congrArg DSA.TrackingState.trackedWord h1
        simp only [DSA.trackedWord_trackingMainNil, DSA.trackedWord_main] at htw
        exact h0 htw.symm
    obtain ⟨q₁, ht₁⟩ := (A.mem_out).mp hl_out
    have hb_out : A.longestPrefixSuffix q b ∈ A.out q :=
      A.longestPrefixSuffix_mem_out_of_isWellFormed hwf ht₁
        ((A.longestPrefixSuffix_isSuffix q l).trans hlb)
    obtain ⟨q₂, ht₂⟩ := (A.mem_out).mp hb_out
    have hbev := h_tr_b q₂ ht₂
    rw [hb_sim.evalFrom_eq] at hbev
    exact hsNot ⟨q₂, hbev.symm⟩

/-- **Proposition 1 (`prop:dsa-derivable-from-tracking-dfa`, `main.tex:1624-1628`)**:
Every well-formed DSA `A` with no useless transitions can be derived from its tracking DFA
`A.trackingDFA` (using `S = trackingMainSet A`, up to the canonical bijection
`trackingMainEquiv A : σ ≃ { s // s ∈ trackingMainSet A }`). -/
theorem dsa_derivable_from_tracking_dfa [Fintype α] [Fintype σ] {A : DSA α σ}
    (hwf : A.IsWellFormed) (hno : A.HasNoUselessTransitions) :
    IsDerivedDSA A.trackingDFA (trackingMainSet A)
      (trackingDFA_isSuffixTrackingSet hwf) (A.reindex (trackingMainEquiv A)) := by
  let hst := trackingDFA_isSuffixTrackingSet hwf
  let I := inducedDSA A.trackingDFA (trackingMainSet A) hst.start_mem
  let A' := A.reindex (trackingMainEquiv A)
  have hA'_no : A'.HasNoUselessTransitions :=
    (DSA.hasNoUselessTransitions_reindex (trackingMainEquiv A)).mpr hno
  -- Every transition of `A'` belongs to `I`.
  have hsub : A'.transitions ⊆ I.transitions := by
    intro ⟨p, l, p'⟩ ht'
    obtain ⟨q, rfl⟩ : ∃ q, trackingMainEquiv A q = p := ⟨(trackingMainEquiv A).symm p, by simp⟩
    obtain ⟨q', rfl⟩ : ∃ q', trackingMainEquiv A q' = p' := ⟨(trackingMainEquiv A).symm p', by simp⟩
    have ht : (q, l, q') ∈ A.transitions := (A.mem_transitions_reindex (trackingMainEquiv A)).mp ht'
    rw [mem_transitions_inducedDSA]
    have hlmem : l ∈ A.outPrefixes q := A.mem_outPrefixes_of_mem_out ((A.mem_out).mpr ⟨q', ht⟩)
    have hsim := isSimpleWord_trackingDFA_of_mem_outPrefixes hwf hlmem (A.nonempty_label _ ht)
    have hev : A.trackingDFA.evalFrom (A.trackingMainNil q) l = A.trackingMainNil q' := by
      obtain ⟨h_tr, _, _⟩ := trackingDFA_evalFrom_of_mid hwf hsim.ne_nil hsim.mid_not_mem
      have hlps : A.longestPrefixSuffix q l = l :=
        A.longestPrefixSuffix_eq_of_spec q l l hlmem (List.suffix_refl _)
          (fun b' _ hsuf' => hsuf'.length_le)
      exact h_tr q' (hlps.symm ▸ ht)
    rw [hev] at hsim
    exact hsim
  -- Helper: any transition `(trackingMainEquiv q, σ, trackingMainEquiv q')` of `I` has
  -- `l = longestPrefixSuffix q σ` satisfying `(q, l, q') ∈ A.transitions`!
  have hI_lps : ∀ q q' : σ, ∀ w : List α,
      (trackingMainEquiv A q, w, trackingMainEquiv A q') ∈ I.transitions →
      (q, A.longestPrefixSuffix q w, q') ∈ A.transitions := by
    intro q q' w hwI
    have hsim := (mem_transitions_inducedDSA A.trackingDFA (trackingMainSet A) hst.start_mem).mp hwI
    have hsim_ev : A.trackingDFA.evalFrom (A.trackingMainNil q) w = A.trackingMainNil q' :=
      hsim.evalFrom_eq
    obtain ⟨h_tr, h_not, h_nil⟩ := trackingDFA_evalFrom_of_mid hwf hsim.ne_nil hsim.mid_not_mem
    have hout : A.longestPrefixSuffix q w ∈ A.out q := by
      by_contra hnot
      by_cases h0 : A.longestPrefixSuffix q w = []
      · have h1 := h_nil h0
        rw [hsim_ev, DSA.trackingMainNil_eq] at h1
        cases h1
      · have h1 := h_not hnot h0
        rw [hsim_ev] at h1
        have htw := congrArg DSA.TrackingState.trackedWord h1
        simp only [DSA.trackedWord_trackingMainNil, DSA.trackedWord_main] at htw
        exact h0 htw.symm
    obtain ⟨r, htr⟩ := (A.mem_out).mp hout
    have h1 := h_tr r htr
    rw [hsim_ev] at h1
    have hqr : q' = r := A.trackingMainNil_injective h1
    subst hqr
    exact htr
  -- Any intermediate DSA `C` with `A'.transitions ⊆ C.transitions ⊆ I.transitions` reduces to `A'`
  -- by removing extra transitions `t ∈ C.transitions \ A'.transitions` one by one as useless
  -- bigger-suffix-transitions!
  have hred_gen : ∀ C : DSA α { s // s ∈ trackingMainSet A },
      C.start = A'.start → C.accept = A'.accept →
      A'.transitions ⊆ C.transitions → C.transitions ⊆ I.transitions →
      DSA.UselessReduction C A' := by
    intro C hstC haccC hAC hCI
    induction hdiff : (C.transitions \ A'.transitions).card using Nat.strong_induction_on
        generalizing C with
    | _ n ih =>
      by_cases h0 : C.transitions \ A'.transitions = ∅
      · have heq : C = A' := by
          apply DSA.ext hstC haccC
          ext t
          constructor
          · intro ht
            by_contra hnot
            have : t ∈ C.transitions \ A'.transitions := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
            rw [h0] at this
            exact Finset.notMem_empty _ this
          · exact fun ht => hAC ht
        rw [heq]
        exact DSA.UselessReduction.refl A'
      · obtain ⟨t, ht_diff⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        rcases t with ⟨p, w, p'⟩
        rcases Finset.mem_sdiff.mp ht_diff with ⟨htC, ht_notA'⟩
        obtain ⟨q, rfl⟩ : ∃ q, trackingMainEquiv A q = p := ⟨(trackingMainEquiv A).symm p, by simp⟩
        obtain ⟨q', rfl⟩ : ∃ q', trackingMainEquiv A q' = p' :=
          ⟨(trackingMainEquiv A).symm p', by simp⟩
        let l := A.longestPrefixSuffix q w
        have htl : (q, l, q') ∈ A.transitions := hI_lps q q' w (hCI htC)
        have htl_A' : (trackingMainEquiv A q, l, trackingMainEquiv A q') ∈ A'.transitions :=
          (A.mem_transitions_reindex (trackingMainEquiv A)).mpr htl
        have htl_C : (trackingMainEquiv A q, l, trackingMainEquiv A q') ∈ C.transitions :=
          hAC htl_A'
        have hl_ne_w : l ≠ w := fun h => ht_notA' (h ▸ htl_A')
        have hu_big : C.IsUselessBiggerSuffixTransition
            (trackingMainEquiv A q) w (trackingMainEquiv A q') := by
          refine ⟨htC, l, hl_ne_w, htl_C, A.longestPrefixSuffix_isSuffix q w, ?_⟩
          intro g p'' htg hlg hgw
          obtain ⟨q'', rfl⟩ : ∃ q'', trackingMainEquiv A q'' = p'' :=
            ⟨(trackingMainEquiv A).symm p'', by simp⟩
          have htg_lps : (q, A.longestPrefixSuffix q g, q'') ∈ A.transitions :=
            hI_lps q q'' g (hCI htg)
          have h1 : l.length ≤ (A.longestPrefixSuffix q g).length :=
            A.longestPrefixSuffix_max q g
              (A.mem_outPrefixes_of_mem_out ((A.mem_out).mpr ⟨q', htl⟩)) hlg
          have h2 : (A.longestPrefixSuffix q g).length ≤ l.length :=
            A.longestPrefixSuffix_max q w (A.longestPrefixSuffix_mem q g)
              ((A.longestPrefixSuffix_isSuffix q g).trans hgw)
          have hleq : A.longestPrefixSuffix q g = l :=
            eq_of_isSuffix_of_length_eq ((A.longestPrefixSuffix_isSuffix q g).trans hgw)
              (A.longestPrefixSuffix_isSuffix q w) (le_antisymm h2 h1)
          rw [hleq] at htg_lps
          exact congrArg (trackingMainEquiv A) (A.deterministic q l q'' q' htg_lps htl)
        let C' := C.removeTransition (trackingMainEquiv A q, w, trackingMainEquiv A q')
        have hAC' : A'.transitions ⊆ C'.transitions := fun x hx =>
          (C.mem_transitions_removeTransition).mpr ⟨fun h => ht_notA' (h ▸ hx), hAC hx⟩
        have hC'I : C'.transitions ⊆ I.transitions := fun x hx =>
          hCI ((C.mem_transitions_removeTransition).mp hx).2
        have hlt : (C'.transitions \ A'.transitions).card < n := by
          rw [← hdiff]
          have hssub : C'.transitions \ A'.transitions ⊂ C.transitions \ A'.transitions := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, ?_⟩
            · rcases Finset.mem_sdiff.mp hx with ⟨hxC', hxnot⟩
              exact Finset.mem_sdiff.mpr ⟨((C.mem_transitions_removeTransition).mp hxC').2, hxnot⟩
            · intro heq
              have : (trackingMainEquiv A q, w, trackingMainEquiv A q') ∈
                  C'.transitions \ A'.transitions := heq ▸ ht_diff
              exact ((C.mem_transitions_removeTransition).mp (Finset.mem_sdiff.mp this).1).1 rfl
          exact Finset.card_lt_card hssub
        exact DSA.UselessReduction.step (Or.inl hu_big)
          (ih _ hlt C' hstC haccC hAC' hC'I rfl)
  have hst_eq : I.start = A'.start := by
    rw [inducedDSA_start, DSA.reindex_start]
    exact Subtype.ext A.trackingDFA_start
  have hacc_eq : I.accept = A'.accept := by
    ext s
    rw [mem_inducedDSA_accept]
    obtain ⟨q, rfl⟩ : ∃ q, trackingMainEquiv A q = s := ⟨(trackingMainEquiv A).symm s, by simp⟩
    rw [DSA.mem_reindex_accept_apply]
    change A.trackingMainNil q ∈ A.trackingDFA.accept ↔ q ∈ A.accept
    rw [DSA.mem_trackingDFA_accept]
    constructor
    · rintro ⟨r, hr, heq⟩
      exact (A.trackingMainNil_injective heq) ▸ hr
    · intro hq
      exact ⟨q, hq, rfl⟩
  exact ⟨hred_gen I hst_eq hacc_eq hsub (fun _ h => h), hA'_no⟩

end Proposition1

end Papers.arxiv_2410_22761
