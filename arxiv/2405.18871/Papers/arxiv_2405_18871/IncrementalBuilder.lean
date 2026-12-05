module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Yong Li, Sven Schewe,
   "DFAMiner: Mining minimal separating DFAs from labelled samples", arXiv:2405.18871,
   https://arxiv.org/abs/2405.18871. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18871.MyhillNerode
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex

import Mathlib.Data.List.Pairwise

/-!
# Lexicographically Ordered Samples and Algorithm 1 Builder (`arXiv:2405.18871`)

Defines lexicographically ordered labelled sample lists and the executable state and procedures
of Algorithm 1 (Appendix A, `main.tex:588-618`) of Dell'Erba, Li, and Schewe,
*DFAMiner: Mining minimal separating DFAs from labelled samples* (`arXiv:2405.18871`).

## Main definitions

- `SampleListSorted`, `sampleOfList`, `LabelledSample.toSortedList`: strictly sorted sample lists.
- `BuilderState`: active state set `Q`, canonical `Register`, labels, and partial transitions.
- `BuilderState.hasChildren`, `BuilderState.lastChild?`, `BuilderState.rule2Equiv`,
  `BuilderState.findEquivInRegister`, `BuilderState.replaceOrRegister`,
  `BuilderState.commonPrefix`, `BuilderState.addSuffix`, `BuilderState.processSample`,
  `BuilderState.runAlgorithm1`, and `BuilderState.toPartial3DFA`.
-/

public section

namespace Papers.arxiv_2405_18871

universe u

section LexHelpers

variable {α : Type u} [LinearOrder α]

/-- Every prefix of a word is lexicographically `≤` the word. -/
theorem list_le_of_prefix {x u : List α} (h : x <+: u) : x ≤ u := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil => exact le_refl []
    | cons a t => exact le_of_lt (List.Lex.nil : ([] : List α) < a :: t)
  | cons a x ih =>
    rcases h with ⟨r, rfl⟩
    exact List.cons_le_cons a (ih (List.prefix_append x r))

/-- Key lexicographic lemma (Appendix A, `main.tex:569-572`): if `x ≤ u`, `x <+: v`, and `u < v`,
then `x <+: u`. -/
theorem list_prefix_of_le_of_prefix_of_lt {x u v : List α}
    (hxu : x ≤ u) (hxv : x <+: v) (huv : u < v) : x <+: u := by
  induction x generalizing u v with
  | nil => exact List.nil_prefix
  | cons a x ih =>
    rcases hxv with ⟨r, rfl⟩
    cases u with
    | nil =>
      have hlt : ([] : List α) < a :: x := List.Lex.nil
      exact absurd (lt_of_le_of_lt hxu hlt) (lt_irrefl _)
    | cons b u =>
      have hab : a ≤ b := by
        rcases eq_or_lt_of_le hxu with heq | hlt
        · exact le_of_eq (List.cons.inj heq).1
        · exact List.head_le_of_lt hlt
      have hba : b ≤ a := List.head_le_of_lt huv
      have hEq : a = b := le_antisymm hab hba
      subst hEq
      have hxu' : x ≤ u := by
        rcases eq_or_lt_of_le hxu with heq | hlt
        · exact le_of_eq (List.cons.inj heq).2
        · exact le_of_lt (List.lex_cons_iff.mp hlt)
      have huv' : u < x ++ r := List.lex_cons_iff.mp huv
      have hpre := ih hxu' (List.prefix_append x r) huv'
      rcases hpre with ⟨s, hs⟩
      exact ⟨s, by simp only [List.cons_append, hs]⟩

/-- Appending a non-empty suffix strictly increases a word in lexicographic order. -/
theorem list_lt_append_cons (x : List α) (a : α) (y : List α) : x < x ++ a :: y := by
  induction x with
  | nil => exact List.Lex.nil
  | cons b x ih => exact List.Lex.cons ih

/-- If `x ++ b :: y₁ < x ++ a :: y₂` lexicographically, then `b ≤ a`. -/
theorem list_head_le_of_append_lt {x y₁ y₂ : List α} {a b : α}
    (h : x ++ b :: y₁ < x ++ a :: y₂) : b ≤ a := by
  induction x with
  | nil => exact List.head_le_of_lt h
  | cons c x ih => exact ih (List.lex_cons_iff.mp h)

end LexHelpers

section SampleLists

variable {α : Type u} [LinearOrder α]

/-- A list of labelled samples `(word, isPositive)` sorted strictly in lexicographic order. -/
@[expose] def SampleListSorted (U : List (List α × Bool)) : Prop :=
  (U.map Prod.fst).Pairwise (· < ·)

theorem sampleListSorted_iff (U : List (List α × Bool)) :
    SampleListSorted U ↔ (U.map Prod.fst).Pairwise (· < ·) := Iff.rfl

theorem sampleListSorted_nil : SampleListSorted ([] : List (List α × Bool)) :=
  List.Pairwise.nil

theorem sampleListSorted_append_iff {U₁ U₂ : List (List α × Bool)} :
    SampleListSorted (U₁ ++ U₂) ↔
      SampleListSorted U₁ ∧ SampleListSorted U₂ ∧
        ∀ p ∈ U₁, ∀ q ∈ U₂, p.1 < q.1 := by
  simp only [SampleListSorted, List.map_append, List.pairwise_append, List.mem_map]
  constructor
  · rintro ⟨h1, h2, h12⟩
    exact ⟨h1, h2, fun p hp q hq ↦ h12 p.1 ⟨p, hp, rfl⟩ q.1 ⟨q, hq, rfl⟩⟩
  · rintro ⟨h1, h2, h12⟩
    refine ⟨h1, h2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact h12 p hp q hq

theorem sampleListSorted_unique_label {U : List (List α × Bool)} (hU : SampleListSorted U)
    {w : List α} {b₁ b₂ : Bool} (h₁ : (w, b₁) ∈ U) (h₂ : (w, b₂) ∈ U) : b₁ = b₂ := by
  induction U with
  | nil => cases h₁
  | cons p U ih =>
    simp only [SampleListSorted, List.map_cons, List.pairwise_cons, List.mem_map] at hU
    rcases hU with ⟨hhead, htail⟩
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · have h12 := h₁.trans h₂.symm
      exact (Prod.mk.inj h12).2
    · exfalso
      have hlt := hhead w ⟨(w, b₂), h₂, rfl⟩
      rw [← h₁] at hlt
      exact lt_irrefl w hlt
    · exfalso
      have hlt := hhead w ⟨(w, b₁), h₁, rfl⟩
      rw [← h₂] at hlt
      exact lt_irrefl w hlt
    · exact ih htail h₁ h₂

/-- Convert a strictly sorted list of labelled samples into a `LabelledSample`. -/
@[expose] def sampleOfList (U : List (List α × Bool)) (hU : SampleListSorted U) :
    LabelledSample α where
  pos := ((U.filter (fun p ↦ p.2)).map Prod.fst).toFinset
  neg := ((U.filter (fun p ↦ !p.2)).map Prod.fst).toFinset
  disjoint := by
    rw [Finset.disjoint_left]
    intro w hpos hneg
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hpos hneg
    rcases hpos with ⟨⟨w₁, b₁⟩, ⟨h1, hb1⟩, rfl⟩
    rcases hneg with ⟨⟨w₂, b₂⟩, ⟨h2, hb2⟩, hw⟩
    dsimp only at hb1 hb2 hw
    subst hw
    have hb : b₁ = b₂ := sampleListSorted_unique_label hU h1 h2
    rw [← hb, hb1] at hb2
    cases hb2

theorem mem_sampleOfList_pos {U : List (List α × Bool)} (hU : SampleListSorted U) (w : List α) :
    w ∈ (sampleOfList U hU).pos ↔ (w, true) ∈ U := by
  simp only [sampleOfList, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨w', b'⟩, ⟨hm, hb⟩, rfl⟩
    dsimp only at hb
    subst hb
    exact hm
  · intro hm
    exact ⟨(w, true), ⟨hm, rfl⟩, rfl⟩

theorem mem_sampleOfList_neg {U : List (List α × Bool)} (hU : SampleListSorted U) (w : List α) :
    w ∈ (sampleOfList U hU).neg ↔ (w, false) ∈ U := by
  simp only [sampleOfList, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨w', b'⟩, ⟨hm, hb⟩, rfl⟩
    dsimp only at hb
    have hf : b' = false := by cases b' <;> simp_all
    subst hf
    exact hm
  · intro hm
    exact ⟨(w, false), ⟨hm, rfl⟩, rfl⟩

theorem mem_sampleOfList_words {U : List (List α × Bool)} (hU : SampleListSorted U) (w : List α) :
    w ∈ (sampleOfList U hU).words ↔ ∃ b : Bool, (w, b) ∈ U := by
  rw [LabelledSample.mem_words, mem_sampleOfList_pos, mem_sampleOfList_neg]
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb

theorem classify_sampleOfList_append_singleton {U : List (List α × Bool)} {u : List α} {b : Bool}
    (hU : SampleListSorted (U ++ [(u, b)])) (w : List α) :
    (sampleOfList (U ++ [(u, b)]) hU).classify w =
      if w = u then ThreeVal.ofBool b
      else (sampleOfList U (sampleListSorted_append_iff.mp hU).1).classify w := by
  have hprev := (sampleListSorted_append_iff.mp hU).1
  by_cases hwu : w = u
  · subst hwu
    simp only [↓reduceIte]
    cases b
    · simp only [ThreeVal.ofBool_false]
      rw [LabelledSample.classify_eq_reject_iff, mem_sampleOfList_neg]
      simp
    · simp only [ThreeVal.ofBool_true]
      rw [LabelledSample.classify_eq_accept_iff, mem_sampleOfList_pos]
      simp
  · simp only [hwu, ↓reduceIte]
    cases hcl : (sampleOfList U hprev).classify w with
    | accept =>
      rw [LabelledSample.classify_eq_accept_iff, mem_sampleOfList_pos] at hcl ⊢
      exact List.mem_append_left _ hcl
    | reject =>
      rw [LabelledSample.classify_eq_reject_iff, mem_sampleOfList_neg] at hcl ⊢
      exact List.mem_append_left _ hcl
    | dontCare =>
      rw [LabelledSample.classify_eq_dontCare_iff, mem_sampleOfList_pos, mem_sampleOfList_neg]
        at hcl ⊢
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, not_or, not_and]
      exact ⟨⟨hcl.1, fun h _ ↦ hwu h⟩, ⟨hcl.2, fun h _ ↦ hwu h⟩⟩

/-- Sort an arbitrary `LabelledSample α` into its unique strictly lexicographically ordered list
of labelled samples (Section 3.1, `main.tex:281`). -/
@[expose] def LabelledSample.toSortedList (S : LabelledSample α) : List (List α × Bool) :=
  (S.words.sort (· ≤ ·)).map (fun w ↦ (w, decide (w ∈ S.pos)))

theorem LabelledSample.toSortedList_sorted (S : LabelledSample α) :
    SampleListSorted S.toSortedList := by
  unfold SampleListSorted toSortedList
  rw [List.map_map]
  have hcomp : (Prod.fst ∘ fun w : List α ↦ (w, decide (w ∈ S.pos))) = id := rfl
  rw [hcomp, List.map_id]
  have hle : (S.words.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S.words (· ≤ ·)
  have hnd : (S.words.sort (· ≤ ·)).Nodup := Finset.sort_nodup S.words (· ≤ ·)
  exact (hle.and hnd).imp (fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2)

theorem LabelledSample.sampleOfList_toSortedList (S : LabelledSample α) :
    sampleOfList S.toSortedList S.toSortedList_sorted = S := by
  ext w
  · rw [mem_sampleOfList_pos]
    simp only [toSortedList, List.mem_map, Prod.mk.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨w', _, rfl, hp⟩; exact hp
    · intro hp
      exact ⟨w, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hp), rfl, hp⟩
  · rw [mem_sampleOfList_neg]
    simp only [toSortedList, List.mem_map, Prod.mk.injEq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨w', hw', rfl, hnp⟩
      have hmem : w' ∈ S.words := (Finset.mem_sort (· ≤ ·)).mp hw'
      rw [LabelledSample.mem_words] at hmem
      exact hmem.resolve_left hnp
    · intro hn
      exact ⟨w, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ hn), rfl,
        Finset.disjoint_right.mp S.disjoint hn⟩

end SampleLists

/-- Mutable-style state of Algorithm 1 (`main.tex:588-618`): active state set `states` (with
initial state `0`), fresh ID counter `nextId`, canonical representative set `register`,
state labels `label`, and partial transitions `trans`. -/
@[ext]
structure BuilderState (α : Type u) where
  /-- Next fresh state identifier (`≥ 1`; `0` is the initial state `ι`). -/
  nextId : ℕ
  /-- Currently active state identifiers `Q`. -/
  states : Finset ℕ
  /-- Set `Register ⊆ Q` of finalized canonical representative states. -/
  register : Finset ℕ
  /-- Three-valued classification label of each state. -/
  label : ℕ → ThreeVal
  /-- Partial deterministic transition table `δ : Q × α ⇀ Q`. -/
  trans : ℕ → α → Option ℕ

namespace BuilderState

section Basic

variable {α : Type u}

/-- Initial single-state builder `P₀` with initial state `0`, empty transitions, and empty
`Register` (`main.tex:561, 592`). -/
@[expose, simps] def init : BuilderState α where
  nextId := 1
  states := {0}
  register := ∅
  label := fun _ ↦ .dontCare
  trans := fun _ _ ↦ none

/-- Partial word evaluation from a state `q` in `st`. -/
@[expose] def evalFrom? (st : BuilderState α) (q : ℕ) : List α → Option ℕ
  | [] => some q
  | a :: w => (st.trans q a).bind (fun q' ↦ st.evalFrom? q' w)

@[simp] theorem evalFrom?_nil (st : BuilderState α) (q : ℕ) : st.evalFrom? q [] = some q := rfl

@[simp] theorem evalFrom?_cons (st : BuilderState α) (q : ℕ) (a : α) (w : List α) :
    st.evalFrom? q (a :: w) = (st.trans q a).bind (fun q' ↦ st.evalFrom? q' w) := rfl

theorem evalFrom?_append (st : BuilderState α) (q : ℕ) (x y : List α) :
    st.evalFrom? q (x ++ y) = (st.evalFrom? q x).bind (fun q' ↦ st.evalFrom? q' y) := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    simp only [List.cons_append, evalFrom?_cons]
    cases st.trans q a with
    | none => rfl
    | some q' => exact ih q'

/-- Partial word evaluation from the initial state `0`. -/
@[expose] def eval? (st : BuilderState α) (w : List α) : Option ℕ :=
  st.evalFrom? 0 w

theorem eval?_eq_evalFrom? (st : BuilderState α) (w : List α) :
    st.eval? w = st.evalFrom? 0 w := rfl

@[simp] theorem eval?_nil (st : BuilderState α) : st.eval? [] = some 0 := rfl

@[simp] theorem eval?_cons (st : BuilderState α) (a : α) (w : List α) :
    st.eval? (a :: w) = (st.trans 0 a).bind (fun q' ↦ st.evalFrom? q' w) := rfl

/-- Classification of a word starting from state `q`. -/
@[expose] def classifyFrom (st : BuilderState α) (q : ℕ) (w : List α) : ThreeVal :=
  (st.evalFrom? q w).elim .dontCare st.label

theorem classifyFrom_eq_elim (st : BuilderState α) (q : ℕ) (w : List α) :
    st.classifyFrom q w = (st.evalFrom? q w).elim .dontCare st.label := rfl

@[simp] theorem classifyFrom_nil (st : BuilderState α) (q : ℕ) :
    st.classifyFrom q [] = st.label q := rfl

theorem classifyFrom_cons (st : BuilderState α) (q : ℕ) (a : α) (w : List α) :
    st.classifyFrom q (a :: w) =
      match st.trans q a with
      | none => .dontCare
      | some q' => st.classifyFrom q' w := by
  unfold classifyFrom
  rw [evalFrom?_cons]
  cases st.trans q a <;> rfl

theorem classifyFrom_append (st : BuilderState α) (q : ℕ) (x y : List α) :
    st.classifyFrom q (x ++ y) =
      match st.evalFrom? q x with
      | none => .dontCare
      | some q' => st.classifyFrom q' y := by
  unfold classifyFrom
  rw [evalFrom?_append]
  cases st.evalFrom? q x <;> rfl

/-- Classification of a word from the initial state `0`. -/
@[expose] def classify (st : BuilderState α) (w : List α) : ThreeVal :=
  st.classifyFrom 0 w

theorem classify_eq_classifyFrom (st : BuilderState α) (w : List α) :
    st.classify w = st.classifyFrom 0 w := rfl

@[simp] theorem classify_nil (st : BuilderState α) : st.classify [] = st.label 0 := rfl

theorem classify_append (st : BuilderState α) (x y : List α) :
    st.classify (x ++ y) =
      match st.eval? x with
      | none => .dontCare
      | some q' => st.classifyFrom q' y :=
  st.classifyFrom_append 0 x y

/-- Auxiliary walk computing `(common_prefix, last_state, remaining_suffix)` from state `p`. -/
@[expose] def commonPrefixAux (st : BuilderState α) (p : ℕ) :
    List α → List α × ℕ × List α
  | [] => ([], p, [])
  | a :: rest =>
    match st.trans p a with
    | some r =>
      let res := commonPrefixAux st r rest
      (a :: res.1, res.2.1, res.2.2)
    | none => ([], p, a :: rest)

/-- `common_prefix(u)` from Algorithm 1 (`main.tex:594-596`), returning `(x, δ(ι, x), y)` where
`u = x ++ y` and `x` is the longest prefix of `u` with a defined run in `st`. -/
@[expose] def commonPrefix (st : BuilderState α) (u : List α) : List α × ℕ × List α :=
  commonPrefixAux st 0 u

theorem commonPrefixAux_spec (st : BuilderState α) (p : ℕ) (u : List α) :
    let res := commonPrefixAux st p u
    res.1 ++ res.2.2 = u ∧
    st.evalFrom? p res.1 = some res.2.1 ∧
    (res.2.2 = [] ∨ ∃ a y', res.2.2 = a :: y' ∧ st.trans res.2.1 a = none) := by
  induction u generalizing p with
  | nil => simp [commonPrefixAux]
  | cons a rest ih =>
    simp only [commonPrefixAux]
    cases h : st.trans p a with
    | none => exact ⟨rfl, rfl, Or.inr ⟨a, rest, rfl, h⟩⟩
    | some r =>
      rcases ih r with ⟨happ, heval, hrem⟩
      refine ⟨?_, ?_, hrem⟩
      · simpa only [List.cons_append] using congrArg (a :: ·) happ
      · rw [evalFrom?_cons, h, Option.bind_some]
        exact heval

/-- `add_suffix(p, y)` from Algorithm 1 (`main.tex:584, 600`): creates a fresh chain from `p` over
suffix `y` and assigns label `ofBool b` to the final state. -/
@[expose] def addSuffix [DecidableEq α] (st : BuilderState α) (p : ℕ) :
    List α → Bool → BuilderState α
  | [], b =>
    { st with label := fun s ↦ if s = p then ThreeVal.ofBool b else st.label s }
  | a :: rest, b =>
    let r := st.nextId
    let st₁ : BuilderState α :=
      { nextId := r + 1
        states := insert r st.states
        register := st.register
        label := st.label
        trans := fun s c ↦ if s = p ∧ c = a then some r else st.trans s c }
    addSuffix st₁ r rest b

theorem addSuffix_nil [DecidableEq α] (st : BuilderState α) (p : ℕ) (b : Bool) :
    st.addSuffix p [] b =
      { st with label := fun s ↦ if s = p then ThreeVal.ofBool b else st.label s } := rfl

theorem addSuffix_cons [DecidableEq α] (st : BuilderState α) (p : ℕ) (a : α) (rest : List α)
    (b : Bool) :
    st.addSuffix p (a :: rest) b =
      addSuffix
        { nextId := st.nextId + 1
          states := insert st.nextId st.states
          register := st.register
          label := st.label
          trans := fun s c ↦ if s = p ∧ c = a then some st.nextId else st.trans s c }
        st.nextId rest b := rfl

/-- Convert a well-formed `BuilderState` into a `Partial3DFA` on `{q // q ∈ st.states}`. -/
@[expose] def toPartial3DFA (st : BuilderState α) (h0 : 0 ∈ st.states) :
    Partial3DFA α {q : ℕ // q ∈ st.states} where
  start := ⟨0, h0⟩
  step q a :=
    match st.trans q.1 a with
    | some r => if hr : r ∈ st.states then some ⟨r, hr⟩ else none
    | none => none
  output q := st.label q.1

theorem toPartial3DFA_evalFrom? (st : BuilderState α) (h0 : 0 ∈ st.states)
    (hclosed : ∀ q ∈ st.states, ∀ a r, st.trans q a = some r → r ∈ st.states)
    (q : {q : ℕ // q ∈ st.states}) (w : List α) :
    ((st.toPartial3DFA h0).evalFrom? q w).map Subtype.val = st.evalFrom? q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [Partial3DFA.evalFrom?_cons, evalFrom?_cons]
    change ((match st.trans q.1 a with
      | some r => if hr : r ∈ st.states then some (⟨r, hr⟩ : {q // q ∈ st.states}) else none
      | none => none).bind (fun q' ↦ (st.toPartial3DFA h0).evalFrom? q' w)).map Subtype.val = _
    cases h : st.trans q.1 a with
    | none => rfl
    | some r =>
      have hr : r ∈ st.states := hclosed q.1 q.2 a r h
      simp only [hr, ↓reduceDIte, Option.bind_some]
      exact ih ⟨r, hr⟩

theorem toPartial3DFA_classifyFrom (st : BuilderState α) (h0 : 0 ∈ st.states)
    (hclosed : ∀ q ∈ st.states, ∀ a r, st.trans q a = some r → r ∈ st.states)
    (q : {q : ℕ // q ∈ st.states}) (w : List α) :
    (st.toPartial3DFA h0).classifyFrom q w = st.classifyFrom q.1 w := by
  rw [Partial3DFA.classifyFrom_eq_elim, classifyFrom_eq_elim]
  have h := toPartial3DFA_evalFrom? st h0 hclosed q w
  cases hev : (st.toPartial3DFA h0).evalFrom? q w with
  | none => rw [hev] at h; rw [← h]; rfl
  | some r => rw [hev] at h; rw [← h]; rfl

theorem toPartial3DFA_classify (st : BuilderState α) (h0 : 0 ∈ st.states)
    (hclosed : ∀ q ∈ st.states, ∀ a r, st.trans q a = some r → r ∈ st.states)
    (w : List α) :
    (st.toPartial3DFA h0).classify w = st.classify w :=
  toPartial3DFA_classifyFrom st h0 hclosed ⟨0, h0⟩ w

end Basic

section Ordered

variable {α : Type u} [Fintype α] [LinearOrder α]

/-- Outgoing transition letters of state `p`. -/
@[expose] def outLetters (st : BuilderState α) (p : ℕ) : Finset α :=
  Finset.univ.filter (fun a : α ↦ (st.trans p a).isSome)

/-- `has_children(p)` from Algorithm 1 (`main.tex:597, 607`). -/
@[expose] def hasChildren (st : BuilderState α) (p : ℕ) : Bool :=
  decide (st.outLetters p).Nonempty

omit [LinearOrder α] in
theorem hasChildren_eq_true_iff (st : BuilderState α) (p : ℕ) :
    st.hasChildren p = true ↔ ∃ a : α, ∃ r : ℕ, st.trans p a = some r := by
  rw [hasChildren, decide_eq_true_eq]
  simp only [Finset.Nonempty, outLetters, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.isSome_iff_exists]

omit [LinearOrder α] in
theorem hasChildren_eq_false_iff (st : BuilderState α) (p : ℕ) :
    st.hasChildren p = false ↔ ∀ a : α, st.trans p a = none := by
  rw [Bool.eq_false_iff, ne_eq, hasChildren_eq_true_iff]
  push Not
  constructor
  · intro h a
    cases ha : st.trans p a with
    | none => rfl
    | some r => exact absurd ha (h a r)
  · intro h a r ha
    rw [h a] at ha
    cases ha

/-- `last_child(p)` from Algorithm 1 (`main.tex:606`): returns the maximal outgoing letter `a`
of `p` together with its target state `δ(p, a)`. -/
@[expose] def lastChild? (st : BuilderState α) (p : ℕ) : Option (α × ℕ) :=
  if h : (st.outLetters p).Nonempty then
    let a := (st.outLetters p).max' h
    (st.trans p a).map (fun r ↦ (a, r))
  else
    none

theorem lastChild?_eq_some_of_max (st : BuilderState α) {p : ℕ} {a : α} {r : ℕ}
    (ha : st.trans p a = some r)
    (hmax : ∀ c : α, (st.trans p c).isSome → c ≤ a) :
    st.lastChild? p = some (a, r) := by
  have hmem : a ∈ st.outLetters p := by
    simp [outLetters, ha]
  have hne : (st.outLetters p).Nonempty := ⟨a, hmem⟩
  have hmaxEq : (st.outLetters p).max' hne = a := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro c hc
      simp only [outLetters, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hmax c hc
    · exact Finset.le_max' _ a hmem
  simp only [lastChild?, hne, ↓reduceDIte, hmaxEq, ha, Option.map_some]

/-- Rule 2' state equivalence (`main.tex:268, 610`): same acceptance status and identical outgoing
transition map. -/
@[expose] def rule2Equiv (st : BuilderState α) (q r : ℕ) : Bool :=
  decide (st.label q = st.label r ∧ ∀ a : α, st.trans q a = st.trans r a)

omit [LinearOrder α] in
theorem rule2Equiv_eq_true_iff (st : BuilderState α) (q r : ℕ) :
    st.rule2Equiv q r = true ↔ st.label q = st.label r ∧ ∀ a : α, st.trans q a = st.trans r a := by
  simp only [rule2Equiv, decide_eq_true_eq]

/-- Lookup of an equivalent representative `q ∈ Register` by Rule 2' (`main.tex:610`). -/
@[expose] def findEquivInRegister (st : BuilderState α) (r : ℕ) : Option ℕ :=
  let cand := st.register.filter (fun q ↦ st.rule2Equiv q r)
  if h : cand.Nonempty then some (cand.min' h) else none

omit [LinearOrder α] in
theorem findEquivInRegister_eq_some_iff (st : BuilderState α) {r q : ℕ}
    (h : st.findEquivInRegister r = some q) :
    q ∈ st.register ∧ st.label q = st.label r ∧ ∀ a : α, st.trans q a = st.trans r a := by
  unfold findEquivInRegister at h
  dsimp only at h
  split_ifs at h with hne
  simp only [Option.some.injEq] at h
  have hmem := Finset.min'_mem _ hne
  rw [h, Finset.mem_filter] at hmem
  exact ⟨hmem.1, (rule2Equiv_eq_true_iff st q r).mp hmem.2⟩

omit [LinearOrder α] in
theorem findEquivInRegister_eq_none_iff (st : BuilderState α) (r : ℕ) :
    st.findEquivInRegister r = none ↔
      ∀ q ∈ st.register, ¬ (st.label q = st.label r ∧ ∀ a : α, st.trans q a = st.trans r a) := by
  unfold findEquivInRegister
  dsimp only
  split_ifs with hne
  · constructor
    · intro h; cases h
    · intro hall
      rcases hne with ⟨q, hq⟩
      rw [Finset.mem_filter] at hq
      exact absurd ((rule2Equiv_eq_true_iff st q r).mp hq.2) (hall q hq.1)
  · constructor
    · intro _ q hq heq
      apply hne
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, (rule2Equiv_eq_true_iff st q r).mpr heq⟩⟩
    · intro _; rfl

/-- Bounded-fuel recursive helper for `replace_or_register` (`main.tex:605-616`). -/
@[expose] def replaceOrRegisterAux : ℕ → BuilderState α → ℕ → BuilderState α
  | 0, st, _ => st
  | fuel + 1, st, p =>
    match st.lastChild? p with
    | none => st
    | some (a, r) =>
      let st₁ := if st.hasChildren r then replaceOrRegisterAux fuel st r else st
      match st₁.findEquivInRegister r with
      | some q =>
        { st₁ with
          states := st₁.states.erase r
          trans := fun s c ↦ if s = p ∧ c = a then some q else st₁.trans s c }
      | none =>
        { st₁ with register := insert r st₁.register }

theorem replaceOrRegisterAux_succ (fuel : ℕ) (st : BuilderState α) (p : ℕ) :
    replaceOrRegisterAux (fuel + 1) st p =
      match st.lastChild? p with
      | none => st
      | some (a, r) =>
        let st₁ := if st.hasChildren r then replaceOrRegisterAux fuel st r else st
        match st₁.findEquivInRegister r with
        | some q =>
          { st₁ with
            states := st₁.states.erase r
            trans := fun s c ↦ if s = p ∧ c = a then some q else st₁.trans s c }
        | none =>
          { st₁ with register := insert r st₁.register } := rfl

/-- `replace_or_register(p)` (`main.tex:605-616`), using `st.states.card` as fuel (always
sufficient on acyclic graphs). -/
@[expose] def replaceOrRegister (st : BuilderState α) (p : ℕ) : BuilderState α :=
  replaceOrRegisterAux st.states.card st p

theorem replaceOrRegister_eq_aux (st : BuilderState α) (p : ℕ) :
    st.replaceOrRegister p = replaceOrRegisterAux st.states.card st p := rfl

/-- One loop iteration of Algorithm 1 (`main.tex:593-601`). -/
@[expose] def processSample (st : BuilderState α) (sample : List α × Bool) : BuilderState α :=
  let res := st.commonPrefix sample.1
  let p := res.2.1
  let y := res.2.2
  let st₁ := if st.hasChildren p then st.replaceOrRegister p else st
  st₁.addSuffix p y sample.2

theorem processSample_eq (st : BuilderState α) (sample : List α × Bool) :
    st.processSample sample =
      let res := st.commonPrefix sample.1
      let st₁ := if st.hasChildren res.2.1 then st.replaceOrRegister res.2.1 else st
      st₁.addSuffix res.2.1 res.2.2 sample.2 := rfl

/-- Full Algorithm 1 (`main.tex:588-618`): processes sorted sample list `U` and finalizes the
last path via `replace_or_register(ι)` when `ι` has children. -/
@[expose] def runAlgorithm1 (U : List (List α × Bool)) : BuilderState α :=
  let st := U.foldl processSample init
  if st.hasChildren 0 then st.replaceOrRegister 0 else st

theorem runAlgorithm1_eq (U : List (List α × Bool)) :
    runAlgorithm1 U =
      let st := U.foldl processSample init
      if st.hasChildren 0 then st.replaceOrRegister 0 else st := rfl

end Ordered

end BuilderState

end Papers.arxiv_2405_18871
