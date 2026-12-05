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

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import TauCeti.Computability.DFAO

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Infix

/-!
# Core Definitions for DFAMiner (`arXiv:2405.18871`)

Core mathematical definitions from Sections 2 and 3 of Dell'Erba, Li, and Schewe,
*DFAMiner: Mining minimal separating DFAs from labelled samples* (`arXiv:2405.18871`).

## Main definitions

- `ThreeVal`: three-valued classification labels `{+, -, ?}`.
- `LabelledSample`: a finite consistent sample pair `S = (S⁺, S⁻)` with classification function,
  prefix set `prefixes`, and Myhill–Nerode equivalence relation `sampleEquiv` (`∼_S`).
- `Partial3DFA`: partial deterministic three-valued finite automaton `(Q, ι, δ, F, R)` with bridge
  `toDFAO` to `TauCeti.DFAO` and regularity of its accepted/rejected languages via
  `Mathlib.Computability.DFA`.
- `IsSeparatingDFA` and `IsMinimalSeparatingDFA`: separating and minimal separating complete DFAs
  on Mathlib's `DFA`.
- `Multi3DFA` and `Multi3DFA.ofPair`: multi-initial partial 3-valued transition systems and double
  DFAs (dDFAs) combining `D⁺` and `D⁻` with disjoint state spaces.
-/

public section

namespace Papers.arxiv_2405_18871

universe u v w

/-- Three-valued classification output `{+, -, ?}` for labelled samples and 3DFAs. -/
inductive ThreeVal : Type
  | accept : ThreeVal
  | reject : ThreeVal
  | dontCare : ThreeVal
  deriving DecidableEq, Repr

namespace ThreeVal

/-- Converts a Boolean sample label (`true` = positive, `false` = negative) into `ThreeVal`. -/
@[expose] def ofBool (b : Bool) : ThreeVal :=
  if b then .accept else .reject

@[simp] theorem ofBool_true : ofBool true = .accept := rfl

@[simp] theorem ofBool_false : ofBool false = .reject := rfl

@[simp] theorem ofBool_ne_dontCare (b : Bool) : ofBool b ≠ .dontCare := by
  cases b <;> decide

/-- `Fintype` instance for `ThreeVal`. -/
instance instFintype : Fintype ThreeVal where
  elems := {.accept, .reject, .dontCare}
  complete := by
    intro x
    cases x <;> simp

theorem card_eq_three : Fintype.card ThreeVal = 3 := rfl

end ThreeVal

/-- A finite consistent set of labelled samples `S = (S⁺, S⁻)` over an alphabet `α`. -/
@[ext]
structure LabelledSample (α : Type u) where
  /-- Positive samples `S⁺`. -/
  pos : Finset (List α)
  /-- Negative samples `S⁻`. -/
  neg : Finset (List α)
  /-- Consistency: no word is both positive and negative. -/
  disjoint : Disjoint pos neg

namespace LabelledSample

variable {α : Type u}

/-- The positive-only sample `(S⁺, ∅)` used to build `D⁺`. -/
@[expose, simps] def posOnly (S : LabelledSample α) : LabelledSample α where
  pos := S.pos
  neg := ∅
  disjoint := Finset.disjoint_empty_right _

/-- The negative-only sample `(S⁻, ∅)` (with negative words marked positive) used to build `D⁻`. -/
@[expose, simps] def negAsPos (S : LabelledSample α) : LabelledSample α where
  pos := S.neg
  neg := ∅
  disjoint := Finset.disjoint_empty_right _

/-- All labelled words `S⁺ ∪ S⁻`. -/
@[expose] def words [DecidableEq α] (S : LabelledSample α) : Finset (List α) :=
  S.pos ∪ S.neg

@[simp] theorem mem_words [DecidableEq α] (S : LabelledSample α) (w : List α) :
    w ∈ S.words ↔ w ∈ S.pos ∨ w ∈ S.neg :=
  Finset.mem_union

/-- The three-valued classification function `S : α* → {+, -, ?}` induced by a sample set. -/
@[expose] def classify [DecidableEq α] (S : LabelledSample α) (w : List α) : ThreeVal :=
  if w ∈ S.pos then .accept else if w ∈ S.neg then .reject else .dontCare

theorem classify_eq_accept_iff [DecidableEq α] (S : LabelledSample α) (w : List α) :
    S.classify w = .accept ↔ w ∈ S.pos := by
  unfold classify
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h ↦ absurd h h1⟩
  · exact ⟨False.elim, fun h ↦ absurd h h1⟩

theorem classify_eq_reject_iff [DecidableEq α] (S : LabelledSample α) (w : List α) :
    S.classify w = .reject ↔ w ∈ S.neg := by
  unfold classify
  split_ifs with h1 h2
  · exact ⟨False.elim, fun h ↦ absurd h (Finset.disjoint_left.mp S.disjoint h1)⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h ↦ absurd h h2⟩

theorem classify_eq_dontCare_iff [DecidableEq α] (S : LabelledSample α) (w : List α) :
    S.classify w = .dontCare ↔ w ∉ S.pos ∧ w ∉ S.neg := by
  unfold classify
  split_ifs with h1 h2
  · exact ⟨False.elim, fun h ↦ absurd h1 h.1⟩
  · exact ⟨False.elim, fun h ↦ absurd h2 h.2⟩
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

theorem classify_ne_dontCare_iff [DecidableEq α] (S : LabelledSample α) (w : List α) :
    S.classify w ≠ .dontCare ↔ w ∈ S.words := by
  rw [ne_eq, classify_eq_dontCare_iff, mem_words]
  tauto

/-- The finite set of all prefixes of words in `S = S⁺ ∪ S⁻`, denoted `prefixes(S)`. -/
@[expose] def prefixes [DecidableEq α] (S : LabelledSample α) : Finset (List α) :=
  S.words.biUnion (fun u ↦ u.inits.toFinset)

theorem mem_prefixes [DecidableEq α] (S : LabelledSample α) (v : List α) :
    v ∈ S.prefixes ↔ ∃ u ∈ S.words, v <+: u := by
  simp only [prefixes, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

theorem words_subset_prefixes [DecidableEq α] (S : LabelledSample α) :
    S.words ⊆ S.prefixes := by
  intro w hw
  rw [mem_prefixes]
  exact ⟨w, hw, List.prefix_refl w⟩

theorem prefixes_prefix_closed [DecidableEq α] (S : LabelledSample α) {u v : List α}
    (hu : u ∈ S.prefixes) (hvu : v <+: u) : v ∈ S.prefixes := by
  rw [mem_prefixes] at hu ⊢
  rcases hu with ⟨w, hw, huw⟩
  exact ⟨w, hw, hvu.trans huw⟩

theorem nil_mem_prefixes [DecidableEq α] (S : LabelledSample α) (h : S.words.Nonempty) :
    [] ∈ S.prefixes := by
  rcases h with ⟨u, hu⟩
  rw [mem_prefixes]
  exact ⟨u, hu, List.nil_prefix⟩

theorem classify_append_eq_dontCare_of_not_mem_prefixes [DecidableEq α] (S : LabelledSample α)
    {x : List α} (hx : x ∉ S.prefixes) (v : List α) :
    S.classify (x ++ v) = .dontCare := by
  by_contra h
  have h' : S.classify (x ++ v) ≠ .dontCare := h
  rw [classify_ne_dontCare_iff] at h'
  exact hx ((mem_prefixes S x).mpr ⟨x ++ v, h', List.prefix_append x v⟩)

/-- The Myhill–Nerode equivalence relation `∼_S` on `α*` induced by `S` (Section 2, L206–210):
`x ∼_S y ↔ ∀ v, S(x ++ v) = S(y ++ v)`. -/
@[expose] def sampleEquiv [DecidableEq α] (S : LabelledSample α) : Setoid (List α) where
  r x y := ∀ v : List α, S.classify (x ++ v) = S.classify (y ++ v)
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h v ↦ (h v).symm
      trans := fun h₁ h₂ v ↦ (h₁ v).trans (h₂ v) }

theorem sampleEquiv_iff [DecidableEq α] (S : LabelledSample α) (x y : List α) :
    S.sampleEquiv.r x y ↔ ∀ v : List α, S.classify (x ++ v) = S.classify (y ++ v) :=
  Iff.rfl

theorem sampleEquiv_append_right [DecidableEq α] (S : LabelledSample α) {x y : List α}
    (h : S.sampleEquiv.r x y) (z : List α) :
    S.sampleEquiv.r (x ++ z) (y ++ z) := by
  intro v
  simpa only [List.append_assoc] using h (z ++ v)

theorem sampleEquiv_of_not_mem_prefixes [DecidableEq α] (S : LabelledSample α) {x y : List α}
    (hx : x ∉ S.prefixes) (hy : y ∉ S.prefixes) :
    S.sampleEquiv.r x y := by
  intro v
  rw [classify_append_eq_dontCare_of_not_mem_prefixes S hx v,
      classify_append_eq_dontCare_of_not_mem_prefixes S hy v]

end LabelledSample

/-- A partial deterministic three-valued finite automaton (3DFA) `(Q, ι, δ, F, R)`.
Missing transitions (`step q a = none`) implicitly classify all extensions as `.dontCare`.
The state partition `(F, R, D)` is represented by `output : Q → ThreeVal`, ensuring `F ∩ R = ∅`. -/
@[ext]
structure Partial3DFA (α : Type u) (Q : Type v) where
  /-- Initial state `ι ∈ Q`. -/
  start : Q
  /-- Partial deterministic transition function `δ : Q × α ⇀ Q`. -/
  step : Q → α → Option Q
  /-- State classification (`accept` = `F`, `reject` = `R`, `dontCare` = `D`). -/
  output : Q → ThreeVal

namespace Partial3DFA

variable {α : Type u} {Q : Type v} {Q' : Type w}

/-- The set of accepting states `F`. -/
@[expose] def acceptSet (M : Partial3DFA α Q) : Set Q :=
  {q | M.output q = .accept}

/-- The set of rejecting states `R`. -/
@[expose] def rejectSet (M : Partial3DFA α Q) : Set Q :=
  {q | M.output q = .reject}

/-- The set of don't-care states `D = Q \ (F ∪ R)`. -/
@[expose] def dontCareSet (M : Partial3DFA α Q) : Set Q :=
  {q | M.output q = .dontCare}

theorem disjoint_acceptSet_rejectSet (M : Partial3DFA α Q) :
    Disjoint M.acceptSet M.rejectSet := by
  rw [Set.disjoint_left]
  intro q h1 h2
  have h1' : M.output q = .accept := h1
  have h2' : M.output q = .reject := h2
  cases h1'.symm.trans h2'

/-- Partial evaluation of a word from a given state. -/
@[expose] def evalFrom? (M : Partial3DFA α Q) (q : Q) : List α → Option Q
  | [] => some q
  | a :: w => (M.step q a).bind (fun q' ↦ M.evalFrom? q' w)

@[simp] theorem evalFrom?_nil (M : Partial3DFA α Q) (q : Q) :
    M.evalFrom? q [] = some q := rfl

@[simp] theorem evalFrom?_cons (M : Partial3DFA α Q) (q : Q) (a : α) (w : List α) :
    M.evalFrom? q (a :: w) = (M.step q a).bind (fun q' ↦ M.evalFrom? q' w) := rfl

theorem evalFrom?_singleton (M : Partial3DFA α Q) (q : Q) (a : α) :
    M.evalFrom? q [a] = M.step q a := by
  simp only [evalFrom?_cons, evalFrom?_nil]
  cases M.step q a <;> rfl

theorem evalFrom?_append (M : Partial3DFA α Q) (q : Q) (x y : List α) :
    M.evalFrom? q (x ++ y) = (M.evalFrom? q x).bind (fun q' ↦ M.evalFrom? q' y) := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    simp only [List.cons_append, evalFrom?_cons]
    cases h : M.step q a with
    | none => rfl
    | some q' => exact ih q'

theorem evalFrom?_append_singleton (M : Partial3DFA α Q) (q : Q) (x : List α) (a : α) :
    M.evalFrom? q (x ++ [a]) = (M.evalFrom? q x).bind (fun q' ↦ M.step q' a) := by
  rw [evalFrom?_append]
  simp only [evalFrom?_singleton]

/-- Partial evaluation of a word from the initial state. -/
@[expose] def eval? (M : Partial3DFA α Q) (w : List α) : Option Q :=
  M.evalFrom? M.start w

theorem eval?_eq_evalFrom? (M : Partial3DFA α Q) (w : List α) :
    M.eval? w = M.evalFrom? M.start w := rfl

@[simp] theorem eval?_nil (M : Partial3DFA α Q) : M.eval? [] = some M.start := rfl

@[simp] theorem eval?_cons (M : Partial3DFA α Q) (a : α) (w : List α) :
    M.eval? (a :: w) = (M.step M.start a).bind (fun q' ↦ M.evalFrom? q' w) := rfl

theorem eval?_append (M : Partial3DFA α Q) (x y : List α) :
    M.eval? (x ++ y) = (M.eval? x).bind (fun q' ↦ M.evalFrom? q' y) :=
  M.evalFrom?_append M.start x y

/-- Three-valued classification of a word starting from state `q`. -/
@[expose] def classifyFrom (M : Partial3DFA α Q) (q : Q) (w : List α) : ThreeVal :=
  (M.evalFrom? q w).elim .dontCare M.output

theorem classifyFrom_eq_elim (M : Partial3DFA α Q) (q : Q) (w : List α) :
    M.classifyFrom q w = (M.evalFrom? q w).elim .dontCare M.output := rfl

@[simp] theorem classifyFrom_nil (M : Partial3DFA α Q) (q : Q) :
    M.classifyFrom q [] = M.output q := rfl

theorem classifyFrom_cons (M : Partial3DFA α Q) (q : Q) (a : α) (w : List α) :
    M.classifyFrom q (a :: w) =
      match M.step q a with
      | none => .dontCare
      | some q' => M.classifyFrom q' w := by
  unfold classifyFrom
  rw [evalFrom?_cons]
  cases M.step q a <;> rfl

theorem classifyFrom_append (M : Partial3DFA α Q) (q : Q) (x y : List α) :
    M.classifyFrom q (x ++ y) =
      match M.evalFrom? q x with
      | none => .dontCare
      | some q' => M.classifyFrom q' y := by
  unfold classifyFrom
  rw [evalFrom?_append]
  cases M.evalFrom? q x <;> rfl

/-- Three-valued classification function `M : α* → {+, -, ?}` of a partial 3DFA. -/
@[expose] def classify (M : Partial3DFA α Q) (w : List α) : ThreeVal :=
  M.classifyFrom M.start w

theorem classify_eq_classifyFrom (M : Partial3DFA α Q) (w : List α) :
    M.classify w = M.classifyFrom M.start w := rfl

@[simp] theorem classify_nil (M : Partial3DFA α Q) : M.classify [] = M.output M.start := rfl

theorem classify_cons (M : Partial3DFA α Q) (a : α) (w : List α) :
    M.classify (a :: w) =
      match M.step M.start a with
      | none => .dontCare
      | some q' => M.classifyFrom q' w :=
  M.classifyFrom_cons M.start a w

theorem classify_append (M : Partial3DFA α Q) (x y : List α) :
    M.classify (x ++ y) =
      match M.eval? x with
      | none => .dontCare
      | some q' => M.classifyFrom q' y :=
  M.classifyFrom_append M.start x y

/-- Language of words accepted by `M`. -/
@[expose] def accepts (M : Partial3DFA α Q) : Language α :=
  {w | M.classify w = .accept}

/-- Language of words rejected by `M`. -/
@[expose] def rejects (M : Partial3DFA α Q) : Language α :=
  {w | M.classify w = .reject}

theorem mem_accepts_iff (M : Partial3DFA α Q) (w : List α) :
    w ∈ M.accepts ↔ M.classify w = .accept := Iff.rfl

theorem mem_rejects_iff (M : Partial3DFA α Q) (w : List α) :
    w ∈ M.rejects ↔ M.classify w = .reject := Iff.rfl

/-- `M` recognises a labelled sample set `S` exactly if their classification functions coincide. -/
@[expose] def Recognises [DecidableEq α] (M : Partial3DFA α Q) (S : LabelledSample α) : Prop :=
  ∀ w : List α, M.classify w = S.classify w

/-- Reindexing states of a `Partial3DFA` along an equivalence `g : Q ≃ Q'`. -/
@[expose, simps] def reindex (g : Q ≃ Q') (M : Partial3DFA α Q) : Partial3DFA α Q' where
  start := g M.start
  step q' a := (M.step (g.symm q') a).map g
  output q' := M.output (g.symm q')

theorem evalFrom?_reindex (g : Q ≃ Q') (M : Partial3DFA α Q) (q' : Q') (w : List α) :
    (M.reindex g).evalFrom? q' w = (M.evalFrom? (g.symm q') w).map g := by
  induction w generalizing q' with
  | nil => simp
  | cons a w ih =>
    rw [evalFrom?_cons, evalFrom?_cons, reindex_step]
    cases h : M.step (g.symm q') a with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some]
      simpa only [Equiv.symm_apply_apply] using ih (g r)

theorem eval?_reindex (g : Q ≃ Q') (M : Partial3DFA α Q) (w : List α) :
    (M.reindex g).eval? w = (M.eval? w).map g := by
  unfold eval?
  rw [reindex_start, evalFrom?_reindex, Equiv.symm_apply_apply]

theorem classify_reindex (g : Q ≃ Q') (M : Partial3DFA α Q) (w : List α) :
    (M.reindex g).classify w = M.classify w := by
  unfold classify classifyFrom
  change ((M.reindex g).eval? w).elim .dontCare (M.reindex g).output =
    (M.eval? w).elim .dontCare M.output
  rw [eval?_reindex]
  cases M.eval? w with
  | none => rfl
  | some q => simp

theorem recognises_reindex [DecidableEq α] (g : Q ≃ Q') (M : Partial3DFA α Q)
    (S : LabelledSample α) :
    (M.reindex g).Recognises S ↔ M.Recognises S := by
  simp only [Recognises, classify_reindex]

/-- Completion of a `Partial3DFA` to a total `TauCeti.DFAO` by adding a don't-care sink `none`. -/
@[expose, simps] def toDFAO (M : Partial3DFA α Q) : TauCeti.DFAO α (Option Q) ThreeVal where
  start := some M.start
  step o a := o.bind (fun q ↦ M.step q a)
  output o := o.elim .dontCare M.output

theorem evalFrom_toDFAO (M : Partial3DFA α Q) (o : Option Q) (w : List α) :
    M.toDFAO.evalFrom o w = o.bind (fun q ↦ M.evalFrom? q w) := by
  induction w generalizing o with
  | nil =>
    rw [TauCeti.DFAO.evalFrom_nil]
    cases o <;> rfl
  | cons a w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, ih]
    cases o with
    | none => rfl
    | some q => rfl

theorem eval_toDFAO (M : Partial3DFA α Q) (w : List α) :
    M.toDFAO.eval w = M.eval? w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, evalFrom_toDFAO]
  rfl

theorem output_eval_toDFAO (M : Partial3DFA α Q) (w : List α) :
    M.toDFAO.output (M.toDFAO.eval w) = M.classify w := by
  rw [eval_toDFAO]
  rfl

theorem accepts_eq_toDFAO_toDFA (M : Partial3DFA α Q) :
    M.accepts = (M.toDFAO.toDFA {.accept}).accepts := by
  ext w
  rw [TauCeti.DFAO.mem_accepts_toDFA, output_eval_toDFAO]
  rfl

theorem rejects_eq_toDFAO_toDFA (M : Partial3DFA α Q) :
    M.rejects = (M.toDFAO.toDFA {.reject}).accepts := by
  ext w
  rw [TauCeti.DFAO.mem_accepts_toDFA, output_eval_toDFAO]
  rfl

/-- Section 2 (L199): The language accepted by a finite 3DFA is regular. -/
theorem isRegular_accepts [Finite Q] (M : Partial3DFA α Q) : M.accepts.IsRegular := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [Language.isRegular_iff, accepts_eq_toDFAO_toDFA]
  exact ⟨Option Q, inferInstance, M.toDFAO.toDFA {.accept}, rfl⟩

/-- Section 2 (L199): The language rejected by a finite 3DFA is regular. -/
theorem isRegular_rejects [Finite Q] (M : Partial3DFA α Q) : M.rejects.IsRegular := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [Language.isRegular_iff, rejects_eq_toDFAO_toDFA]
  exact ⟨Option Q, inferInstance, M.toDFAO.toDFA {.reject}, rfl⟩

/-- Minimality of a finite partial 3DFA recognising `S` (Sections 3.1 and Appendix A). -/
@[expose] def IsMinimal3DFA [DecidableEq α] [Fintype Q] (M : Partial3DFA α Q)
    (S : LabelledSample α) : Prop :=
  M.Recognises S ∧
    ∀ (n : ℕ) (M' : Partial3DFA α (Fin n)), M'.Recognises S → Fintype.card Q ≤ n

/-- Universe-polymorphic minimality consequence for any finite state type `Q'`. -/
theorem IsMinimal3DFA.card_le [DecidableEq α] [Fintype Q] {M : Partial3DFA α Q}
    {S : LabelledSample α} (hM : M.IsMinimal3DFA S)
    {Q' : Type w} [Fintype Q'] {M' : Partial3DFA α Q'} (hM' : M'.Recognises S) :
    Fintype.card Q ≤ Fintype.card Q' := by
  let e := Fintype.equivFin Q'
  exact hM.2 (Fintype.card Q') (M'.reindex e) ((recognises_reindex e M' S).mpr hM')

/-- Any completion of a partial 3DFA on the same state set (mapping missing transitions to `start`
and don't-care states to rejecting) yields a complete `Mathlib.Computability.DFA`. -/
@[expose, simps] def toSeparatingDFA (M : Partial3DFA α Q) : DFA α Q where
  step q a := (M.step q a).getD M.start
  start := M.start
  accept := M.acceptSet

theorem evalFrom_toSeparatingDFA_of_evalFrom?_eq_some (M : Partial3DFA α Q) {q r : Q}
    {w : List α} (h : M.evalFrom? q w = some r) :
    M.toSeparatingDFA.evalFrom q w = r := by
  induction w generalizing q with
  | nil =>
    simp only [evalFrom?_nil, Option.some.injEq] at h
    simpa [DFA.evalFrom_nil] using h
  | cons a w ih =>
    simp only [evalFrom?_cons] at h
    cases hstep : M.step q a with
    | none => simp [hstep] at h
    | some q' =>
      simp only [hstep, Option.bind_some] at h
      rw [DFA.evalFrom_cons, toSeparatingDFA_step, hstep]
      exact ih h

end Partial3DFA

/-- A complete DFA `D` separates a labelled sample `S = (S⁺, S⁻)` if it accepts every word in `S⁺`
and rejects every word in `S⁻` (Section 3, L221). -/
@[expose] def IsSeparatingDFA {α : Type u} {Q : Type v} (S : LabelledSample α)
    (D : DFA α Q) : Prop :=
  (∀ u ∈ S.pos, u ∈ D.accepts) ∧ (∀ u ∈ S.neg, u ∉ D.accepts)

theorem isSeparatingDFA_iff_classify {α : Type u} {Q : Type v} [DecidableEq α]
    (S : LabelledSample α) (D : DFA α Q) :
    IsSeparatingDFA S D ↔
      (∀ u, S.classify u = .accept → u ∈ D.accepts) ∧
      (∀ u, S.classify u = .reject → u ∉ D.accepts) := by
  simp only [IsSeparatingDFA, LabelledSample.classify_eq_accept_iff,
    LabelledSample.classify_eq_reject_iff]

theorem isSeparatingDFA_reindex {α : Type u} {Q : Type v} {Q' : Type w}
    (S : LabelledSample α) (g : Q ≃ Q') (D : DFA α Q) :
    IsSeparatingDFA S (DFA.reindex g D) ↔ IsSeparatingDFA S D := by
  simp only [IsSeparatingDFA, DFA.accepts_reindex]

theorem Partial3DFA.toSeparatingDFA_isSeparating {α : Type u} {Q : Type v} [DecidableEq α]
    {M : Partial3DFA α Q} {S : LabelledSample α} (hM : M.Recognises S) :
    IsSeparatingDFA S M.toSeparatingDFA := by
  constructor
  · intro u hu
    have hcl : M.classify u = .accept := by
      rw [hM u, LabelledSample.classify_eq_accept_iff]
      exact hu
    unfold Partial3DFA.classify Partial3DFA.classifyFrom at hcl
    cases heval : M.evalFrom? M.start u with
    | none => simp [heval] at hcl
    | some q =>
      simp only [heval, Option.elim_some] at hcl
      rw [DFA.mem_accepts]
      change M.toSeparatingDFA.evalFrom M.start u ∈ M.acceptSet
      rw [M.evalFrom_toSeparatingDFA_of_evalFrom?_eq_some heval]
      exact hcl
  · intro u hu
    have hcl : M.classify u = .reject := by
      rw [hM u, LabelledSample.classify_eq_reject_iff]
      exact hu
    unfold Partial3DFA.classify Partial3DFA.classifyFrom at hcl
    cases heval : M.evalFrom? M.start u with
    | none => simp [heval] at hcl
    | some q =>
      simp only [heval, Option.elim_some] at hcl
      rw [DFA.mem_accepts]
      change M.toSeparatingDFA.evalFrom M.start u ∉ M.acceptSet
      rw [M.evalFrom_toSeparatingDFA_of_evalFrom?_eq_some heval]
      intro hacc
      have hacc' : M.output q = .accept := hacc
      cases hacc'.symm.trans hcl

/-- A finite complete DFA `D` is a minimal separating DFA for `S` if it separates `S` and no
complete separating DFA has strictly fewer states (Section 3, L221–222). -/
@[expose] def IsMinimalSeparatingDFA {α : Type u} {Q : Type v} [Fintype Q]
    (S : LabelledSample α) (D : DFA α Q) : Prop :=
  IsSeparatingDFA S D ∧
    ∀ (n : ℕ) (D' : DFA α (Fin n)), IsSeparatingDFA S D' → Fintype.card Q ≤ n

/-- Universe-polymorphic minimality consequence for `IsMinimalSeparatingDFA`. -/
theorem IsMinimalSeparatingDFA.card_le {α : Type u} {Q : Type v} [Fintype Q]
    {S : LabelledSample α} {D : DFA α Q} (hD : IsMinimalSeparatingDFA S D)
    {Q' : Type w} [Fintype Q'] {D' : DFA α Q'} (hD' : IsSeparatingDFA S D') :
    Fintype.card Q ≤ Fintype.card Q' := by
  let e := Fintype.equivFin Q'
  exact hD.2 (Fintype.card Q') (DFA.reindex e D') ((isSeparatingDFA_reindex S e D').mpr hD')

/-- A multi-initial partial deterministic 3-valued transition system `N = ((Q, I, δ), A, R)`,
generalising both a single 3DFA (`|I| = 1`) and a double DFA / dDFA (`|I| = 2`, Section 3.2 and
Appendix B.1, L636). -/
@[ext]
structure Multi3DFA (α : Type u) (Q : Type v) where
  /-- Initial states `I ⊆ Q`. -/
  starts : Set Q
  /-- Partial deterministic transition function `δ : Q × α ⇀ Q`. -/
  step : Q → α → Option Q
  /-- Accepting states `A ⊆ Q`. -/
  accept : Set Q
  /-- Rejecting states `R ⊆ Q`. -/
  reject : Set Q

namespace Multi3DFA

variable {α : Type u} {Q : Type v} {Q₁ : Type v} {Q₂ : Type w}

/-- Partial evaluation of a word from a state `q`. -/
@[expose] def evalFrom? (N : Multi3DFA α Q) (q : Q) : List α → Option Q
  | [] => some q
  | a :: w => (N.step q a).bind (fun q' ↦ N.evalFrom? q' w)

@[simp] theorem evalFrom?_nil (N : Multi3DFA α Q) (q : Q) :
    N.evalFrom? q [] = some q := rfl

@[simp] theorem evalFrom?_cons (N : Multi3DFA α Q) (q : Q) (a : α) (w : List α) :
    N.evalFrom? q (a :: w) = (N.step q a).bind (fun q' ↦ N.evalFrom? q' w) := rfl

theorem evalFrom?_append (N : Multi3DFA α Q) (q : Q) (x y : List α) :
    N.evalFrom? q (x ++ y) = (N.evalFrom? q x).bind (fun q' ↦ N.evalFrom? q' y) := by
  induction x generalizing q with
  | nil => simp
  | cons a x ih =>
    simp only [List.cons_append, evalFrom?_cons]
    cases h : N.step q a with
    | none => rfl
    | some q' => exact ih q'

/-- State `p` is reached from some initial state of `N` on word `w`. -/
@[expose] def Reaches (N : Multi3DFA α Q) (w : List α) (p : Q) : Prop :=
  ∃ ι ∈ N.starts, N.evalFrom? ι w = some p

/-- Word `w` is accepted by `N` (reaches some accepting state `p ∈ A`). -/
@[expose] def AcceptsWord (N : Multi3DFA α Q) (w : List α) : Prop :=
  ∃ p ∈ N.accept, N.Reaches w p

/-- Word `w` is rejected by `N` (reaches some rejecting state `p ∈ R`). -/
@[expose] def RejectsWord (N : Multi3DFA α Q) (w : List α) : Prop :=
  ∃ p ∈ N.reject, N.Reaches w p

/-- `N` recognises `S = (S⁺, S⁻)` exactly. -/
@[expose] def Recognises (N : Multi3DFA α Q) (S : LabelledSample α) : Prop :=
  (∀ w, N.AcceptsWord w ↔ w ∈ S.pos) ∧ (∀ w, N.RejectsWord w ↔ w ∈ S.neg)

/-- A complete DFA `D` is separating for `N` (Appendix B.1, L637). -/
@[expose] def IsSeparatingDFA {Q' : Type*} (N : Multi3DFA α Q) (D : DFA α Q') : Prop :=
  (∀ w, N.AcceptsWord w → w ∈ D.accepts) ∧ (∀ w, N.RejectsWord w → w ∉ D.accepts)

theorem isSeparatingDFA_iff_of_recognises {Q' : Type*} {N : Multi3DFA α Q}
    {S : LabelledSample α} (hN : N.Recognises S) (D : DFA α Q') :
    N.IsSeparatingDFA D ↔ Papers.arxiv_2405_18871.IsSeparatingDFA S D := by
  simp only [IsSeparatingDFA, Papers.arxiv_2405_18871.IsSeparatingDFA, hN.1, hN.2]

/-- Embed a single `Partial3DFA` as a `Multi3DFA` with singleton initial state `{M.start}`. -/
@[expose, simps] def ofPartial3DFA (M : Partial3DFA α Q) : Multi3DFA α Q where
  starts := {M.start}
  step := M.step
  accept := M.acceptSet
  reject := M.rejectSet

theorem evalFrom?_ofPartial3DFA (M : Partial3DFA α Q) (q : Q) (w : List α) :
    (ofPartial3DFA M).evalFrom? q w = M.evalFrom? q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom?_cons, Partial3DFA.evalFrom?_cons, ofPartial3DFA_step]
    cases M.step q a with
    | none => rfl
    | some q' => exact ih q'

theorem acceptsWord_ofPartial3DFA_iff (M : Partial3DFA α Q) (w : List α) :
    (ofPartial3DFA M).AcceptsWord w ↔ M.classify w = .accept := by
  simp only [AcceptsWord, Reaches, ofPartial3DFA_starts, ofPartial3DFA_accept,
    Set.mem_singleton_iff, evalFrom?_ofPartial3DFA, Partial3DFA.acceptSet, Set.mem_ofPred_eq]
  unfold Partial3DFA.classify Partial3DFA.classifyFrom
  cases h : M.evalFrom? M.start w with
  | none =>
    exact ⟨fun ⟨_, _, _, hι, hp⟩ ↦ by subst hι; simp [h] at hp, fun hc ↦ by cases hc⟩
  | some q =>
    simp only [Option.elim_some]
    constructor
    · rintro ⟨p, hp, ι, rfl, heq⟩
      rw [h, Option.some.injEq] at heq
      subst heq
      exact hp
    · intro hq
      exact ⟨q, hq, M.start, rfl, h⟩

theorem rejectsWord_ofPartial3DFA_iff (M : Partial3DFA α Q) (w : List α) :
    (ofPartial3DFA M).RejectsWord w ↔ M.classify w = .reject := by
  simp only [RejectsWord, Reaches, ofPartial3DFA_starts, ofPartial3DFA_reject,
    Set.mem_singleton_iff, evalFrom?_ofPartial3DFA, Partial3DFA.rejectSet, Set.mem_ofPred_eq]
  unfold Partial3DFA.classify Partial3DFA.classifyFrom
  cases h : M.evalFrom? M.start w with
  | none =>
    exact ⟨fun ⟨_, _, _, hι, hp⟩ ↦ by subst hι; simp [h] at hp, fun hc ↦ by cases hc⟩
  | some q =>
    simp only [Option.elim_some]
    constructor
    · rintro ⟨p, hp, ι, rfl, heq⟩
      rw [h, Option.some.injEq] at heq
      subst heq
      exact hp
    · intro hq
      exact ⟨q, hq, M.start, rfl, h⟩

theorem ofPartial3DFA_recognises_iff [DecidableEq α] (M : Partial3DFA α Q)
    (S : LabelledSample α) :
    (ofPartial3DFA M).Recognises S ↔ M.Recognises S := by
  simp only [Recognises, acceptsWord_ofPartial3DFA_iff, rejectsWord_ofPartial3DFA_iff,
    Partial3DFA.Recognises]
  constructor
  · intro ⟨hA, hR⟩ w
    cases hcl : M.classify w with
    | accept =>
      symm
      rw [LabelledSample.classify_eq_accept_iff]
      exact (hA w).mp hcl
    | reject =>
      symm
      rw [LabelledSample.classify_eq_reject_iff]
      exact (hR w).mp hcl
    | dontCare =>
      symm
      rw [LabelledSample.classify_eq_dontCare_iff]
      refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
      · have h := (hA w).mpr hp; rw [hcl] at h; cases h
      · have h := (hR w).mpr hn; rw [hcl] at h; cases h
  · intro hM
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [hM w, LabelledSample.classify_eq_accept_iff]
    · rw [hM w, LabelledSample.classify_eq_reject_iff]

/-- Double DFA (dDFA) construction (Section 3.2, L340–345): disjoint union of `D⁺` and `D⁻`
where accepting states of `D⁻` become rejecting states of the combined automaton. -/
@[expose, simps] def ofPair (Dpos : Partial3DFA α Q₁) (Dneg : Partial3DFA α Q₂) :
    Multi3DFA α (Q₁ ⊕ Q₂) where
  starts := {Sum.inl Dpos.start, Sum.inr Dneg.start}
  step q a :=
    match q with
    | .inl q₁ => (Dpos.step q₁ a).map .inl
    | .inr q₂ => (Dneg.step q₂ a).map .inr
  accept := Sum.inl '' Dpos.acceptSet
  reject := Sum.inr '' Dneg.acceptSet

theorem evalFrom?_ofPair_inl (Dpos : Partial3DFA α Q₁) (Dneg : Partial3DFA α Q₂)
    (q₁ : Q₁) (w : List α) :
    (ofPair Dpos Dneg).evalFrom? (.inl q₁) w = (Dpos.evalFrom? q₁ w).map .inl := by
  induction w generalizing q₁ with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom?_cons, Partial3DFA.evalFrom?_cons, ofPair_step]
    dsimp only
    cases h : Dpos.step q₁ a with
    | none => rfl
    | some r => exact ih r

theorem evalFrom?_ofPair_inr (Dpos : Partial3DFA α Q₁) (Dneg : Partial3DFA α Q₂)
    (q₂ : Q₂) (w : List α) :
    (ofPair Dpos Dneg).evalFrom? (.inr q₂) w = (Dneg.evalFrom? q₂ w).map .inr := by
  induction w generalizing q₂ with
  | nil => rfl
  | cons a w ih =>
    rw [evalFrom?_cons, Partial3DFA.evalFrom?_cons, ofPair_step]
    dsimp only
    cases h : Dneg.step q₂ a with
    | none => rfl
    | some r => exact ih r

/-- Section 3.2 (L345): Combining minimal 3DFAs `D⁺` for `(S⁺, ∅)` and `D⁻` for `(S⁻, ∅)` yields
a dDFA `N` that recognises `S = (S⁺, S⁻)` exactly. -/
theorem ofPair_recognises [DecidableEq α] {Dpos : Partial3DFA α Q₁} {Dneg : Partial3DFA α Q₂}
    {S : LabelledSample α} (hpos : Dpos.Recognises S.posOnly)
    (hneg : Dneg.Recognises S.negAsPos) :
    (ofPair Dpos Dneg).Recognises S := by
  constructor
  · intro w
    have hcl : Dpos.classify w = .accept ↔ w ∈ S.pos := by
      rw [hpos w, LabelledSample.classify_eq_accept_iff]
      rfl
    rw [← hcl]
    simp only [AcceptsWord, Reaches, ofPair_starts, ofPair_accept, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff, Partial3DFA.acceptSet, Set.mem_ofPred_eq]
    unfold Partial3DFA.classify Partial3DFA.classifyFrom
    constructor
    · rintro ⟨p, ⟨q₁, hq₁, rfl⟩, ι, (rfl | rfl), heval⟩
      · rw [evalFrom?_ofPair_inl] at heval
        cases h : Dpos.evalFrom? Dpos.start w with
        | none => simp [h] at heval
        | some r =>
          simp only [h, Option.map_some, Option.some.injEq, Sum.inl.injEq] at heval
          subst heval
          exact hq₁
      · rw [evalFrom?_ofPair_inr] at heval
        cases h : Dneg.evalFrom? Dneg.start w <;> simp [h] at heval
    · intro h
      cases heval : Dpos.evalFrom? Dpos.start w with
      | none => simp [heval] at h
      | some q₁ =>
        simp only [heval, Option.elim_some] at h
        refine ⟨.inl q₁, ⟨q₁, h, rfl⟩, .inl Dpos.start, Or.inl rfl, ?_⟩
        rw [evalFrom?_ofPair_inl, heval]
        rfl
  · intro w
    have hcl : Dneg.classify w = .accept ↔ w ∈ S.neg := by
      rw [hneg w, LabelledSample.classify_eq_accept_iff]
      rfl
    rw [← hcl]
    simp only [RejectsWord, Reaches, ofPair_starts, ofPair_reject, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff, Partial3DFA.acceptSet, Set.mem_ofPred_eq]
    unfold Partial3DFA.classify Partial3DFA.classifyFrom
    constructor
    · rintro ⟨p, ⟨q₂, hq₂, rfl⟩, ι, (rfl | rfl), heval⟩
      · rw [evalFrom?_ofPair_inl] at heval
        cases h : Dpos.evalFrom? Dpos.start w <;> simp [h] at heval
      · rw [evalFrom?_ofPair_inr] at heval
        cases h : Dneg.evalFrom? Dneg.start w with
        | none => simp [h] at heval
        | some r =>
          simp only [h, Option.map_some, Option.some.injEq, Sum.inr.injEq] at heval
          subst heval
          exact hq₂
    · intro h
      cases heval : Dneg.evalFrom? Dneg.start w with
      | none => simp [heval] at h
      | some q₂ =>
        simp only [heval, Option.elim_some] at h
        refine ⟨.inr q₂, ⟨q₂, h, rfl⟩, .inr Dneg.start, Or.inr rfl, ?_⟩
        rw [evalFrom?_ofPair_inr, heval]
        rfl

/-- Converting `Dpos` to a complete DFA with a rejecting sink gives a separating DFA for `S`
of size `|Q₁| + 1 ≤ |Q₁| + |Q₂|` (Appendix B.1, L638). -/
@[expose] def toSeparatingDFAOfPair (Dpos : Partial3DFA α Q₁) : DFA α (Option Q₁) :=
  Dpos.toDFAO.toDFA {.accept}

theorem toSeparatingDFAOfPair_isSeparating [DecidableEq α] {Dpos : Partial3DFA α Q₁}
    {S : LabelledSample α} (hpos : Dpos.Recognises S.posOnly) :
    Papers.arxiv_2405_18871.IsSeparatingDFA S (toSeparatingDFAOfPair Dpos) := by
  constructor
  · intro u hu
    rw [toSeparatingDFAOfPair, TauCeti.DFAO.mem_accepts_toDFA, Partial3DFA.output_eval_toDFAO,
      hpos u, Set.mem_singleton_iff, LabelledSample.classify_eq_accept_iff]
    exact hu
  · intro u hu
    rw [toSeparatingDFAOfPair, TauCeti.DFAO.mem_accepts_toDFA, Partial3DFA.output_eval_toDFAO,
      hpos u, Set.mem_singleton_iff, LabelledSample.classify_eq_accept_iff]
    exact Finset.disjoint_right.mp S.disjoint hu

end Multi3DFA

end Papers.arxiv_2405_18871
