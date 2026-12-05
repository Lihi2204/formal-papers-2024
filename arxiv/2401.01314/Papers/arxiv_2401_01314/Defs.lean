module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Jastrząb, Frédéric Lardeux, Eric
   Monfroy, "Classifying Words with 3-sort Automata", arXiv:2401.01314,
   https://arxiv.org/abs/2401.01314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Computability.NFA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Infix

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sublists

/-!
# Core Definitions for 3-sort Automata

This module defines the foundational mathematical structures from Jastrząb, Lardeux, and Monfroy,
*Classifying Words with 3-sort Automata* (`arXiv:2401.01314`):

## Main definitions

- `ThreeSortNFA`: a 3-sort non-deterministic finite automaton (`3NFA`, Definition 1,
  `main.tex:301-307`), extending Mathlib's `NFA` with a set of rejecting final states `reject`,
  with bridges to `Cslib.Automata.NA.FinAcc`.
- `Sample`: a finite learning sample `(S⁺, S⁻)` of positive and negative words (`main.tex:309`),
  together with sample consistency, prefixes/suffixes, suffix cover `Ω`, the suffix preorder `≽`,
  and the ILS fitness function (`main.tex:430-438`).
- `pathFinset`, `pathOcc`: finite enumeration and transition occurrence counting for physical paths
  `NFA.Path` (`main.tex:660-686`).
- `WeightConfig`, `ThreeSortNWFFA`: 3-sort non-deterministic weighted-frequency finite automata
  (`3_NWFFA`, Definition 2, `main.tex:596-722`).
- `ThreeSortNPFA`: 3-sort non-deterministic probabilistic finite automata (`3_NPFA`, Definition 3,
  `main.tex:741-780`), with both the repaired stochastic / substochastic conditions and the
  literal parenthesization from `main.tex:772-776`.

## Main results

- `ThreeSortNFA.language_toAcceptNA`, `ThreeSortNFA.language_toRejectNA`: agreement between
  Mathlib `NFA.accepts` and `Cslib.Automata.Acceptor.language` for accepting and rejecting runs.
- `mem_pathFinset`, `sum_pathOcc_eq_length`, `pathOcc_flow_balance`: completeness of physical
  path enumeration, length identity, and Kirchhoff flow balance along every physical path.
-/

public section

namespace Papers.arxiv_2401_01314

open Cslib.Automata
open scoped NNReal

universe u v

/-! ### 3-sort Non-deterministic Finite Automata (Definition 1, `main.tex:301-307`) -/

/-- A 3-sort non-deterministic finite automaton (`3NFA`, Definition 1, `main.tex:301-307`).
It extends Mathlib's `NFA` (`step`, `start`, `accept` = `F₊`) with a set `reject` (`F₋`) of
rejecting final states. States in `Q \ (accept ∪ reject)` are non-conclusive ("whatever") states. -/
@[ext]
structure ThreeSortNFA (α : Type u) (Q : Type v) extends NFA α Q where
  /-- The set `F₋` of rejecting final states. -/
  reject : Set Q

namespace ThreeSortNFA

variable {α : Type u} {Q : Type v}

/-- The underlying `NFA` whose accepting states are `F₋`. -/
@[expose, simps]
def toRejectNFA (A : ThreeSortNFA α Q) : NFA α Q where
  step := A.step
  start := A.start
  accept := A.reject

/-- The language `L(A)_A` recognized (accepted) by a `3NFA` (`main.tex:311`). -/
def acceptLanguage (A : ThreeSortNFA α Q) : Language α :=
  A.toNFA.accepts

/-- The language `L(A)_R` rejected by a `3NFA` (`main.tex:311`). -/
def rejectLanguage (A : ThreeSortNFA α Q) : Language α :=
  A.toRejectNFA.accepts

/-- A `3NFA` is non-ambiguous if `L(A)_A ∩ L(A)_R = ∅` (`main.tex:314`). -/
def IsNonAmbiguous (A : ThreeSortNFA α Q) : Prop :=
  Disjoint A.acceptLanguage A.rejectLanguage

/-- A `3NFA` has a unique initial state `q₀` (`I = {q₀}`, `main.tex:291, 306`). -/
def HasSingleStart (A : ThreeSortNFA α Q) (q₀ : Q) : Prop :=
  A.start = {q₀}

/-- The set `Q \ (F₊ ∪ F₋)` of non-conclusive ("whatever") states (`main.tex:276, 620`). -/
def whateverStates (A : ThreeSortNFA α Q) : Set Q :=
  (A.accept ∪ A.reject)ᶜ

private theorem evalFrom_toRejectNFA (A : ThreeSortNFA α Q) (S : Set Q) (w : List α) :
    A.toRejectNFA.evalFrom S w = A.toNFA.evalFrom S w := by
  induction w generalizing S with
  | nil => simp [NFA.evalFrom_nil]
  | cons a x ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    have hstep : A.toRejectNFA.stepSet S a = A.toNFA.stepSet S a := by
      ext q
      simp [NFA.mem_stepSet]
    rw [hstep, ih]

theorem mem_acceptLanguage_iff_evalFrom (A : ThreeSortNFA α Q) (w : List α) :
    w ∈ A.acceptLanguage ↔ ∃ t ∈ A.accept, t ∈ A.toNFA.evalFrom A.start w :=
  NFA.mem_accepts

theorem mem_rejectLanguage_iff_evalFrom (A : ThreeSortNFA α Q) (w : List α) :
    w ∈ A.rejectLanguage ↔ ∃ t ∈ A.reject, t ∈ A.toNFA.evalFrom A.start w := by
  rw [rejectLanguage, NFA.mem_accepts, evalFrom_toRejectNFA]
  rfl

theorem mem_acceptLanguage_iff (A : ThreeSortNFA α Q) (w : List α) :
    w ∈ A.acceptLanguage ↔ ∃ s ∈ A.start, ∃ t ∈ A.accept, Nonempty (A.toNFA.Path s t w) :=
  NFA.accepts_iff_exists_path

theorem mem_rejectLanguage_iff (A : ThreeSortNFA α Q) (w : List α) :
    w ∈ A.rejectLanguage ↔ ∃ s ∈ A.start, ∃ t ∈ A.reject, Nonempty (A.toNFA.Path s t w) := by
  rw [mem_rejectLanguage_iff_evalFrom]
  constructor
  · rintro ⟨t, ht, heval⟩
    rw [NFA.mem_evalFrom_iff_exists] at heval
    rcases heval with ⟨s, hs, hst⟩
    exact ⟨s, hs, t, ht, (NFA.mem_evalFrom_iff_nonempty_path).mp hst⟩
  · rintro ⟨s, hs, t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨s, hs, (NFA.mem_evalFrom_iff_nonempty_path).mpr hp⟩

theorem hasSingleStart_iff (A : ThreeSortNFA α Q) (q₀ : Q) :
    A.HasSingleStart q₀ ↔ A.start = {q₀} := by rfl

theorem isNonAmbiguous_iff (A : ThreeSortNFA α Q) :
    A.IsNonAmbiguous ↔ ∀ w : List α, ¬ (w ∈ A.acceptLanguage ∧ w ∈ A.rejectLanguage) := by
  rw [IsNonAmbiguous]
  constructor
  · intro h w ⟨h1, h2⟩
    exact (Set.disjoint_left.mp h h1) h2
  · intro h
    exact Set.disjoint_left.mpr fun w h1 h2 ↦ h w ⟨h1, h2⟩

theorem mem_whateverStates_iff (A : ThreeSortNFA α Q) (q : Q) :
    q ∈ A.whateverStates ↔ q ∉ A.accept ∧ q ∉ A.reject := by
  simp [whateverStates]

/-- Bridge from `ThreeSortNFA` to Cslib's `NA.FinAcc` for accepting runs. -/
def toAcceptNA (A : ThreeSortNFA α Q) : NA.FinAcc Q α where
  Tr q s q' := q' ∈ A.step q s
  start := A.start
  accept := A.accept

/-- Bridge from `ThreeSortNFA` to Cslib's `NA.FinAcc` for rejecting runs. -/
def toRejectNA (A : ThreeSortNFA α Q) : NA.FinAcc Q α where
  Tr q s q' := q' ∈ A.step q s
  start := A.start
  accept := A.reject

private theorem mtr_toAcceptNA_iff (A : ThreeSortNFA α Q) {q₁ q₂ : Q} {w : List α} :
    A.toAcceptNA.MTr q₁ w q₂ ↔ q₂ ∈ A.toNFA.evalFrom {q₁} w := by
  induction w generalizing q₁ with
  | nil =>
    simp [Cslib.LTS.MTr.nil_iff, eq_comm]
  | cons a x ih =>
    rw [Cslib.LTS.MTr.cons_iff, NFA.evalFrom_cons, NFA.stepSet_singleton,
      NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨t, ht, hrest⟩
      exact ⟨t, ht, ih.mp hrest⟩
    · rintro ⟨t, ht, hrest⟩
      exact ⟨t, ht, ih.mpr hrest⟩

private theorem mtr_toRejectNA_iff (A : ThreeSortNFA α Q) {q₁ q₂ : Q} {w : List α} :
    A.toRejectNA.MTr q₁ w q₂ ↔ q₂ ∈ A.toNFA.evalFrom {q₁} w := by
  induction w generalizing q₁ with
  | nil =>
    simp [Cslib.LTS.MTr.nil_iff, eq_comm]
  | cons a x ih =>
    rw [Cslib.LTS.MTr.cons_iff, NFA.evalFrom_cons, NFA.stepSet_singleton,
      NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨t, ht, hrest⟩
      exact ⟨t, ht, ih.mp hrest⟩
    · rintro ⟨t, ht, hrest⟩
      exact ⟨t, ht, ih.mpr hrest⟩

/-- Agreement between `acceptLanguage` (Mathlib `NFA`) and Cslib's `Acceptor.language`. -/
theorem language_toAcceptNA (A : ThreeSortNFA α Q) :
    Acceptor.language A.toAcceptNA = A.acceptLanguage := by
  ext w
  rw [Acceptor.mem_language, mem_acceptLanguage_iff_evalFrom]
  simp only [Acceptor.Accepts, toAcceptNA]
  constructor
  · rintro ⟨s, hs, t, ht, hmtr⟩
    refine ⟨t, ht, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨s, hs, (mtr_toAcceptNA_iff A).mp hmtr⟩
  · rintro ⟨t, ht, heval⟩
    rw [NFA.mem_evalFrom_iff_exists] at heval
    rcases heval with ⟨s, hs, heval'⟩
    exact ⟨s, hs, t, ht, (mtr_toAcceptNA_iff A).mpr heval'⟩

/-- Agreement between `rejectLanguage` (Mathlib `NFA`) and Cslib's `Acceptor.language`. -/
theorem language_toRejectNA (A : ThreeSortNFA α Q) :
    Acceptor.language A.toRejectNA = A.rejectLanguage := by
  ext w
  rw [Acceptor.mem_language, mem_rejectLanguage_iff_evalFrom]
  simp only [Acceptor.Accepts, toRejectNA]
  constructor
  · rintro ⟨s, hs, t, ht, hmtr⟩
    refine ⟨t, ht, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨s, hs, (mtr_toRejectNA_iff A).mp hmtr⟩
  · rintro ⟨t, ht, heval⟩
    rw [NFA.mem_evalFrom_iff_exists] at heval
    rcases heval with ⟨s, hs, heval'⟩
    exact ⟨s, hs, t, ht, (mtr_toRejectNA_iff A).mpr heval'⟩

end ThreeSortNFA

/-! ### Learning Samples, Prefixes, Suffixes, and Consistency (`main.tex:295, 309, 430-438`) -/

/-- A finite learning sample `S = (S⁺, S⁻)` of positive and negative words (`main.tex:309`). -/
@[ext]
structure Sample (α : Type u) where
  /-- The finite set `S⁺` of positive words to be accepted. -/
  pos : Finset (List α)
  /-- The finite set `S⁻` of negative words to be rejected. -/
  neg : Finset (List α)

namespace Sample

variable {α : Type u} {Q : Type v}

/-- The combined sample `S = S⁺ ∪ S⁻` (`main.tex:309`). -/
def words [DecidableEq α] (S : Sample α) : Finset (List α) :=
  S.pos ∪ S.neg

theorem mem_words_iff [DecidableEq α] {S : Sample α} {w : List α} :
    w ∈ S.words ↔ w ∈ S.pos ∨ w ∈ S.neg :=
  Finset.mem_union

theorem mem_words_of_mem_pos [DecidableEq α] {S : Sample α} {w : List α} (h : w ∈ S.pos) :
    w ∈ S.words :=
  Finset.mem_union_left S.neg h

theorem mem_words_of_mem_neg [DecidableEq α] {S : Sample α} {w : List α} (h : w ∈ S.neg) :
    w ∈ S.words :=
  Finset.mem_union_right S.pos h

/-- The total word length `σ = ∑_{w ∈ S} |w|` (`main.tex:334-335`). -/
def totalLength [DecidableEq α] (S : Sample α) : ℕ :=
  ∑ w ∈ S.words, w.length

theorem totalLength_eq [DecidableEq α] (S : Sample α) :
    S.totalLength = ∑ w ∈ S.words, w.length := by rfl

/-- The standing assumption that the empty word `λ` is not in the sample (`main.tex:291`). -/
def NoEmptyWord (S : Sample α) : Prop :=
  [] ∉ S.pos ∧ [] ∉ S.neg

theorem noEmptyWord_iff (S : Sample α) :
    S.NoEmptyWord ↔ [] ∉ S.pos ∧ [] ∉ S.neg := by rfl

theorem ne_nil_of_mem_words [DecidableEq α] {S : Sample α} (h : S.NoEmptyWord)
    {w : List α} (hw : w ∈ S.words) : w ≠ [] := by
  intro hnil
  subst hnil
  exact (mem_words_iff.mp hw).elim h.1 h.2

/-- Sample consistency for a `3NFA`: disjoint accepting/rejecting states, every positive word
accepted and not rejected, and every negative word rejected and not accepted
(Constraints (1)–(5), `main.tex:352-373`). -/
def IsConsistent (A : ThreeSortNFA α Q) (S : Sample α) : Prop :=
  Disjoint A.accept A.reject ∧
  (∀ w ∈ S.pos, w ∈ A.acceptLanguage ∧ w ∉ A.rejectLanguage) ∧
  (∀ w ∈ S.neg, w ∈ A.rejectLanguage ∧ w ∉ A.acceptLanguage)

theorem isConsistent_iff (A : ThreeSortNFA α Q) (S : Sample α) :
    S.IsConsistent A ↔
      Disjoint A.accept A.reject ∧
      (∀ w ∈ S.pos, w ∈ A.acceptLanguage ∧ w ∉ A.rejectLanguage) ∧
      (∀ w ∈ S.neg, w ∈ A.rejectLanguage ∧ w ∉ A.acceptLanguage) := by rfl

/-- A sample-consistent `3NFA` can exist only if `S⁺` and `S⁻` are disjoint. -/
theorem disjoint_of_isConsistent {A : ThreeSortNFA α Q} {S : Sample α}
    (h : S.IsConsistent A) : Disjoint S.pos S.neg := by
  rw [Finset.disjoint_left]
  intro w hpos hneg
  exact (h.2.1 w hpos).2 (h.2.2 w hneg).1

/-- The finite set `Pref(w)` of prefixes of a word `w` (`main.tex:295`). -/
def wordPrefixes [DecidableEq α] (w : List α) : Finset (List α) :=
  w.inits.toFinset

/-- The finite set `Suf(w)` of suffixes of a word `w` (`main.tex:295`). -/
def wordSuffixes [DecidableEq α] (w : List α) : Finset (List α) :=
  w.tails.toFinset

/-- The finite set `Pref(W)` of prefixes of a word set `W` (`main.tex:295`). -/
def prefixes [DecidableEq α] (W : Finset (List α)) : Finset (List α) :=
  W.biUnion wordPrefixes

/-- The finite set `Suf(W)` of suffixes of a word set `W` (`main.tex:295`). -/
def suffixes [DecidableEq α] (W : Finset (List α)) : Finset (List α) :=
  W.biUnion wordSuffixes

/-- The non-empty prefixes of a finite word set `W`. -/
def nonemptyPrefixes [DecidableEq α] (W : Finset (List α)) : Finset (List α) :=
  (prefixes W).erase []

/-- The non-empty suffixes of a finite word set `W`. -/
def nonemptySuffixes [DecidableEq α] (W : Finset (List α)) : Finset (List α) :=
  (suffixes W).erase []

theorem mem_wordPrefixes_iff [DecidableEq α] {u w : List α} :
    u ∈ wordPrefixes w ↔ u <+: w := by
  simp [wordPrefixes]

theorem mem_wordSuffixes_iff [DecidableEq α] {v w : List α} :
    v ∈ wordSuffixes w ↔ v <:+ w := by
  simp [wordSuffixes]

theorem mem_prefixes_iff [DecidableEq α] {u : List α} {W : Finset (List α)} :
    u ∈ prefixes W ↔ ∃ w ∈ W, u <+: w := by
  simp [prefixes, mem_wordPrefixes_iff]

theorem mem_suffixes_iff [DecidableEq α] {v : List α} {W : Finset (List α)} :
    v ∈ suffixes W ↔ ∃ w ∈ W, v <:+ w := by
  simp [suffixes, mem_wordSuffixes_iff]

theorem mem_nonemptyPrefixes_iff [DecidableEq α] {u : List α} {W : Finset (List α)} :
    u ∈ nonemptyPrefixes W ↔ u ≠ [] ∧ ∃ w ∈ W, u <+: w := by
  simp [nonemptyPrefixes, mem_prefixes_iff]

theorem mem_nonemptySuffixes_iff [DecidableEq α] {v : List α} {W : Finset (List α)} :
    v ∈ nonemptySuffixes W ↔ v ≠ [] ∧ ∃ w ∈ W, v <:+ w := by
  simp [nonemptySuffixes, mem_suffixes_iff]

theorem card_wordPrefixes_le [DecidableEq α] (w : List α) :
    (wordPrefixes w).card ≤ w.length + 1 := by
  calc
    (wordPrefixes w).card ≤ w.inits.length := List.toFinset_card_le w.inits
    _ = w.length + 1 := List.length_inits w

theorem card_wordSuffixes_le [DecidableEq α] (w : List α) :
    (wordSuffixes w).card ≤ w.length + 1 := by
  calc
    (wordSuffixes w).card ≤ w.tails.length := List.toFinset_card_le w.tails
    _ = w.length + 1 := List.length_tails w

theorem card_nonemptyPrefixes_le [DecidableEq α] (W : Finset (List α)) :
    (nonemptyPrefixes W).card ≤ ∑ w ∈ W, w.length := by
  have hsub : nonemptyPrefixes W ⊆ W.biUnion (fun w ↦ (wordPrefixes w).erase []) := by
    intro u hu
    rw [nonemptyPrefixes, Finset.mem_erase, mem_prefixes_iff] at hu
    rcases hu with ⟨hne, w, hw, hpref⟩
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_erase.mpr ⟨hne, mem_wordPrefixes_iff.mpr hpref⟩⟩
  calc
    (nonemptyPrefixes W).card
        ≤ (W.biUnion (fun w ↦ (wordPrefixes w).erase [])).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ W, ((wordPrefixes w).erase []).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ W, w.length := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hnil : [] ∈ wordPrefixes w := mem_wordPrefixes_iff.mpr List.nil_prefix
      have hcard := card_wordPrefixes_le w
      rw [Finset.card_erase_of_mem hnil]
      omega

theorem card_nonemptySuffixes_le [DecidableEq α] (W : Finset (List α)) :
    (nonemptySuffixes W).card ≤ ∑ w ∈ W, w.length := by
  have hsub : nonemptySuffixes W ⊆ W.biUnion (fun w ↦ (wordSuffixes w).erase []) := by
    intro v hv
    rw [nonemptySuffixes, Finset.mem_erase, mem_suffixes_iff] at hv
    rcases hv with ⟨hne, w, hw, hsuf⟩
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_erase.mpr ⟨hne, mem_wordSuffixes_iff.mpr hsuf⟩⟩
  calc
    (nonemptySuffixes W).card
        ≤ (W.biUnion (fun w ↦ (wordSuffixes w).erase [])).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ W, ((wordSuffixes w).erase []).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ W, w.length := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hnil : [] ∈ wordSuffixes w := mem_wordSuffixes_iff.mpr List.nil_suffix
      have hcard := card_wordSuffixes_le w
      rw [Finset.card_erase_of_mem hnil]
      omega

/-- The set `Ω(v) = {w ∈ S | v is a suffix of w}` (`main.tex:430`). -/
def suffixCover [DecidableEq α] (S : Sample α) (v : List α) : Finset (List α) :=
  S.words.filter (fun w ↦ v <:+ w)

theorem mem_suffixCover_iff [DecidableEq α] (S : Sample α) (v w : List α) :
    w ∈ S.suffixCover v ↔ w ∈ S.words ∧ v <:+ w :=
  Finset.mem_filter

/-- The suffix ordering `v₁ ≽ v₂ ↔ |v₁| · |Ω(v₁)| ≥ |v₂| · |Ω(v₂)|` (`main.tex:433`). -/
def suffixGe [DecidableEq α] (S : Sample α) (v₁ v₂ : List α) : Prop :=
  v₁.length * (S.suffixCover v₁).card ≥ v₂.length * (S.suffixCover v₂).card

theorem suffixGe_iff [DecidableEq α] (S : Sample α) (v₁ v₂ : List α) :
    S.suffixGe v₁ v₂ ↔
      v₁.length * (S.suffixCover v₁).card ≥ v₂.length * (S.suffixCover v₂).card := by rfl

/-- The ILS fitness function `f(S_p, S_s) = |Pref(S_p)| + k · |Suf(S_s)|` (`main.tex:438`). -/
def ilsFitness [DecidableEq α] (k : ℕ) (S_p S_s : Finset (List α)) : ℕ :=
  (prefixes S_p).card + k * (suffixes S_s).card

theorem ilsFitness_eq [DecidableEq α] (k : ℕ) (S_p S_s : Finset (List α)) :
    ilsFitness k S_p S_s = (prefixes S_p).card + k * (suffixes S_s).card := by rfl

end Sample

/-! ### Physical Paths and Occurrence Counting (`main.tex:660-686`) -/

section PhysicalPaths

variable {α : Type u} {Q : Type v}

private def pathConsEmb (M : NFA α Q) (q₁ q₂ : Q) (a : α) (x : List α)
    (t : Q) (ht : t ∈ M.step q₁ a) :
    M.Path t q₂ x ↪ M.Path q₁ q₂ (a :: x) where
  toFun p := NFA.Path.cons t q₁ q₂ a x ht p
  inj' p₁ p₂ hp := by cases hp; rfl

private theorem pathCons_pairwiseDisjoint (M : NFA α Q) [Fintype Q]
    [∀ q s, DecidablePred (· ∈ M.step q s)] (q₁ q₂ : Q) (a : α) (x : List α)
    (f : ∀ t : Q, Finset (M.Path t q₂ x)) :
    ((Finset.univ.filter (fun t ↦ t ∈ M.step q₁ a)).attach :
      Set {t : Q // t ∈ Finset.univ.filter (fun t ↦ t ∈ M.step q₁ a)}).PairwiseDisjoint
      (fun t ↦ (f t.1).map (pathConsEmb M q₁ q₂ a x t.1 (Finset.mem_filter.mp t.2).2)) := by
  intro t₁ _ t₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp hp₂ with ⟨_, _, hp⟩
  have ht : t₂.1 = t₁.1 := by injection hp
  exact hne (Subtype.ext ht.symm)

/-- The finite set `Π_{w, q₁, q₂}` of all physical paths for `w` from `q₁` to `q₂` in `M`
(`main.tex:666-668`), enumerated computably over `Mathlib.Computability.NFA.Path`. -/
def pathFinset (M : NFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ M.step q s)] :
    ∀ (q₁ q₂ : Q) (w : List α), Finset (M.Path q₁ q₂ w)
  | q₁, q₂, [] =>
      if h : q₁ = q₂ then {h ▸ NFA.Path.nil q₁} else ∅
  | q₁, q₂, a :: x =>
      (Finset.univ.filter (fun t ↦ t ∈ M.step q₁ a)).attach.disjiUnion
        (fun t ↦ (pathFinset M t.1 q₂ x).map
          (pathConsEmb M q₁ q₂ a x t.1 (Finset.mem_filter.mp t.2).2))
        (pathCons_pairwiseDisjoint M q₁ q₂ a x (fun t ↦ pathFinset M t q₂ x))

@[simp]
theorem pathFinset_nil_self (M : NFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ M.step q s)] (q : Q) :
    pathFinset M q q [] = {NFA.Path.nil q} := by
  simp [pathFinset]

theorem pathFinset_nil_of_ne (M : NFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ M.step q s)] {q₁ q₂ : Q} (h : q₁ ≠ q₂) :
    pathFinset M q₁ q₂ [] = ∅ := by
  simp [pathFinset, h]

/-- Every physical path belongs to `pathFinset`. -/
theorem mem_pathFinset (M : NFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ M.step q s)] {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    p ∈ pathFinset M q₁ q₂ w := by
  induction p with
  | nil s =>
    simp [pathFinset]
  | cons t s u a x ht rest ih =>
    rw [pathFinset, Finset.mem_disjiUnion]
    refine ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact Finset.mem_map.mpr ⟨rest, ih, rfl⟩

/-- Equation lemma for summing any function over `pathFinset` along a cons word `a :: x`. -/
theorem sum_pathFinset_cons {β : Type*} [AddCommMonoid β]
    (M : NFA α Q) [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ M.step q s)]
    (q₁ q₂ : Q) (a : α) (x : List α) (f : M.Path q₁ q₂ (a :: x) → β) :
    ∑ p ∈ pathFinset M q₁ q₂ (a :: x), f p =
      ∑ t ∈ (Finset.univ.filter (fun t ↦ t ∈ M.step q₁ a)).attach,
        ∑ p ∈ pathFinset M t.1 q₂ x,
          f (NFA.Path.cons t.1 q₁ q₂ a x (Finset.mem_filter.mp t.2).2 p) := by
  rw [pathFinset, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_map]
  rfl

theorem pathFinset_nonempty_iff_mem_evalFrom (M : NFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ M.step q s)] (q₁ q₂ : Q) (w : List α) :
    (pathFinset M q₁ q₂ w).Nonempty ↔ q₂ ∈ M.evalFrom {q₁} w := by
  rw [NFA.mem_evalFrom_iff_nonempty_path]
  constructor
  · rintro ⟨p, _⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    exact ⟨p, mem_pathFinset M p⟩

/-- `occ(p)(Δ_{s, q, q'})`: number of occurrences of the physical transition `(q, s, q')` in the
physical path `p` (`main.tex:670-686`). -/
def pathOcc [DecidableEq α] [DecidableEq Q] {M : NFA α Q} {q₁ q₂ : Q} {w : List α} :
    M.Path q₁ q₂ w → Q → α → Q → ℕ
  | .nil _, _, _, _ => 0
  | .cons t s _ a _ _ rest, q, sym, q' =>
      (if s = q ∧ a = sym ∧ t = q' then 1 else 0) + pathOcc rest q sym q'

@[simp]
theorem pathOcc_nil [DecidableEq α] [DecidableEq Q] {M : NFA α Q} (s q : Q) (sym : α) (q' : Q) :
    pathOcc (M := M) (NFA.Path.nil s) q sym q' = 0 := by
  rfl

@[simp]
theorem pathOcc_cons [DecidableEq α] [DecidableEq Q] {M : NFA α Q}
    {t s u : Q} {a : α} {x : List α} (ht : t ∈ M.step s a) (rest : M.Path t u x)
    (q : Q) (sym : α) (q' : Q) :
    pathOcc (NFA.Path.cons t s u a x ht rest) q sym q' =
      (if s = q ∧ a = sym ∧ t = q' then 1 else 0) + pathOcc rest q sym q' := by
  rfl

/-- Transitions absent from `M.step` never occur in any physical path. -/
theorem pathOcc_eq_zero_of_not_step [DecidableEq α] [DecidableEq Q] {M : NFA α Q}
    {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) {q q' : Q} {sym : α}
    (h : q' ∉ M.step q sym) :
    pathOcc p q sym q' = 0 := by
  induction p with
  | nil _ => rfl
  | cons t s _ a _ ht rest ih =>
    rw [pathOcc_cons, ih, add_zero]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl, rfl⟩
      exact absurd ht h
    · rfl

/-- The sum of transition occurrence counts along any physical path equals the word length. -/
theorem sum_pathOcc_eq_length [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    {M : NFA α Q} {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) :
    ∑ q : Q, ∑ sym : α, ∑ q' : Q, pathOcc p q sym q' = w.length := by
  induction p with
  | nil _ =>
    simp
  | cons t s _ a x _ rest ih =>
    simp only [pathOcc_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 :
        ∑ q : Q, ∑ sym : α, ∑ q' : Q, (if s = q ∧ a = sym ∧ t = q' then (1 : ℕ) else 0) = 1 := by
      have hinner : ∀ q : Q, ∀ sym : α,
          ∑ q' : Q, (if s = q ∧ a = sym ∧ t = q' then (1 : ℕ) else 0) =
            if s = q ∧ a = sym then 1 else 0 := by
        intro q sym
        rcases eq_or_ne s q with rfl | hsq
        · rcases eq_or_ne a sym with rfl | has
          · simp
          · simp [has]
        · simp [hsq]
      simp_rw [hinner]
      have hmid : ∀ q : Q,
          ∑ sym : α, (if s = q ∧ a = sym then (1 : ℕ) else 0) = if s = q then 1 else 0 := by
        intro q
        rcases eq_or_ne s q with rfl | hsq
        · simp
        · simp [hsq]
      simp_rw [hmid]
      simp
    rw [h1, add_comm]

/-- Kirchhoff flow conservation along any single physical path `p` from `q₁` to `q₂`:
for every state `q`, incoming visits (plus 1 if `q = q₁`) equal outgoing visits
(plus 1 if `q = q₂`). -/
theorem pathOcc_flow_balance [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    {M : NFA α Q} {q₁ q₂ : Q} {w : List α} (p : M.Path q₁ q₂ w) (q : Q) :
    (if q = q₁ then 1 else 0) + ∑ q' : Q, ∑ sym : α, pathOcc p q' sym q =
      (if q = q₂ then 1 else 0) + ∑ q' : Q, ∑ sym : α, pathOcc p q sym q' := by
  induction p with
  | nil s =>
    simp
  | cons t s u a x _ rest ih =>
    simp only [pathOcc_cons, Finset.sum_add_distrib]
    have hin :
        ∑ q' : Q, ∑ sym : α, (if s = q' ∧ a = sym ∧ t = q then (1 : ℕ) else 0) =
          if q = t then 1 else 0 := by
      rcases eq_or_ne t q with rfl | hqt
      · trans ∑ q' : Q, if s = q' then (1 : ℕ) else 0
        · refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rcases eq_or_ne s q' with rfl | hsq
          · simp
          · simp [hsq]
        · simp
      · have hne : q ≠ t := Ne.symm hqt
        simp [hqt, hne]
    have hout :
        ∑ q' : Q, ∑ sym : α, (if s = q ∧ a = sym ∧ t = q' then (1 : ℕ) else 0) =
          if q = s then 1 else 0 := by
      rcases eq_or_ne s q with rfl | hqs
      · trans ∑ q' : Q, if t = q' then (1 : ℕ) else 0
        · refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rcases eq_or_ne t q' with rfl | htq
          · simp
          · simp [htq]
        · simp
      · have hne : q ≠ s := Ne.symm hqs
        simp [hqs, hne]
    rw [hin, hout]
    omega

end PhysicalPaths

/-! ### Weighted-Frequency Automata (`3_NWFFA`, Definition 2, `main.tex:596-722`) -/

/-- The eight non-negative real weights `ω_{(f,+,+)}, …, ω_{(δ,-,?)}` parameterizing the
transformation from a `3NFA` to a `3_NWFFA` (`main.tex:628-652, 721`). -/
@[ext]
structure WeightConfig where
  /-- Weight `ω_{(f,+,+)}` for positive words ending in accepting states. -/
  finalPosAccept : ℝ≥0
  /-- Weight `ω_{(f,+,?)}` for positive words ending in non-conclusive ("whatever") states. -/
  finalPosWhatever : ℝ≥0
  /-- Weight `ω_{(f,-,-)}` for negative words ending in rejecting states. -/
  finalNegReject : ℝ≥0
  /-- Weight `ω_{(f,-,?)}` for negative words ending in non-conclusive ("whatever") states. -/
  finalNegWhatever : ℝ≥0
  /-- Weight `ω_{(δ,+,+)}` for transitions on positive paths ending in accepting states. -/
  transPosAccept : ℝ≥0
  /-- Weight `ω_{(δ,+,?)}` for transitions on positive paths ending in non-conclusive states. -/
  transPosWhatever : ℝ≥0
  /-- Weight `ω_{(δ,-,-)}` for transitions on negative paths ending in rejecting states. -/
  transNegReject : ℝ≥0
  /-- Weight `ω_{(δ,-,?)}` for transitions on negative paths ending in non-conclusive states. -/
  transNegWhatever : ℝ≥0

/-- Unit weight configuration setting all eight weights to `1` (`main.tex:905`). -/
@[expose, simps]
def WeightConfig.unit : WeightConfig where
  finalPosAccept := 1
  finalPosWhatever := 1
  finalNegReject := 1
  finalNegWhatever := 1
  transPosAccept := 1
  transPosWhatever := 1
  transNegReject := 1
  transNegWhatever := 1

/-- A 3-sort non-deterministic weighted-frequency finite automaton (`3_NWFFA`, Definition 2,
`main.tex:596-722`). It extends a `3NFA` with non-negative weighted-frequency functions
`Ω_{(f,+)}, Ω_{(f,-)} : Q → ℝ≥0` and `Ω_{(δ,+)}, Ω_{(δ,-)} : Q → α → Q → ℝ≥0`. -/
@[ext]
structure ThreeSortNWFFA (α : Type u) (Q : Type v) extends ThreeSortNFA α Q where
  /-- Weighted frequency `Ω_{(f,+)}` for positive words ending at a state. -/
  finalPosWeight : Q → ℝ≥0
  /-- Weighted frequency `Ω_{(f,-)}` for negative words ending at a state. -/
  finalNegWeight : Q → ℝ≥0
  /-- Weighted frequency `Ω_{(δ,+)}` for positive words traversing a transition. -/
  transPosWeight : Q → α → Q → ℝ≥0
  /-- Weighted frequency `Ω_{(δ,-)}` for negative words traversing a transition. -/
  transNegWeight : Q → α → Q → ℝ≥0

/-! ### Probabilistic Automata (`3_NPFA`, Definition 3, `main.tex:741-780`) -/

/-- A 3-sort non-deterministic probabilistic finite automaton (`3_NPFA`, Definition 3,
`main.tex:741-780`): an 8-tuple `(Q, Σ, I, δ, Γ_{(f,+)}, Γ_{(f,-)}, Γ_{(δ,+)}, Γ_{(δ,-)})`. -/
@[ext]
structure ThreeSortNPFA (α : Type u) (Q : Type v) where
  /-- The transition function `δ : Q × Σ → 2^Q`. -/
  step : Q → α → Set Q
  /-- The set `I` of initial states. -/
  start : Set Q
  /-- Accepting final-state probability `Γ_{(f,+)} : Q → ℝ`. -/
  finalPosProb : Q → ℝ
  /-- Rejecting final-state probability `Γ_{(f,-)} : Q → ℝ`. -/
  finalNegProb : Q → ℝ
  /-- Positive-word transition probability `Γ_{(δ,+)} : Q × Σ × Q → ℝ`. -/
  transPosProb : Q → α → Q → ℝ
  /-- Negative-word transition probability `Γ_{(δ,-)} : Q × Σ × Q → ℝ`. -/
  transNegProb : Q → α → Q → ℝ

namespace ThreeSortNPFA

variable {α : Type u} {Q : Type v}

/-- The underlying `NFA` transition structure of a `3_NPFA` (with arbitrary acceptance set `F`). -/
@[expose, simps]
def toNFA (A : ThreeSortNPFA α Q) (F : Set Q) : NFA α Q where
  step := A.step
  start := A.start
  accept := F

/-- All state and transition probabilities of a `3_NPFA` lie in `[0, 1]` (`main.tex:757-763`). -/
def InUnitInterval (A : ThreeSortNPFA α Q) : Prop :=
  (∀ q, 0 ≤ A.finalPosProb q ∧ A.finalPosProb q ≤ 1) ∧
  (∀ q, 0 ≤ A.finalNegProb q ∧ A.finalNegProb q ≤ 1) ∧
  (∀ q s q', 0 ≤ A.transPosProb q s q' ∧ A.transPosProb q s q' ≤ 1) ∧
  (∀ q s q', 0 ≤ A.transNegProb q s q' ∧ A.transNegProb q s q' ≤ 1)

/-- The intended stochastic normalization constraint for a `3_NPFA` (repaired Definition 3,
`main.tex:769-779` & `810-884`): at every state `q`, the final probability plus the sum of
outgoing transition probabilities equals `1`, for both `+` and `-`. -/
def IsStochastic [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) : Prop :=
  (∀ q : Q, A.finalPosProb q + ∑ q' : Q, ∑ s : α, A.transPosProb q s q' = 1) ∧
  (∀ q : Q, A.finalNegProb q + ∑ q' : Q, ∑ s : α, A.transNegProb q s q' = 1)

/-- The substochastic normalization condition (allowing inactive states with zero outgoing and
final weight to sum to `0` rather than `1`). -/
def IsSubstochastic [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) : Prop :=
  (∀ q : Q, A.finalPosProb q + ∑ q' : Q, ∑ s : α, A.transPosProb q s q' ≤ 1) ∧
  (∀ q : Q, A.finalNegProb q + ∑ q' : Q, ∑ s : α, A.transNegProb q s q' ≤ 1)

/-- The literal displayed constraint of Definition 3 (`main.tex:772-776`), where `Γ_{(f,±)}(q)`
is placed inside the double sum over `(q', s) ∈ Q × Σ`. -/
def IsLiteralDef3Stochastic [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) : Prop :=
  (∀ q : Q, ∑ q' : Q, ∑ s : α, (A.transPosProb q s q' + A.finalPosProb q) = 1) ∧
  (∀ q : Q, ∑ q' : Q, ∑ s : α, (A.transNegProb q s q' + A.finalNegProb q) = 1)

theorem inUnitInterval_iff (A : ThreeSortNPFA α Q) :
    A.InUnitInterval ↔
      (∀ q, 0 ≤ A.finalPosProb q ∧ A.finalPosProb q ≤ 1) ∧
      (∀ q, 0 ≤ A.finalNegProb q ∧ A.finalNegProb q ≤ 1) ∧
      (∀ q s q', 0 ≤ A.transPosProb q s q' ∧ A.transPosProb q s q' ≤ 1) ∧
      (∀ q s q', 0 ≤ A.transNegProb q s q' ∧ A.transNegProb q s q' ≤ 1) := by rfl

theorem isStochastic_iff [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) :
    A.IsStochastic ↔
      (∀ q : Q, A.finalPosProb q + ∑ q' : Q, ∑ s : α, A.transPosProb q s q' = 1) ∧
      (∀ q : Q, A.finalNegProb q + ∑ q' : Q, ∑ s : α, A.transNegProb q s q' = 1) := by rfl

theorem isSubstochastic_iff [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) :
    A.IsSubstochastic ↔
      (∀ q : Q, A.finalPosProb q + ∑ q' : Q, ∑ s : α, A.transPosProb q s q' ≤ 1) ∧
      (∀ q : Q, A.finalNegProb q + ∑ q' : Q, ∑ s : α, A.transNegProb q s q' ≤ 1) := by rfl

theorem isLiteralDef3Stochastic_iff [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) :
    A.IsLiteralDef3Stochastic ↔
      (∀ q : Q, ∑ q' : Q, ∑ s : α, (A.transPosProb q s q' + A.finalPosProb q) = 1) ∧
      (∀ q : Q, ∑ q' : Q, ∑ s : α, (A.transNegProb q s q' + A.finalNegProb q) = 1) := by rfl

theorem isSubstochastic_of_isStochastic [Fintype α] [Fintype Q] {A : ThreeSortNPFA α Q}
    (h : A.IsStochastic) : A.IsSubstochastic :=
  ⟨fun q ↦ (h.1 q).le, fun q ↦ (h.2 q).le⟩

end ThreeSortNPFA

end Papers.arxiv_2401_01314
