module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Stream.Defs
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Stream.Init

/-!
# Denotational Semantics of Reductive Reasoning

Formalization of the fixed-point preliminaries (Section 1) and the denotational semantics of
reduction operators, reduction states, termination conditions, and soundness/completeness relative
to deductive calculi (Sections 3.1 and 3.3) from Gheorghiu and Pym, *"Semantic Foundations of
Reductive Reasoning"* (`arXiv:2412.14758`, `main.tex`). All
declarations reside inside `namespace Papers.arxiv_2412_14758`.

## Main declarations

- **Inductive and coinductive string fixed points**:
  `AbChar`, `NoConsecB`, `noConsecB_iff_no_adj_b_and_getLast_ne_b`, `noConsecBOp`,
  `mem_lfp_noConsecBOp_iff`, `iUnion_iterate_noConsecBOp_empty`, `coindErratumOp`,
  `erratum_coind_gfp_counterexample`, `iUnion_iterate_coindErratumOp_empty`, `noConsecBStreamOp`,
  `mem_gfp_noConsecBStreamOp_iff`, `iInter_iterate_noConsecBStreamOp_univ`.
- **Denotational reduction operators and states**:
  `ReductionOp`, `ReductionOp.dom`, `RedStep`, `RedSystemStep`, `ReducesTo`, `IsEmptyState`,
  `IsIrreducibleState`, `isIrreducibleState_iff_not_redSystemStep`, `IsSystemSound`,
  `IsSystemComplete`.
- **Deductive systems, faithfulness, adequacy, soundness, and completeness**:
  `DeductiveSystem`, `DeductiveSystem.Provable`, `DeductiveSystem.IsSound`,
  `DeductiveSystem.IsComplete`, `IsFaithful`, `IsAdequate`, `reducesTo_empty_subset`,
  `reducesTo_empty_union`, `isSystemSound_of_isFaithful`, `isSystemComplete_of_isAdequate`.
- **Concrete examples and non-vacuity witnesses**:
  `AliceBobGoal`, `aliceBobRedOp`, `LJSequent`, `impLeftOp`, `axHeadOp`, `ljImpAxOps`,
  `ex_infinite_reduction`, `ex_t1_terminating`, `erratum_t2_counterexample`, `ex_t2_repaired`,
  `ljImpAxCalculus`, `isFaithful_ljImpAxOps`, `isAdequate_ljImpAxOps`, `isSystemSound_ljImpAxOps`,
  `isSystemComplete_ljImpAxOps`, `ljImpAxCalculus_provable_liProves`.

## Source correspondence

- `main.tex`:
  `AbChar`, `NoConsecB`, `noConsecB_iff_no_adj_b_and_getLast_ne_b`, `noConsecBOp`,
  `mem_lfp_noConsecBOp_iff`, `iUnion_iterate_noConsecBOp_empty`, `coindErratumOp`,
  `coindErratumOp_gfp_eq_univ`, `erratum_coind_gfp_counterexample`, `lfp_coindErratumOp_eq`,
  `iUnion_iterate_coindErratumOp_empty`, `noConsecBStreamOp`, `mem_gfp_noConsecBStreamOp_iff`,
  `iInter_iterate_noConsecBStreamOp_univ`.
- `main.tex`:
  denotational reduction operators, state transitions, termination, and soundness/completeness.
- `main.tex`:
  `AliceBobGoal`, `aliceBobRedOp`, `aliceBobRedOp_step`, `aliceBobRedOp_reducesTo`,
  `aliceBobRedOp_irreducible`.
- `main.tex`:
  `ReductionOp`, `ReductionOp.dom`, `RedStep`, `RedSystemStep`, `ReducesTo`.
- `main.tex`:
  `IsEmptyState`, `IsSystemSound`, `IsSystemComplete`.
- `main.tex`:
  `IsIrreducibleState`, `isIrreducibleState_iff_not_redSystemStep`,
  `IsEmptyState.not_isIrreducibleState`.
- `main.tex`:
  `LJSequent`, `impLeftOp`, `ex_infinite_reduction`, `not_reducesTo_empty_impLeftOp`.
- `main.tex`:
  `axHeadOp`, `ljImpAxOps`, `ex_t1_terminating`.
- `main.tex` (Section 3.1, Termination T2 example):
  `erratum_t2_counterexample`, `ex_t2_repaired`, `isIrreducibleState_singleton_iff`.
- `main.tex` (Section 3.3, Soundness & Completeness):
  `DeductiveSystem`, `DeductiveSystem.Provable`, `DeductiveSystem.IsSound`,
  `DeductiveSystem.IsComplete`, `IsFaithful`, `IsAdequate`, `reducesTo_empty_subset`,
  `reducesTo_empty_union`, `isSystemSound_of_isFaithful`, `isSystemComplete_of_isAdequate`,
  `ljImpAxCalculus`, `isFaithful_ljImpAxOps`, `isAdequate_ljImpAxOps`, `isSystemSound_ljImpAxOps`,
  `isSystemComplete_ljImpAxOps`, `ljImpAxCalculus_provable_liProves`.

## Formalization Notes

1. **Section 1 coinductive fixed-point operator**:
   The source defines `f(X) := X ∪ {ε} ∪ {aw | w ∈ X} ∪ {baw | aw ∈ X}` and identifies its
   greatest fixed point as the set of strings without consecutive `b`s. Because `X ⊆ f(X)` for
   every `X`, `OrderHom.gfp coindErratumOp = Set.univ`, which includes `[.b, .b]`
   (`erratum_coind_gfp_counterexample`). Moreover, the three inductive rules omit finite strings
   ending in `b` such as `[.b]` (`not_noConsecB_singleton_b`; characterized sharply by
   `noConsecB_iff_no_adj_b_and_getLast_ne_b`). Removing `X ∪` and `{ε}` and passing to
   `Stream' AbChar` yields `noConsecBStreamOp`, whose greatest fixed point coincides with infinite
   streams having no consecutive `.b`s (`mem_gfp_noConsecBStreamOp_iff`).
2. **Section 3.1 Termination T2 example**:
   The source asserts that for `ρ₁` (`impLeftOp`) and `ρ₂` (`axHeadOp`), `[φ] ▷ ψ` is
   irreducible whenever `φ ≠ ψ`. When `φ` is an implication `χ₁.imp χ₂`, `impLeftOp` applies even
   when `φ ≠ ψ` (`erratum_t2_counterexample`). Irreducibility holds precisely when `φ ≠ ψ` and
   `∀ χ₁ χ₂, φ ≠ χ₁.imp χ₂` (`ex_t2_repaired`, `isIrreducibleState_singleton_iff`).
-/

public section

universe u

namespace Papers.arxiv_2412_14758

/-! ### Section 1: Inductive and Coinductive String Fixed Points -/

section StringFixedPoints

/-- Binary alphabet `{a, b}` used in the inductive and coinductive string examples. -/
inductive AbChar : Type
  /-- Letter `a`. -/
  | a : AbChar
  /-- Letter `b`. -/
  | b : AbChar
  deriving DecidableEq

/-- `AbChar` is inhabited by `AbChar.a`. -/
instance : Inhabited AbChar := ⟨.a⟩

/-- Inductive string predicate generated by `[]`, `w ↦ a :: w`, and `a :: w ↦ b :: a :: w`. -/
inductive NoConsecB : List AbChar → Prop
  /-- Empty string base case. -/
  | nil : NoConsecB []
  /-- Prepending `a` to any valid string. -/
  | consA {w : List AbChar} : NoConsecB w → NoConsecB (.a :: w)
  /-- Prepending `b` to any valid string starting with `a`. -/
  | consBA {w : List AbChar} : NoConsecB (.a :: w) → NoConsecB (.b :: .a :: w)

/-- Strings satisfying `NoConsecB` contain no two adjacent occurrences of `AbChar.b`. -/
theorem NoConsecB.no_adj_b {w : List AbChar} (hw : NoConsecB w) :
    ∀ i : ℕ, (hi : i + 1 < w.length) → ¬ (w[i] = .b ∧ w[i + 1] = .b) := by
  induction hw with
  | nil =>
    intro i hi
    simp at hi
  | consA _ ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      intro h
      exact absurd h.1 (by decide)
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      exact ih j hi
  | consBA _ ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      intro h
      exact absurd h.2 (by decide)
    | succ j =>
      exact ih j (by simpa using hi)

/-- Formalization note: the singleton `[AbChar.b]` is omitted by the three inductive rules in
`NoConsecB`. -/
theorem not_noConsecB_singleton_b : ¬ NoConsecB [.b] := by
  intro h
  cases h

/-- The two-character string `[AbChar.b, AbChar.b]` does not satisfy `NoConsecB`. -/
theorem not_noConsecB_bb : ¬ NoConsecB [.b, .b] := by
  intro h
  cases h

/-- Monotone fixed-point operator on finite string sets corresponding to `NoConsecB`:
`X ↦ {[]} ∪ {.a :: w | w ∈ X} ∪ {.b :: .a :: w | .a :: w ∈ X}`. -/
@[expose]
def noConsecBOp : Set (List AbChar) →o Set (List AbChar) where
  toFun X := {[]} ∪ {u | ∃ w ∈ X, u = .a :: w} ∪ {u | ∃ w, .a :: w ∈ X ∧ u = .b :: .a :: w}
  monotone' _ _ h u hu := by
    rcases hu with (rfl | ⟨w, hw, rfl⟩) | ⟨w, haw, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨w, h hw, rfl⟩)
    · exact Or.inr ⟨w, h haw, rfl⟩

/-- Definitional expansion of `noConsecBOp`. -/
lemma noConsecBOp_def (X : Set (List AbChar)) :
    noConsecBOp X =
      {[]} ∪ {u | ∃ w ∈ X, u = .a :: w} ∪ {u | ∃ w, .a :: w ∈ X ∧ u = .b :: .a :: w} := rfl

/-- Membership characterization for `noConsecBOp`. -/
@[simp, grind =] theorem mem_noConsecBOp_iff {X : Set (List AbChar)} {u : List AbChar} :
    u ∈ noConsecBOp X ↔
      u = [] ∨ (∃ w ∈ X, u = .a :: w) ∨ (∃ w, .a :: w ∈ X ∧ u = .b :: .a :: w) := by
  simp only [noConsecBOp_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_assoc]

/-- The least fixed point of `noConsecBOp` coincides with the inductive predicate `NoConsecB`. -/
theorem mem_lfp_noConsecBOp_iff {w : List AbChar} :
    w ∈ OrderHom.lfp noConsecBOp ↔ NoConsecB w := by
  constructor
  · intro hw
    have hpre : noConsecBOp {u | NoConsecB u} ⊆ {u | NoConsecB u} := by
      intro u hu
      rcases (mem_noConsecBOp_iff).1 hu with rfl | ⟨v, hv, rfl⟩ | ⟨v, hav, rfl⟩
      · exact .nil
      · exact .consA hv
      · exact .consBA hav
    exact OrderHom.lfp_le noConsecBOp hpre hw
  · intro hw
    induction hw with
    | nil =>
      rw [← noConsecBOp.map_lfp]
      exact (mem_noConsecBOp_iff).2 (Or.inl rfl)
    | consA _ ih =>
      rw [← noConsecBOp.map_lfp]
      exact (mem_noConsecBOp_iff).2 (Or.inr (Or.inl ⟨_, ih, rfl⟩))
    | consBA _ ih =>
      rw [← noConsecBOp.map_lfp]
      exact (mem_noConsecBOp_iff).2 (Or.inr (Or.inr ⟨_, ih, rfl⟩))

/-- The inflationary monotone operator `X ↦ X ∪ noConsecBOp X` on sets of finite strings over
`AbChar`. -/
@[expose]
def coindErratumOp : Set (List AbChar) →o Set (List AbChar) where
  toFun X := X ∪ noConsecBOp X
  monotone' _ _ h := Set.union_subset_union h (noConsecBOp.mono h)

/-- Definitional expansion of `coindErratumOp`. -/
lemma coindErratumOp_def (X : Set (List AbChar)) :
    coindErratumOp X = X ∪ noConsecBOp X := rfl

/-- Membership characterization for `coindErratumOp`. -/
@[simp, grind =] theorem mem_coindErratumOp_iff {X : Set (List AbChar)} {w : List AbChar} :
    w ∈ coindErratumOp X ↔ w ∈ X ∨ w ∈ noConsecBOp X := Iff.rfl

/-- Because `X ⊆ coindErratumOp X` for every set `X`, `OrderHom.gfp coindErratumOp = Set.univ`. -/
theorem coindErratumOp_gfp_eq_univ : OrderHom.gfp coindErratumOp = Set.univ := by
  apply Set.eq_univ_iff_forall.2
  intro w
  exact OrderHom.le_gfp coindErratumOp Set.subset_union_left (Set.mem_univ w)

/-- Erratum witness: `[AbChar.b, AbChar.b]` belongs to `OrderHom.gfp coindErratumOp`, even though
it contains consecutive `b`s. -/
theorem erratum_coind_gfp_counterexample : [.b, .b] ∈ OrderHom.gfp coindErratumOp := by
  rw [coindErratumOp_gfp_eq_univ]
  trivial

/-- On least fixed points, adding `X ∪` does not alter the fixed point:
`OrderHom.lfp coindErratumOp = OrderHom.lfp noConsecBOp`. -/
theorem lfp_coindErratumOp_eq : OrderHom.lfp coindErratumOp = OrderHom.lfp noConsecBOp := by
  apply le_antisymm
  · exact OrderHom.lfp_le coindErratumOp
      (Set.union_subset Set.Subset.rfl (OrderHom.map_lfp noConsecBOp).le)
  · exact OrderHom.lfp_le noConsecBOp
      (Set.subset_union_right.trans (OrderHom.map_lfp coindErratumOp).le)

/-- Repaired coinductive monotone operator on infinite streams `Stream' AbChar`, removing the
inflationary `X ∪` term and the finite base case `{[]}`. -/
@[expose]
def noConsecBStreamOp : Set (Stream' AbChar) →o Set (Stream' AbChar) where
  toFun X :=
    {s | (∃ t ∈ X, s = Stream'.cons .a t) ∨
      (∃ t, Stream'.cons .a t ∈ X ∧ s = Stream'.cons .b (Stream'.cons .a t))}
  monotone' _ _ h s hs := by
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, hat, rfl⟩
    · exact Or.inl ⟨t, h ht, rfl⟩
    · exact Or.inr ⟨t, h hat, rfl⟩

/-- Definitional expansion of `noConsecBStreamOp`. -/
lemma noConsecBStreamOp_def (X : Set (Stream' AbChar)) :
    noConsecBStreamOp X =
      {s | (∃ t ∈ X, s = Stream'.cons .a t) ∨
        (∃ t, Stream'.cons .a t ∈ X ∧ s = Stream'.cons .b (Stream'.cons .a t))} := rfl

/-- Membership characterization for `noConsecBStreamOp`. -/
@[simp, grind =] theorem mem_noConsecBStreamOp_iff {X : Set (Stream' AbChar)}
    {s : Stream' AbChar} :
    s ∈ noConsecBStreamOp X ↔
      (∃ t ∈ X, s = Stream'.cons .a t) ∨
        (∃ t, Stream'.cons .a t ∈ X ∧ s = Stream'.cons .b (Stream'.cons .a t)) := Iff.rfl

private theorem no_adj_b_of_mem_gfp_noConsecBStreamOp :
    ∀ (n : ℕ) (s : Stream' AbChar), s ∈ OrderHom.gfp noConsecBStreamOp →
      ¬ (s.get n = .b ∧ s.get (n + 1) = .b)
  | 0, s, hs => by
    rw [← noConsecBStreamOp.map_gfp] at hs
    rcases (mem_noConsecBStreamOp_iff).1 hs with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · intro h
      exact absurd h.1 (by simp [Stream'.get, Stream'.cons])
    · intro h
      exact absurd h.2 (by simp [Stream'.get, Stream'.cons])
  | n + 1, s, hs => by
    rw [← noConsecBStreamOp.map_gfp] at hs
    rcases (mem_noConsecBStreamOp_iff).1 hs with ⟨t, ht, rfl⟩ | ⟨t, hat, rfl⟩
    · have ih := no_adj_b_of_mem_gfp_noConsecBStreamOp n t ht
      simpa [Stream'.get_succ_cons] using ih
    · have ih := no_adj_b_of_mem_gfp_noConsecBStreamOp n (Stream'.cons .a t) hat
      simpa [Stream'.get_succ_cons] using ih

/-- The greatest fixed point of `noConsecBStreamOp` consists precisely of all infinite streams over
`AbChar` with no consecutive occurrences of `AbChar.b`. -/
theorem mem_gfp_noConsecBStreamOp_iff {s : Stream' AbChar} :
    s ∈ OrderHom.gfp noConsecBStreamOp ↔ ∀ n : ℕ, ¬ (s.get n = .b ∧ s.get (n + 1) = .b) := by
  constructor
  · intro hs n
    exact no_adj_b_of_mem_gfp_noConsecBStreamOp n s hs
  · intro hs
    let S : Set (Stream' AbChar) := {u | ∀ n : ℕ, ¬ (u.get n = .b ∧ u.get (n + 1) = .b)}
    have hpost : S ⊆ noConsecBStreamOp S := by
      intro u hu
      have htail : u.tail ∈ S := fun n ↦ hu (n + 1)
      cases h0 : u.head with
      | a =>
        refine (mem_noConsecBStreamOp_iff).2 (Or.inl ⟨u.tail, htail, ?_⟩)
        rw [← h0, Stream'.eta]
      | b =>
        have h1ne : u.get 1 ≠ .b := fun h1 ↦ hu 0 ⟨h0, h1⟩
        have h1a : u.get 1 = .a := by
          cases h1 : u.get 1 with
          | a => rfl
          | b => exact absurd h1 h1ne
        have htail_eq : Stream'.cons .a u.tail.tail = u.tail := by
          rw [← h1a]
          exact Stream'.eta u.tail
        refine (mem_noConsecBStreamOp_iff).2 (Or.inr ⟨u.tail.tail, ?_, ?_⟩)
        · rw [htail_eq]
          exact htail
        · rw [htail_eq, ← h0, Stream'.eta]
    exact OrderHom.le_gfp noConsecBStreamOp hpost hs

/-- Non-vacuity witness: the constant `AbChar.a` stream belongs to
`OrderHom.gfp noConsecBStreamOp`. -/
theorem const_a_mem_gfp_noConsecBStreamOp :
    Stream'.const .a ∈ OrderHom.gfp noConsecBStreamOp := by
  rw [mem_gfp_noConsecBStreamOp_iff]
  intro n
  simp [Stream'.get, Stream'.const]

/-- Alternating stream `a, b, a, b, ...` over `AbChar`. -/
@[expose]
def altAbStream : Stream' AbChar :=
  fun n ↦ if n % 2 = 0 then .a else .b

/-- Definitional expansion of `altAbStream`. -/
lemma altAbStream_def : altAbStream = fun n : ℕ ↦ if n % 2 = 0 then AbChar.a else .b := rfl

/-- Evaluation of `altAbStream` at index `n`. -/
@[simp, grind =] theorem get_altAbStream (n : ℕ) :
    altAbStream.get n = if n % 2 = 0 then AbChar.a else .b := rfl

/-- Non-vacuity witness: the alternating stream `a, b, a, b, ...` belongs to
`OrderHom.gfp noConsecBStreamOp`. -/
theorem alt_ab_mem_gfp_noConsecBStreamOp :
    altAbStream ∈ OrderHom.gfp noConsecBStreamOp := by
  rw [mem_gfp_noConsecBStreamOp_iff]
  intro n ⟨hn, hn1⟩
  simp only [get_altAbStream] at hn hn1
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hmod with h0 | h1
  · simp [h0] at hn
  · have hsucc : (n + 1) % 2 = 0 := by omega
    simp [hsucc] at hn1

/-- Negative witness: the constant `AbChar.b` stream does not belong to
`OrderHom.gfp noConsecBStreamOp`. -/
theorem const_b_not_mem_gfp_noConsecBStreamOp :
    Stream'.const .b ∉ OrderHom.gfp noConsecBStreamOp := by
  rw [mem_gfp_noConsecBStreamOp_iff]
  intro h
  exact h 0 ⟨rfl, rfl⟩

private theorem NoConsecB.getLast?_ne_b {w : List AbChar} (hw : NoConsecB w) :
    w.getLast? ≠ some .b := by
  induction hw with
  | nil => simp
  | @consA u _ ih =>
    cases u with
    | nil => simp
    | cons c v => simpa using ih
  | consBA _ ih => simpa using ih

private theorem noConsecB_of_no_adj_b_of_getLast?_ne_b {w : List AbChar}
    (hadj : ∀ i : ℕ, (hi : i + 1 < w.length) → ¬ (w[i] = .b ∧ w[i + 1] = .b))
    (hlast : w.getLast? ≠ some .b) : NoConsecB w := by
  induction w with
  | nil => exact .nil
  | cons c t ih =>
    have hadj' : ∀ i : ℕ, (hi : i + 1 < t.length) → ¬ (t[i] = .b ∧ t[i + 1] = .b) :=
      fun i hi ↦ by simpa using hadj (i + 1) (Nat.succ_lt_succ hi)
    cases c with
    | a =>
      refine .consA (ih hadj' ?_)
      cases t with
      | nil => simp
      | cons d u => simpa using hlast
    | b =>
      cases t with
      | nil => exact absurd rfl hlast
      | cons d u =>
        cases d with
        | a => exact .consBA (ih hadj' (by simpa using hlast))
        | b => exact absurd ⟨rfl, rfl⟩ (hadj 0 (by simp))

/-- Finite strings generated by `NoConsecB` are precisely those with no two consecutive
occurrences of `AbChar.b` whose final character (when nonempty) is not `AbChar.b`. -/
theorem noConsecB_iff_no_adj_b_and_getLast_ne_b {w : List AbChar} :
    NoConsecB w ↔
      (∀ i : ℕ, (hi : i + 1 < w.length) → ¬ (w[i] = .b ∧ w[i + 1] = .b)) ∧
        w.getLast? ≠ some .b :=
  ⟨fun hw ↦ ⟨hw.no_adj_b, hw.getLast?_ne_b⟩,
    fun ⟨hadj, hlast⟩ ↦ noConsecB_of_no_adj_b_of_getLast?_ne_b hadj hlast⟩

/-- Kleene `ω`-chain colimit representation of the least fixed point of `noConsecBOp`:
`OrderHom.lfp noConsecBOp` equals the countable union `⋃ n, (noConsecBOp^[n]) ∅`. -/
theorem iUnion_iterate_noConsecBOp_empty :
    (⋃ n : ℕ, (noConsecBOp^[n]) ∅) = OrderHom.lfp noConsecBOp := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n ↦ ?_
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← noConsecBOp.map_lfp]
      exact noConsecBOp.mono ih
  · refine OrderHom.lfp_le noConsecBOp fun u hu ↦ ?_
    rcases (mem_noConsecBOp_iff).1 hu with rfl | ⟨w, hw, rfl⟩ | ⟨w, haw, rfl⟩
    · refine Set.mem_iUnion.2 ⟨1, ?_⟩
      exact (mem_noConsecBOp_iff).2 (Or.inl rfl)
    · rcases Set.mem_iUnion.1 hw with ⟨n, hn⟩
      refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact (mem_noConsecBOp_iff).2 (Or.inr (Or.inl ⟨w, hn, rfl⟩))
    · rcases Set.mem_iUnion.1 haw with ⟨n, hn⟩
      refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact (mem_noConsecBOp_iff).2 (Or.inr (Or.inr ⟨w, hn, rfl⟩))

/-- Kleene `ω`-chain colimit representation of the least fixed point of `coindErratumOp`:
`OrderHom.lfp coindErratumOp` equals the countable union `⋃ n, (coindErratumOp^[n]) ∅`. -/
theorem iUnion_iterate_coindErratumOp_empty :
    (⋃ n : ℕ, (coindErratumOp^[n]) ∅) = OrderHom.lfp coindErratumOp := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun n ↦ ?_
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← coindErratumOp.map_lfp]
      exact coindErratumOp.mono ih
  · rw [lfp_coindErratumOp_eq, ← iUnion_iterate_noConsecBOp_empty]
    refine Set.iUnion_mono fun n ↦ ?_
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (noConsecBOp.mono ih).trans Set.subset_union_right

/-- Dual `ωᵒᵖ`-chain limit representation of the greatest fixed point of `noConsecBStreamOp`:
`OrderHom.gfp noConsecBStreamOp` equals the countable intersection
`⋂ n, (noConsecBStreamOp^[n]) Set.univ`. -/
theorem iInter_iterate_noConsecBStreamOp_univ :
    (⋂ n : ℕ, (noConsecBStreamOp^[n]) Set.univ) = OrderHom.gfp noConsecBStreamOp := by
  apply Set.Subset.antisymm
  · refine OrderHom.le_gfp noConsecBStreamOp fun s hs ↦ ?_
    have hs1 : s ∈ noConsecBStreamOp Set.univ := Set.mem_iInter.1 hs 1
    rcases (mem_noConsecBStreamOp_iff).1 hs1 with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
    · refine (mem_noConsecBStreamOp_iff).2 (Or.inl ⟨u, Set.mem_iInter.2 fun n ↦ ?_, rfl⟩)
      have hsn : Stream'.cons .a u ∈ noConsecBStreamOp ((noConsecBStreamOp^[n]) Set.univ) := by
        simpa only [Function.iterate_succ_apply'] using Set.mem_iInter.1 hs (n + 1)
      rcases (mem_noConsecBStreamOp_iff).1 hsn with ⟨t, ht, heq⟩ | ⟨t, _, heq⟩
      · have hut : u = t := congrArg Stream'.tail heq
        exact hut ▸ ht
      · exact nomatch (congrArg Stream'.head heq : AbChar.a = .b)
    · refine (mem_noConsecBStreamOp_iff).2 (Or.inr ⟨u, Set.mem_iInter.2 fun n ↦ ?_, rfl⟩)
      have hsn :
          Stream'.cons .b (Stream'.cons .a u) ∈
            noConsecBStreamOp ((noConsecBStreamOp^[n]) Set.univ) := by
        simpa only [Function.iterate_succ_apply'] using Set.mem_iInter.1 hs (n + 1)
      rcases (mem_noConsecBStreamOp_iff).1 hsn with ⟨t, _, heq⟩ | ⟨t, hat, heq⟩
      · exact nomatch (congrArg Stream'.head heq : AbChar.b = .a)
      · have hut : Stream'.cons .a u = Stream'.cons .a t := congrArg Stream'.tail heq
        exact hut ▸ hat
  · refine Set.subset_iInter fun n ↦ ?_
    induction n with
    | zero => exact Set.subset_univ _
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← noConsecBStreamOp.map_gfp]
      exact noConsecBStreamOp.mono ih

end StringFixedPoints

/-! ### Section 3.1: Denotational Reduction Operators, States, and Termination -/

section ReductionOperators

/-- A denotational reduction operator on `Goals` is a partial map from goals to finite sets of
sufficient subgoals. -/
abbrev ReductionOp (Goals : Type u) : Type u := Goals → Option (Finset Goals)

/-- Domain of applicability of a reduction operator `ρ`. -/
@[expose]
def ReductionOp.dom {Goals : Type u} (ρ : ReductionOp Goals) : Set Goals :=
  {G | (ρ G).isSome}

/-- Definitional expansion of `ReductionOp.dom`. -/
lemma ReductionOp.dom_def {Goals : Type u} (ρ : ReductionOp Goals) :
    ρ.dom = {G | (ρ G).isSome} := rfl

/-- Membership characterization for `ReductionOp.dom`. -/
@[simp, grind =] theorem ReductionOp.mem_dom_iff {Goals : Type u} {ρ : ReductionOp Goals}
    {G : Goals} : G ∈ ρ.dom ↔ ∃ T, ρ G = some T := by
  simp [ReductionOp.dom, Option.isSome_iff_exists]

section Steps

variable {Goals : Type u}

/-- Single reduction step induced by a reduction operator `ρ` on finite goal states: replaces a
selected goal `G ∈ S` with its finite subgoal set `T` whenever `ρ G = some T`. -/
@[expose]
def RedStep (ρ : ReductionOp Goals) (S S' : Finset Goals) : Prop :=
  ∃ G ∈ S, ∃ T, ρ G = some T ∧ ∀ H, H ∈ S' ↔ (H ∈ S ∧ H ≠ G) ∨ H ∈ T

/-- Definitional expansion of `RedStep`. -/
lemma redStep_def (ρ : ReductionOp Goals) (S S' : Finset Goals) :
    RedStep ρ S S' =
      (∃ G ∈ S, ∃ T, ρ G = some T ∧ ∀ H, H ∈ S' ↔ (H ∈ S ∧ H ≠ G) ∨ H ∈ T) := rfl

/-- Characterization of `RedStep`. -/
@[simp, grind =] theorem redStep_iff {ρ : ReductionOp Goals} {S S' : Finset Goals} :
    RedStep ρ S S' ↔
      ∃ G ∈ S, ∃ T, ρ G = some T ∧ ∀ H, H ∈ S' ↔ (H ∈ S ∧ H ≠ G) ∨ H ∈ T := Iff.rfl

/-- Under `[DecidableEq Goals]`, `RedStep ρ S S'` is equivalent to `S' = (S.erase G) ∪ T` for
some `G ∈ S` and `T` with `ρ G = some T`. -/
theorem redStep_iff_erase_union [DecidableEq Goals] {ρ : ReductionOp Goals}
    {S S' : Finset Goals} :
    RedStep ρ S S' ↔ ∃ G ∈ S, ∃ T, ρ G = some T ∧ S' = (S.erase G) ∪ T := by
  simp only [redStep_iff, Finset.ext_iff, Finset.mem_union, Finset.mem_erase, and_comm]

/-- Single reduction step generated by a finite system `R` of reduction operators. -/
@[expose]
def RedSystemStep (R : Finset (ReductionOp Goals)) (S S' : Finset Goals) : Prop :=
  ∃ ρ ∈ R, RedStep ρ S S'

/-- Definitional expansion of `RedSystemStep`. -/
lemma redSystemStep_def (R : Finset (ReductionOp Goals)) (S S' : Finset Goals) :
    RedSystemStep R S S' = ∃ ρ ∈ R, RedStep ρ S S' := rfl

/-- Characterization of `RedSystemStep`. -/
@[simp, grind =] theorem redSystemStep_iff {R : Finset (ReductionOp Goals)}
    {S S' : Finset Goals} :
    RedSystemStep R S S' ↔ ∃ ρ ∈ R, RedStep ρ S S' := Iff.rfl

/-- Multi-step reduction relation under a finite system `R` of reduction operators. -/
@[expose]
def ReducesTo (R : Finset (ReductionOp Goals)) : Finset Goals → Finset Goals → Prop :=
  Relation.ReflTransGen (RedSystemStep R)

/-- Definitional expansion of `ReducesTo`. -/
lemma reducesTo_def (R : Finset (ReductionOp Goals)) :
    ReducesTo R = Relation.ReflTransGen (RedSystemStep R) := rfl

/-- Characterization of `ReducesTo` as reflexive-transitive closure of `RedSystemStep`. -/
@[grind =] theorem reducesTo_iff {R : Finset (ReductionOp Goals)} {S S' : Finset Goals} :
    ReducesTo R S S' ↔ Relation.ReflTransGen (RedSystemStep R) S S' := Iff.rfl

/-- Reflexivity of `ReducesTo`. -/
@[simp] theorem ReducesTo.refl (R : Finset (ReductionOp Goals)) (S : Finset Goals) :
    ReducesTo R S S :=
  Relation.ReflTransGen.refl

/-- A single `RedSystemStep` yields a `ReducesTo` derivation. -/
theorem ReducesTo.single {R : Finset (ReductionOp Goals)} {S S' : Finset Goals}
    (h : RedSystemStep R S S') : ReducesTo R S S' :=
  Relation.ReflTransGen.single h

/-- Prepending a single `RedSystemStep` to a `ReducesTo` derivation. -/
theorem ReducesTo.head {R : Finset (ReductionOp Goals)} {S₁ S₂ S₃ : Finset Goals}
    (h₁₂ : RedSystemStep R S₁ S₂) (h₂₃ : ReducesTo R S₂ S₃) :
    ReducesTo R S₁ S₃ :=
  Relation.ReflTransGen.head h₁₂ h₂₃

/-- Transitivity of `ReducesTo`. -/
theorem ReducesTo.trans {R : Finset (ReductionOp Goals)} {S₁ S₂ S₃ : Finset Goals}
    (h₁₂ : ReducesTo R S₁ S₂) (h₂₃ : ReducesTo R S₂ S₃) :
    ReducesTo R S₁ S₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Monotonicity of `ReducesTo` with respect to operator-set inclusion. -/
theorem ReducesTo.mono {R₁ R₂ : Finset (ReductionOp Goals)} (hR : R₁ ⊆ R₂)
    {S S' : Finset Goals} (h : ReducesTo R₁ S S') : ReducesTo R₂ S S' := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hstep ih =>
    rcases hstep with ⟨ρ, hρ, hred⟩
    exact ih.trans (.single ⟨ρ, hR hρ, hred⟩)

/-- Termination condition T1: the goal state has been reduced to the empty set `∅`. -/
@[expose]
def IsEmptyState (S : Finset Goals) : Prop := S = ∅

/-- Definitional expansion of `IsEmptyState`. -/
lemma isEmptyState_def (S : Finset Goals) : IsEmptyState S = (S = ∅) := rfl

/-- Characterization of `IsEmptyState`. -/
@[simp, grind =] theorem isEmptyState_iff {S : Finset Goals} :
    IsEmptyState S ↔ S = ∅ := Iff.rfl

/-- Termination condition T2: the state is nonempty and no reduction operator in `R` is
applicable to any goal in `S`. -/
@[expose]
def IsIrreducibleState (R : Finset (ReductionOp Goals)) (S : Finset Goals) : Prop :=
  S.Nonempty ∧ ∀ G ∈ S, ∀ ρ ∈ R, ρ G = none

/-- Definitional expansion of `IsIrreducibleState`. -/
lemma isIrreducibleState_def (R : Finset (ReductionOp Goals)) (S : Finset Goals) :
    IsIrreducibleState R S = (S.Nonempty ∧ ∀ G ∈ S, ∀ ρ ∈ R, ρ G = none) := rfl

/-- Characterization of `IsIrreducibleState`. -/
@[grind =] theorem isIrreducibleState_iff {R : Finset (ReductionOp Goals)}
    {S : Finset Goals} :
    IsIrreducibleState R S ↔ S.Nonempty ∧ ∀ G ∈ S, ∀ ρ ∈ R, ρ G = none := Iff.rfl

/-- Equivalence between `IsIrreducibleState` and being a nonempty state with no outgoing
`RedSystemStep`. -/
theorem isIrreducibleState_iff_not_redSystemStep {R : Finset (ReductionOp Goals)}
    {S : Finset Goals} :
    IsIrreducibleState R S ↔ S.Nonempty ∧ ∀ S', ¬ RedSystemStep R S S' := by
  classical
  constructor
  · rintro ⟨hne, hnone⟩
    refine ⟨hne, fun S' ⟨ρ, hρ, hstep⟩ ↦ ?_⟩
    rcases redStep_iff_erase_union.1 hstep with ⟨G, hG, T, hGT, _⟩
    rw [hnone G hG ρ hρ] at hGT
    cases hGT
  · rintro ⟨hne, hnostep⟩
    refine ⟨hne, fun G hG ρ hρ ↦ ?_⟩
    cases hρG : ρ G with
    | none => rfl
    | some T =>
      exact False.elim (hnostep ((S.erase G) ∪ T)
        ⟨ρ, hρ, redStep_iff_erase_union.2 ⟨G, hG, T, hρG, rfl⟩⟩)

/-- Empty states (T1) and irreducible states (T2) are mutually exclusive. -/
theorem IsEmptyState.not_isIrreducibleState {R : Finset (ReductionOp Goals)}
    {S : Finset Goals} (h : IsEmptyState S) : ¬ IsIrreducibleState R S := by
  rintro ⟨hne, _⟩
  rw [isEmptyState_iff.1 h] at hne
  exact Finset.not_nonempty_empty hne

/-- An irreducible state admits no one-step reduction under `R`. -/
theorem IsIrreducibleState.not_redSystemStep {R : Finset (ReductionOp Goals)}
    {S S' : Finset Goals} (h : IsIrreducibleState R S) :
    ¬ RedSystemStep R S S' :=
  (isIrreducibleState_iff_not_redSystemStep.1 h).2 S'

/-- Any multi-step reduction starting from an irreducible state is trivial. -/
theorem IsIrreducibleState.reducesTo_iff {R : Finset (ReductionOp Goals)}
    {S S' : Finset Goals} (h : IsIrreducibleState R S) :
    ReducesTo R S S' ↔ S = S' := by
  constructor
  · intro hred
    induction hred using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact False.elim (h.not_redSystemStep hstep)
  · rintro rfl
    exact .refl _ _

/-- Soundness of a system `R` of reduction operators relative to a validity predicate `Valid`:
every goal `G` whose singleton state `{G}` reduces to `∅` is valid. -/
@[expose]
def IsSystemSound (R : Finset (ReductionOp Goals)) (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, ReducesTo R {G} ∅ → Valid G

/-- Definitional expansion of `IsSystemSound`. -/
lemma isSystemSound_def (R : Finset (ReductionOp Goals)) (Valid : Goals → Prop) :
    IsSystemSound R Valid = (∀ G : Goals, ReducesTo R {G} ∅ → Valid G) := rfl

/-- Characterization of `IsSystemSound`. -/
@[simp, grind =] theorem isSystemSound_iff {R : Finset (ReductionOp Goals)}
    {Valid : Goals → Prop} :
    IsSystemSound R Valid ↔ ∀ G : Goals, ReducesTo R {G} ∅ → Valid G := Iff.rfl

/-- Completeness of a system `R` of reduction operators relative to a validity predicate `Valid`:
for every valid goal `G`, the singleton state `{G}` reduces to `∅`. -/
@[expose]
def IsSystemComplete (R : Finset (ReductionOp Goals)) (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, Valid G → ReducesTo R {G} ∅

/-- Definitional expansion of `IsSystemComplete`. -/
lemma isSystemComplete_def (R : Finset (ReductionOp Goals)) (Valid : Goals → Prop) :
    IsSystemComplete R Valid = (∀ G : Goals, Valid G → ReducesTo R {G} ∅) := rfl

/-- Characterization of `IsSystemComplete`. -/
@[simp, grind =] theorem isSystemComplete_iff {R : Finset (ReductionOp Goals)}
    {Valid : Goals → Prop} :
    IsSystemComplete R Valid ↔ ∀ G : Goals, Valid G → ReducesTo R {G} ∅ := Iff.rfl

end Steps

end ReductionOperators

/-! ### Section 3.3: Deductive Systems, Faithfulness, Adequacy, Soundness, and Completeness -/

section DeductiveSystems

/-- Abstract deductive system over `Goals`, specified by a set of inference rules `(P, G)`
deriving conclusion `G` from a finite set of premises `P`. -/
structure DeductiveSystem (Goals : Type u) : Type u where
  /-- Set of inference rules `(P, G)` deriving conclusion `G` from finite premise set `P`. -/
  rules : Set (Finset Goals × Goals)

/-- `L.HasRule P G` holds when `L` has an inference rule from premises `P` to conclusion `G`. -/
@[expose]
def DeductiveSystem.HasRule {Goals : Type u} (L : DeductiveSystem Goals)
    (P : Finset Goals) (G : Goals) : Prop :=
  (P, G) ∈ L.rules

/-- Extensionality for `DeductiveSystem`: two deductive systems with the same inference rules
are equal. -/
@[ext]
theorem DeductiveSystem.ext {Goals : Type u} {L₁ L₂ : DeductiveSystem Goals}
    (h : ∀ P G, L₁.HasRule P G ↔ L₂.HasRule P G) : L₁ = L₂ := by
  rcases L₁ with ⟨r₁⟩
  rcases L₂ with ⟨r₂⟩
  congr 1
  ext ⟨P, G⟩
  exact h P G

/-- Inductive provability of goals in a deductive system `L`. -/
inductive DeductiveSystem.Provable {Goals : Type u} (L : DeductiveSystem Goals) : Goals → Prop
  /-- Deduction step from an inference rule `L.HasRule P G` whose premises are all provable. -/
  | step {P : Finset Goals} {G : Goals} :
      L.HasRule P G → (∀ G' ∈ P, L.Provable G') → L.Provable G

/-- Any zero-premise rule (`L.HasRule ∅ G`) makes `G` provable in `L`. -/
theorem DeductiveSystem.provable_of_empty_rule {Goals : Type u} {L : DeductiveSystem Goals}
    {G : Goals} (h : L.HasRule ∅ G) : L.Provable G :=
  .step h (fun _ hmem ↦ nomatch hmem)

/-- Soundness of a deductive system `L` with respect to `Valid`. -/
@[expose]
def DeductiveSystem.IsSound {Goals : Type u} (L : DeductiveSystem Goals)
    (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, L.Provable G → Valid G

/-- Definitional expansion of `DeductiveSystem.IsSound`. -/
lemma DeductiveSystem.isSound_def {Goals : Type u} (L : DeductiveSystem Goals)
    (Valid : Goals → Prop) :
    L.IsSound Valid = (∀ G : Goals, L.Provable G → Valid G) := rfl

/-- Characterization of `DeductiveSystem.IsSound`. -/
@[simp, grind =] theorem DeductiveSystem.isSound_iff {Goals : Type u}
    {L : DeductiveSystem Goals} {Valid : Goals → Prop} :
    L.IsSound Valid ↔ ∀ G : Goals, L.Provable G → Valid G := Iff.rfl

/-- Completeness of a deductive system `L` with respect to `Valid`. -/
@[expose]
def DeductiveSystem.IsComplete {Goals : Type u} (L : DeductiveSystem Goals)
    (Valid : Goals → Prop) : Prop :=
  ∀ G : Goals, Valid G → L.Provable G

/-- Definitional expansion of `DeductiveSystem.IsComplete`. -/
lemma DeductiveSystem.isComplete_def {Goals : Type u} (L : DeductiveSystem Goals)
    (Valid : Goals → Prop) :
    L.IsComplete Valid = (∀ G : Goals, Valid G → L.Provable G) := rfl

/-- Characterization of `DeductiveSystem.IsComplete`. -/
@[simp, grind =] theorem DeductiveSystem.isComplete_iff {Goals : Type u}
    {L : DeductiveSystem Goals} {Valid : Goals → Prop} :
    L.IsComplete Valid ↔ ∀ G : Goals, Valid G → L.Provable G := Iff.rfl

/-- Faithfulness of a system `R` of reduction operators for a deductive system `L`: every
applicable reduction `ρ G = some T` corresponds to a rule `L.HasRule T G`. -/
@[expose]
def IsFaithful {Goals : Type u} (R : Finset (ReductionOp Goals))
    (L : DeductiveSystem Goals) : Prop :=
  ∀ G : Goals, ∀ ρ ∈ R, ∀ T : Finset Goals, ρ G = some T → L.HasRule T G

/-- Definitional expansion of `IsFaithful`. -/
lemma isFaithful_def {Goals : Type u} (R : Finset (ReductionOp Goals))
    (L : DeductiveSystem Goals) :
    IsFaithful R L =
      (∀ G : Goals, ∀ ρ ∈ R, ∀ T : Finset Goals, ρ G = some T → L.HasRule T G) := rfl

/-- Characterization of `IsFaithful`. -/
@[simp, grind =] theorem isFaithful_iff {Goals : Type u} {R : Finset (ReductionOp Goals)}
    {L : DeductiveSystem Goals} :
    IsFaithful R L ↔
      ∀ G : Goals, ∀ ρ ∈ R, ∀ T : Finset Goals, ρ G = some T → L.HasRule T G := Iff.rfl

/-- Adequacy of a system `R` of reduction operators for a deductive system `L`: every inference rule
`L.HasRule T G` is realized by some reduction operator `ρ ∈ R` with `ρ G = some T`. -/
@[expose]
def IsAdequate {Goals : Type u} (R : Finset (ReductionOp Goals))
    (L : DeductiveSystem Goals) : Prop :=
  ∀ G : Goals, ∀ T : Finset Goals, L.HasRule T G → ∃ ρ ∈ R, ρ G = some T

/-- Definitional expansion of `IsAdequate`. -/
lemma isAdequate_def {Goals : Type u} (R : Finset (ReductionOp Goals))
    (L : DeductiveSystem Goals) :
    IsAdequate R L =
      (∀ G : Goals, ∀ T : Finset Goals, L.HasRule T G → ∃ ρ ∈ R, ρ G = some T) := rfl

/-- Characterization of `IsAdequate`. -/
@[simp, grind =] theorem isAdequate_iff {Goals : Type u} {R : Finset (ReductionOp Goals)}
    {L : DeductiveSystem Goals} :
    IsAdequate R L ↔
      ∀ G : Goals, ∀ T : Finset Goals, L.HasRule T G → ∃ ρ ∈ R, ρ G = some T := Iff.rfl

private theorem reducesTo_subset_simulation {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {S₂ S₂' : Finset Goals} (hred : ReducesTo R S₂ S₂') :
    ∀ {S₁ : Finset Goals}, S₁ ⊆ S₂ → ∃ S₁' ⊆ S₂', ReducesTo R S₁ S₁' := by
  classical
  induction hred with
  | refl =>
    intro S₁ hsub
    exact ⟨S₁, hsub, .refl _ _⟩
  | @tail S₂mid S₂next _ hstep ih =>
    intro S₁ hsub
    rcases ih hsub with ⟨S₁', hsub', hred₁⟩
    rcases hstep with ⟨ρ, hρ, hred'⟩
    rcases redStep_iff_erase_union.1 hred' with ⟨G, hG, T, hρG, rfl⟩
    by_cases hG₁ : G ∈ S₁'
    · refine ⟨(S₁'.erase G) ∪ T, ?_,
        hred₁.trans (.single ⟨ρ, hρ, redStep_iff_erase_union.2 ⟨G, hG₁, T, hρG, rfl⟩⟩)⟩
      intro x hx
      rcases Finset.mem_union.1 hx with hx_erase | hx_T
      · rcases Finset.mem_erase.1 hx_erase with ⟨hx_ne, hx_mem⟩
        exact Finset.mem_union_left T (Finset.mem_erase.2 ⟨hx_ne, hsub' hx_mem⟩)
      · exact Finset.mem_union_right _ hx_T
    · refine ⟨S₁', ?_, hred₁⟩
      intro x hx
      have hx_ne : x ≠ G := fun hEq ↦ hG₁ (hEq ▸ hx)
      exact Finset.mem_union_left T (Finset.mem_erase.2 ⟨hx_ne, hsub' hx⟩)

/-- Subset monotonicity of termination to `∅`: if `S₁ ⊆ S₂` and `S₂` reduces to `∅`, then `S₁`
also reduces to `∅`. -/
theorem reducesTo_empty_subset {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {S₁ S₂ : Finset Goals} (hsub : S₁ ⊆ S₂)
    (hred : ReducesTo R S₂ ∅) : ReducesTo R S₁ ∅ := by
  rcases reducesTo_subset_simulation hred hsub with ⟨S₁', hS₁', hred₁⟩
  rw [Finset.subset_empty.1 hS₁'] at hred₁
  exact hred₁

private theorem reducesTo_empty_union_aux {Goals : Type u} [DecidableEq Goals]
    {R : Finset (ReductionOp Goals)} {A A' : Finset Goals} (hA : ReducesTo R A A') :
    A' = ∅ → ∀ B : Finset Goals, ReducesTo R B ∅ → ReducesTo R (A ∪ B) ∅ := by
  induction hA using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hEq B hB
    subst hEq
    simpa using hB
  | @head A₁ A₂ hstep hrest ih =>
    intro hEq B hB
    rcases hstep with ⟨ρ, hρ, hred'⟩
    rcases redStep_iff_erase_union.1 hred' with ⟨G, hG, T, hρG, rfl⟩
    have hstepAB :
        RedSystemStep R (A₁ ∪ B) (((A₁.erase G) ∪ T) ∪ (B.erase G)) := by
      refine ⟨ρ, hρ, redStep_iff_erase_union.2 ⟨G, Finset.mem_union_left B hG, T, hρG, ?_⟩⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      tauto
    have hBerase : ReducesTo R (B.erase G) ∅ :=
      reducesTo_empty_subset (Finset.erase_subset G B) hB
    exact (ih hEq (B.erase G) hBerase).head hstepAB

/-- Union closure for reduction to `∅`: if both `A` and `B` reduce to `∅`, then `A ∪ B` reduces
to `∅`. -/
theorem reducesTo_empty_union {Goals : Type u} [DecidableEq Goals]
    {R : Finset (ReductionOp Goals)} {A B : Finset Goals} (hA : ReducesTo R A ∅)
    (hB : ReducesTo R B ∅) : ReducesTo R (A ∪ B) ∅ :=
  reducesTo_empty_union_aux hA rfl B hB

/-- Pointwise reduction to `∅` implies reduction of the whole finite set `T` to `∅`. -/
theorem reducesTo_empty_of_forall_mem {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {T : Finset Goals}
    (hT : ∀ G ∈ T, ReducesTo R {G} ∅) : ReducesTo R T ∅ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact .refl _ _
  | @insert G S hGS ih =>
    have hG : ReducesTo R {G} ∅ := hT G (Finset.mem_insert_self G S)
    have hS : ReducesTo R S ∅ := ih (fun x hx ↦ hT x (Finset.mem_insert_of_mem hx))
    have hEq : insert G S = {G} ∪ S := by
      ext x
      simp
    rw [hEq]
    exact reducesTo_empty_union hG hS

private theorem provable_of_reducesTo_aux {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {L : DeductiveSystem Goals} (hR : IsFaithful R L)
    {S S' : Finset Goals} (hred : ReducesTo R S S') :
    (∀ G ∈ S', L.Provable G) → ∀ G ∈ S, L.Provable G := by
  classical
  induction hred using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hS' G hG
    exact hS' G hG
  | @head S₁ S₂ hstep _ ih =>
    intro hS' G hG
    have hS₂ : ∀ x ∈ S₂, L.Provable x := ih hS'
    rcases hstep with ⟨ρ, hρ, hred'⟩
    rcases redStep_iff_erase_union.1 hred' with ⟨G₀, hG₀, T, hρG₀, rfl⟩
    by_cases hEq : G = G₀
    · subst hEq
      have hrule : L.HasRule T G := hR G ρ hρ T hρG₀
      exact .step hrule (fun x hx ↦ hS₂ x (Finset.mem_union_right _ hx))
    · exact hS₂ G (Finset.mem_union_left T (Finset.mem_erase.2 ⟨hEq, hG⟩))

/-- Under faithfulness of `R` for `L`, every goal in a state reducing to `∅` is provable in
`L`. -/
theorem provable_of_reducesTo_empty {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {L : DeductiveSystem Goals} (hR : IsFaithful R L)
    {S : Finset Goals} (hred : ReducesTo R S ∅) : ∀ G ∈ S, L.Provable G :=
  provable_of_reducesTo_aux hR hred (fun _ hmem ↦ nomatch hmem)

/-- Under adequacy of `R` for `L`, every `L`-provable goal reduces as a singleton state to `∅`. -/
theorem reducesTo_empty_of_provable {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {L : DeductiveSystem Goals} (hR : IsAdequate R L)
    {G : Goals} (hp : L.Provable G) : ReducesTo R {G} ∅ := by
  classical
  induction hp with
  | @step P G hrule _ ih =>
    rcases hR G P hrule with ⟨ρ, hρ, hρG⟩
    have hstep : RedSystemStep R {G} P := by
      refine ⟨ρ, hρ, redStep_iff_erase_union.2 ⟨G, Finset.mem_singleton_self G, P, hρG, ?_⟩⟩
      simp
    exact (reducesTo_empty_of_forall_mem ih).head hstep

/-- Soundness of faithful reduction systems: if `L` is sound for `Valid` and `R` is faithful for
`L`, then `R` is sound for `Valid`. -/
theorem isSystemSound_of_isFaithful {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {L : DeductiveSystem Goals} {Valid : Goals → Prop}
    (hL : L.IsSound Valid) (hR : IsFaithful R L) : IsSystemSound R Valid := by
  intro G hred
  exact hL G (provable_of_reducesTo_empty hR hred G (Finset.mem_singleton_self G))

/-- Completeness of adequate reduction systems: if `L` is complete for `Valid` and `R` is
adequate for `L`, then `R` is complete for `Valid`. -/
theorem isSystemComplete_of_isAdequate {Goals : Type u}
    {R : Finset (ReductionOp Goals)} {L : DeductiveSystem Goals} {Valid : Goals → Prop}
    (hL : L.IsComplete Valid) (hR : IsAdequate R L) : IsSystemComplete R Valid := by
  intro G hvalid
  exact reducesTo_empty_of_provable hR (hL G hvalid)

end DeductiveSystems

/-! ### Concrete Examples, Errata Witnesses, and Non-Vacuity -/

section ConcreteExamples

/-! #### Alice and Bob Meeting Example -/

/-- Goals in the Alice–Bob meeting example. -/
inductive AliceBobGoal : Type
  /-- Goal $G$: Alice and Bob meet before noon on Saturday. -/
  | meet : AliceBobGoal
  /-- Subgoal $G_1$: Alice arrives under the clock at Waterloo Station before noon. -/
  | aliceArrives : AliceBobGoal
  /-- Subgoal $G_2$: Bob arrives under the clock at Waterloo Station before noon. -/
  | bobArrives : AliceBobGoal
  deriving DecidableEq

/-- `AliceBobGoal` is inhabited by `AliceBobGoal.meet`. -/
instance : Inhabited AliceBobGoal := ⟨.meet⟩

/-- Reduction operator modeling Alice and Bob's plan: `meet ↦ {aliceArrives, bobArrives}`. -/
@[expose]
def aliceBobRedOp : ReductionOp AliceBobGoal
  | .meet => some {.aliceArrives, .bobArrives}
  | .aliceArrives | .bobArrives => none

/-- Evaluation of `aliceBobRedOp` at `AliceBobGoal.meet`. -/
@[simp, grind =] theorem aliceBobRedOp_meet :
    aliceBobRedOp .meet = some {.aliceArrives, .bobArrives} := rfl

/-- Evaluation of `aliceBobRedOp` at `AliceBobGoal.aliceArrives`. -/
@[simp, grind =] theorem aliceBobRedOp_aliceArrives :
    aliceBobRedOp .aliceArrives = none := rfl

/-- Evaluation of `aliceBobRedOp` at `AliceBobGoal.bobArrives`. -/
@[simp, grind =] theorem aliceBobRedOp_bobArrives :
    aliceBobRedOp .bobArrives = none := rfl

/-- Single reduction step from `{.meet}` to `{.aliceArrives, .bobArrives}`. -/
theorem aliceBobRedOp_step :
    RedStep aliceBobRedOp {.meet} {.aliceArrives, .bobArrives} := by
  refine redStep_iff_erase_union.2
    ⟨.meet, Finset.mem_singleton_self _, {.aliceArrives, .bobArrives}, rfl, ?_⟩
  simp

/-- Multi-step reduction from `{.meet}` to `{.aliceArrives, .bobArrives}`. -/
theorem aliceBobRedOp_reducesTo :
    ReducesTo {aliceBobRedOp} {.meet} {.aliceArrives, .bobArrives} :=
  ReducesTo.single ⟨aliceBobRedOp, Finset.mem_singleton_self _, aliceBobRedOp_step⟩

/-- The subgoal state `{.aliceArrives, .bobArrives}` is irreducible under `{aliceBobRedOp}`. -/
theorem aliceBobRedOp_irreducible :
    IsIrreducibleState {aliceBobRedOp} {.aliceArrives, .bobArrives} := by
  refine ⟨⟨.aliceArrives, by simp⟩, ?_⟩
  intro G hG ρ hρ
  rw [Finset.mem_singleton.1 hρ]
  rcases Finset.mem_insert.1 hG with rfl | hG'
  · rfl
  · rw [Finset.mem_singleton.1 hG']
    rfl

/-! #### Intuitionistic Sequents, `impLeftOp`, `axHeadOp`, and Termination Witnesses -/

/-- Single-succedent intuitionistic sequent `Γ ▷ φ` over `PropForm α`. -/
@[ext]
structure LJSequent (α : Type u) : Type u where
  /-- List of antecedent formulas `Γ`. -/
  antecedent : List (PropForm α)
  /-- Single succedent formula `φ`. -/
  succedent : PropForm α
  deriving DecidableEq

/-- `LJSequent α` is inhabited by `[] ▷ PropForm.bot`. -/
instance {α : Type u} : Inhabited (LJSequent α) := ⟨⟨[], .bot⟩⟩

/-- Scoped turnstile notation `Γ ▷ φ` for `LJSequent.mk Γ φ`. -/
scoped infix:55 " ▷ " => LJSequent.mk

/-- Antecedent projection of `Γ ▷ φ`. -/
@[simp] theorem LJSequent.antecedent_mk {α : Type u} (Γ : List (PropForm α))
    (φ : PropForm α) : (Γ ▷ φ).antecedent = Γ := rfl

/-- Succedent projection of `Γ ▷ φ`. -/
@[simp] theorem LJSequent.succedent_mk {α : Type u} (Γ : List (PropForm α))
    (φ : PropForm α) : (Γ ▷ φ).succedent = φ := rfl

/-- Extracts the rightmost implication `(a, b)` occurring in a list of formulas `Γ`, if any. -/
@[expose]
def lastImp? {α : Type u} : List (PropForm α) → Option (PropForm α × PropForm α)
  | [] => none
  | φ :: Γ =>
    match lastImp? Γ with
    | some p => some p
    | none =>
      match φ with
      | .imp a b => some (a, b)
      | _ => none

/-- Evaluation of `lastImp?` on the empty list. -/
@[simp] theorem lastImp?_nil {α : Type u} : lastImp? ([] : List (PropForm α)) = none := rfl

/-- Evaluation of `lastImp?` on a singleton implication `[a.imp b]`. -/
@[simp] theorem lastImp?_singleton_imp {α : Type u} (a b : PropForm α) :
    lastImp? [a.imp b] = some (a, b) := rfl

/-- Evaluation of `lastImp?` on a two-element list `[φ, a.imp b]`. -/
@[simp] theorem lastImp?_pair_imp {α : Type u} (φ a b : PropForm α) :
    lastImp? [φ, a.imp b] = some (a, b) := rfl

private theorem lastImp?_mem {α : Type u} :
    ∀ {Γ : List (PropForm α)} {a b : PropForm α}, lastImp? Γ = some (a, b) → a.imp b ∈ Γ
  | [], _, _, h => by simp at h
  | φ :: Γ, a, b, h => by
    simp only [lastImp?] at h
    cases hΓ : lastImp? Γ with
    | some p =>
      rw [hΓ] at h
      cases h
      exact List.mem_cons_of_mem φ (lastImp?_mem hΓ)
    | none =>
      rw [hΓ] at h
      cases φ with
      | var _ | bot => simp at h
      | imp c d =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact List.mem_cons_self

private theorem lastImp?_singleton_eq_none {α : Type u} {φ : PropForm α}
    (h : ∀ χ₁ χ₂ : PropForm α, φ ≠ χ₁.imp χ₂) : lastImp? [φ] = none := by
  cases φ with
  | var _ | bot => rfl
  | imp χ₁ χ₂ => exact absurd rfl (h χ₁ χ₂)

/-- Left-implication reduction operator `ρ₁`: selects the rightmost implication `a ⊃ b` in the
antecedent of `Γ ▷ χ` and reduces to `{Γ ▷ a, (b :: Γ) ▷ χ}`. -/
@[expose]
def impLeftOp {α : Type u} [DecidableEq α] : ReductionOp (LJSequent α) :=
  fun G ↦
    match lastImp? G.antecedent with
    | none => none
    | some (a, b) => some {G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent}

/-- Definitional expansion of `impLeftOp`. -/
lemma impLeftOp_def {α : Type u} [DecidableEq α] (G : LJSequent α) :
    impLeftOp G =
      match lastImp? G.antecedent with
      | none => none
      | some (a, b) => some {G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent} := rfl

/-- Evaluation of `impLeftOp` on `[a.imp b] ▷ χ`. -/
@[simp, grind =] theorem impLeftOp_singleton_imp {α : Type u} [DecidableEq α]
    (a b χ : PropForm α) :
    impLeftOp ([a.imp b] ▷ χ) = some {[a.imp b] ▷ a, [b, a.imp b] ▷ χ} := rfl

/-- Evaluation of `impLeftOp` on `[φ, a.imp b] ▷ χ`. -/
@[simp, grind =] theorem impLeftOp_pair_imp {α : Type u} [DecidableEq α]
    (φ a b χ : PropForm α) :
    impLeftOp ([φ, a.imp b] ▷ χ) = some {[φ, a.imp b] ▷ a, [b, φ, a.imp b] ▷ χ} := rfl

/-- Head-identity reduction operator `ρ₂`: closes `(φ :: Γ) ▷ φ` to `∅`. -/
@[expose]
def axHeadOp {α : Type u} [DecidableEq α] : ReductionOp (LJSequent α)
  | ⟨φ :: _, ψ⟩ => if φ = ψ then some ∅ else none
  | ⟨[], _⟩ => none

/-- Definitional expansion of `axHeadOp` on nonempty antecedents. -/
@[simp, grind =] theorem axHeadOp_cons {α : Type u} [DecidableEq α] (φ ψ : PropForm α)
    (Γ : List (PropForm α)) :
    axHeadOp ((φ :: Γ) ▷ ψ) = if φ = ψ then some ∅ else none := rfl

/-- Evaluation of `axHeadOp` on empty antecedents. -/
@[simp, grind =] theorem axHeadOp_nil {α : Type u} [DecidableEq α] (ψ : PropForm α) :
    axHeadOp ([] ▷ ψ) = none := rfl

/-- `impLeftOp` and `axHeadOp` are distinct reduction operators for every variable type `α`. -/
theorem impLeftOp_ne_axHeadOp {α : Type u} [DecidableEq α] :
    (impLeftOp : ReductionOp (LJSequent α)) ≠ axHeadOp := by
  intro h
  have hval := congrArg (fun ρ ↦ ρ ([PropForm.bot.imp .bot] ▷ .bot)) h
  simp only [impLeftOp_singleton_imp, axHeadOp_cons] at hval
  split_ifs at hval with heq
  · cases heq
  · simp only [Option.some.injEq] at hval
    have hmem : ([PropForm.bot.imp .bot] ▷ .bot) ∈ (∅ : Finset (LJSequent α)) :=
      hval ▸ Finset.mem_insert_self _ _
    simp at hmem

/-- Finite reduction system `{impLeftOp, axHeadOp}` on `LJSequent α`. -/
@[expose]
def ljImpAxOps {α : Type u} [DecidableEq α] : Finset (ReductionOp (LJSequent α)) :=
  Finset.cons impLeftOp {axHeadOp} (by
    rw [Finset.mem_singleton]
    exact impLeftOp_ne_axHeadOp)

/-- Definitional expansion of `ljImpAxOps`. -/
lemma ljImpAxOps_def {α : Type u} [DecidableEq α] :
    (ljImpAxOps : Finset (ReductionOp (LJSequent α))) =
      Finset.cons impLeftOp {axHeadOp} (by
        rw [Finset.mem_singleton]
        exact impLeftOp_ne_axHeadOp) := rfl

/-- Membership characterization for `ljImpAxOps`. -/
@[simp, grind =] theorem mem_ljImpAxOps_iff {α : Type u} [DecidableEq α]
    {ρ : ReductionOp (LJSequent α)} :
    ρ ∈ (ljImpAxOps : Finset (ReductionOp (LJSequent α))) ↔ ρ = impLeftOp ∨ ρ = axHeadOp := by
  simp [ljImpAxOps]

/-- Infinite reduction sequence starting from `{[p ⊃ p] ▷ p}` under `{impLeftOp}`. -/
@[expose]
def infRedSeq {α : Type u} [DecidableEq α] (p : α) : ℕ → Finset (LJSequent α)
  | 0 => {[(PropForm.var p).imp (.var p)] ▷ (.var p)}
  | _ + 1 =>
    {[(PropForm.var p).imp (.var p)] ▷ (.var p),
      [.var p, (PropForm.var p).imp (.var p)] ▷ (.var p)}

/-- Witness of an infinite reduction sequence under `{impLeftOp}` starting from
`{[p ⊃ p] ▷ p}` (`p = 0`), never reaching the empty state. -/
theorem ex_infinite_reduction :
    ∃ seq : ℕ → Finset (LJSequent ℕ),
      seq 0 = {[(PropForm.var 0).imp (.var 0)] ▷ (.var 0)} ∧
        (∀ n : ℕ, RedSystemStep {impLeftOp} (seq n) (seq (n + 1))) ∧
        (∀ n : ℕ, ¬ IsEmptyState (seq n)) := by
  refine ⟨infRedSeq 0, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
  · refine ⟨impLeftOp, Finset.mem_singleton_self _, redStep_iff_erase_union.2
      ⟨[(PropForm.var 0).imp (.var 0)] ▷ (.var 0), ?_,
      {[(PropForm.var 0).imp (.var 0)] ▷ (.var 0),
        [.var 0, (PropForm.var 0).imp (.var 0)] ▷ (.var 0)},
      impLeftOp_singleton_imp _ _ _, ?_⟩⟩
    · cases n <;> simp [infRedSeq]
    · cases n
      · simp [infRedSeq]
      · simp only [infRedSeq]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
  · cases n
    · simp [infRedSeq]
    · simp only [infRedSeq, isEmptyState_iff]
      intro h
      have hmem : ([(PropForm.var 0).imp (.var 0)] ▷ (.var 0)) ∈ (∅ : Finset (LJSequent ℕ)) :=
        h ▸ Finset.mem_insert_self _ _
      simp at hmem

/-- Under `{impLeftOp}` alone, no nonempty state ever reduces to `∅`. -/
theorem not_reducesTo_empty_impLeftOp {α : Type u} [DecidableEq α]
    (S : Finset (LJSequent α)) (hS : S.Nonempty) : ¬ ReducesTo {impLeftOp} S ∅ := by
  intro hred
  have haux : ∀ {S₁ S₂ : Finset (LJSequent α)}, ReducesTo {impLeftOp} S₁ S₂ →
      S₁.Nonempty → S₂.Nonempty := by
    intro S₁ S₂ h
    induction h with
    | refl => exact id
    | tail _ hstep _ =>
      intro _
      rcases hstep with ⟨ρ, hρ, hred'⟩
      rcases redStep_iff_erase_union.1 hred' with ⟨G, _, T, hρG, rfl⟩
      rw [Finset.mem_singleton.1 hρ] at hρG
      simp only [impLeftOp_def] at hρG
      cases hlast : lastImp? G.antecedent with
      | none => simp [hlast] at hρG
      | some ab =>
        simp only [hlast, Option.some.injEq] at hρG
        rw [← hρG]
        exact ⟨G.antecedent ▷ ab.1, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
  exact Finset.not_nonempty_empty (haux hred hS)

/-- Witness of T1 termination under `ljImpAxOps`: `{[φ, φ.imp ψ] ▷ ψ}` reduces in three steps to
`∅` for arbitrary formulas `φ` and `ψ`. -/
theorem ex_t1_terminating {α : Type u} [DecidableEq α] (φ ψ : PropForm α) :
    ReducesTo ljImpAxOps {[φ, φ.imp ψ] ▷ ψ} ∅ := by
  have h1 : RedSystemStep ljImpAxOps {[φ, φ.imp ψ] ▷ ψ}
      {[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ} := by
    refine ⟨impLeftOp, (mem_ljImpAxOps_iff).2 (Or.inl rfl), redStep_iff_erase_union.2
      ⟨[φ, φ.imp ψ] ▷ ψ, Finset.mem_singleton_self _,
      {[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ}, impLeftOp_pair_imp _ _ _ _, ?_⟩⟩
    simp
  have h2 : RedSystemStep ljImpAxOps {[φ, φ.imp ψ] ▷ φ, [ψ, φ, φ.imp ψ] ▷ ψ}
      {[ψ, φ, φ.imp ψ] ▷ ψ} := by
    refine ⟨axHeadOp, (mem_ljImpAxOps_iff).2 (Or.inr rfl), redStep_iff_erase_union.2
      ⟨[φ, φ.imp ψ] ▷ φ, Finset.mem_insert_self _ _, ∅, by simp, ?_⟩⟩
    by_cases heq : [φ, φ.imp ψ] ▷ φ = [ψ, φ, φ.imp ψ] ▷ ψ
    · have hlen := congrArg (fun G ↦ G.antecedent.length) heq
      simp at hlen
    · ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro rfl
        exact ⟨Ne.symm heq, Or.inr rfl⟩
      · rintro ⟨hx, rfl | rfl⟩
        · exact False.elim (hx rfl)
        · rfl
  have h3 : RedSystemStep ljImpAxOps {[ψ, φ, φ.imp ψ] ▷ ψ} ∅ := by
    refine ⟨axHeadOp, (mem_ljImpAxOps_iff).2 (Or.inr rfl), redStep_iff_erase_union.2
      ⟨[ψ, φ, φ.imp ψ] ▷ ψ, Finset.mem_singleton_self _, ∅, by simp, ?_⟩⟩
    simp
  exact ReducesTo.head h1 (ReducesTo.head h2 (ReducesTo.single h3))

/-- Counterexample showing that `φ ≠ ψ` alone does not guarantee irreducibility of `{[φ] ▷ ψ}`
under `ljImpAxOps`: taking `φ = (.var 0).imp (.var 1)` and `ψ = .var 2` satisfies `φ ≠ ψ`, yet
`{[φ] ▷ ψ}` is reducible via `impLeftOp`. -/
theorem erratum_t2_counterexample :
    ((.var 0 : PropForm ℕ).imp (.var 1)) ≠ .var 2 ∧
      ¬ IsIrreducibleState ljImpAxOps {[(.var 0 : PropForm ℕ).imp (.var 1)] ▷ .var 2} := by
  refine ⟨(fun h ↦ by cases h), fun hirr ↦ ?_⟩
  have h := (isIrreducibleState_iff.1 hirr).2 ([(.var 0 : PropForm ℕ).imp (.var 1)] ▷ .var 2)
    (Finset.mem_singleton_self _) impLeftOp ((mem_ljImpAxOps_iff).2 (Or.inl rfl))
  simp at h

/-- Repaired Termination T2 criterion for singleton states `{[φ] ▷ ψ}` under `ljImpAxOps`:
when `φ ≠ ψ` and `φ` is not an implication, `{[φ] ▷ ψ}` is irreducible. -/
theorem ex_t2_repaired {α : Type u} [DecidableEq α] {φ ψ : PropForm α} (hne : φ ≠ ψ)
    (hnotImp : ∀ χ₁ χ₂ : PropForm α, φ ≠ χ₁.imp χ₂) :
    IsIrreducibleState ljImpAxOps {[φ] ▷ ψ} := by
  refine ⟨Finset.singleton_nonempty _, fun G hG ρ hρ ↦ ?_⟩
  rw [Finset.mem_singleton.1 hG]
  rcases (mem_ljImpAxOps_iff).1 hρ with rfl | rfl
  · simp [impLeftOp, lastImp?_singleton_eq_none hnotImp]
  · simp [axHeadOp, hne]

/-- Exact characterization of irreducibility of `{[φ] ▷ ψ}` under `ljImpAxOps`. -/
theorem isIrreducibleState_singleton_iff {α : Type u} [DecidableEq α] {φ ψ : PropForm α} :
    IsIrreducibleState ljImpAxOps {[φ] ▷ ψ} ↔
      φ ≠ ψ ∧ ∀ χ₁ χ₂ : PropForm α, φ ≠ χ₁.imp χ₂ := by
  constructor
  · rintro ⟨_, hnone⟩
    refine ⟨?_, ?_⟩
    · intro heq
      have h := hnone ([φ] ▷ ψ) (Finset.mem_singleton_self _) axHeadOp
        ((mem_ljImpAxOps_iff).2 (Or.inr rfl))
      simp [heq] at h
    · intro χ₁ χ₂ himp
      have h := hnone ([φ] ▷ ψ) (Finset.mem_singleton_self _) impLeftOp
        ((mem_ljImpAxOps_iff).2 (Or.inl rfl))
      simp [himp] at h
  · rintro ⟨hne, hnotImp⟩
    exact ex_t2_repaired hne hnotImp

/-! #### Associated Deductive Calculus and Intuitionistic Proof Soundness -/

/-- Inference rules corresponding to `axHeadOp` and `impLeftOp` on `LJSequent α`. -/
inductive LJImpAxRule {α : Type u} [DecidableEq α] :
    Finset (LJSequent α) → LJSequent α → Prop
  /-- Head identity axiom deriving `(φ :: Γ) ▷ φ` from no premises. -/
  | axHead (φ : PropForm α) (Γ : List (PropForm α)) : LJImpAxRule ∅ ((φ :: Γ) ▷ φ)
  /-- Left implication rule deriving `G` from `{G.antecedent ▷ a, (b :: G.antecedent) ▷ χ}`
  (where `χ = G.succedent`) when `lastImp? G.antecedent = some (a, b)`. -/
  | impLeft (G : LJSequent α) (a b : PropForm α) :
      lastImp? G.antecedent = some (a, b) →
      LJImpAxRule {G.antecedent ▷ a, (b :: G.antecedent) ▷ G.succedent} G

/-- Deductive system on `LJSequent α` whose rules are `LJImpAxRule`. -/
@[expose]
def ljImpAxCalculus (α : Type u) [DecidableEq α] : DeductiveSystem (LJSequent α) :=
  ⟨{ p | LJImpAxRule p.1 p.2 }⟩

/-- Definitional expansion of `(ljImpAxCalculus α).HasRule`. -/
lemma ljImpAxCalculus_hasRule_def {α : Type u} [DecidableEq α]
    (P : Finset (LJSequent α)) (G : LJSequent α) :
    (ljImpAxCalculus α).HasRule P G = LJImpAxRule P G := rfl

/-- Characterization of `(ljImpAxCalculus α).HasRule`. -/
@[simp, grind =] theorem ljImpAxCalculus_hasRule_iff {α : Type u} [DecidableEq α]
    {P : Finset (LJSequent α)} {G : LJSequent α} :
    (ljImpAxCalculus α).HasRule P G ↔ LJImpAxRule P G := Iff.rfl

/-- `ljImpAxOps` is faithful for `ljImpAxCalculus α`. -/
theorem isFaithful_ljImpAxOps {α : Type u} [DecidableEq α] :
    IsFaithful (ljImpAxOps (α := α)) (ljImpAxCalculus α) := by
  intro G ρ hρ T hGT
  rcases (mem_ljImpAxOps_iff).1 hρ with rfl | rfl
  · simp only [impLeftOp] at hGT
    cases hlast : lastImp? G.antecedent with
    | none => simp [hlast] at hGT
    | some ab =>
      simp only [hlast, Option.some.injEq] at hGT
      rw [← hGT]
      exact .impLeft G ab.1 ab.2 hlast
  · rcases G with ⟨Γ, ψ⟩
    cases Γ with
    | nil => simp at hGT
    | cons φ Γ' =>
      simp only [axHeadOp_cons] at hGT
      split_ifs at hGT with heq
      · cases hGT
        subst heq
        exact .axHead φ Γ'

/-- `ljImpAxOps` is adequate for `ljImpAxCalculus α`. -/
theorem isAdequate_ljImpAxOps {α : Type u} [DecidableEq α] :
    IsAdequate (ljImpAxOps (α := α)) (ljImpAxCalculus α) := by
  intro G T hrule
  rw [ljImpAxCalculus_hasRule_iff] at hrule
  cases hrule with
  | axHead φ Γ =>
    refine ⟨axHeadOp, (mem_ljImpAxOps_iff).2 (Or.inr rfl), ?_⟩
    simp
  | impLeft G a b hlast =>
    refine ⟨impLeftOp, (mem_ljImpAxOps_iff).2 (Or.inl rfl), ?_⟩
    simp [impLeftOp, hlast]

/-- Soundness of `ljImpAxOps` with respect to provability in `ljImpAxCalculus α`. -/
theorem isSystemSound_ljImpAxOps {α : Type u} [DecidableEq α] :
    IsSystemSound (ljImpAxOps (α := α)) (ljImpAxCalculus α).Provable :=
  isSystemSound_of_isFaithful (fun _ h ↦ h) isFaithful_ljImpAxOps

/-- Completeness of `ljImpAxOps` with respect to provability in `ljImpAxCalculus α`. -/
theorem isSystemComplete_ljImpAxOps {α : Type u} [DecidableEq α] :
    IsSystemComplete (ljImpAxOps (α := α)) (ljImpAxCalculus α).Provable :=
  isSystemComplete_of_isAdequate (fun _ h ↦ h) isAdequate_ljImpAxOps

/-- Non-triviality witness: `[PropForm.var 0] ▷ PropForm.var 1` is not provable in
`ljImpAxCalculus ℕ`. -/
theorem not_provable_var0_var1 :
    ¬ (ljImpAxCalculus ℕ).Provable ([.var 0] ▷ .var 1) := by
  intro hp
  cases hp with
  | step hrule _ =>
    rw [ljImpAxCalculus_hasRule_iff] at hrule
    cases hrule with
    | impLeft _ _ _ hlast => simp [lastImp?] at hlast

private def castLILeft {α : Type u} {Γ₁ Γ₂ : List (PropForm α)} {χ : PropForm α}
    (h : Γ₁ = Γ₂) (d : { d : LKDeriv Γ₁ [χ] // d.IsLI }) :
    { d : LKDeriv Γ₂ [χ] // d.IsLI } :=
  ⟨h ▸ d.1, by cases h; exact d.2⟩

private def idHeadLI {α : Type u} (φ : PropForm α) :
    ∀ (Γ : List (PropForm α)), { d : LKDeriv (φ :: Γ) [φ] // d.IsLI }
  | [] => ⟨.id φ, trivial⟩
  | ψ :: Γ =>
    let ⟨d, hd⟩ := idHeadLI φ Γ
    ⟨.exchL [] Γ ψ φ (.weakL ψ d), by simp [hd]⟩

private def moveToHeadLI {α : Type u} (φ : PropForm α) (Γ₀ : List (PropForm α)) :
    ∀ (Γ₁ Γ₂ : List (PropForm α)) {χ : PropForm α},
      { d : LKDeriv (Γ₀ ++ (Γ₁ ++ φ :: Γ₂)) [χ] // d.IsLI } →
      { d : LKDeriv (Γ₀ ++ φ :: (Γ₁ ++ Γ₂)) [χ] // d.IsLI }
  | [], _, _, d => d
  | ψ :: Γ₁, Γ₂, _, d =>
    let d1 := moveToHeadLI φ (Γ₀ ++ [ψ]) Γ₁ Γ₂ (castLILeft (by simp [List.append_assoc]) d)
    let d2 := castLILeft (by simp [List.append_assoc]) d1
    ⟨.exchL Γ₀ (Γ₁ ++ Γ₂) ψ φ d2.1, by simp [d2.2]⟩

private def moveFromHeadLI {α : Type u} (φ : PropForm α) (Γ₀ : List (PropForm α)) :
    ∀ (Γ₁ Γ₂ : List (PropForm α)) {χ : PropForm α},
      { d : LKDeriv (Γ₀ ++ φ :: (Γ₁ ++ Γ₂)) [χ] // d.IsLI } →
      { d : LKDeriv (Γ₀ ++ (Γ₁ ++ φ :: Γ₂)) [χ] // d.IsLI }
  | [], _, _, d => d
  | ψ :: Γ₁, Γ₂, _, ⟨d, hd⟩ =>
    let d1 : { d : LKDeriv ((Γ₀ ++ [ψ]) ++ φ :: (Γ₁ ++ Γ₂)) _ // d.IsLI } :=
      castLILeft (by simp [List.append_assoc]) ⟨.exchL Γ₀ (Γ₁ ++ Γ₂) φ ψ d, by simp [hd]⟩
    castLILeft (by simp [List.append_assoc]) (moveFromHeadLI φ (Γ₀ ++ [ψ]) Γ₁ Γ₂ d1)

private def splitListMem {α : Type u} [DecidableEq α] (φ : PropForm α) :
    ∀ (Γ : List (PropForm α)), φ ∈ Γ →
      Σ' (Γ₁ Γ₂ : List (PropForm α)), Γ = Γ₁ ++ φ :: Γ₂
  | [], h => nomatch h
  | ψ :: Γ, h =>
    if hφ : φ = ψ then ⟨[], Γ, congrArg (· :: Γ) hφ.symm⟩
    else
      let ⟨Γ₁, Γ₂, hEq⟩ := splitListMem φ Γ (List.mem_of_ne_of_mem hφ h)
      ⟨ψ :: Γ₁, Γ₂, congrArg (ψ :: ·) hEq⟩

private def contrMemLI {α : Type u} [DecidableEq α] {φ : PropForm α} {Γ : List (PropForm α)}
    {χ : PropForm α} (h : φ ∈ Γ) (d : { d : LKDeriv (φ :: Γ) [χ] // d.IsLI }) :
    { d : LKDeriv Γ [χ] // d.IsLI } :=
  let ⟨Γ₁, Γ₂, hEq⟩ := splitListMem φ Γ h
  let d0 : { d : LKDeriv ((φ :: Γ₁) ++ φ :: Γ₂) [χ] // d.IsLI } :=
    castLILeft (congrArg (φ :: ·) hEq) d
  let ⟨d1, hd1⟩ := moveToHeadLI φ [] (φ :: Γ₁) Γ₂ d0
  let d2 := moveFromHeadLI φ [] Γ₁ Γ₂ ⟨.contrL φ d1, by simp [hd1]⟩
  castLILeft hEq.symm d2

/-- Soundness of `ljImpAxCalculus α` relative to Gentzen's intuitionistic sequent calculus
$\mathfrak{LI}$ (`PropForm.LIProves`). -/
theorem ljImpAxCalculus_provable_liProves {α : Type u} [DecidableEq α] {G : LJSequent α}
    (h : (ljImpAxCalculus α).Provable G) : PropForm.LIProves G.antecedent [G.succedent] := by
  induction h with
  | @step P G hrule _ ih =>
    rw [ljImpAxCalculus_hasRule_iff] at hrule
    cases hrule with
    | axHead φ Γ =>
      exact ⟨(idHeadLI φ Γ).1, (idHeadLI φ Γ).2⟩
    | impLeft G a b hlast =>
      have h1 : PropForm.LIProves G.antecedent [a] :=
        ih (G.antecedent ▷ a) (Finset.mem_insert_self _ _)
      have h2 : PropForm.LIProves (b :: G.antecedent) [G.succedent] :=
        ih ((b :: G.antecedent) ▷ G.succedent)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases h1 with ⟨d₁, hd₁⟩
      rcases h2 with ⟨d₂, hd₂⟩
      let dImp : LKDeriv ((a.imp b) :: G.antecedent) [G.succedent] :=
        .impL a b (Δ₁ := []) (Δ₂ := [G.succedent]) d₁ d₂
      have hdImp : dImp.IsLI := by simp [dImp, hd₁, hd₂]
      have hmem : a.imp b ∈ G.antecedent := lastImp?_mem hlast
      let ⟨dOut, hdOut⟩ := contrMemLI hmem ⟨dImp, hdImp⟩
      exact ⟨dOut, hdOut⟩

end ConcreteExamples

end Papers.arxiv_2412_14758
