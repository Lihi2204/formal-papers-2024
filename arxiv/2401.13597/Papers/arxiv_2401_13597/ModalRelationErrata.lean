module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v1),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ModalBES
public import Papers.arxiv_2401_13597.KripkeHilbert

import Mathlib.Tactic.Push

/-!
# Literal Modal Relation Discrepancies and Counterexamples

Formalization under standard Lean axioms of the two literal-text discrepancies in Definition 11
of Eckhardt and Pym, *Base-extension Semantics for Modal Logic*
(`arXiv:2401.13597v1`), together with compiling counterexamples over `At = ℕ`.

## Main declarations

- `Papers.arxiv_2401_13597.IsLiteralModalRelationD`,
  `Papers.arxiv_2401_13597.not_isLiteralModalRelationD`,
  `Papers.arxiv_2401_13597.not_isLiteralModalRelationD_nat`: literal downward-closure
  predicate omitting `IsConsistent B` in `(d)`, and proof that no such relation exists over any
  nonempty atom type `At` (and over `ℕ`).
- `Papers.arxiv_2401_13597.IsOneStepModalRelation`,
  `Papers.arxiv_2401_13597.IsModalRelation.isOneStepModalRelation`,
  `Papers.arxiv_2401_13597.OneStepModalBESValid`: literal one-step upward condition `(c)`
  with repaired `(d)`, showing every `IsModalRelation` is an `IsOneStepModalRelation`.
- `Papers.arxiv_2401_13597.infiniteCodimRel`,
  `Papers.arxiv_2401_13597.isOneStepModalRelation_infiniteCodimRel`,
  `Papers.arxiv_2401_13597.isGammaFrame_systemK4_infiniteCodimRel`,
  `Papers.arxiv_2401_13597.not_isModalRelation_infiniteCodimRel`,
  `Papers.arxiv_2401_13597.not_modalValidAt_infiniteCodimRel_box_bot_of_infinite_diff`,
  `Papers.arxiv_2401_13597.forall_isMaxConsistent_modalValidAt_infiniteCodimRel_box_bot`:
  transitive (`K4`) one-step modal relation over `ℕ` separating one-step `(c)` from maximal
  completion, falsifying `□⊥` at every infinite-codimension sub-maximal base while validating
  `□⊥` at every maximally-consistent base.
- `Papers.arxiv_2401_13597.exists_belowMaxCon_counterexample_infiniteCodimRel`,
  `Papers.arxiv_2401_13597.not_modalMaxCon_infiniteCodimRel`,
  `Papers.arxiv_2401_13597.not_doubleNegation_infiniteCodimRel`,
  `Papers.arxiv_2401_13597.exists_modalTheorem_not_valid_isOneStep`: explicit refutations of
  the literal statements of `BelowMaxCon`, `lem: ModalMaxCon`, `DoubleNegation`, and
  `Completeness` under one-step `(c)`.

## Source correspondence

- `modalPTS.tex` (`\label{modalRelation}`, Definition 11,
  lines 448–466): `IsLiteralModalRelationD`, `not_isLiteralModalRelationD`,
  `IsOneStepModalRelation`.
- `modalPTS.tex` (`\label{BelowMaxCon}`, lines 726–742):
  `exists_belowMaxCon_counterexample_infiniteCodimRel`.
- `modalPTS.tex` (`\label{lem: ModalMaxCon}`, lines 1255–1264):
  `not_modalMaxCon_infiniteCodimRel`.
- `modalPTS.tex` (`\label{DoubleNegation}`, lines 838–862):
  `not_doubleNegation_infiniteCodimRel`.
- `modalPTS.tex` (`\label{Completeness}`, lines 752–760):
  `exists_modalTheorem_not_valid_isOneStep`.

## Formalization Notes

In Definition 11 (`\label{modalRelation}`, lines 448–466) of `modalPTS.tex`:
1. Clause `(d)` (line 460) literally omits the consistency condition on `ℬ`, which together with
   `(a)` and `(b)` along `∅ ⊆ Set.univ` makes `IsLiteralModalRelationD` uninhabited whenever
   `At` is nonempty (`not_isLiteralModalRelationD`). The paper itself restricts downward closure
   to consistent supersets in clause `(3)` at lines 982 and 1189.
2. Clause `(c)` (line 458) literally requires only a single strict extension `𝒟 ⊃ ℬ` with
   `ℜ 𝒟 𝒞`, whereas Figure 2 and line 569 describe "completing `ℬ`". Over `At = ℕ`,
   `infiniteCodimRel` satisfies all of `(a)`, `(b)`, literal one-step `(c)`, consistent `(d)`,
   and transitivity (`K4`), yet invalidates `BelowMaxCon`, `lem: ModalMaxCon`, `DoubleNegation`,
   and soundness in `Completeness`. See `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2401_13597

/-! ### Literal Downward Closure `(d)` Without Consistency -/

/-- Literal version of the modal-relation admissibility predicate in which the downward-closure
clause drops the consistency hypothesis on the source base. -/
def IsLiteralModalRelationD {At : Type u} (ℜ : Base At → Base At → Prop) : Prop :=
  (∀ B : Base At, IsInconsistent B →
    (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧ (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C →
    IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C) ∧
  (∀ B C : Base At, ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C)

/-- Characterization of `IsLiteralModalRelationD ℜ`. -/
@[simp, grind =]
theorem isLiteralModalRelationD_iff {At : Type u} {ℜ : Base At → Base At → Prop} :
    IsLiteralModalRelationD ℜ ↔
      (∀ B : Base At, IsInconsistent B →
        (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧
          (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C →
        IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C) ∧
      (∀ B C : Base At, ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C) := Iff.rfl

/-- Definitional expansion of `IsLiteralModalRelationD`. -/
lemma isLiteralModalRelationD_def {At : Type u} (ℜ : Base At → Base At → Prop) :
    IsLiteralModalRelationD ℜ =
      ((∀ B : Base At, IsInconsistent B →
          (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧
            (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C →
          IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C) ∧
        (∀ B C : Base At, ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C)) :=
  propext isLiteralModalRelationD_iff

/-- Over any nonempty atom type `At`, no relation satisfies `IsLiteralModalRelationD`: the
universal base `Set.univ` is inconsistent and therefore relates to some inconsistent `C`, and
unrestricted downward closure along `∅ ⊆ Set.univ` forces `ℜ ∅ C`, contradicting consistency
preservation from the consistent empty base `∅`. -/
theorem not_isLiteralModalRelationD {At : Type u} [Nonempty At]
    (ℜ : Base At → Base At → Prop) : ¬ IsLiteralModalRelationD ℜ := by
  intro h
  rw [isLiteralModalRelationD_iff] at h
  obtain ⟨C, hUnivC, hCinc⟩ := (h.1 Set.univ isInconsistent_univ).1
  have hEmptyC : ℜ (∅ : Base At) C := h.2.2.2 Set.univ C hUnivC ∅ (Set.empty_subset _)
  exact h.2.1 ∅ C isConsistent_empty hEmptyC hCinc

/-- Concrete specialization of `not_isLiteralModalRelationD` to `At = ℕ`. -/
theorem not_isLiteralModalRelationD_nat (ℜ : Base ℕ → Base ℕ → Prop) :
    ¬ IsLiteralModalRelationD ℜ :=
  not_isLiteralModalRelationD ℜ

/-! ### Literal One-Step Condition `(c)` and the Infinite-Codimension Relation -/

/-- Modal-relation predicate with consistent downward closure and literal one-step upward
extension `B ⊂ D` in place of maximally-consistent completion. -/
def IsOneStepModalRelation {At : Type u} (ℜ : Base At → Base At → Prop) : Prop :=
  (∀ B : Base At, IsInconsistent B →
    (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧ (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C →
    IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C)

/-- Characterization of `IsOneStepModalRelation ℜ`. -/
@[simp, grind =]
theorem isOneStepModalRelation_iff {At : Type u} {ℜ : Base At → Base At → Prop} :
    IsOneStepModalRelation ℜ ↔
      (∀ B : Base At, IsInconsistent B →
        (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧
          (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C →
        IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C) := Iff.rfl

/-- Definitional expansion of `IsOneStepModalRelation`. -/
lemma isOneStepModalRelation_def {At : Type u} (ℜ : Base At → Base At → Prop) :
    IsOneStepModalRelation ℜ =
      ((∀ B : Base At, IsInconsistent B →
          (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧
            (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C →
          IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C)) :=
  propext isOneStepModalRelation_iff

/-- Every repaired modal relation satisfies `IsOneStepModalRelation`. -/
theorem IsModalRelation.isOneStepModalRelation {At : Type u} {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) : IsOneStepModalRelation ℜ :=
  ⟨fun _ hB ↦ hℜ.inconsistent_rel hB,
    fun _ _ hB hBC ↦ hℜ.consistent_rel hB hBC,
    fun _ _ hB hBC ↦ hℜ.isMaxConsistent_or_exists_ssubset_rel hB hBC,
    fun _ _ hB hBC _ hDB ↦ hℜ.consistent_down hB hBC hDB⟩

/-- Global validity across all bases and all frame-admissible one-step modal relations satisfying
`IsOneStepModalRelation`. -/
def OneStepModalBESValid {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) : Prop :=
  ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
    IsOneStepModalRelation ℜ → IsGammaFrame γ ℜ → ModalValidAt ℜ B φ

/-- Characterization of `OneStepModalBESValid γ φ`. -/
@[simp, grind =]
theorem oneStepModalBESValid_iff {At : Type u} {γ : Set TableAxiom} {φ : UnimodalFormula At} :
    OneStepModalBESValid γ φ ↔
      ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsOneStepModalRelation ℜ → IsGammaFrame γ ℜ → ModalValidAt ℜ B φ := Iff.rfl

/-- Definitional expansion of `OneStepModalBESValid`. -/
lemma oneStepModalBESValid_def {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    OneStepModalBESValid γ φ =
      (∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsOneStepModalRelation ℜ → IsGammaFrame γ ℜ → ModalValidAt ℜ B φ) :=
  propext oneStepModalBESValid_iff

/-- Global one-step validity implies `ModalBESValid`. -/
theorem OneStepModalBESValid.modalBESValid {At : Type u} {γ : Set TableAxiom}
    {φ : UnimodalFormula At} (h : OneStepModalBESValid γ φ) : ModalBESValid γ φ :=
  fun B ℜ hℜ ↦ h B ℜ hℜ.isModalRelation.isOneStepModalRelation hℜ.isGammaFrame

/-- Counterexample relation on `Base ℕ`: inconsistent bases relate to all inconsistent bases,
and consistent bases `B` relate to consistent bases `C` iff `B` has infinite codimension in
some maximally-consistent superset `M ⊇ B`. -/
def infiniteCodimRel (B C : Base ℕ) : Prop :=
  (IsInconsistent B ∧ IsInconsistent C) ∨
    (IsConsistent B ∧ IsConsistent C ∧
      ∃ M : Base ℕ, IsMaxConsistent M ∧ B ⊆ M ∧ (M \ B).Infinite)

/-- Pointwise characterization of `infiniteCodimRel B C`. -/
@[simp, grind =]
theorem infiniteCodimRel_apply (B C : Base ℕ) :
    infiniteCodimRel B C ↔
      (IsInconsistent B ∧ IsInconsistent C) ∨
        (IsConsistent B ∧ IsConsistent C ∧
          ∃ M : Base ℕ, IsMaxConsistent M ∧ B ⊆ M ∧ (M \ B).Infinite) := Iff.rfl

/-- Unapplied definitional expansion of `infiniteCodimRel`. -/
theorem infiniteCodimRel_def :
    infiniteCodimRel = fun B C : Base ℕ ↦
      (IsInconsistent B ∧ IsInconsistent C) ∨
        (IsConsistent B ∧ IsConsistent C ∧
          ∃ M : Base ℕ, IsMaxConsistent M ∧ B ⊆ M ∧ (M \ B).Infinite) := by
  funext B C
  exact propext (infiniteCodimRel_apply B C)

/-- `infiniteCodimRel` satisfies all clauses of `IsOneStepModalRelation`. -/
theorem isOneStepModalRelation_infiniteCodimRel :
    IsOneStepModalRelation infiniteCodimRel := by
  rw [isOneStepModalRelation_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    refine ⟨⟨Set.univ, Or.inl ⟨hB, isInconsistent_univ⟩, isInconsistent_univ⟩, fun D hBD ↦ ?_⟩
    rw [infiniteCodimRel_apply] at hBD
    rcases hBD with ⟨_, hD⟩ | ⟨hBcons, _⟩
    · exact hD
    · exact False.elim (hBcons hB)
  · intro B C hB hBC
    rw [infiniteCodimRel_apply] at hBC
    rcases hBC with ⟨hBinc, _⟩ | ⟨_, hC, _⟩
    · exact False.elim (hB hBinc)
    · exact hC
  · intro B C hB hBC
    rw [infiniteCodimRel_apply] at hBC
    rcases hBC with ⟨hBinc, _⟩ | ⟨_, hC, M, hMmax, hBM, hMBinf⟩
    · exact False.elim (hB hBinc)
    · right
      obtain ⟨r, hrM, hrNotB⟩ := hMBinf.nonempty
      refine ⟨insert r B, Set.ssubset_insert hrNotB, ?_⟩
      have hDM : insert r B ⊆ M := Set.insert_subset hrM hBM
      have hDcons : IsConsistent (insert r B) := hMmax.isConsistent.mono hDM
      have hMDinf : (M \ insert r B).Infinite := by
        have hdiff : M \ insert r B = (M \ B) \ {r} := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [hdiff]
        exact hMBinf.sdiff (Set.finite_singleton r)
      exact (infiniteCodimRel_apply _ _).mpr (Or.inr ⟨hDcons, hC, M, hMmax, hDM, hMDinf⟩)
  · intro B C hB hBC D hDB
    rw [infiniteCodimRel_apply] at hBC ⊢
    rcases hBC with ⟨hBinc, _⟩ | ⟨_, hC, M, hMmax, hBM, hMBinf⟩
    · exact False.elim (hB hBinc)
    · exact Or.inr ⟨hB.mono hDB, hC, M, hMmax, hDB.trans hBM,
        hMBinf.mono (Set.sdiff_subset_sdiff_right hDB)⟩

/-- `infiniteCodimRel` is transitive and hence a `systemK4`-frame (as well as a
`systemK`-frame). -/
theorem isGammaFrame_systemK4_infiniteCodimRel :
    IsGammaFrame systemK4 infiniteCodimRel := by
  rw [isGammaFrame_systemK4]
  intro B C D hBC hCD
  rw [infiniteCodimRel_apply] at hBC hCD ⊢
  rcases hBC with ⟨hBinc, hCinc⟩ | ⟨hBcons, hCcons, M, hMmax, hBM, hMBinf⟩
  · rcases hCD with ⟨_, hDinc⟩ | ⟨hCcons, _⟩
    · exact Or.inl ⟨hBinc, hDinc⟩
    · exact False.elim (hCcons hCinc)
  · rcases hCD with ⟨hCinc, _⟩ | ⟨_, hDcons, _⟩
    · exact False.elim (hCcons hCinc)
    · exact Or.inr ⟨hBcons, hDcons, M, hMmax, hBM, hMBinf⟩

/-- Sufficient condition for `infiniteCodimRel B C`: `B` has infinite codimension in some
maximally-consistent superset `M` and `C` is consistent. -/
theorem infiniteCodimRel_of_infinite_diff {B C M : Base ℕ} (hM : IsMaxConsistent M)
    (hBM : B ⊆ M) (hinf : (M \ B).Infinite) (hC : IsConsistent C) :
    infiniteCodimRel B C :=
  (infiniteCodimRel_apply B C).mpr
    (Or.inr ⟨hM.isConsistent.mono hBM, hC, M, hM, hBM, hinf⟩)

/-- If `B` has infinite codimension in a maximally-consistent superset `M`, then `□⊥` fails at
`B` under `infiniteCodimRel` because `infiniteCodimRel B ∅` holds. -/
theorem not_modalValidAt_infiniteCodimRel_box_bot_of_infinite_diff {B M : Base ℕ}
    (hM : IsMaxConsistent M) (hBM : B ⊆ M) (hinf : (M \ B).Infinite) :
    ¬ ModalValidAt infiniteCodimRel B UnimodalFormula.bot.box := by
  intro hbox
  have hrel : infiniteCodimRel B (∅ : Base ℕ) :=
    infiniteCodimRel_of_infinite_diff hM hBM hinf isConsistent_empty
  have hbot : ModalValidAt infiniteCodimRel (∅ : Base ℕ) .bot :=
    (modalValidAt_box.mp hbox) B ∅ Set.Subset.rfl hrel
  exact isConsistent_empty ((modalValidAt_bot_iff_isInconsistent).mp hbot)

/-- No maximally-consistent base over `ℕ` has an `infiniteCodimRel`-successor. -/
theorem not_infiniteCodimRel_of_isMaxConsistent {M D : Base ℕ} (hM : IsMaxConsistent M) :
    ¬ infiniteCodimRel M D := by
  rw [infiniteCodimRel_apply]
  rintro (⟨hMinc, _⟩ | ⟨_, _, M', hM'max, hMM', hinf⟩)
  · exact hM.isConsistent hMinc
  · have heq : M' = M := hM.eq_of_subset_of_isConsistent hMM' hM'max.isConsistent
    rw [heq, sdiff_self] at hinf
    exact hinf Set.finite_empty

/-- At every maximally-consistent base `M : Base ℕ`, `□⊥` holds under `infiniteCodimRel`. -/
theorem forall_isMaxConsistent_modalValidAt_infiniteCodimRel_box_bot (M : Base ℕ)
    (hM : IsMaxConsistent M) :
    ModalValidAt infiniteCodimRel M UnimodalFormula.bot.box := by
  rw [modalValidAt_box]
  intro C D hMC hCD
  by_cases hC : IsConsistent C
  · have heq : C = M := hM.eq_of_subset_of_isConsistent hMC hC
    subst heq
    exact False.elim (not_infiniteCodimRel_of_isMaxConsistent hM hCD)
  · have hCinc : IsInconsistent C := not_isConsistent_iff_isInconsistent.mp hC
    rw [infiniteCodimRel_apply] at hCD
    rcases hCD with ⟨_, hDinc⟩ | ⟨hCcons, _⟩
    · exact modalValidAt_bot_iff_isInconsistent.mpr hDinc
    · exact False.elim (hCcons hCinc)

private lemma infiniteCodimRel_empty_empty : infiniteCodimRel (∅ : Base ℕ) ∅ := by
  have hT : (∅ : Set ℕ) ≠ Set.univ := fun h ↦ by
    have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := h ▸ trivial
    exact h0
  have hM : IsMaxConsistent (maxBase (∅ : Set ℕ)) := isMaxConsistent_maxBase hT
  have hinf : (maxBase (∅ : Set ℕ) \ ∅).Infinite := by
    rw [Set.sdiff_empty]
    exact not_finite_of_isMaxConsistent hM
  exact infiniteCodimRel_of_infinite_diff hM (Set.empty_subset _) hinf isConsistent_empty

/-- `infiniteCodimRel` fails the repaired maximal-completion condition of `IsModalRelation`. -/
theorem not_isModalRelation_infiniteCodimRel : ¬ IsModalRelation infiniteCodimRel := by
  intro hℜ
  obtain ⟨M', _, hM'max, hM'0⟩ := hℜ.consistent_up isConsistent_empty infiniteCodimRel_empty_empty
  exact not_infiniteCodimRel_of_isMaxConsistent hM'max hM'0

/-! ### Four Refutations Under One-Step `(c)` on `At = ℕ` -/

/-- Counterexample to `BelowMaxCon` under one-step `(c)`: there exist `B ⊂ M` over `ℕ` such that
`M` is the unique maximally-consistent superset of `B` and `□⊥` holds at `M`, yet `□⊥` fails at
`B` under `infiniteCodimRel`. -/
theorem exists_belowMaxCon_counterexample_infiniteCodimRel :
    ∃ B M : Base ℕ, B ⊂ M ∧ IsUniqueMaxSuperset M B ∧
      ModalValidAt infiniteCodimRel M UnimodalFormula.bot.box ∧
      ¬ ModalValidAt infiniteCodimRel B UnimodalFormula.bot.box := by
  let T : Set ℕ := {n : ℕ | 0 < n}
  let B : Base ℕ := (BaseRule.ofAxiom '' T) ∪ Set.range (BaseRule.ofSingle 0)
  let M : Base ℕ := maxBase T
  have hT : T ≠ Set.univ := fun h ↦ by
    have h0 : (0 : ℕ) ∈ T := h ▸ trivial
    exact Nat.lt_irrefl 0 h0
  have hMmax : IsMaxConsistent M := isMaxConsistent_maxBase hT
  have hBM : B ⊆ M := by
    rintro r (⟨n, hn, rfl⟩ | ⟨n, rfl⟩)
    · exact mem_maxBase_iff.mpr fun _ ↦ hn
    · refine mem_maxBase_iff.mpr fun hsub ↦ ?_
      have h0 : (0 : ℕ) ∈ T := hsub (by simp)
      exact False.elim (Nat.lt_irrefl 0 h0)
  let f : ℕ → BaseRule ℕ := fun k ↦ ⟨{1, 2}, k + 1⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hc := congrArg BaseRule.conclusion h
    simpa [f] using hc
  have hf_mem : ∀ k : ℕ, f k ∈ M \ B := by
    intro k
    refine ⟨mem_maxBase_iff.mpr fun _ ↦ Nat.succ_pos k, fun hrB ↦ ?_⟩
    rcases hrB with ⟨n, _, hax⟩ | ⟨n, hsg⟩
    · have hp : (∅ : Finset ℕ) = {1, 2} := congrArg BaseRule.premises hax
      have h1 : (1 : ℕ) ∈ (∅ : Finset ℕ) := hp ▸ by simp
      exact absurd h1 (Finset.notMem_empty 1)
    · have hp : ({0} : Finset ℕ) = {1, 2} := congrArg BaseRule.premises hsg
      have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := hp ▸ by simp
      simp at h1
  have hstrict : B ⊂ M :=
    Set.ssubset_iff_subset_ne.mpr ⟨hBM, fun heq ↦ (hf_mem 0).2 (heq ▸ (hf_mem 0).1)⟩
  have hinf : (M \ B).Infinite :=
    (Set.infinite_range_of_injective hf_inj).mono (by
      rintro _ ⟨k, rfl⟩
      exact hf_mem k)
  have huniq : IsUniqueMaxSuperset M B := by
    refine ⟨hMmax, hBM, fun D hD hBD ↦ ?_⟩
    rw [eq_maxBase_baseClosure_of_isMaxConsistent hD]
    congr 1
    apply Set.Subset.antisymm
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exfalso
        refine hD.isConsistent (fun m ↦ ?_)
        have hrule : BaseRule.ofSingle 0 m ∈ D := hBD (Or.inr ⟨m, rfl⟩)
        exact mem_baseClosure_of_rule hrule (by simpa using hn)
      · exact hpos
    · intro n hn
      exact mem_baseClosure_of_ofAxiom (hBD (Or.inl ⟨n, hn, rfl⟩))
  exact ⟨B, M, hstrict, huniq,
    forall_isMaxConsistent_modalValidAt_infiniteCodimRel_box_bot M hMmax,
    not_modalValidAt_infiniteCodimRel_box_bot_of_infinite_diff hMmax hBM hinf⟩

/-- Under `infiniteCodimRel`, `□⊥` fails at `∅`. -/
theorem not_modalValidAt_infiniteCodimRel_empty_box_bot :
    ¬ ModalValidAt infiniteCodimRel ∅ UnimodalFormula.bot.box := by
  intro hbox
  have hbot : ModalValidAt infiniteCodimRel (∅ : Base ℕ) .bot :=
    (modalValidAt_box.mp hbox) ∅ ∅ Set.Subset.rfl infiniteCodimRel_empty_empty
  exact isConsistent_empty ((modalValidAt_bot_iff_isInconsistent).mp hbot)

/-- Counterexample to `lem: ModalMaxCon` under one-step `(c)`: `□⊥` fails at `∅` under
`infiniteCodimRel`, yet `□⊥` holds at every maximally-consistent superset `M ⊇ ∅`. -/
theorem not_modalMaxCon_infiniteCodimRel :
    ¬ ModalValidAt infiniteCodimRel ∅ UnimodalFormula.bot.box ∧
      ∀ M : Base ℕ, (∅ : Base ℕ) ⊆ M → IsMaxConsistent M →
        ModalValidAt infiniteCodimRel M UnimodalFormula.bot.box :=
  ⟨not_modalValidAt_infiniteCodimRel_empty_box_bot,
    fun M _ hM ↦ forall_isMaxConsistent_modalValidAt_infiniteCodimRel_box_bot M hM⟩

/-- Under `infiniteCodimRel`, `¬¬□⊥` holds at `∅` because every consistent superset extends to a
maximally-consistent base where `□⊥` holds. -/
theorem modalValidAt_infiniteCodimRel_empty_neg_neg_box_bot :
    ModalValidAt infiniteCodimRel ∅ ((UnimodalFormula.bot.box).neg.neg) := by
  rw [modalValidAt_neg]
  intro C _ hCneg
  by_contra hCnotBot
  have hCcons : IsConsistent C := fun hbot ↦ hCnotBot hbot
  obtain ⟨M, hCM, hMmax⟩ := hCcons.exists_isMaxConsistent_superset
  have hMbox : ModalValidAt infiniteCodimRel M UnimodalFormula.bot.box :=
    forall_isMaxConsistent_modalValidAt_infiniteCodimRel_box_bot M hMmax
  have hMbot : ModalValidAt infiniteCodimRel M .bot := (modalValidAt_neg.mp hCneg) M hCM hMbox
  exact hMmax.isConsistent hMbot

/-- Under `infiniteCodimRel`, double-negation elimination `¬¬□⊥ → □⊥` fails at `∅`. -/
theorem not_modalValidAt_infiniteCodimRel_empty_dne_box_bot :
    ¬ ModalValidAt infiniteCodimRel ∅
      (((UnimodalFormula.bot.box).neg.neg).imp UnimodalFormula.bot.box) := by
  intro hdne
  exact not_modalValidAt_infiniteCodimRel_empty_box_bot
    (modalValidAt_imp.mp hdne ∅ Set.Subset.rfl
      modalValidAt_infiniteCodimRel_empty_neg_neg_box_bot)

/-- Entailment form of the `DoubleNegation` failure at `∅` under `infiniteCodimRel`:
`{¬¬□⊥}` does not entail `□⊥` at `∅`. -/
theorem not_modalEntailsAt_infiniteCodimRel_empty_dne_box_bot :
    ¬ ModalEntailsAt infiniteCodimRel ∅ {(UnimodalFormula.bot.box).neg.neg}
      UnimodalFormula.bot.box := by
  rw [modalEntailsAt_singleton_iff]
  exact not_modalValidAt_infiniteCodimRel_empty_dne_box_bot

/-- Counterexample to `DoubleNegation` under one-step `(c)`: at `∅`, `¬¬□⊥` holds while `□⊥`
fails, and hence `¬¬□⊥ → □⊥` fails at `∅`. -/
theorem not_doubleNegation_infiniteCodimRel :
    ModalValidAt infiniteCodimRel ∅ ((UnimodalFormula.bot.box).neg.neg) ∧
      ¬ ModalValidAt infiniteCodimRel ∅ UnimodalFormula.bot.box ∧
      ¬ ModalValidAt infiniteCodimRel ∅
        (((UnimodalFormula.bot.box).neg.neg).imp UnimodalFormula.bot.box) :=
  ⟨modalValidAt_infiniteCodimRel_empty_neg_neg_box_bot,
    not_modalValidAt_infiniteCodimRel_empty_box_bot,
    not_modalValidAt_infiniteCodimRel_empty_dne_box_bot⟩

/-- Explicit failure of soundness in `Completeness` under one-step `(c)`: `φ = ¬¬□⊥ → □⊥` is a
theorem of `systemK` (and `systemK4`), yet `infiniteCodimRel` is a `K4`-one-step modal relation
falsifying `φ` at `∅`, so `OneStepModalBESValid` fails for both `systemK4` and `systemK`. -/
theorem not_oneStepModalBESValid_dne_box_bot :
    let φ : UnimodalFormula ℕ := ((UnimodalFormula.bot.box).neg.neg).imp UnimodalFormula.bot.box
    ModalTheorem systemK φ ∧ IsOneStepModalRelation infiniteCodimRel ∧
      IsGammaFrame systemK4 infiniteCodimRel ∧ ¬ ModalValidAt infiniteCodimRel ∅ φ ∧
      ¬ OneStepModalBESValid systemK4 φ ∧ ¬ OneStepModalBESValid systemK φ := by
  refine ⟨ModalTheorem.dne systemK UnimodalFormula.bot.box,
    isOneStepModalRelation_infiniteCodimRel, isGammaFrame_systemK4_infiniteCodimRel,
    not_modalValidAt_infiniteCodimRel_empty_dne_box_bot, ?_, ?_⟩
  · intro hval
    exact not_modalValidAt_infiniteCodimRel_empty_dne_box_bot
      (hval ∅ infiniteCodimRel isOneStepModalRelation_infiniteCodimRel
        isGammaFrame_systemK4_infiniteCodimRel)
  · intro hval
    exact not_modalValidAt_infiniteCodimRel_empty_dne_box_bot
      (hval ∅ infiniteCodimRel isOneStepModalRelation_infiniteCodimRel
        (isGammaFrame_systemK infiniteCodimRel))

/-- Counterexample to `Completeness` under one-step `(c)`: there exists a theorem of `systemK`
that fails global `systemK`-validity across one-step modal relations. -/
theorem exists_modalTheorem_not_valid_isOneStep :
    ∃ φ : UnimodalFormula ℕ, ModalTheorem systemK φ ∧ ¬ OneStepModalBESValid systemK φ :=
  ⟨((UnimodalFormula.bot.box).neg.neg).imp UnimodalFormula.bot.box,
    not_oneStepModalBESValid_dne_box_bot.1,
    not_oneStepModalBESValid_dne_box_bot.2.2.2.2.2⟩

end Papers.arxiv_2401_13597
