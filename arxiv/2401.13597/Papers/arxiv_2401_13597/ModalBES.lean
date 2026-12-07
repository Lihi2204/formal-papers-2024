module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v2),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ClassicalBES
public import Papers.arxiv_2401_13597.ProofSystems

import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Modal Base-Extension Semantics, Modal Relations, and Maximally-Consistent Base Theory

Formalization of proof-theoretic base-extension semantics for normal modal logics under
standard Lean axioms, following Section 4 and the Appendix of Eckhardt and Pym,
*Base-extension Semantics for Modal Logic* (`arXiv:2401.13597v2`), evaluating `UnimodalFormula At`
at classical rule bases `B : Base At` relative to modal relations (`IsModalRelation` and
`IsGammaModalRelation`).

## Main declarations

- `Papers.arxiv_2401_13597.IsModalRelation`, `Papers.arxiv_2401_13597.IsGammaModalRelation`,
  `Papers.arxiv_2401_13597.inconsistentOnlyModalRel`,
  `Papers.arxiv_2401_13597.totalConsistentModalRel`,
  `Papers.arxiv_2401_13597.isGammaModalRelation_systemS5_totalConsistentModalRel`: modal and
  `γ`-modal relations on bases, consistency-partition invariance, strict maximal-extension
  consequences, and universe-polymorphic non-vacuity witnesses for `K`, `KT`, `K4`, `S4`, `K5`,
  and `S5`.
- `Papers.arxiv_2401_13597.ModalValidAt`, `Papers.arxiv_2401_13597.ModalEntailsAt`,
  `Papers.arxiv_2401_13597.ModalBESValid`, `Papers.arxiv_2401_13597.ModalBESEntails`,
  `Papers.arxiv_2401_13597.modalValidAt_propToModal_iff`,
  `Papers.arxiv_2401_13597.modalBESValid_propToModal_iff`: base-level and global `γ`-validity
  and `γ`-consequence, and conservativity over classical propositional base-extension semantics.
- `Papers.arxiv_2401_13597.ModalValidAt.mono`, `Papers.arxiv_2401_13597.ModalEntailsAt.mono`,
  `Papers.arxiv_2401_13597.ModalValidAt.of_isInconsistent`,
  `Papers.arxiv_2401_13597.IsMaxConsistent.modalValidAt_imp_iff`,
  `Papers.arxiv_2401_13597.IsMaxConsistent.modalValidAt_box_iff`,
  `Papers.arxiv_2401_13597.IsMaxConsistent.modalValidAt_or_neg`,
  `Papers.arxiv_2401_13597.IsModalRelation.exists_isMaxConsistent_superset_not_modalValidAt`,
  `Papers.arxiv_2401_13597.IsModalRelation.rel_iff_of_isUniqueMaxSuperset`,
  `Papers.arxiv_2401_13597.IsModalRelation.modalValidAt_iff_of_isUniqueMaxSuperset`:
  monotonicity, ex falso quodlibet, Kripke-world connective behavior and excluded middle at
  maximally-consistent bases, refutation-preserving maximal extension, and modal agreement below a
  unique maximally-consistent superset.

## Source correspondence

- `modalPTS.tex` (`\label{sec:ModalBES}`, lines 422–432): modal
  formula grammar (`UnimodalFormula At`) and propositional embedding (`propToModal`).
- `modalPTS.tex` (`\label{modalRelation}`, Definition 11,
  lines 448–469; Figures 1–3, lines 472–615): `IsModalRelation`, `IsGammaModalRelation`,
  `IsModalRelation.isConsistent_iff_of_rel`, `IsModalRelation.exists_ssubset_isMaxConsistent_rel`,
  `inconsistentOnlyModalRel`, `totalConsistentModalRel`.
- `modalPTS.tex` (`\label{EXTValidity}`, Definition 12,
  lines 619–658; line 770): `ModalValidAt`, `ModalEntailsAt`, `ModalBESValid`, `ModalBESEntails`,
  `modalValidAt_propToModal_iff`, `modalBESValid_propToModal_iff`.
- `modalPTS.tex` (`\label{ModalMonotonicity}`, lines 665–742): `ModalValidAt.mono`,
  `ModalEntailsAt.mono`, `ModalValidAt.of_isInconsistent`, `IsMaxConsistent.not_modalValidAt_bot`,
  `IsMaxConsistent.modalValidAt_imp_iff`, `IsMaxConsistent.modalValidAt_neg_iff`,
  `IsMaxConsistent.modalValidAt_box_iff`, `IsMaxConsistent.modalValidAt_diamond_iff`,
  `IsModalRelation.rel_iff_of_isUniqueMaxSuperset`,
  `IsModalRelation.modalValidAt_iff_of_isUniqueMaxSuperset`.
- `modalPTS.tex` (`\label{lem:MaxConOr}`, Appendix Lemmas 16–17, lines 1239–1264):
  `IsMaxConsistent.modalValidAt_or_neg`,
  `IsModalRelation.exists_isMaxConsistent_superset_not_modalValidAt`, and
  `IsModalRelation.modalValidAt_all_iff_forall_isMaxConsistent`.

## Formalization Notes

In `Definition 11` (`\label{modalRelation}`, lines 448–466), `IsModalRelation` incorporates the
two repairs used implicitly by the paper's constructions: (1) downward closure `(d)` restricts
`ℬ` to consistent bases (`IsConsistent B`), matching clause `(3)` at lines 982 and 1189 so `(a)`
and `(d)` along `∅ ⊆ Set.univ` do not contradict `(b)`; (2) upward completion `(c)` requires a
maximally-consistent superset `𝒟 ⊇ ℬ` with `ℜ 𝒟 𝒞` (matching line 569 "completing `ℬ`" and
Figure 2), avoiding non-terminating chains on `At = ℕ`. See `README.md#formalization-notes`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2401_13597

variable {At : Type u}

/-! ### Modal Relations, $\gamma$-Modal Relations, and Non-Vacuity Witnesses -/

/-- Repaired relational admissibility predicate on classical bases: `ℜ` is a modal relation iff
inconsistent bases relate to at least one inconsistent base and only to inconsistent bases,
consistent bases relate only to consistent bases, every relation from a consistent base lifts to a
maximally-consistent superset, and accessibility from any consistent base is downward closed. -/
def IsModalRelation (ℜ : Base At → Base At → Prop) : Prop :=
  (∀ B : Base At, IsInconsistent B →
    (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧ (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C →
    ∃ D : Base At, B ⊆ D ∧ IsMaxConsistent D ∧ ℜ D C) ∧
  (∀ B C : Base At, IsConsistent B → ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C)
/-- Definitional expansion of `IsModalRelation`. -/
lemma isModalRelation_def (ℜ : Base At → Base At → Prop) :
    IsModalRelation ℜ =
      ((∀ B : Base At, IsInconsistent B →
          (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧
            (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C →
          ∃ D : Base At, B ⊆ D ∧ IsMaxConsistent D ∧ ℜ D C) ∧
        (∀ B C : Base At, IsConsistent B → ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C)) := rfl
/-- Characterization of `IsModalRelation ℜ` by its four defining conditions. -/
@[simp, grind =]
theorem isModalRelation_iff {ℜ : Base At → Base At → Prop} :
    IsModalRelation ℜ ↔
      (∀ B : Base At, IsInconsistent B →
        (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧
          (∀ D : Base At, ℜ B D → IsInconsistent D)) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C → IsConsistent C) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C →
        ∃ D : Base At, B ⊆ D ∧ IsMaxConsistent D ∧ ℜ D C) ∧
      (∀ B C : Base At, IsConsistent B → ℜ B C → ∀ D : Base At, D ⊆ B → ℜ D C) := Iff.rfl

/-- Inconsistent-base clause of `IsModalRelation`. -/
theorem IsModalRelation.inconsistent_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} (hB : IsInconsistent B) :
    (∃ C : Base At, ℜ B C ∧ IsInconsistent C) ∧ (∀ D : Base At, ℜ B D → IsInconsistent D) :=
  hℜ.1 B hB
/-- Every inconsistent base admits at least one `ℜ`-successor, which is itself inconsistent. -/
theorem IsModalRelation.exists_inconsistent_of_isInconsistent {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} (hB : IsInconsistent B) :
    ∃ C : Base At, ℜ B C ∧ IsInconsistent C := (hℜ.inconsistent_rel hB).1
/-- Any `ℜ`-successor of an inconsistent base is inconsistent. -/
theorem IsModalRelation.isInconsistent_of_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B D : Base At} (hB : IsInconsistent B) (hBD : ℜ B D) :
    IsInconsistent D := (hℜ.inconsistent_rel hB).2 D hBD
/-- Consistent-successor clause: any `ℜ`-successor of a consistent base is consistent. -/
theorem IsModalRelation.consistent_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hB : IsConsistent B) (hBC : ℜ B C) :
    IsConsistent C := hℜ.2.1 B C hB hBC
/-- Upward completion clause: any relation from a consistent `B` lifts to a maximal `D ⊇ B`. -/
theorem IsModalRelation.consistent_up {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hB : IsConsistent B) (hBC : ℜ B C) :
    ∃ D : Base At, B ⊆ D ∧ IsMaxConsistent D ∧ ℜ D C := hℜ.2.2.1 B C hB hBC
/-- Downward-closure clause: any relation from a consistent `B` descends to subsets `D ⊆ B`. -/
theorem IsModalRelation.consistent_down {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C D : Base At} (hB : IsConsistent B) (hBC : ℜ B C)
    (hDB : D ⊆ B) : ℜ D C := hℜ.2.2.2 B C hB hBC D hDB

/-- A modal relation never links consistent and inconsistent bases in either direction. -/
theorem IsModalRelation.isConsistent_iff_of_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hBC : ℜ B C) :
    IsConsistent B ↔ IsConsistent C := by
  refine ⟨fun hB ↦ hℜ.consistent_rel hB hBC, fun hC ↦ ?_⟩
  by_contra hnotB
  exact hC (hℜ.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hnotB) hBC)
/-- Whenever `ℜ B C` holds for a modal relation `ℜ`, `IsInconsistent B ↔ IsInconsistent C`. -/
theorem IsModalRelation.isInconsistent_iff_of_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hBC : ℜ B C) :
    IsInconsistent B ↔ IsInconsistent C := by
  rw [← not_isConsistent_iff_isInconsistent, ← not_isConsistent_iff_isInconsistent,
    hℜ.isConsistent_iff_of_rel hBC]

/-- Strict maximal-extension consequence: if `B` is consistent, `ℜ B C`, and `B` is not
maximally-consistent, then some strict superset `D ⊃ B` is maximally-consistent with `ℜ D C`. -/
theorem IsModalRelation.exists_ssubset_isMaxConsistent_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hB : IsConsistent B) (hBC : ℜ B C)
    (hnotMax : ¬ IsMaxConsistent B) :
    ∃ D : Base At, B ⊂ D ∧ IsConsistent D ∧ IsMaxConsistent D ∧ ℜ D C := by
  obtain ⟨D, hBD, hDmax, hDC⟩ := hℜ.consistent_up hB hBC
  exact ⟨D, Set.ssubset_iff_subset_ne.mpr ⟨hBD, fun h ↦ hnotMax (h ▸ hDmax)⟩,
    hDmax.isConsistent, hDmax, hDC⟩
/-- One-step strict-extension dichotomy recovered from `IsModalRelation.consistent_up`. -/
theorem IsModalRelation.isMaxConsistent_or_exists_ssubset_rel {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hB : IsConsistent B) (hBC : ℜ B C) :
    IsMaxConsistent B ∨ ∃ D : Base At, B ⊂ D ∧ ℜ D C := by
  by_cases hmax : IsMaxConsistent B
  · exact Or.inl hmax
  · obtain ⟨D, hBD, _, _, hDC⟩ := hℜ.exists_ssubset_isMaxConsistent_rel hB hBC hmax
    exact Or.inr ⟨D, hBD, hDC⟩

/-- `ℜ` is a `γ`-modal relation iff `ℜ` is a modal relation satisfying `IsGammaFrame γ ℜ`. -/
def IsGammaModalRelation (γ : Set TableAxiom) (ℜ : Base At → Base At → Prop) : Prop :=
  IsModalRelation ℜ ∧ IsGammaFrame γ ℜ
/-- Definitional expansion of `IsGammaModalRelation`. -/
lemma isGammaModalRelation_def (γ : Set TableAxiom) (ℜ : Base At → Base At → Prop) :
    IsGammaModalRelation γ ℜ = (IsModalRelation ℜ ∧ IsGammaFrame γ ℜ) := rfl
/-- Characterization of `IsGammaModalRelation γ ℜ`. -/
@[simp, grind =]
theorem isGammaModalRelation_iff {γ : Set TableAxiom} {ℜ : Base At → Base At → Prop} :
    IsGammaModalRelation γ ℜ ↔ IsModalRelation ℜ ∧ IsGammaFrame γ ℜ := Iff.rfl
/-- Extracts `IsModalRelation ℜ` from `IsGammaModalRelation γ ℜ`. -/
theorem IsGammaModalRelation.isModalRelation {γ : Set TableAxiom}
    {ℜ : Base At → Base At → Prop} (h : IsGammaModalRelation γ ℜ) : IsModalRelation ℜ := h.1
/-- Extracts `IsGammaFrame γ ℜ` from `IsGammaModalRelation γ ℜ`. -/
theorem IsGammaModalRelation.isGammaFrame {γ : Set TableAxiom}
    {ℜ : Base At → Base At → Prop} (h : IsGammaModalRelation γ ℜ) : IsGammaFrame γ ℜ := h.2
/-- `IsGammaModalRelation γ ℜ` is antitone in the modal axiom set `γ`. -/
theorem IsGammaModalRelation.anti {γ₁ γ₂ : Set TableAxiom} (hsub : γ₁ ⊆ γ₂)
    {ℜ : Base At → Base At → Prop} (h : IsGammaModalRelation γ₂ ℜ) :
    IsGammaModalRelation γ₁ ℜ := ⟨h.1, h.2.anti hsub⟩
/-- Over `∅`, `IsGammaModalRelation ∅ ℜ` reduces to `IsModalRelation ℜ`. -/
theorem isGammaModalRelation_empty_iff {ℜ : Base At → Base At → Prop} :
    IsGammaModalRelation ∅ ℜ ↔ IsModalRelation ℜ := by simp
/-- For `systemK`, `IsGammaModalRelation systemK ℜ` reduces to `IsModalRelation ℜ`. -/
theorem isGammaModalRelation_systemK_iff {ℜ : Base At → Base At → Prop} :
    IsGammaModalRelation systemK ℜ ↔ IsModalRelation ℜ := by simp

/-- Minimal modal relation relating two bases iff both are inconsistent. -/
def inconsistentOnlyModalRel (B C : Base At) : Prop := IsInconsistent B ∧ IsInconsistent C
/-- Unapplied definitional expansion of `inconsistentOnlyModalRel`. -/
theorem inconsistentOnlyModalRel_def :
    inconsistentOnlyModalRel (At := At) = fun B C ↦ IsInconsistent B ∧ IsInconsistent C := rfl
/-- Pointwise characterization of `inconsistentOnlyModalRel B C`. -/
@[simp, grind =]
theorem inconsistentOnlyModalRel_apply (B C : Base At) :
    inconsistentOnlyModalRel B C ↔ IsInconsistent B ∧ IsInconsistent C := Iff.rfl
/-- `inconsistentOnlyModalRel` is a modal relation over every atom type `At`. -/
theorem isModalRelation_inconsistentOnlyModalRel :
    IsModalRelation (inconsistentOnlyModalRel (At := At)) :=
  ⟨fun _ hB ↦ ⟨⟨Set.univ, ⟨hB, isInconsistent_univ⟩, isInconsistent_univ⟩, fun _ hBD ↦ hBD.2⟩,
    fun _ _ hB hBC ↦ False.elim (hB hBC.1), fun _ _ hB hBC ↦ False.elim (hB hBC.1),
    fun _ _ hB hBC _ _ ↦ False.elim (hB hBC.1)⟩
/-- `inconsistentOnlyModalRel` is a `systemK`-modal relation. -/
theorem isGammaModalRelation_systemK_inconsistentOnly :
    IsGammaModalRelation systemK (inconsistentOnlyModalRel (At := At)) :=
  ⟨isModalRelation_inconsistentOnlyModalRel, isGammaFrame_systemK _⟩
/-- `inconsistentOnlyModalRel` is transitive, hence a `systemK4`-modal relation. -/
theorem isGammaModalRelation_systemK4_inconsistentOnly :
    IsGammaModalRelation systemK4 (inconsistentOnlyModalRel (At := At)) :=
  ⟨isModalRelation_inconsistentOnlyModalRel,
    isGammaFrame_systemK4.mpr fun _ _ _ hxy hyz ↦ ⟨hxy.1, hyz.2⟩⟩
/-- `inconsistentOnlyModalRel` is Euclidean, hence a `systemK5`-modal relation. -/
theorem isGammaModalRelation_systemK5_inconsistentOnly :
    IsGammaModalRelation systemK5 (inconsistentOnlyModalRel (At := At)) :=
  ⟨isModalRelation_inconsistentOnlyModalRel,
    isGammaFrame_systemK5.mpr fun _ _ _ hxy hxz ↦ ⟨hxy.2, hxz.2⟩⟩
/-- Over `[Nonempty At]`, `inconsistentOnlyModalRel` is not reflexive (`∅` is consistent). -/
theorem not_isGammaModalRelation_systemKT_inconsistentOnly [Nonempty At] :
    ¬ IsGammaModalRelation systemKT (inconsistentOnlyModalRel (At := At)) :=
  fun h ↦ isConsistent_empty ((isGammaFrame_systemKT.mp h.isGammaFrame (∅ : Base At)).1)

/-- Canonical equivalence modal relation partitioning bases into consistent and inconsistent. -/
def totalConsistentModalRel (B C : Base At) : Prop :=
  (IsConsistent B ∧ IsConsistent C) ∨ (IsInconsistent B ∧ IsInconsistent C)
/-- Unapplied definitional expansion of `totalConsistentModalRel`. -/
theorem totalConsistentModalRel_def :
    totalConsistentModalRel (At := At) =
      fun B C ↦ (IsConsistent B ∧ IsConsistent C) ∨ (IsInconsistent B ∧ IsInconsistent C) := rfl
/-- Pointwise characterization of `totalConsistentModalRel B C`. -/
@[simp, grind =]
theorem totalConsistentModalRel_apply (B C : Base At) :
    totalConsistentModalRel B C ↔
      (IsConsistent B ∧ IsConsistent C) ∨ (IsInconsistent B ∧ IsInconsistent C) := Iff.rfl

/-- `totalConsistentModalRel` is a modal relation over every atom type `At`. -/
theorem isModalRelation_totalConsistentModalRel :
    IsModalRelation (totalConsistentModalRel (At := At)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    refine ⟨⟨Set.univ, Or.inr ⟨hB, isInconsistent_univ⟩, isInconsistent_univ⟩, fun _ hBD ↦ ?_⟩
    exact hBD.elim (fun h ↦ False.elim (h.1 hB)) And.right
  · exact fun _ _ hB hBC ↦ hBC.elim And.right (fun h ↦ False.elim (hB h.1))
  · intro B C hB hBC
    have hC : IsConsistent C := hBC.elim And.right (fun h ↦ False.elim (hB h.1))
    obtain ⟨D, hBD, hDmax⟩ := hB.exists_isMaxConsistent_superset
    exact ⟨D, hBD, hDmax, Or.inl ⟨hDmax.isConsistent, hC⟩⟩
  · exact fun _ _ hB hBC _ hDB ↦
      hBC.elim (fun h ↦ Or.inl ⟨hB.mono hDB, h.2⟩) (fun h ↦ False.elim (hB h.1))

/-- `totalConsistentModalRel` is an equivalence relation, hence a `γ`-frame for every `γ`. -/
theorem isGammaFrame_totalConsistentModalRel (γ : Set TableAxiom) :
    IsGammaFrame γ (totalConsistentModalRel (At := At)) := by
  intro ax _
  cases ax with
  | axK => trivial
  | axT =>
    intro B
    exact (Classical.em (IsConsistent B)).imp (fun h ↦ ⟨h, h⟩)
      (fun h ↦ ⟨not_isConsistent_iff_isInconsistent.mp h,
        not_isConsistent_iff_isInconsistent.mp h⟩)
  | axFour =>
    rintro x y z (⟨hx, hy⟩ | ⟨hx, hy⟩) (⟨hy', hz⟩ | ⟨hy', hz⟩)
    · exact Or.inl ⟨hx, hz⟩
    · exact False.elim (hy hy')
    · exact False.elim (hy' hy)
    · exact Or.inr ⟨hx, hz⟩
  | axFive =>
    rintro x y z (⟨hx, hy⟩ | ⟨hx, hy⟩) (⟨hx', hz⟩ | ⟨hx', hz⟩)
    · exact Or.inl ⟨hy, hz⟩
    · exact False.elim (hx hx')
    · exact False.elim (hx' hx)
    · exact Or.inr ⟨hy, hz⟩

/-- `totalConsistentModalRel` is a `γ`-modal relation for every set of table axioms `γ`. -/
theorem isGammaModalRelation_totalConsistentModalRel (γ : Set TableAxiom) :
    IsGammaModalRelation γ (totalConsistentModalRel (At := At)) :=
  ⟨isModalRelation_totalConsistentModalRel, isGammaFrame_totalConsistentModalRel γ⟩
/-- `totalConsistentModalRel` is an `S5`-modal relation (`S4`, `KT`, `K4`, `K5`, and `K`). -/
theorem isGammaModalRelation_systemS5_totalConsistentModalRel :
    IsGammaModalRelation systemS5 (totalConsistentModalRel (At := At)) :=
  isGammaModalRelation_totalConsistentModalRel systemS5
/-- `totalConsistentModalRel` is an `S4`-modal relation (reflexive and transitive). -/
theorem isGammaModalRelation_systemS4_totalConsistentModalRel :
    IsGammaModalRelation systemS4 (totalConsistentModalRel (At := At)) :=
  isGammaModalRelation_totalConsistentModalRel systemS4
/-- Over `[Nonempty At]`, `inconsistentOnlyModalRel` and `totalConsistentModalRel` differ. -/
theorem ne_inconsistentOnlyModalRel_totalConsistentModalRel [Nonempty At] :
    inconsistentOnlyModalRel (At := At) ≠ totalConsistentModalRel (At := At) := by
  intro heq
  have hrel : totalConsistentModalRel (∅ : Base At) ∅ :=
    Or.inl ⟨isConsistent_empty, isConsistent_empty⟩
  rw [← heq] at hrel
  exact isConsistent_empty hrel.1

/-! ### Modal Base-Extension Validity, Consequence, and Propositional Conservativity -/

/-- Modal base-extension satisfaction $\Vdash^\gamma_{\mathscr{B},\mathfrak{R}} \varphi$ of a
formula `φ : UnimodalFormula At` at a base `B : Base At` given `ℜ : Base At → Base At → Prop`. -/
def ModalValidAt (ℜ : Base At → Base At → Prop) : Base At → UnimodalFormula At → Prop
  | B, .var p => p ∈ baseClosure B
  | B, .bot => ∀ p : At, p ∈ baseClosure B
  | B, .imp φ ψ => ∀ C : Base At, B ⊆ C → ModalValidAt ℜ C φ → ModalValidAt ℜ C ψ
  | B, .box φ => ∀ C D : Base At, B ⊆ C → ℜ C D → ModalValidAt ℜ D φ
/-- Definitional case-split equation for `ModalValidAt`. -/
lemma modalValidAt_def (ℜ : Base At → Base At → Prop) (B : Base At) (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ = match φ with
      | .var p => p ∈ baseClosure B
      | .bot => ∀ p : At, p ∈ baseClosure B
      | .imp ψ χ => ∀ C : Base At, B ⊆ C → ModalValidAt ℜ C ψ → ModalValidAt ℜ C χ
      | .box ψ => ∀ C D : Base At, B ⊆ C → ℜ C D → ModalValidAt ℜ D ψ := by
  cases φ <;> rfl
/-- Modal satisfaction clause for atomic variables (`p ∈ baseClosure B`). -/
@[simp, grind =]
theorem modalValidAt_var {ℜ : Base At → Base At → Prop} {B : Base At} {p : At} :
    ModalValidAt ℜ B (.var p) ↔ p ∈ baseClosure B := Iff.rfl
/-- Modal satisfaction clause for $\bot$: `ModalValidAt ℜ B .bot ↔ ∀ p, p ∈ baseClosure B`. -/
@[simp, grind =]
theorem modalValidAt_bot {ℜ : Base At → Base At → Prop} {B : Base At} :
    ModalValidAt ℜ B .bot ↔ ∀ p : At, p ∈ baseClosure B := Iff.rfl
/-- Satisfaction of $\bot$ at `B` under any relation `ℜ` coincides with `IsInconsistent B`. -/
theorem modalValidAt_bot_iff_isInconsistent {ℜ : Base At → Base At → Prop} {B : Base At} :
    ModalValidAt ℜ B .bot ↔ IsInconsistent B := Iff.rfl
/-- Modal satisfaction clause for $\varphi \to \psi$ via superset bases `C ⊇ B`. -/
@[simp, grind =]
theorem modalValidAt_imp {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ ψ : UnimodalFormula At} :
    ModalValidAt ℜ B (φ.imp ψ) ↔
      ∀ C : Base At, B ⊆ C → ModalValidAt ℜ C φ → ModalValidAt ℜ C ψ := Iff.rfl
/-- Modal satisfaction clause for $\Box \varphi$ across supersets `C ⊇ B` and successors `D`. -/
@[simp, grind =]
theorem modalValidAt_box {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : UnimodalFormula At} :
    ModalValidAt ℜ B φ.box ↔ ∀ C D : Base At, B ⊆ C → ℜ C D → ModalValidAt ℜ D φ := Iff.rfl
/-- Modal satisfaction clause for defined negation $\neg \varphi = \varphi \to \bot$. -/
@[simp, grind =]
theorem modalValidAt_neg {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : UnimodalFormula At} :
    ModalValidAt ℜ B φ.neg ↔
      ∀ C : Base At, B ⊆ C → ModalValidAt ℜ C φ → ModalValidAt ℜ C .bot := by
  rw [UnimodalFormula.neg_def, modalValidAt_imp]
/-- Characterization of `ModalValidAt ℜ B φ.neg` in terms of `IsInconsistent C`. -/
theorem modalValidAt_neg_iff_isInconsistent {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : UnimodalFormula At} :
    ModalValidAt ℜ B φ.neg ↔ ∀ C : Base At, B ⊆ C → ModalValidAt ℜ C φ → IsInconsistent C := by
  rw [modalValidAt_neg]; rfl
/-- Defined verum $\top = \neg \bot$ holds at every base under every relation `ℜ`. -/
@[simp]
theorem modalValidAt_top (ℜ : Base At → Base At → Prop) (B : Base At) :
    ModalValidAt ℜ B .top := by
  rw [UnimodalFormula.top_def, modalValidAt_neg]; exact fun _ _ hbot ↦ hbot

/-- Hypothetical modal consequence $\Gamma \Vdash^\gamma_{\mathscr{B},\mathfrak{R}} \varphi$. -/
def ModalEntailsAt (ℜ : Base At → Base At → Prop) (B : Base At)
    (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) : Prop :=
  ∀ C : Base At, B ⊆ C → (∀ ψ ∈ Γ, ModalValidAt ℜ C ψ) → ModalValidAt ℜ C φ
/-- Definitional expansion of `ModalEntailsAt`. -/
lemma modalEntailsAt_def (ℜ : Base At → Base At → Prop) (B : Base At)
    (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) :
    ModalEntailsAt ℜ B Γ φ =
      (∀ C : Base At, B ⊆ C → (∀ ψ ∈ Γ, ModalValidAt ℜ C ψ) → ModalValidAt ℜ C φ) := rfl
/-- Unfolding equivalence for `ModalEntailsAt`. -/
@[grind =]
theorem modalEntailsAt_iff {ℜ : Base At → Base At → Prop} {B : Base At}
    {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} :
    ModalEntailsAt ℜ B Γ φ ↔
      ∀ C : Base At, B ⊆ C → (∀ ψ ∈ Γ, ModalValidAt ℜ C ψ) → ModalValidAt ℜ C φ := Iff.rfl
/-- Equivalence between `ModalValidAt ℜ B (φ.imp ψ)` and `ModalEntailsAt ℜ B {φ} ψ`. -/
theorem modalValidAt_imp_iff_entailsAt {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ ψ : UnimodalFormula At} :
    ModalValidAt ℜ B (φ.imp ψ) ↔ ModalEntailsAt ℜ B {φ} ψ := by simp [ModalEntailsAt]
/-- Singleton consequence `ModalEntailsAt ℜ B {φ} ψ` reduces to `ModalValidAt ℜ B (φ.imp ψ)`. -/
@[simp, grind =]
theorem modalEntailsAt_singleton_iff {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ ψ : UnimodalFormula At} :
    ModalEntailsAt ℜ B {φ} ψ ↔ ModalValidAt ℜ B (φ.imp ψ) := modalValidAt_imp_iff_entailsAt.symm

/-- Global modal base-extension validity $\Vdash^\gamma \varphi$ across `B` and `γ`-modal `ℜ`. -/
def ModalBESValid (γ : Set TableAxiom) (φ : UnimodalFormula At) : Prop :=
  ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
    IsGammaModalRelation γ ℜ → ModalValidAt ℜ B φ
/-- Definitional expansion of `ModalBESValid`. -/
lemma modalBESValid_def (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    ModalBESValid γ φ =
      (∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsGammaModalRelation γ ℜ → ModalValidAt ℜ B φ) := rfl
/-- Characterization of global `γ`-validity `ModalBESValid γ φ`. -/
@[simp, grind =]
theorem modalBESValid_iff {γ : Set TableAxiom} {φ : UnimodalFormula At} :
    ModalBESValid γ φ ↔
      ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsGammaModalRelation γ ℜ → ModalValidAt ℜ B φ := Iff.rfl
/-- Global modal base-extension validity is monotone in the modal axiom set `γ`. -/
theorem ModalBESValid.mono {γ₁ γ₂ : Set TableAxiom} (hsub : γ₁ ⊆ γ₂)
    {φ : UnimodalFormula At} (h : ModalBESValid γ₁ φ) : ModalBESValid γ₂ φ :=
  fun B ℜ hℜ ↦ h B ℜ (hℜ.anti hsub)

/-- Global modal base-extension consequence $\Gamma \Vdash^\gamma \varphi$. -/
def ModalBESEntails (γ : Set TableAxiom) (Γ : Set (UnimodalFormula At))
    (φ : UnimodalFormula At) : Prop :=
  ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
    IsGammaModalRelation γ ℜ → ModalEntailsAt ℜ B Γ φ
/-- Definitional expansion of `ModalBESEntails`. -/
lemma modalBESEntails_def (γ : Set TableAxiom) (Γ : Set (UnimodalFormula At))
    (φ : UnimodalFormula At) :
    ModalBESEntails γ Γ φ =
      (∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsGammaModalRelation γ ℜ → ModalEntailsAt ℜ B Γ φ) := rfl
/-- Characterization of global `γ`-consequence `ModalBESEntails γ Γ φ`. -/
@[grind =]
theorem modalBESEntails_iff {γ : Set TableAxiom}
    {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} :
    ModalBESEntails γ Γ φ ↔
      ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsGammaModalRelation γ ℜ → ModalEntailsAt ℜ B Γ φ := Iff.rfl
/-- Global `γ`-consequence is monotone in the modal axiom set `γ`. -/
theorem ModalBESEntails.mono {γ₁ γ₂ : Set TableAxiom} (hsub : γ₁ ⊆ γ₂)
    {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At}
    (h : ModalBESEntails γ₁ Γ φ) : ModalBESEntails γ₂ Γ φ :=
  fun B ℜ hℜ ↦ h B ℜ (hℜ.anti hsub)
/-- Global `γ`-consequence is monotone under weakening of the hypothesis set `Γ₁ ⊆ Γ₂`. -/
theorem ModalBESEntails.mono_set {γ : Set TableAxiom}
    {Γ₁ Γ₂ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} (hsub : Γ₁ ⊆ Γ₂)
    (h : ModalBESEntails γ Γ₁ φ) : ModalBESEntails γ Γ₂ φ :=
  fun B ℜ hℜ C hBC hΓ₂ ↦ h B ℜ hℜ C hBC (fun ψ hψ ↦ hΓ₂ ψ (hsub hψ))
/-- Singleton global consequence `ModalBESEntails γ {φ} ψ` equals `ModalBESValid γ (φ.imp ψ)`. -/
theorem modalBESEntails_singleton_iff_modalBESValid_imp {γ : Set TableAxiom}
    {φ ψ : UnimodalFormula At} :
    ModalBESEntails γ {φ} ψ ↔ ModalBESValid γ (φ.imp ψ) := by
  simp only [modalBESEntails_iff, modalBESValid_iff, modalEntailsAt_singleton_iff]

/-- Base-level conservativity: `ModalValidAt ℜ B (propToModal φ) ↔ ClassicalValidAt B φ`. -/
@[simp, grind =]
theorem modalValidAt_propToModal_iff (ℜ : Base At → Base At → Prop) (B : Base At)
    (φ : PropForm At) : ModalValidAt ℜ B (propToModal φ) ↔ ClassicalValidAt B φ := by
  induction φ generalizing B with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ihψ ihχ =>
    simp only [propToModal_imp, modalValidAt_imp, classicalValidAt_imp, ihψ, ihχ]
/-- Base-level conservativity for hypothetical consequence along `propToModal`. -/
theorem modalEntailsAt_propToModal_iff (ℜ : Base At → Base At → Prop) (B : Base At)
    (Γ : Set (PropForm At)) (φ : PropForm At) :
    ModalEntailsAt ℜ B (propToModal '' Γ) (propToModal φ) ↔ ClassicalEntailsAt B Γ φ := by
  simp only [modalEntailsAt_iff, classicalEntailsAt_iff, Set.forall_mem_image,
    modalValidAt_propToModal_iff]
/-- Global conservativity: `ModalBESValid γ (propToModal φ) ↔ ClassicalValid φ`. -/
theorem modalBESValid_propToModal_iff {γ : Set TableAxiom} (φ : PropForm At) :
    ModalBESValid γ (propToModal φ) ↔ ClassicalValid φ :=
  ⟨fun h B ↦ (modalValidAt_propToModal_iff totalConsistentModalRel B φ).mp
      (h B totalConsistentModalRel (isGammaModalRelation_totalConsistentModalRel γ)),
    fun h B ℜ _ ↦ (modalValidAt_propToModal_iff ℜ B φ).mpr (h B)⟩
/-- Global conservativity for hypothetical consequence along `propToModal`. -/
theorem modalBESEntails_propToModal_iff {γ : Set TableAxiom}
    (Γ : Set (PropForm At)) (φ : PropForm At) :
    ModalBESEntails γ (propToModal '' Γ) (propToModal φ) ↔
      ∀ B : Base At, ClassicalEntailsAt B Γ φ :=
  ⟨fun h B ↦ (modalEntailsAt_propToModal_iff totalConsistentModalRel B Γ φ).mp
      (h B totalConsistentModalRel (isGammaModalRelation_totalConsistentModalRel γ)),
    fun h B ℜ _ ↦ (modalEntailsAt_propToModal_iff ℜ B Γ φ).mpr (h B)⟩

/-! ### Monotonicity, Ex Falso Quodlibet, and Connective Behavior at Maximal Bases -/

/-- Base-extension monotonicity for modal formula satisfaction (`B ⊆ C`). -/
theorem ModalValidAt.mono {ℜ : Base At → Base At → Prop} {B C : Base At}
    {φ : UnimodalFormula At} (h : ModalValidAt ℜ B φ) (hBC : B ⊆ C) :
    ModalValidAt ℜ C φ := by
  induction φ generalizing B C with
  | var _ => exact baseClosure_mono hBC h
  | bot => exact fun p ↦ baseClosure_mono hBC (h p)
  | imp _ _ _ _ => exact fun D hCD hψ ↦ h D (hBC.trans hCD) hψ
  | box _ _ => exact fun D E hCD hDE ↦ h D E (hBC.trans hCD) hDE
/-- Base-extension monotonicity for modal hypothetical consequence (`B ⊆ C`). -/
theorem ModalEntailsAt.mono {ℜ : Base At → Base At → Prop} {B C : Base At}
    {Γ : Set (UnimodalFormula At)} {φ : UnimodalFormula At}
    (h : ModalEntailsAt ℜ B Γ φ) (hBC : B ⊆ C) : ModalEntailsAt ℜ C Γ φ :=
  fun D hCD hΓ ↦ h D (hBC.trans hCD) hΓ
/-- Hypothesis-set weakening (`Γ₁ ⊆ Γ₂`) for `ModalEntailsAt`. -/
theorem ModalEntailsAt.mono_set {ℜ : Base At → Base At → Prop} {B : Base At}
    {Γ₁ Γ₂ : Set (UnimodalFormula At)} {φ : UnimodalFormula At} (hsub : Γ₁ ⊆ Γ₂)
    (h : ModalEntailsAt ℜ B Γ₁ φ) : ModalEntailsAt ℜ B Γ₂ φ :=
  fun C hBC hΓ₂ ↦ h C hBC (fun ψ hψ ↦ hΓ₂ ψ (hsub hψ))
/-- Modal consequence from `∅` coincides with formula satisfaction at `B`. -/
@[simp, grind =]
theorem modalEntailsAt_empty_iff {ℜ : Base At → Base At → Prop} {B : Base At}
    {φ : UnimodalFormula At} : ModalEntailsAt ℜ B ∅ φ ↔ ModalValidAt ℜ B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl (fun _ hmem ↦ False.elim hmem), fun h _ hBC _ ↦ h.mono hBC⟩
/-- Global modal consequence from `∅` coincides with `ModalBESValid γ φ`. -/
theorem modalBESEntails_empty_iff_modalBESValid {γ : Set TableAxiom} {φ : UnimodalFormula At} :
    ModalBESEntails γ ∅ φ ↔ ModalBESValid γ φ := by
  simp only [modalBESEntails_iff, modalBESValid_iff, modalEntailsAt_empty_iff]

/-- Ex falso quodlibet: under any modal relation `ℜ`, every modal formula holds at an inconsistent
base `B`. -/
theorem ModalValidAt.of_isInconsistent {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} (hB : IsInconsistent B)
    (φ : UnimodalFormula At) : ModalValidAt ℜ B φ := by
  induction φ generalizing B with
  | var p => exact hB p
  | bot => exact hB
  | imp _ _ _ ihχ => exact fun C hBC _ ↦ ihχ (IsInconsistent.mono hBC hB)
  | box _ ih =>
    exact fun C D hBC hCD ↦ ih (hℜ.isInconsistent_of_rel (IsInconsistent.mono hBC hB) hCD)
/-- Ex falso quodlibet for modal hypothetical consequence on an inconsistent base `B`. -/
theorem ModalEntailsAt.of_isInconsistent {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B : Base At} (hB : IsInconsistent B)
    (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) : ModalEntailsAt ℜ B Γ φ :=
  fun _ hBC _ ↦ ModalValidAt.of_isInconsistent hℜ (IsInconsistent.mono hBC hB) φ

/-- At any maximally-consistent base `B`, $\bot$ is not satisfied under any relation `ℜ`. -/
theorem IsMaxConsistent.not_modalValidAt_bot {B : Base At}
    (hB : IsMaxConsistent B) (ℜ : Base At → Base At → Prop) : ¬ ModalValidAt ℜ B .bot := hB.1
/-- Truth-functional material implication at a maximally-consistent base `B`:
`ModalValidAt ℜ B (φ.imp ψ) ↔ ¬ ModalValidAt ℜ B φ ∨ ModalValidAt ℜ B ψ`. -/
theorem IsMaxConsistent.modalValidAt_imp_iff {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ)
    (φ ψ : UnimodalFormula At) :
    ModalValidAt ℜ B (φ.imp ψ) ↔ (¬ ModalValidAt ℜ B φ ∨ ModalValidAt ℜ B ψ) := by
  constructor
  · intro himp
    exact (Classical.em (ModalValidAt ℜ B φ)).imp_left (fun hφ ↦ himp B Set.Subset.rfl hφ)
      |>.symm
  · intro h C hBC hCφ
    by_cases hC : IsConsistent C
    · rw [hB.eq_of_subset_of_isConsistent hBC hC] at hCφ ⊢
      exact h.elim (fun hnotφ ↦ False.elim (hnotφ hCφ)) id
    · exact ModalValidAt.of_isInconsistent hℜ (not_isConsistent_iff_isInconsistent.mp hC) ψ
/-- Implicational truth-functionality at a maximally-consistent base `B`:
`ModalValidAt ℜ B (φ.imp ψ) ↔ (ModalValidAt ℜ B φ → ModalValidAt ℜ B ψ)`. -/
theorem IsMaxConsistent.modalValidAt_imp_iff_imp {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ)
    (φ ψ : UnimodalFormula At) :
    ModalValidAt ℜ B (φ.imp ψ) ↔ (ModalValidAt ℜ B φ → ModalValidAt ℜ B ψ) := by
  rw [hB.modalValidAt_imp_iff hℜ]; tauto
/-- Truth-functional negation at a maximally-consistent base `B`:
`ModalValidAt ℜ B φ.neg ↔ ¬ ModalValidAt ℜ B φ`. -/
theorem IsMaxConsistent.modalValidAt_neg_iff {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ.neg ↔ ¬ ModalValidAt ℜ B φ := by
  rw [UnimodalFormula.neg_def, hB.modalValidAt_imp_iff hℜ,
    or_iff_left (hB.not_modalValidAt_bot ℜ)]
/-- Truth-functional disjunction at a maximally-consistent base `B` under a modal relation `ℜ`. -/
theorem IsMaxConsistent.modalValidAt_or_iff {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ)
    (φ ψ : UnimodalFormula At) :
    ModalValidAt ℜ B (φ.or ψ) ↔ (ModalValidAt ℜ B φ ∨ ModalValidAt ℜ B ψ) := by
  rw [UnimodalFormula.or_def, hB.modalValidAt_imp_iff hℜ, hB.modalValidAt_neg_iff hℜ,
    Classical.not_not]
/-- Truth-functional conjunction at a maximally-consistent base `B` under a modal relation `ℜ`. -/
theorem IsMaxConsistent.modalValidAt_and_iff {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ)
    (φ ψ : UnimodalFormula At) :
    ModalValidAt ℜ B (φ.and ψ) ↔ (ModalValidAt ℜ B φ ∧ ModalValidAt ℜ B ψ) := by
  rw [UnimodalFormula.and_def, hB.modalValidAt_neg_iff hℜ, hB.modalValidAt_imp_iff hℜ,
    hB.modalValidAt_neg_iff hℜ]; tauto

/-- Kripke-world necessity behavior at a maximally-consistent base `B`:
`ModalValidAt ℜ B φ.box ↔ ∀ C, ℜ B C → ModalValidAt ℜ C φ`. -/
theorem IsMaxConsistent.modalValidAt_box_iff {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ.box ↔ ∀ C : Base At, ℜ B C → ModalValidAt ℜ C φ := by
  refine ⟨fun h C hBC ↦ h B C Set.Subset.rfl hBC, fun h D E hBD hDE ↦ ?_⟩
  by_cases hD : IsConsistent D
  · rw [hB.eq_of_subset_of_isConsistent hBD hD] at hDE
    exact h E hDE
  · exact ModalValidAt.of_isInconsistent hℜ
      (hℜ.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hD) hDE) φ
/-- At maximal `B`, `φ.diamond` holds iff some `ℜ`-successor of `B` refutes `φ.neg`. -/
theorem IsMaxConsistent.modalValidAt_diamond_iff {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ.diamond ↔ ∃ C : Base At, ℜ B C ∧ ¬ ModalValidAt ℜ C φ.neg := by
  rw [UnimodalFormula.diamond_def, hB.modalValidAt_neg_iff hℜ, hB.modalValidAt_box_iff hℜ]
  push Not; rfl
/-- Any `ℜ`-successor `C` satisfying `φ` witnesses `ModalValidAt ℜ B φ.diamond` at maximal `B`. -/
theorem IsMaxConsistent.modalValidAt_diamond_of_rel {ℜ : Base At → Base At → Prop}
    {B C : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (hBC : ℜ B C)
    {φ : UnimodalFormula At} (hφ : ModalValidAt ℜ C φ) : ModalValidAt ℜ B φ.diamond := by
  rw [hB.modalValidAt_diamond_iff hℜ]
  exact ⟨C, hBC, fun hneg ↦ hℜ.consistent_rel hB.isConsistent hBC (hneg C Set.Subset.rfl hφ)⟩
/-- When every `ℜ`-successor of maximal `B` is maximal,
`ModalValidAt ℜ B φ.diamond ↔ ∃ C, ℜ B C ∧ ModalValidAt ℜ C φ`. -/
theorem IsMaxConsistent.modalValidAt_diamond_iff_of_forall_isMaxConsistent
    {ℜ : Base At → Base At → Prop} {B : Base At} (hB : IsMaxConsistent B)
    (hℜ : IsModalRelation ℜ) (hmax : ∀ C : Base At, ℜ B C → IsMaxConsistent C)
    (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ.diamond ↔ ∃ C : Base At, ℜ B C ∧ ModalValidAt ℜ C φ := by
  rw [hB.modalValidAt_diamond_iff hℜ]
  refine exists_congr fun C ↦ and_congr_right fun hBC ↦ ?_
  rw [(hmax C hBC).modalValidAt_neg_iff hℜ, Classical.not_not]
/-- Law of excluded middle at maximally-consistent bases (`ModalValidAt ℜ B φ ∨ ... φ.neg`). -/
theorem IsMaxConsistent.modalValidAt_or_neg {ℜ : Base At → Base At → Prop}
    {B : Base At} (hB : IsMaxConsistent B) (hℜ : IsModalRelation ℜ) (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ ∨ ModalValidAt ℜ B φ.neg := by
  rw [hB.modalValidAt_neg_iff hℜ]; exact Classical.em (ModalValidAt ℜ B φ)

/-! ### Unique Maximally-Consistent Supersets and Refutation-Preserving Maximal Extension -/

/-- If `C` is the unique maximally-consistent superset of `B` and `B ⊆ D ⊆ C`, then for every
modal relation `ℜ` and target base `G`, `ℜ D G ↔ ℜ C G`. -/
theorem IsModalRelation.rel_iff_of_isUniqueMaxSuperset {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C D : Base At} (hC : IsUniqueMaxSuperset C B)
    (hBD : B ⊆ D) (hDC : D ⊆ C) (G : Base At) : ℜ D G ↔ ℜ C G := by
  refine ⟨fun hDG ↦ ?_, fun hCG ↦ hℜ.consistent_down hC.1.isConsistent hCG hDC⟩
  obtain ⟨M, hDM, hMmax, hMG⟩ := hℜ.consistent_up (hC.1.isConsistent.mono hDC) hDG
  exact hC.2.2 M hMmax (hBD.trans hDM) ▸ hMG
/-- Special case of `IsModalRelation.rel_iff_of_isUniqueMaxSuperset` at `D = B`. -/
theorem IsModalRelation.rel_iff_of_isUniqueMaxSuperset_left {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hC : IsUniqueMaxSuperset C B) (G : Base At) :
    ℜ B G ↔ ℜ C G :=
  hℜ.rel_iff_of_isUniqueMaxSuperset hC Set.Subset.rfl hC.2.1 G

/-- Modal agreement below a unique maximally-consistent superset: if `C` is the unique
maximally-consistent superset of `B` and `ℜ` is a modal relation, then `B` and `C` satisfy the
exact same modal formulas. -/
theorem IsModalRelation.modalValidAt_iff_of_isUniqueMaxSuperset {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hC : IsUniqueMaxSuperset C B)
    (φ : UnimodalFormula At) : ModalValidAt ℜ B φ ↔ ModalValidAt ℜ C φ := by
  induction φ generalizing B with
  | var p => exact classicalValidAt_iff_of_isUniqueMaxSuperset hC (.var p)
  | bot => exact classicalValidAt_iff_of_isUniqueMaxSuperset hC .bot
  | imp ψ χ ihψ ihχ =>
    refine ⟨fun hB ↦ hB.mono hC.2.1, fun hCimp D hBD hDψ ↦ ?_⟩
    by_cases hD : IsConsistent D
    · have hDC : D ⊆ C := subset_of_isConsistent_of_isUniqueMaxSuperset hC hBD hD
      have hCD : IsUniqueMaxSuperset C D := hC.of_subset hBD hDC
      exact (ihχ hCD).mpr (hCimp C Set.Subset.rfl ((ihψ hCD).mp hDψ))
    · exact ModalValidAt.of_isInconsistent hℜ (not_isConsistent_iff_isInconsistent.mp hD) χ
  | box ψ _ =>
    refine ⟨fun hB ↦ hB.mono hC.2.1, fun hCbox D G hBD hDG ↦ ?_⟩
    by_cases hD : IsConsistent D
    · have hDC : D ⊆ C := subset_of_isConsistent_of_isUniqueMaxSuperset hC hBD hD
      exact hCbox C G Set.Subset.rfl ((hℜ.rel_iff_of_isUniqueMaxSuperset hC hBD hDC G).mp hDG)
    · exact ModalValidAt.of_isInconsistent hℜ
        (hℜ.isInconsistent_of_rel (not_isConsistent_iff_isInconsistent.mp hD) hDG) ψ
/-- Hypothetical modal consequence agrees between `B` and its unique maximal superset `C`. -/
theorem IsModalRelation.modalEntailsAt_iff_of_isUniqueMaxSuperset {ℜ : Base At → Base At → Prop}
    (hℜ : IsModalRelation ℜ) {B C : Base At} (hC : IsUniqueMaxSuperset C B)
    (Γ : Set (UnimodalFormula At)) (φ : UnimodalFormula At) :
    ModalEntailsAt ℜ B Γ φ ↔ ModalEntailsAt ℜ C Γ φ := by
  refine ⟨fun hB ↦ hB.mono hC.2.1, fun hCent D hBD hDΓ ↦ ?_⟩
  by_cases hD : IsConsistent D
  · have hDC : D ⊆ C := subset_of_isConsistent_of_isUniqueMaxSuperset hC hBD hD
    have hCD : IsUniqueMaxSuperset C D := hC.of_subset hBD hDC
    exact (hℜ.modalValidAt_iff_of_isUniqueMaxSuperset hCD φ).mpr (hCent C Set.Subset.rfl
      fun ψ hψ ↦ (hℜ.modalValidAt_iff_of_isUniqueMaxSuperset hCD ψ).mp (hDΓ ψ hψ))
  · exact ModalValidAt.of_isInconsistent hℜ (not_isConsistent_iff_isInconsistent.mp hD) φ

/-- Refutation-preserving extension to a maximally-consistent superset: under any modal relation
`ℜ`, `¬ ModalValidAt ℜ B φ` lifts to some maximally-consistent `B_star ⊇ B`. -/
theorem IsModalRelation.exists_isMaxConsistent_superset_not_modalValidAt
    {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ) {B : Base At}
    {φ : UnimodalFormula At} (hφ : ¬ ModalValidAt ℜ B φ) :
    ∃ B_star : Base At, B ⊆ B_star ∧ IsMaxConsistent B_star ∧ ¬ ModalValidAt ℜ B_star φ := by
  induction φ generalizing B with
  | var p =>
    simp only [modalValidAt_var] at hφ ⊢
    exact exists_isMaxConsistent_superset_not_mem_baseClosure hφ
  | bot =>
    obtain ⟨B_star, hBB, hmax⟩ := IsConsistent.exists_isMaxConsistent_superset hφ
    exact ⟨B_star, hBB, hmax, hmax.not_modalValidAt_bot ℜ⟩
  | imp ψ χ _ ihχ =>
    rw [modalValidAt_imp] at hφ; push Not at hφ
    obtain ⟨C, hBC, hCψ, hCχ⟩ := hφ
    obtain ⟨B_star, hCB, hmax, hnotχ⟩ := ihχ hCχ
    refine ⟨B_star, hBC.trans hCB, hmax, ?_⟩
    rw [hmax.modalValidAt_imp_iff hℜ]; push Not
    exact ⟨hCψ.mono hCB, hnotχ⟩
  | box ψ _ =>
    rw [modalValidAt_box] at hφ; push Not at hφ
    obtain ⟨C, D, hBC, hCD, hnotDψ⟩ := hφ
    have hCcons : IsConsistent C := fun hCins ↦
      hnotDψ (ModalValidAt.of_isInconsistent hℜ (hℜ.isInconsistent_of_rel hCins hCD) ψ)
    obtain ⟨B_star, hCB, hmax, hBstarD⟩ := hℜ.consistent_up hCcons hCD
    exact ⟨B_star, hBC.trans hCB, hmax, fun hbox ↦ hnotDψ (hbox B_star D Set.Subset.rfl hBstarD)⟩

/-- Under any modal relation `ℜ`, `φ` holds at `B` iff it holds at all maximal `B_star ⊇ B`. -/
theorem IsModalRelation.modalValidAt_iff_forall_isMaxConsistent_superset
    {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ) (B : Base At)
    (φ : UnimodalFormula At) :
    ModalValidAt ℜ B φ ↔
      ∀ B_star : Base At, B ⊆ B_star → IsMaxConsistent B_star → ModalValidAt ℜ B_star φ := by
  refine ⟨fun h _ hBB _ ↦ h.mono hBB, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨B_star, hBB, hmax, hnot_star⟩ :=
    hℜ.exists_isMaxConsistent_superset_not_modalValidAt hnot
  exact hnot_star (h B_star hBB hmax)
/-- Under any modal relation `ℜ`, `φ` holds at all bases iff it holds at all maximal bases. -/
theorem IsModalRelation.modalValidAt_all_iff_forall_isMaxConsistent
    {ℜ : Base At → Base At → Prop} (hℜ : IsModalRelation ℜ) (φ : UnimodalFormula At) :
    (∀ B : Base At, ModalValidAt ℜ B φ) ↔
      (∀ B : Base At, IsMaxConsistent B → ModalValidAt ℜ B φ) := by
  refine ⟨fun h B _ ↦ h B, fun h B ↦ ?_⟩
  rw [hℜ.modalValidAt_iff_forall_isMaxConsistent_superset]
  exact fun B_star _ hmax ↦ h B_star hmax
/-- Global `γ`-validity of `φ` is equivalent to satisfaction of `φ` at all maximally-consistent
bases across all `γ`-modal relations `ℜ`. -/
theorem modalBESValid_iff_forall_isMaxConsistent {γ : Set TableAxiom} {φ : UnimodalFormula At} :
    ModalBESValid γ φ ↔
      ∀ (B : Base At) (ℜ : Base At → Base At → Prop),
        IsGammaModalRelation γ ℜ → IsMaxConsistent B → ModalValidAt ℜ B φ := by
  refine ⟨fun h B ℜ hℜ _ ↦ h B ℜ hℜ, fun h B ℜ hℜ ↦ ?_⟩
  exact (hℜ.isModalRelation.modalValidAt_all_iff_forall_isMaxConsistent φ).mpr
    (fun B_star hmax ↦ h B_star ℜ hℜ hmax) B

/-- Over `[Nonempty At]`, $\bot$ is not `γ`-valid for any set of table axioms `γ`. -/
theorem not_modalBESValid_bot [Nonempty At] (γ : Set TableAxiom) :
    ¬ ModalBESValid γ (.bot : UnimodalFormula At) :=
  fun hbot ↦ isConsistent_empty
    (hbot ∅ totalConsistentModalRel (isGammaModalRelation_totalConsistentModalRel γ))
/-- Over `[Nonempty At]`, $\Box p$ is not `γ`-valid for any atom `p` and any `γ`. -/
theorem not_modalBESValid_box_var [Nonempty At] (γ : Set TableAxiom) (p : At) :
    ¬ ModalBESValid γ (UnimodalFormula.var p).box := by
  intro hbox
  have h0 := hbox ∅ totalConsistentModalRel (isGammaModalRelation_totalConsistentModalRel γ)
  exact not_classicalValidAt_empty_var p
    (h0 ∅ ∅ Set.Subset.rfl (Or.inl ⟨isConsistent_empty, isConsistent_empty⟩))
/-- Necessitation of verum $\Box \top$ is `γ`-valid for every set of table axioms `γ`. -/
theorem modalBESValid_box_top (γ : Set TableAxiom) :
    ModalBESValid γ (UnimodalFormula.top : UnimodalFormula At).box :=
  fun _ ℜ _ _ D _ _ ↦ modalValidAt_top ℜ D

end Papers.arxiv_2401_13597
