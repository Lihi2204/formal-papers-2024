module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Augmented
public import Papers.arxiv_2404_15461.KripkeConsequence
public import Papers.arxiv_2404_15461.ElementarySets
public import Papers.arxiv_2404_15461.BeliefSemantics

/-!
# Modal Equivalence of Probabilistic Kripke and Additive Belief Models

This module formalizes the frame- and model-equivalence theory from Section 6 of Nino Guallart,
*Modal Semantics for Reasoning with Probability and Uncertainty* (`arXiv:2404.15461v1`), under
standard Lean axioms:

- **Classical Kripke and augmented neighbourhood models**: `rNecessary` ($\mathcal{N}^R_w$) and
  `IsPointwiseEquiv` connect relational Kripke frames to `NeighborhoodFrame.equivAugmentedSetRel`,
  yielding mutual modal equivalence (`ClassicalPointedModalEquivKN`,
  `kripke_augmented_class_modalEquiv`) between relational Kripke models and augmented
  neighbourhood models.
- **Probabilistic Kripke and additive belief neighbourhood frames**:
  `ProbKripkeFrame.toBeliefNbhdFrame` and `BeliefNbhdFrame.IsAdditive.toProbKripkeFrame` form the
  canonical bijection `ProbKripkeFrame.equivAdditiveBeliefNbhdFrame` on finite carriers, preserving
  elementary sets, certainty cores, and elementary-set interiors.
- **$\mathcal{L}_{PR}$-modal equivalence and logical consequence**:
  `ProbKripkeModel.toBeliefNbhdModel` and `BeliefNbhdModel.toProbKripkeModel` establish mutual
  pointed and class-level $\mathcal{L}_{PR}$-modal equivalence
  (`ProbModalFormula.PointedModalEquivKN`,
  `ProbModalFormula.probKripke_additiveBeliefNbhd_class_modalEquiv`), equate
  `ProbModalFormula.KripkeEntails` and `ProbModalFormula.KripkeLogEquiv` with
  `ProbModalFormula.AdditiveBeliefNbhdEntails` and `ProbModalFormula.AdditiveBeliefNbhdLogEquiv`,
  and equate direct strict belief `NbhdSatisfiesBelGt` with syntactic `belGt` on additive frames
  (`BeliefNbhdFrame.IsAdditive.nbhdSatisfiesBelGt_iff_belGt`).

## Main declarations

- `Papers.arxiv_2404_15461.rNecessary`, `IsPointwiseEquiv`, `ClassicalPointedModalEquivKN`,
  `exists_isAugmented_isPointwiseEquiv`, `isAugmented_exists_setRel_isPointwiseEquiv`,
  `kripke_augmented_class_modalEquiv`: classical relational/augmented equivalence.
- `Papers.arxiv_2404_15461.ProbKripkeFrame.toBeliefNbhdFrame`,
  `BeliefNbhdFrame.IsAdditive.toProbKripkeFrame`,
  `ProbKripkeFrame.equivAdditiveBeliefNbhdFrame`: frame bijection on finite carriers.
- `Papers.arxiv_2404_15461.ProbModalFormula.PointedModalEquivKN`,
  `ProbKripkeModel.toBeliefNbhdModel`, `BeliefNbhdModel.toProbKripkeModel`,
  `ProbModalFormula.probKripke_additiveBeliefNbhd_class_modalEquiv`,
  `ProbModalFormula.AdditiveBeliefNbhdEntails`, `ProbModalFormula.AdditiveBeliefNbhdLogEquiv`,
  `ProbModalFormula.kripkeEntails_iff_additiveBeliefNbhdEntails`,
  `ProbModalFormula.kripkeLogEquiv_iff_additiveBeliefNbhdLogEquiv`,
  `BeliefNbhdFrame.IsAdditive.nbhdSatisfiesBelGt_iff_belGt`: model equivalence and logical
  consequence coincidence.

## Source correspondence

- `main.tex`, Section 6 `\label{sect3}` (lines 530–635):
  - `\label{kmandanm}`, line 565, `\label{class-aug-k}` (lines 535–582): `rNecessary`,
    `IsPointwiseEquiv`, `isPointwiseEquiv_iff_eq_ofSetRel`, `ClassicalPointedModalEquivKN`,
    `exists_isAugmented_isPointwiseEquiv`, `isAugmented_exists_setRel_isPointwiseEquiv`,
    `kripke_augmented_class_modalEquiv`.
  - `\label{KtoMp}`, `\label{NtoPp}` (lines 586–620): `ProbKripkeFrame.toBeliefNbhdFrame`,
    `ProbKripkeFrame.isAdditive_toBeliefNbhdFrame`,
    `ProbKripkeFrame.elementarySets_toBeliefNbhdFrame`,
    `ProbKripkeFrame.core_nbhdGe_one_toBeliefNbhdFrame`,
    `ProbKripkeFrame.b_toBeliefNbhdFrame_eq_b_interior`,
    `BeliefNbhdFrame.IsAdditive.toProbKripkeFrame`,
    `BeliefNbhdFrame.IsAdditive.succ_rel_toProbKripkeFrame`,
    `ProbKripkeFrame.equivAdditiveBeliefNbhdFrame`.
  - `\label{Meq-kn}` (lines 622–635): `ProbModalFormula.PointedModalEquivKN`,
    `ProbKripkeModel.toBeliefNbhdModel`, `BeliefNbhdModel.toProbKripkeModel`,
    `ProbModalFormula.probKripke_additiveBeliefNbhd_class_modalEquiv`,
    `ProbModalFormula.AdditiveBeliefNbhdEntails`, `ProbModalFormula.AdditiveBeliefNbhdLogEquiv`,
    `ProbModalFormula.kripkeEntails_iff_additiveBeliefNbhdEntails`,
    `ProbModalFormula.kripkeLogEquiv_iff_additiveBeliefNbhdLogEquiv`,
    `BeliefNbhdFrame.IsAdditive.nbhdSatisfiesBelGt_iff_belGt`.

## Formalization Notes

- On `main.tex` line 541, `$R(w) \subseteq W$` in prose is a typographical slip for
  `$R(w) \subseteq X$`.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe u w w₁ w₂

/-! ### Classical Kripke Frames and Augmented Neighbourhood Frames -/

section ClassicalEquivalence

variable {W : Type w}

/-- The collection $\mathcal{N}^R_w = \{X \subseteq W \mid R(w) \subseteq X\}$ of subsets of `W`
that are `R`-necessary at world `w` in a Kripke frame `R : SetRel W W`. -/
def rNecessary (R : SetRel W W) (w : W) : Set (Set W) := {X : Set W | R.succ w ⊆ X}

/-- Definitional expansion of `rNecessary`. -/
lemma rNecessary_def (R : SetRel W W) (w : W) : rNecessary R w = {X : Set W | R.succ w ⊆ X} := rfl

@[simp, grind =] theorem mem_rNecessary_iff {R : SetRel W W} {w : W} {X : Set W} :
    X ∈ rNecessary R w ↔ R.succ w ⊆ X := Iff.rfl

/-- `rNecessary R w` coincides with `(NeighborhoodFrame.ofSetRel R).toLocal w`. -/
theorem rNecessary_eq_ofSetRel_toLocal (R : SetRel W W) (w : W) :
    rNecessary R w = (NeighborhoodFrame.ofSetRel R).toLocal w := by
  ext X
  rw [mem_rNecessary_iff, NeighborhoodFrame.mem_toLocal_iff, NeighborhoodFrame.mem_ofSetRel_box_iff]
  rfl

/-- A Kripke frame `R : SetRel W W` and a neighbourhood frame `F : NeighborhoodFrame W` are
*pointwise equivalent* if `X ∈ F.toLocal w ↔ X ∈ rNecessary R w` for all `w : W` and
`X : Set W`. -/
def IsPointwiseEquiv (R : SetRel W W) (F : NeighborhoodFrame W) : Prop :=
  ∀ (w : W) (X : Set W), X ∈ F.toLocal w ↔ X ∈ rNecessary R w

/-- Definitional expansion of `IsPointwiseEquiv`. -/
lemma isPointwiseEquiv_def (R : SetRel W W) (F : NeighborhoodFrame W) :
    IsPointwiseEquiv R F = ∀ (w : W) (X : Set W), X ∈ F.toLocal w ↔ X ∈ rNecessary R w := rfl

@[simp, grind =] theorem isPointwiseEquiv_iff {R : SetRel W W} {F : NeighborhoodFrame W} :
    IsPointwiseEquiv R F ↔ ∀ (w : W) (X : Set W), X ∈ F.toLocal w ↔ X ∈ rNecessary R w := Iff.rfl

/-- `R` and `F` are pointwise equivalent iff `F = NeighborhoodFrame.ofSetRel R`. -/
theorem isPointwiseEquiv_iff_eq_ofSetRel {R : SetRel W W} {F : NeighborhoodFrame W} :
    IsPointwiseEquiv R F ↔ F = NeighborhoodFrame.ofSetRel R := by
  rw [isPointwiseEquiv_iff, NeighborhoodFrame.ext_iff]
  simp only [funext_iff, Set.ext_iff, NeighborhoodFrame.mem_toLocal_iff,
    rNecessary_eq_ofSetRel_toLocal]
  exact ⟨fun h X w ↦ h w X, fun h w X ↦ h X w⟩

/-- Every Kripke frame `R` is pointwise equivalent to `NeighborhoodFrame.ofSetRel R`. -/
theorem isPointwiseEquiv_ofSetRel (R : SetRel W W) :
    IsPointwiseEquiv R (NeighborhoodFrame.ofSetRel R) :=
  isPointwiseEquiv_iff_eq_ofSetRel.mpr rfl

/-- Every augmented neighbourhood frame `F` is pointwise equivalent to `F.toSetRel`. -/
theorem isPointwiseEquiv_toSetRel {F : NeighborhoodFrame W} (hF : F.IsAugmented) :
    IsPointwiseEquiv F.toSetRel F :=
  isPointwiseEquiv_iff_eq_ofSetRel.mpr hF.ofSetRel_toSetRel.symm

/-- Pointed classical modal equivalence between a relational Kripke model `(R, V₁, w₁)` and a
Scott–Montague neighbourhood model `(F, V₂, w₂)` over `ModalFormula K`. -/
def ClassicalPointedModalEquivKN {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    (R : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (F : NeighborhoodFrame W₂) (V₂ : K → Set W₂) (w₂ : W₂) : Prop :=
  ∀ φ : ModalFormula K, φ.Satisfies R V₁ w₁ ↔ φ.NbhdSatisfies F V₂ w₂

/-- Definitional expansion of `ClassicalPointedModalEquivKN`. -/
lemma classicalPointedModalEquivKN_def {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    (R : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (F : NeighborhoodFrame W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    ClassicalPointedModalEquivKN R V₁ w₁ F V₂ w₂ =
      (∀ φ : ModalFormula K, φ.Satisfies R V₁ w₁ ↔ φ.NbhdSatisfies F V₂ w₂) := rfl

@[simp, grind =] theorem classicalPointedModalEquivKN_iff {K : Type u} {W₁ : Type w₁}
    {W₂ : Type w₂} {R : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁}
    {F : NeighborhoodFrame W₂} {V₂ : K → Set W₂} {w₂ : W₂} :
    ClassicalPointedModalEquivKN R V₁ w₁ F V₂ w₂ ↔
      ∀ φ : ModalFormula K, φ.Satisfies R V₁ w₁ ↔ φ.NbhdSatisfies F V₂ w₂ := Iff.rfl

/-- Pointwise-equivalent Kripke and neighbourhood frames yield modally equivalent models under
every shared valuation `V` at every world `w`. -/
theorem pointedModalEquivKN_of_isPointwiseEquiv {K : Type u}
    {R : SetRel W W} {F : NeighborhoodFrame W} (hRF : IsPointwiseEquiv R F)
    (V : K → Set W) (w : W) :
    ClassicalPointedModalEquivKN R V w F V w := by
  rw [isPointwiseEquiv_iff_eq_ofSetRel.mp hRF]
  intro φ
  rw [ModalFormula.satisfies_iff, ModalFormula.nbhdSatisfies_iff,
    ModalFormula.nbhdTruthSet_ofSetRel]

/-- Every relational Kripke frame `R : SetRel W W` admits an augmented neighbourhood frame on `W`
that is both pointwise equivalent and modally equivalent to `R` under every valuation. -/
theorem exists_isAugmented_isPointwiseEquiv (R : SetRel W W) :
    ∃ F : NeighborhoodFrame W, F.IsAugmented ∧ IsPointwiseEquiv R F ∧
      ∀ (K : Type u) (V : K → Set W) (w : W),
        ClassicalPointedModalEquivKN R V w F V w :=
  ⟨((NeighborhoodFrame.equivAugmentedSetRel W).symm R).1,
    ((NeighborhoodFrame.equivAugmentedSetRel W).symm R).2,
    isPointwiseEquiv_ofSetRel R,
    fun _ V w ↦ pointedModalEquivKN_of_isPointwiseEquiv (isPointwiseEquiv_ofSetRel R) V w⟩

/-- Every augmented neighbourhood frame `F : NeighborhoodFrame W` admits a relational Kripke frame
`R : SetRel W W` that is both pointwise equivalent and modally equivalent to `F` under every
valuation. -/
theorem isAugmented_exists_setRel_isPointwiseEquiv {F : NeighborhoodFrame W} (hF : F.IsAugmented) :
    ∃ R : SetRel W W, IsPointwiseEquiv R F ∧
      ∀ (K : Type u) (V : K → Set W) (w : W),
        ClassicalPointedModalEquivKN R V w F V w :=
  ⟨NeighborhoodFrame.equivAugmentedSetRel W ⟨F, hF⟩, isPointwiseEquiv_toSetRel hF,
    fun _ V w φ ↦ (hF.nbhdSatisfies_iff_satisfies V w φ).symm⟩

/-- Class-level mutual modal equivalence between relational Kripke models and augmented
Scott–Montague neighbourhood models over `ModalFormula K` on `W`. -/
theorem kripke_augmented_class_modalEquiv (K : Type u) (W : Type w) :
    (∀ (R : SetRel W W) (V : K → Set W),
      ∃ F : NeighborhoodFrame W, F.IsAugmented ∧
        ∀ w : W, ClassicalPointedModalEquivKN R V w F V w) ∧
    (∀ F : NeighborhoodFrame W, F.IsAugmented → ∀ V : K → Set W,
      ∃ R : SetRel W W, ∀ w : W, ClassicalPointedModalEquivKN R V w F V w) :=
  ⟨fun R V ↦ ⟨NeighborhoodFrame.ofSetRel R, NeighborhoodFrame.isAugmented_ofSetRel R,
      fun w ↦ pointedModalEquivKN_of_isPointwiseEquiv (isPointwiseEquiv_ofSetRel R) V w⟩,
    fun F hF V ↦ ⟨F.toSetRel, fun w φ ↦ (hF.nbhdSatisfies_iff_satisfies V w φ).symm⟩⟩

end ClassicalEquivalence

/-! ### Bijection Between Probabilistic Kripke Frames and Additive Belief Neighbourhood Frames -/

namespace ProbKripkeFrame

variable {W : Type w}

/-- At every world `w`, `F.prob w : Set W → ℝ` is a Dempster–Shafer belief function. -/
theorem isBeliefFunction_prob (F : ProbKripkeFrame W) (w : W) :
    MeasureTheory.IsBeliefFunction (F.prob w) :=
  F.isBeliefFunction_bel w

/-- Canonical belief neighbourhood frame induced by a probabilistic Kripke frame `F`. -/
noncomputable def toBeliefNbhdFrame (F : ProbKripkeFrame W) : BeliefNbhdFrame W :=
  ⟨F.prob, F.isBeliefFunction_prob⟩

lemma toBeliefNbhdFrame_def (F : ProbKripkeFrame W) :
    F.toBeliefNbhdFrame = ⟨F.prob, F.isBeliefFunction_prob⟩ := rfl
@[simp, grind =] theorem toBeliefNbhdFrame_b (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.toBeliefNbhdFrame.b w X = F.prob w X := rfl

/-- The belief neighbourhood frame induced by any probabilistic Kripke frame is additive. -/
theorem isAdditive_toBeliefNbhdFrame (F : ProbKripkeFrame W) : F.toBeliefNbhdFrame.IsAdditive :=
  BeliefNbhdFrame.isAdditive_iff.mpr F.isFinitelyAdditive_prob

/-- On a finite world carrier `W`, the elementary sets of `F.toBeliefNbhdFrame` at `w` are the
singletons `{x}` of accessible successors `x ∈ F.rel.succ w`. -/
theorem elementarySets_toBeliefNbhdFrame [Finite W] (F : ProbKripkeFrame W) (w : W) :
    F.toBeliefNbhdFrame.elementarySets w = (fun x : W ↦ ({x} : Set W)) '' (F.rel.succ w) := by
  rw [F.isAdditive_toBeliefNbhdFrame.elementarySets_eq_singletons w]
  congr 1; ext x
  rw [Set.mem_ofPred_eq, toBeliefNbhdFrame_b, F.prob_singleton, F.mem_succ_rel_iff]

/-- On a finite world carrier `W`, `(F.toBeliefNbhdFrame.nbhdGe 1).core w = F.rel.succ w`. -/
theorem core_nbhdGe_one_toBeliefNbhdFrame [Finite W] (F : ProbKripkeFrame W) (w : W) :
    (F.toBeliefNbhdFrame.nbhdGe 1).core w = F.rel.succ w := by
  rw [F.isAdditive_toBeliefNbhdFrame.core_nbhdGe_one_eq w]
  ext x; rw [Set.mem_ofPred_eq, toBeliefNbhdFrame_b, F.prob_singleton, F.mem_succ_rel_iff]

/-- On a finite world carrier `W`, `F.toBeliefNbhdFrame` assigns to every subset `X` the belief of
its elementary-set interior. -/
theorem b_toBeliefNbhdFrame_eq_b_interior [Finite W] (F : ProbKripkeFrame W) (w : W) (X : Set W) :
    F.toBeliefNbhdFrame.b w X = F.toBeliefNbhdFrame.b w (F.toBeliefNbhdFrame.interior w X) :=
  F.isAdditive_toBeliefNbhdFrame.b_eq_b_interior w X

end ProbKripkeFrame

namespace BeliefNbhdFrame

variable {W : Type w}

/-- Canonical probabilistic Kripke frame on a finite world carrier `W` induced by an additive
belief neighbourhood frame `F`, assigning transition weight `μ w w' = F.b w {w'}`. -/
noncomputable def IsAdditive.toProbKripkeFrame [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) : ProbKripkeFrame W :=
  ⟨fun w w' ↦ F.b w {w'}, fun w w' ↦ F.b_nonneg w {w'},
    fun w ↦ isAdditive_iff_tsum_singleton_eq_one.mp hF w⟩

lemma IsAdditive.toProbKripkeFrame_def [Finite W] {F : BeliefNbhdFrame W} (hF : F.IsAdditive) :
    hF.toProbKripkeFrame =
      ⟨fun w w' ↦ F.b w {w'}, fun w w' ↦ F.b_nonneg w {w'},
        fun w ↦ isAdditive_iff_tsum_singleton_eq_one.mp hF w⟩ := rfl
@[simp, grind =] theorem IsAdditive.toProbKripkeFrame_μ [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w w' : W) : hF.toProbKripkeFrame.μ w w' = F.b w {w'} := rfl

/-- On a finite world carrier `W`, `hF.toProbKripkeFrame.rel.succ w = (F.nbhdGe 1).core w`. -/
theorem IsAdditive.succ_rel_toProbKripkeFrame [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w : W) :
    hF.toProbKripkeFrame.rel.succ w = (F.nbhdGe 1).core w := by
  ext w'; rw [ProbKripkeFrame.mem_succ_rel_iff, hF.toProbKripkeFrame_μ, hF.core_nbhdGe_one_eq]; rfl

/-- On a finite world carrier `W`, `hF.toProbKripkeFrame.prob` recovers `F.b`. -/
@[simp, grind =] theorem IsAdditive.prob_toProbKripkeFrame [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w : W) (X : Set W) : hF.toProbKripkeFrame.prob w X = F.b w X := by
  rw [ProbKripkeFrame.prob_def, hF.b_eq_tsum_singleton w X]; rfl

/-- Converting `hF.toProbKripkeFrame` back to a belief neighbourhood frame recovers `F`. -/
@[simp, grind =] theorem IsAdditive.toBeliefNbhdFrame_toProbKripkeFrame [Finite W]
    {F : BeliefNbhdFrame W} (hF : F.IsAdditive) : hF.toProbKripkeFrame.toBeliefNbhdFrame = F := by
  ext w X; simp

end BeliefNbhdFrame

namespace ProbKripkeFrame

variable {W : Type w}

/-- Converting `F.toBeliefNbhdFrame` back to a probabilistic Kripke frame on finite `W` recovers
`F`. -/
@[simp, grind =] theorem toProbKripkeFrame_toBeliefNbhdFrame [Finite W] (F : ProbKripkeFrame W) :
    F.isAdditive_toBeliefNbhdFrame.toProbKripkeFrame = F := by ext w w'; simp

/-- Canonical bijection between probabilistic Kripke frames on a finite world carrier `W` and
additive belief neighbourhood frames on `W`. -/
noncomputable def equivAdditiveBeliefNbhdFrame (W : Type w) [Finite W] :
    ProbKripkeFrame W ≃ {F : BeliefNbhdFrame W // F.IsAdditive} where
  toFun F := ⟨F.toBeliefNbhdFrame, F.isAdditive_toBeliefNbhdFrame⟩
  invFun F := F.2.toProbKripkeFrame
  left_inv := toProbKripkeFrame_toBeliefNbhdFrame
  right_inv F := Subtype.ext F.2.toBeliefNbhdFrame_toProbKripkeFrame

@[simp, grind =] theorem equivAdditiveBeliefNbhdFrame_apply [Finite W] (F : ProbKripkeFrame W) :
    equivAdditiveBeliefNbhdFrame W F = ⟨F.toBeliefNbhdFrame, F.isAdditive_toBeliefNbhdFrame⟩ := rfl
@[simp, grind =] theorem equivAdditiveBeliefNbhdFrame_symm_apply [Finite W]
    (F : {F : BeliefNbhdFrame W // F.IsAdditive}) :
    (equivAdditiveBeliefNbhdFrame W).symm F = F.2.toProbKripkeFrame := rfl

end ProbKripkeFrame

/-! ### Model Conversions and $\mathcal{L}_{PR}$-Modal Equivalence -/

namespace ProbModalFormula

/-- Pointed $\mathcal{L}_{PR}$-modal equivalence between a probabilistic Kripke model `(M, w₁)` and
a belief neighbourhood model `(N, w₂)`. -/
def PointedModalEquivKN {At : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    (M : ProbKripkeModel At W₁) (w₁ : W₁) (N : BeliefNbhdModel At W₂) (w₂ : W₂) : Prop :=
  ∀ φ : ProbModalFormula At, φ.KripkeSatisfies M w₁ ↔ φ.NbhdSatisfies N w₂

/-- Definitional expansion of `ProbModalFormula.PointedModalEquivKN`. -/
lemma pointedModalEquivKN_def {At : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    (M : ProbKripkeModel At W₁) (w₁ : W₁) (N : BeliefNbhdModel At W₂) (w₂ : W₂) :
    PointedModalEquivKN M w₁ N w₂ =
      (∀ φ : ProbModalFormula At, φ.KripkeSatisfies M w₁ ↔ φ.NbhdSatisfies N w₂) := rfl

@[simp, grind =] theorem pointedModalEquivKN_iff {At : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    {M : ProbKripkeModel At W₁} {w₁ : W₁} {N : BeliefNbhdModel At W₂} {w₂ : W₂} :
    PointedModalEquivKN M w₁ N w₂ ↔
      ∀ φ : ProbModalFormula At, φ.KripkeSatisfies M w₁ ↔ φ.NbhdSatisfies N w₂ := Iff.rfl

end ProbModalFormula

section ModelConversions

variable {At : Type u} {W : Type w}

/-- Canonical additive belief neighbourhood model induced by a probabilistic Kripke model `M`. -/
noncomputable def ProbKripkeModel.toBeliefNbhdModel (M : ProbKripkeModel At W) :
    BeliefNbhdModel At W := ⟨M.frame.toBeliefNbhdFrame, M.val⟩

lemma ProbKripkeModel.toBeliefNbhdModel_def (M : ProbKripkeModel At W) :
    M.toBeliefNbhdModel = ⟨M.frame.toBeliefNbhdFrame, M.val⟩ := rfl
@[simp, grind =] theorem ProbKripkeModel.toBeliefNbhdModel_frame (M : ProbKripkeModel At W) :
    M.toBeliefNbhdModel.frame = M.frame.toBeliefNbhdFrame := rfl
@[simp, grind =] theorem ProbKripkeModel.toBeliefNbhdModel_val (M : ProbKripkeModel At W) :
    M.toBeliefNbhdModel.val = M.val := rfl

/-- The underlying frame of `M.toBeliefNbhdModel` is additive. -/
theorem ProbKripkeModel.isAdditive_toBeliefNbhdModel (M : ProbKripkeModel At W) :
    M.toBeliefNbhdModel.frame.IsAdditive := M.frame.isAdditive_toBeliefNbhdFrame

/-- Canonical probabilistic Kripke model on finite `W` induced by an additive belief neighbourhood
model `N`. -/
noncomputable def BeliefNbhdModel.toProbKripkeModel [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) : ProbKripkeModel At W :=
  ⟨hF.toProbKripkeFrame, N.val⟩

lemma BeliefNbhdModel.toProbKripkeModel_def [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) :
    N.toProbKripkeModel hF = ⟨hF.toProbKripkeFrame, N.val⟩ := rfl
@[simp, grind =] theorem BeliefNbhdModel.toProbKripkeModel_frame [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) :
    (N.toProbKripkeModel hF).frame = hF.toProbKripkeFrame := rfl
@[simp, grind =] theorem BeliefNbhdModel.toProbKripkeModel_val [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) :
    (N.toProbKripkeModel hF).val = N.val := rfl
@[simp, grind =] theorem ProbKripkeModel.toProbKripkeModel_toBeliefNbhdModel [Finite W]
    (M : ProbKripkeModel At W) :
    M.toBeliefNbhdModel.toProbKripkeModel M.isAdditive_toBeliefNbhdModel = M := by ext <;> simp
@[simp, grind =] theorem BeliefNbhdModel.toBeliefNbhdModel_toProbKripkeModel [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) :
    (N.toProbKripkeModel hF).toBeliefNbhdModel = N := by ext <;> simp

/-- Every $\mathcal{L}_{PR}$ formula has the same neighbourhood truth set in
`M.toBeliefNbhdModel` as its Kripke truth set in `M`. -/
@[simp, grind =] theorem ProbModalFormula.nbhdTruthSet_toBeliefNbhdModel
    (M : ProbKripkeModel At W) (φ : ProbModalFormula At) :
    φ.nbhdTruthSet M.toBeliefNbhdModel = φ.kripkeTruthSet M := by
  induction φ with
  | atom p => rfl
  | neg φ ih => simp [ih]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | probGe α φ ih =>
    ext w
    simp only [nbhdTruthSet_probGe, kripkeTruthSet_probGe, ProbKripkeModel.toBeliefNbhdModel_frame,
      ProbKripkeFrame.toBeliefNbhdFrame_b, ih, Set.mem_ofPred_eq]
    have hsum : M.frame.prob w (φ.kripkeTruthSet M)ᶜ + M.frame.prob w (φ.kripkeTruthSet M) = 1 := by
      rw [add_comm]; exact M.frame.prob_add_prob_compl w (φ.kripkeTruthSet M)
    exact and_iff_left hsum
  | belGe α φ ih => ext w; simp [ih]

@[simp, grind =] theorem ProbModalFormula.nbhdSatisfies_toBeliefNbhdModel
    {M : ProbKripkeModel At W} {w : W} {φ : ProbModalFormula At} :
    φ.NbhdSatisfies M.toBeliefNbhdModel w ↔ φ.KripkeSatisfies M w := by
  rw [nbhdSatisfies_iff, kripkeSatisfies_iff, nbhdTruthSet_toBeliefNbhdModel]

/-- Pointed $\mathcal{L}_{PR}$-modal equivalence between `M` and `M.toBeliefNbhdModel` at `w`. -/
theorem ProbKripkeModel.pointedModalEquivKN_toBeliefNbhdModel
    (M : ProbKripkeModel At W) (w : W) :
    ProbModalFormula.PointedModalEquivKN M w M.toBeliefNbhdModel w :=
  fun _ ↦ ProbModalFormula.nbhdSatisfies_toBeliefNbhdModel.symm

/-- On finite `W`, every $\mathcal{L}_{PR}$ formula has the same Kripke truth set in
`N.toProbKripkeModel hF` as its neighbourhood truth set in the additive model `N`. -/
@[simp, grind =] theorem ProbModalFormula.kripkeTruthSet_toProbKripkeModel [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) (φ : ProbModalFormula At) :
    φ.kripkeTruthSet (N.toProbKripkeModel hF) = φ.nbhdTruthSet N := by
  have hN : N = (N.toProbKripkeModel hF).toBeliefNbhdModel :=
    (N.toBeliefNbhdModel_toProbKripkeModel hF).symm
  conv_rhs => rw [hN]
  exact (ProbModalFormula.nbhdTruthSet_toBeliefNbhdModel (N.toProbKripkeModel hF) φ).symm

@[simp, grind =] theorem ProbModalFormula.kripkeSatisfies_toProbKripkeModel [Finite W]
    {N : BeliefNbhdModel At W} {hF : N.frame.IsAdditive} {w : W} {φ : ProbModalFormula At} :
    φ.KripkeSatisfies (N.toProbKripkeModel hF) w ↔ φ.NbhdSatisfies N w := by
  rw [kripkeSatisfies_iff, nbhdSatisfies_iff, kripkeTruthSet_toProbKripkeModel]

/-- On finite `W`, every additive belief neighbourhood model `N` is pointedly
$\mathcal{L}_{PR}$-modally equivalent at `w` to `N.toProbKripkeModel hF`. -/
theorem BeliefNbhdModel.pointedModalEquivKN_toProbKripkeModel [Finite W]
    (N : BeliefNbhdModel At W) (hF : N.frame.IsAdditive) (w : W) :
    ProbModalFormula.PointedModalEquivKN (N.toProbKripkeModel hF) w N w :=
  fun _ ↦ ProbModalFormula.kripkeSatisfies_toProbKripkeModel

end ModelConversions

namespace ProbModalFormula

/-- Class-level mutual $\mathcal{L}_{PR}$-modal equivalence between probabilistic Kripke models and
additive belief neighbourhood models on any finite world carrier `W`. -/
theorem probKripke_additiveBeliefNbhd_class_modalEquiv (At : Type u) (W : Type w) [Finite W] :
    (∀ M : ProbKripkeModel At W,
      ∃ N : BeliefNbhdModel At W, N.frame.IsAdditive ∧
        ∀ w : W, PointedModalEquivKN M w N w) ∧
    (∀ N : BeliefNbhdModel At W, N.frame.IsAdditive →
      ∃ M : ProbKripkeModel At W, ∀ w : W, PointedModalEquivKN M w N w) :=
  ⟨fun M ↦ ⟨M.toBeliefNbhdModel, M.isAdditive_toBeliefNbhdModel,
      M.pointedModalEquivKN_toBeliefNbhdModel⟩,
    fun N hF ↦ ⟨N.toProbKripkeModel hF, N.pointedModalEquivKN_toProbKripkeModel hF⟩⟩

/-- Logical consequence $\varphi \models_{N,\mathrm{add}} \psi$ over all finite nonempty additive
belief neighbourhood models in universe `v'`. -/
def AdditiveBeliefNbhdEntails.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) : Prop :=
  ∀ (W : Type v') [Finite W] [Nonempty W] (N : BeliefNbhdModel At W),
    N.frame.IsAdditive → ∀ w : W, φ.NbhdSatisfies N w → ψ.NbhdSatisfies N w

/-- Definitional expansion of `ProbModalFormula.AdditiveBeliefNbhdEntails`. -/
lemma additiveBeliefNbhdEntails_def.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) :
    AdditiveBeliefNbhdEntails.{u', v'} φ ψ =
      (∀ (W : Type v') [Finite W] [Nonempty W] (N : BeliefNbhdModel At W),
        N.frame.IsAdditive → ∀ w : W, φ.NbhdSatisfies N w → ψ.NbhdSatisfies N w) := rfl

@[simp, grind =] theorem additiveBeliefNbhdEntails_iff.{u', v'} {At : Type u'}
    {φ ψ : ProbModalFormula At} :
    AdditiveBeliefNbhdEntails.{u', v'} φ ψ ↔
      ∀ (W : Type v') [Finite W] [Nonempty W] (N : BeliefNbhdModel At W),
        N.frame.IsAdditive → ∀ w : W, φ.NbhdSatisfies N w → ψ.NbhdSatisfies N w := Iff.rfl

/-- Logical consequence over finite nonempty probabilistic Kripke models coincides with logical
consequence over finite nonempty additive belief neighbourhood models. -/
theorem kripkeEntails_iff_additiveBeliefNbhdEntails.{u', v'} {At : Type u'}
    {φ ψ : ProbModalFormula At} :
    KripkeEntails.{u', v'} φ ψ ↔ AdditiveBeliefNbhdEntails.{u', v'} φ ψ := by
  rw [kripkeEntails_iff, additiveBeliefNbhdEntails_iff]
  refine ⟨fun hK W _ _ N hF w hφ ↦ kripkeSatisfies_toProbKripkeModel.mp
      (hK W (N.toProbKripkeModel hF) w (kripkeSatisfies_toProbKripkeModel.mpr hφ)),
    fun hN W _ _ M w hφ ↦ nbhdSatisfies_toBeliefNbhdModel.mp
      (hN W M.toBeliefNbhdModel M.isAdditive_toBeliefNbhdModel w
        (nbhdSatisfies_toBeliefNbhdModel.mpr hφ))⟩

/-- Every logical consequence valid across all finite nonempty belief neighbourhood models also
holds across all finite nonempty probabilistic Kripke models. -/
theorem BeliefNbhdEntails.kripkeEntails.{u', v'} {At : Type u'} {φ ψ : ProbModalFormula At}
    (h : BeliefNbhdEntails.{u', v'} φ ψ) : KripkeEntails.{u', v'} φ ψ :=
  kripkeEntails_iff_additiveBeliefNbhdEntails.mpr fun W _ _ N _ w hφ ↦ h W N w hφ

/-- Logical equivalence $\varphi \equiv_{N,\mathrm{add}} \psi$ over all finite nonempty additive
belief neighbourhood models in universe `v'`. -/
def AdditiveBeliefNbhdLogEquiv.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) : Prop :=
  ∀ (W : Type v') [Finite W] [Nonempty W] (N : BeliefNbhdModel At W),
    N.frame.IsAdditive → ∀ w : W, φ.NbhdSatisfies N w ↔ ψ.NbhdSatisfies N w

/-- Definitional expansion of `ProbModalFormula.AdditiveBeliefNbhdLogEquiv`. -/
lemma additiveBeliefNbhdLogEquiv_def.{u', v'} {At : Type u'} (φ ψ : ProbModalFormula At) :
    AdditiveBeliefNbhdLogEquiv.{u', v'} φ ψ =
      (∀ (W : Type v') [Finite W] [Nonempty W] (N : BeliefNbhdModel At W),
        N.frame.IsAdditive → ∀ w : W, φ.NbhdSatisfies N w ↔ ψ.NbhdSatisfies N w) := rfl

@[simp, grind =] theorem additiveBeliefNbhdLogEquiv_iff.{u', v'} {At : Type u'}
    {φ ψ : ProbModalFormula At} :
    AdditiveBeliefNbhdLogEquiv.{u', v'} φ ψ ↔
      ∀ (W : Type v') [Finite W] [Nonempty W] (N : BeliefNbhdModel At W),
        N.frame.IsAdditive → ∀ w : W, φ.NbhdSatisfies N w ↔ ψ.NbhdSatisfies N w := Iff.rfl

/-- Two formulas are logically equivalent in additive belief neighbourhood models iff each
logically entails the other across finite nonempty additive belief neighbourhood models. -/
theorem additiveBeliefNbhdLogEquiv_iff_additiveBeliefNbhdEntails.{u', v'} {At : Type u'}
    {φ ψ : ProbModalFormula At} :
    AdditiveBeliefNbhdLogEquiv.{u', v'} φ ψ ↔
      AdditiveBeliefNbhdEntails.{u', v'} φ ψ ∧ AdditiveBeliefNbhdEntails.{u', v'} ψ φ := by
  rw [additiveBeliefNbhdLogEquiv_iff, additiveBeliefNbhdEntails_iff, additiveBeliefNbhdEntails_iff]
  exact ⟨fun h ↦ ⟨fun W _ _ N hF w hφ ↦ (h W N hF w).mp hφ,
      fun W _ _ N hF w hψ ↦ (h W N hF w).mpr hψ⟩,
    fun ⟨h₁, h₂⟩ W _ _ N hF w ↦ ⟨h₁ W N hF w, h₂ W N hF w⟩⟩

/-- Logical equivalence over finite nonempty probabilistic Kripke models coincides with logical
equivalence over finite nonempty additive belief neighbourhood models. -/
theorem kripkeLogEquiv_iff_additiveBeliefNbhdLogEquiv.{u', v'} {At : Type u'}
    {φ ψ : ProbModalFormula At} :
    KripkeLogEquiv.{u', v'} φ ψ ↔ AdditiveBeliefNbhdLogEquiv.{u', v'} φ ψ := by
  rw [kripkeLogEquiv_iff_kripkeEntails, additiveBeliefNbhdLogEquiv_iff_additiveBeliefNbhdEntails,
    kripkeEntails_iff_additiveBeliefNbhdEntails, kripkeEntails_iff_additiveBeliefNbhdEntails]

end ProbModalFormula

/-- On an additive belief neighbourhood model `N`, direct strict-belief satisfaction
`NbhdSatisfiesBelGt N w α φ` ($b(w, \llbracket\varphi\rrbracket_N) > \alpha$) coincides with
satisfaction of the syntactic abbreviation `ProbModalFormula.belGt α φ`
($\neg \underline{B}_{\ge 1 - \alpha} \neg \varphi$). -/
theorem BeliefNbhdFrame.IsAdditive.nbhdSatisfiesBelGt_iff_belGt {At : Type u} {W : Type w}
    {N : BeliefNbhdModel At W} (hF : N.frame.IsAdditive) (w : W) (α : UnitRat)
    (φ : ProbModalFormula At) :
    φ.NbhdSatisfiesBelGt N w α ↔ (ProbModalFormula.belGt α φ).NbhdSatisfies N w := by
  rw [ProbModalFormula.nbhdSatisfiesBelGt_iff, BeliefNbhdFrame.mem_nbhdGt_toLocal_iff,
    ProbModalFormula.nbhdSatisfies_belGt]
  have hadd := BeliefNbhdFrame.isAdditive_iff_forall_add_compl_eq_one.mp hF w
    (φ.nbhdTruthSet N)
  constructor <;> intro h <;> linarith

end Papers.arxiv_2404_15461
