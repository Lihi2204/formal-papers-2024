module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Operator-Valued Multishifts and Weighted Formal Power Series Spaces

Foundations for the similarity theory of operator-valued multishifts with invertible operator
weights over a complex Hilbert space `H`, corresponding to Section 1 (preliminaries) and
Lemma 2.1 of Ghara–Kumar–Trivedi (`arXiv:2401.12144v1`).

## Main declarations

* **Tuple similarity and unitary equivalence (`ContinuousLinearMap`)**:
  - `ContinuousLinearMap.AreSimilarTuple`, `ContinuousLinearMap.areSimilarTuple_def`,
    `ContinuousLinearMap.areSimilarTuple_iff`, `ContinuousLinearMap.AreSimilarTuple.refl`,
    `ContinuousLinearMap.AreSimilarTuple.symm`, `ContinuousLinearMap.AreSimilarTuple.trans`.
  - `ContinuousLinearMap.AreUnitarilyEquivalentTuple`,
    `ContinuousLinearMap.areUnitarilyEquivalentTuple_def`,
    `ContinuousLinearMap.areUnitarilyEquivalentTuple_iff`,
    `ContinuousLinearMap.AreUnitarilyEquivalentTuple.refl`,
    `ContinuousLinearMap.AreUnitarilyEquivalentTuple.symm`,
    `ContinuousLinearMap.AreUnitarilyEquivalentTuple.trans`,
    `ContinuousLinearMap.AreUnitarilyEquivalentTuple.areSimilarTuple`,
    `ContinuousLinearMap.AreUnitarilyEquivalentTuple.areSimilarTuple_iff`.
* **Direct-sum space $\ell^2_H(\mathbb{N}^d)$ and operator-valued multishifts
  (`InnerProductSpace`)**:
  - `InnerProductSpace.OperatorMultishiftWeights`: bounded commuting multisequence of invertible
    operators on `H`.
  - `InnerProductSpace.multishiftTuple`, `InnerProductSpace.commute_multishiftTuple`: commuting
    $d$-tuple of bounded shift operators on `lp (fun _ : Fin d → ℕ ↦ H) 2`.
* **Weighted formal power series Hilbert space $\mathcal{H}^2(\mathscr{B})$**:
  - `InnerProductSpace.WeightedFormalSeries`, `InnerProductSpace.WeightedFormalSeries.toLp`,
    `InnerProductSpace.WeightedFormalSeries.toLpIso`: $\mathcal{H}^2(\mathscr{B})$ equipped with
    `AddCommGroup`, `Module ℂ`, `NormedAddCommGroup`, `InnerProductSpace ℂ`, and `CompleteSpace`.
  - `InnerProductSpace.WeightedFormalSeries.monomial`,
    `InnerProductSpace.WeightedFormalSeries.evalCoeff`,
    `InnerProductSpace.WeightedFormalSeries.polynomialSubmodule`,
    `InnerProductSpace.WeightedFormalSeries.polynomialSubmodule_topologicalClosure`: monomials,
    coefficient evaluations, and density of $H$-valued polynomials.
  - `InnerProductSpace.WeightedFormalSeries.homogeneousSubspace`,
    `InnerProductSpace.WeightedFormalSeries.homogeneousEquiv`,
    `InnerProductSpace.WeightedFormalSeries.starProjection_homogeneousSubspace_apply`,
    `InnerProductSpace.WeightedFormalSeries.hasSum_starProjection_homogeneousSubspace`:
    closed homogeneous subspaces $\mathcal{H}_\alpha$ and orthogonal decomposition.
* **Coordinate multiplication and adjoint/block-invertibility identities**:
  - `InnerProductSpace.formalCoordMul`, `InnerProductSpace.IsBoundedCoordMul`,
    `InnerProductSpace.isBoundedCoordMul_iff_bddAbove`, `InnerProductSpace.coordMulTuple`,
    `InnerProductSpace.commute_coordMulTuple`.
  - `InnerProductSpace.momentWeights`, `InnerProductSpace.isBoundedCoordMul_momentWeights`,
    `InnerProductSpace.areUnitarilyEquivalentTuple_multishiftTuple`: moment weights and unitary
    equivalence between an operator-valued multishift and coordinate multiplication.
  - `InnerProductSpace.gramOp`, `InnerProductSpace.coordMulTuple_adjoint_monomial`,
    `InnerProductSpace.homogeneousCoordMul`, `InnerProductSpace.homogeneousCoordMulEquiv`,
    `InnerProductSpace.homogeneousCoordMul_isUnit`: Gram operator, adjoint action on monomials,
    and invertibility of compressed coordinate multiplications between adjacent homogeneous
    subspaces.

## Source correspondence

* `main.tex` (`arXiv:2401.12144v1`):
  - Section 1 (preliminaries on $\ell^2_H(\mathbb{N}^d)$, operator-valued multishifts,
    $\mathcal{H}^2(\mathscr{B})$, polynomial density, and unitary model via moments):
    `InnerProductSpace.OperatorMultishiftWeights`, `InnerProductSpace.multishiftTuple`,
    `InnerProductSpace.commute_multishiftTuple`, `InnerProductSpace.WeightedFormalSeries`,
    `InnerProductSpace.WeightedFormalSeries.polynomialSubmodule_topologicalClosure`,
    `InnerProductSpace.momentWeights`, `InnerProductSpace.isBoundedCoordMul_momentWeights`,
    `InnerProductSpace.areUnitarilyEquivalentTuple_multishiftTuple`.
  - Equations (2) and (3):
    `InnerProductSpace.WeightedFormalSeries.homogeneousSubspace`,
    `InnerProductSpace.WeightedFormalSeries.isOrtho_homogeneousSubspace`,
    `InnerProductSpace.WeightedFormalSeries.hasSum_starProjection_homogeneousSubspace`.
  - Lemma 2.1 and equation (4):
    `InnerProductSpace.coordMulTuple_adjoint_monomial`,
    `InnerProductSpace.homogeneousCoordMul`,
    `InnerProductSpace.homogeneousCoordMulEquiv`,
    `InnerProductSpace.homogeneousCoordMul_isUnit`.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace Topology

namespace Papers.arxiv_2401_12144

/-! ### Tuple similarity and unitary equivalence -/

namespace ContinuousLinearMap

section TupleEquivalence

/-- Two indexed tuples of bounded linear operators on complex normed spaces `H₁` and `H₂` are
similar if there exists a continuous linear equivalence `X : H₁ ≃L[ℂ] H₂` intertwining every
coordinate operator. -/
@[expose] def AreSimilarTuple {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T₁ : ι → (H₁ →L[ℂ] H₁)) (T₂ : ι → (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ X : H₁ ≃L[ℂ] H₂, ∀ j : ι, (X : H₁ →L[ℂ] H₂) ∘L T₁ j = T₂ j ∘L (X : H₁ →L[ℂ] H₂)

/-- Definitional unfolding of `ContinuousLinearMap.AreSimilarTuple`. -/
theorem areSimilarTuple_def {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T₁ : ι → (H₁ →L[ℂ] H₁)) (T₂ : ι → (H₂ →L[ℂ] H₂)) :
    AreSimilarTuple T₁ T₂ ↔
      ∃ X : H₁ ≃L[ℂ] H₂, ∀ j : ι, (X : H₁ →L[ℂ] H₂) ∘L T₁ j = T₂ j ∘L (X : H₁ →L[ℂ] H₂) := Iff.rfl

@[simp, grind =] theorem areSimilarTuple_iff {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T₁ : ι → (H₁ →L[ℂ] H₁)) (T₂ : ι → (H₂ →L[ℂ] H₂)) :
    AreSimilarTuple T₁ T₂ ↔
      ∃ X : H₁ ≃L[ℂ] H₂, ∀ j : ι, (X : H₁ →L[ℂ] H₂) ∘L T₁ j = T₂ j ∘L (X : H₁ →L[ℂ] H₂) := Iff.rfl

/-- Similarity of operator tuples is reflexive. -/
theorem AreSimilarTuple.refl {ι H₁ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    (T : ι → (H₁ →L[ℂ] H₁)) : AreSimilarTuple T T :=
  ⟨ContinuousLinearEquiv.refl ℂ H₁, fun _ ↦ rfl⟩

/-- Similarity of operator tuples is symmetric. -/
theorem AreSimilarTuple.symm {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {T₁ : ι → (H₁ →L[ℂ] H₁)} {T₂ : ι → (H₂ →L[ℂ] H₂)}
    (h : AreSimilarTuple T₁ T₂) : AreSimilarTuple T₂ T₁ := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X.symm, fun j ↦ ?_⟩
  ext y; apply X.injective
  have hy := DFunLike.congr_fun (hX j) (X.symm y)
  simpa [ContinuousLinearMap.comp_apply] using hy.symm

/-- Similarity of operator tuples is transitive. -/
theorem AreSimilarTuple.trans {ι H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]
    {T₁ : ι → (H₁ →L[ℂ] H₁)} {T₂ : ι → (H₂ →L[ℂ] H₂)} {T₃ : ι → (H₃ →L[ℂ] H₃)}
    (h₁₂ : AreSimilarTuple T₁ T₂) (h₂₃ : AreSimilarTuple T₂ T₃) : AreSimilarTuple T₁ T₃ := by
  obtain ⟨X₁₂, hX₁₂⟩ := h₁₂; obtain ⟨X₂₃, hX₂₃⟩ := h₂₃
  refine ⟨X₁₂.trans X₂₃, fun j ↦ ?_⟩
  ext x
  have h1 := DFunLike.congr_fun (hX₁₂ j) x
  have h2 := DFunLike.congr_fun (hX₂₃ j) (X₁₂ x)
  simpa [ContinuousLinearMap.comp_apply] using (congrArg X₂₃ h1).trans h2

/-- Two indexed tuples of bounded linear operators on complex normed spaces `H₁` and `H₂` are
isometrically (hence unitarily, on Hilbert spaces) equivalent if there exists a linear isometric
equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂` intertwining every coordinate operator. -/
@[expose] def AreUnitarilyEquivalentTuple {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T₁ : ι → (H₁ →L[ℂ] H₁)) (T₂ : ι → (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ j : ι, (U : H₁ →L[ℂ] H₂) ∘L T₁ j = T₂ j ∘L (U : H₁ →L[ℂ] H₂)

/-- Definitional unfolding of `ContinuousLinearMap.AreUnitarilyEquivalentTuple`. -/
theorem areUnitarilyEquivalentTuple_def {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T₁ : ι → (H₁ →L[ℂ] H₁)) (T₂ : ι → (H₂ →L[ℂ] H₂)) :
    AreUnitarilyEquivalentTuple T₁ T₂ ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ j : ι, (U : H₁ →L[ℂ] H₂) ∘L T₁ j = T₂ j ∘L (U : H₁ →L[ℂ] H₂) :=
  Iff.rfl

@[simp, grind =] theorem areUnitarilyEquivalentTuple_iff {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (T₁ : ι → (H₁ →L[ℂ] H₁)) (T₂ : ι → (H₂ →L[ℂ] H₂)) :
    AreUnitarilyEquivalentTuple T₁ T₂ ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ j : ι, (U : H₁ →L[ℂ] H₂) ∘L T₁ j = T₂ j ∘L (U : H₁ →L[ℂ] H₂) :=
  Iff.rfl

/-- Isometric equivalence of operator tuples is reflexive. -/
theorem AreUnitarilyEquivalentTuple.refl {ι H₁ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    (T : ι → (H₁ →L[ℂ] H₁)) : AreUnitarilyEquivalentTuple T T :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, fun _ ↦ rfl⟩

/-- Isometric equivalence of operator tuples is symmetric. -/
theorem AreUnitarilyEquivalentTuple.symm {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {T₁ : ι → (H₁ →L[ℂ] H₁)} {T₂ : ι → (H₂ →L[ℂ] H₂)}
    (h : AreUnitarilyEquivalentTuple T₁ T₂) : AreUnitarilyEquivalentTuple T₂ T₁ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun j ↦ ?_⟩
  ext y; apply U.injective
  have hy := DFunLike.congr_fun (hU j) (U.symm y)
  simpa [ContinuousLinearMap.comp_apply] using hy.symm

/-- Isometric equivalence of operator tuples is transitive. -/
theorem AreUnitarilyEquivalentTuple.trans {ι H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup H₃] [NormedSpace ℂ H₃]
    {T₁ : ι → (H₁ →L[ℂ] H₁)} {T₂ : ι → (H₂ →L[ℂ] H₂)} {T₃ : ι → (H₃ →L[ℂ] H₃)}
    (h₁₂ : AreUnitarilyEquivalentTuple T₁ T₂) (h₂₃ : AreUnitarilyEquivalentTuple T₂ T₃) :
    AreUnitarilyEquivalentTuple T₁ T₃ := by
  obtain ⟨U₁₂, hU₁₂⟩ := h₁₂; obtain ⟨U₂₃, hU₂₃⟩ := h₂₃
  refine ⟨U₁₂.trans U₂₃, fun j ↦ ?_⟩
  ext x
  have h1 := DFunLike.congr_fun (hU₁₂ j) x
  have h2 := DFunLike.congr_fun (hU₂₃ j) (U₁₂ x)
  simpa [ContinuousLinearMap.comp_apply] using (congrArg U₂₃ h1).trans h2

/-- Isometrically equivalent operator tuples are similar. -/
theorem AreUnitarilyEquivalentTuple.areSimilarTuple {ι H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {T₁ : ι → (H₁ →L[ℂ] H₁)} {T₂ : ι → (H₂ →L[ℂ] H₂)}
    (h : AreUnitarilyEquivalentTuple T₁ T₂) : AreSimilarTuple T₁ T₂ := by
  obtain ⟨U, hU⟩ := h; exact ⟨U.toContinuousLinearEquiv, fun j ↦ hU j⟩

/-- Similarity of operator tuples is invariant under isometric equivalence on both sides. -/
theorem AreUnitarilyEquivalentTuple.areSimilarTuple_iff {ι H₁ H₂ H₁' H₂' : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup H₁'] [NormedSpace ℂ H₁']
    [NormedAddCommGroup H₂'] [NormedSpace ℂ H₂']
    {S₁ : ι → (H₁ →L[ℂ] H₁)} {T₁ : ι → (H₁' →L[ℂ] H₁')}
    {S₂ : ι → (H₂ →L[ℂ] H₂)} {T₂ : ι → (H₂' →L[ℂ] H₂')}
    (h₁ : AreUnitarilyEquivalentTuple S₁ T₁) (h₂ : AreUnitarilyEquivalentTuple S₂ T₂) :
    AreSimilarTuple S₁ S₂ ↔ AreSimilarTuple T₁ T₂ :=
  ⟨fun hS ↦ h₁.symm.areSimilarTuple.trans (hS.trans h₂.areSimilarTuple),
   fun hT ↦ h₁.areSimilarTuple.trans (hT.trans h₂.symm.areSimilarTuple)⟩

end TupleEquivalence

end ContinuousLinearMap

/-! ### Multi-index arithmetic, $\ell^2_H(\mathbb{N}^d)$, and operator-valued multishifts -/

namespace InnerProductSpace

section MultiIndexHelpers

variable {d : ℕ}

private lemma add_single_ne_zero (α : Fin d → ℕ) (j : Fin d) :
    (α + (Pi.single j 1 : Fin d → ℕ)) j ≠ 0 := by simp

private lemma add_single_sub_single (α : Fin d → ℕ) (j : Fin d) :
    (α + (Pi.single j 1 : Fin d → ℕ)) - (Pi.single j 1 : Fin d → ℕ) = α := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma sub_single_add_single {α : Fin d → ℕ} {j : Fin d} (h : α j ≠ 0) :
    (α - (Pi.single j 1 : Fin d → ℕ)) + (Pi.single j 1 : Fin d → ℕ) = α := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
  · simp [hij]

private lemma sub_single_apply_ne (α : Fin d → ℕ) {i j : Fin d} (h : i ≠ j) :
    (α - (Pi.single j 1 : Fin d → ℕ)) i = α i := by simp [h]

private lemma sub_single_eq_iff {α β : Fin d → ℕ} {j : Fin d} (hβ : β j ≠ 0) :
    β - (Pi.single j 1 : Fin d → ℕ) = α ↔ β = α + (Pi.single j 1 : Fin d → ℕ) :=
  ⟨fun h ↦ by rw [← h, sub_single_add_single hβ], fun h ↦ by rw [h, add_single_sub_single]⟩

private lemma sub_single_comm (α : Fin d → ℕ) (i j : Fin d) :
    (α - (Pi.single i 1 : Fin d → ℕ)) - (Pi.single j 1 : Fin d → ℕ) =
      (α - (Pi.single j 1 : Fin d → ℕ)) - (Pi.single i 1 : Fin d → ℕ) := by
  ext k; exact tsub_right_comm

private lemma single_shift_eq_single {H : Type*} [Zero H] (j : Fin d) (α β : Fin d → ℕ)
    (W : (Fin d → ℕ) → H → H) (hW0 : ∀ γ, W γ 0 = 0) (x : H) :
    (if β j = 0 then (0 : H) else
        W (β - Pi.single j 1) ((Pi.single α x : (Fin d → ℕ) → H) (β - Pi.single j 1))) =
      (Pi.single (α + (Pi.single j 1 : Fin d → ℕ)) (W α x) : (Fin d → ℕ) → H) β := by
  by_cases hβ : β j = 0
  · have hne : β ≠ α + (Pi.single j 1 : Fin d → ℕ) := fun h ↦ by
      have hj := congrArg (fun γ ↦ γ j) h
      simp [hβ] at hj
    simp [hβ, Pi.single_eq_of_ne hne]
  · simp only [hβ, ↓reduceIte]
    by_cases hβα : β = α + (Pi.single j 1 : Fin d → ℕ)
    · subst hβα; simp [add_single_sub_single]
    · have hsub : β - (Pi.single j 1 : Fin d → ℕ) ≠ α :=
        fun h ↦ hβα ((sub_single_eq_iff hβ).mp h)
      simp [Pi.single_eq_of_ne hsub, Pi.single_eq_of_ne hβα, hW0]

end MultiIndexHelpers

section LpShift

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weighted coordinate shift on `lp (fun _ : Fin d → ℕ ↦ H) 2` for a uniformly norm-bounded
family of operators `W : (Fin d → ℕ) → (H →L[ℂ] H)`. -/
@[expose]
def lpShift (j : Fin d) (W : (Fin d → ℕ) → (H →L[ℂ] H))
    (hbdd : BddAbove (Set.range fun α ↦ ‖W α‖)) :
    lp (fun _ : Fin d → ℕ ↦ H) 2 →L[ℂ] lp (fun _ : Fin d → ℕ ↦ H) 2 :=
  let M : ℝ := max (sSup (Set.range fun α ↦ ‖W α‖)) 0
  have hmem : ∀ x : lp (fun _ : Fin d → ℕ ↦ H) 2,
      let f : (Fin d → ℕ) → H :=
        fun α ↦ if α j = 0 then 0 else W (α - Pi.single j 1) (x (α - Pi.single j 1))
      ∃ hx : Memℓp f 2, ‖(⟨f, hx⟩ : lp (fun _ : Fin d → ℕ ↦ H) 2)‖ ≤ M * ‖x‖ := by
    intro x f
    have hM0 : 0 ≤ M := le_max_right _ _
    have hWM : ∀ α, ‖W α‖ ≤ M := fun α ↦ (le_csSup hbdd ⟨α, rfl⟩).trans (le_max_left _ _)
    let s : Set (Fin d → ℕ) := {α | α j ≠ 0}
    let g : (Fin d → ℕ) → (Fin d → ℕ) := fun α ↦ α - (Pi.single j 1 : Fin d → ℕ)
    have hInj : s.InjOn g := fun α hα β hβ h ↦ by
      have h' := congrArg (· + (Pi.single j 1 : Fin d → ℕ)) h
      rwa [sub_single_add_single hα, sub_single_add_single hβ] at h'
    let y : lp (fun _ : Fin d → ℕ ↦ H) 2 :=
      ⟨s.indicator (x ∘ g), (lp.memℓp x).indicator_comp hInj⟩
    have hEq : ∀ α, y α = s.indicator (x ∘ g) α := fun _ ↦ rfl
    have hy : ‖y‖ ≤ ‖x‖ := lp.norm_le_of_forall_eq_indicator_comp hInj hEq
    have hpt : ∀ α, ‖f α‖ ≤ ‖((M : ℂ) • y) α‖ := fun α ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hM0]
      by_cases hα : α j = 0
      · simp [f, hα, y, s]
      · have hαs : α ∈ s := hα
        simp only [f, hα, ↓reduceIte, y, Set.indicator_of_mem hαs, Function.comp_apply, g]
        exact (W _).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hWM _) (norm_nonneg _))
    have hfmem : Memℓp f 2 := Memℓp.mono' (lp.memℓp ((M : ℂ) • y)) hpt
    refine ⟨hfmem, ?_⟩
    calc ‖(⟨f, hfmem⟩ : lp (fun _ : Fin d → ℕ ↦ H) 2)‖
        ≤ ‖(M : ℂ) • y‖ := lp.norm_mono (by norm_num) hpt
      _ ≤ ‖(M : ℂ)‖ * ‖y‖ := lp.norm_const_smul_le (by norm_num) (M : ℂ) y
      _ = M * ‖y‖ := by simp [Real.norm_of_nonneg hM0]
      _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_left hy hM0
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨_, (hmem x).1⟩
      map_add' := fun x₁ x₂ ↦ lp.ext <| funext fun α ↦ by
        simp only [lp.coeFn_add, Pi.add_apply]
        by_cases hα : α j = 0 <;> simp [hα]
      map_smul' := fun c x ↦ lp.ext <| funext fun α ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hα : α j = 0 <;> simp [hα] }
    M fun x ↦ (hmem x).2

@[simp]
theorem lpShift_apply (j : Fin d) (W : (Fin d → ℕ) → (H →L[ℂ] H))
    (hbdd : BddAbove (Set.range fun α ↦ ‖W α‖))
    (x : lp (fun _ : Fin d → ℕ ↦ H) 2) (α : Fin d → ℕ) :
    lpShift j W hbdd x α =
      if α j = 0 then 0 else W (α - Pi.single j 1) (x (α - Pi.single j 1)) :=
  rfl

end LpShift

section Multishift

/-- Weight data for an operator-valued multishift on $\ell^2_H(\mathbb{N}^d)$: a commuting,
uniformly norm-bounded multisequence of bounded invertible operators on a complex Hilbert space
`H`. -/
@[ext]
structure OperatorMultishiftWeights (d : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The invertible operator weight `A^{(j)}_\alpha` at direction `j` and multi-index `α`. -/
  weight : Fin d → (Fin d → ℕ) → (H ≃L[ℂ] H)
  /-- Uniform operator-norm boundedness of `A^{(j)}_\alpha` over `α ∈ Fin d → ℕ` for each
  direction `j`. -/
  bdd_norm : ∀ j : Fin d, BddAbove (Set.range fun α : Fin d → ℕ ↦ ‖(weight j α : H →L[ℂ] H)‖)
  /-- Commutation step condition ensuring that the coordinate shifts pairwise commute. -/
  comm_step : ∀ (i j : Fin d) (α : Fin d → ℕ),
    (weight i (α + Pi.single j 1) : H →L[ℂ] H) ∘L (weight j α : H →L[ℂ] H) =
      (weight j (α + Pi.single i 1) : H →L[ℂ] H) ∘L (weight i α : H →L[ℂ] H)

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The commuting $d$-tuple of bounded operator-valued multishift operators on
$\ell^2_H(\mathbb{N}^d)$ associated with `A : OperatorMultishiftWeights d H`. -/
@[expose]
def multishiftTuple (A : OperatorMultishiftWeights d H) :
    Fin d → (lp (fun _ : Fin d → ℕ ↦ H) 2 →L[ℂ] lp (fun _ : Fin d → ℕ ↦ H) 2) :=
  fun j ↦ lpShift j (fun α ↦ (A.weight j α : H →L[ℂ] H)) (A.bdd_norm j)

/-- Definitional unfolding of `InnerProductSpace.multishiftTuple`. -/
theorem multishiftTuple_def (A : OperatorMultishiftWeights d H) (j : Fin d)
    (x : lp (fun _ : Fin d → ℕ ↦ H) 2) :
    multishiftTuple A j x =
      lpShift j (fun α ↦ (A.weight j α : H →L[ℂ] H)) (A.bdd_norm j) x :=
  rfl

@[simp, grind =]
theorem multishiftTuple_apply (A : OperatorMultishiftWeights d H) (j : Fin d)
    (x : lp (fun _ : Fin d → ℕ ↦ H) 2) (α : Fin d → ℕ) :
    multishiftTuple A j x α =
      if α j = 0 then 0 else A.weight j (α - Pi.single j 1) (x (α - Pi.single j 1)) :=
  rfl

theorem multishiftTuple_apply_add_single (A : OperatorMultishiftWeights d H) (j : Fin d)
    (x : lp (fun _ : Fin d → ℕ ↦ H) 2) (α : Fin d → ℕ) :
    multishiftTuple A j x (α + Pi.single j 1) = A.weight j α (x α) := by
  simp [add_single_sub_single]

@[simp]
theorem multishiftTuple_single (A : OperatorMultishiftWeights d H) (j : Fin d)
    (α : Fin d → ℕ) (x : H) :
    multishiftTuple A j (lp.single 2 α x) = lp.single 2 (α + Pi.single j 1) (A.weight j α x) := by
  ext β
  rw [multishiftTuple_apply, lp.single_apply]
  simpa using single_shift_eq_single j α β (fun γ v ↦ A.weight j γ v)
    (fun γ ↦ (A.weight j γ).map_zero) x

/-- The coordinate shift operators of an operator-valued multishift pairwise commute. -/
theorem commute_multishiftTuple (A : OperatorMultishiftWeights d H) (i j : Fin d) :
    Commute (multishiftTuple A i) (multishiftTuple A j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  rw [Commute, SemiconjBy]
  ext x α
  change multishiftTuple A i (multishiftTuple A j x) α =
    multishiftTuple A j (multishiftTuple A i x) α
  by_cases hi : α i = 0
  · by_cases hj : α j = 0
    · simp [hi, hj]
    · have hsub : (α - (Pi.single j 1 : Fin d → ℕ)) i = 0 := by
        rw [sub_single_apply_ne α hij, hi]
      simp [hi, hj, hsub]
  · by_cases hj : α j = 0
    · have hsub : (α - (Pi.single i 1 : Fin d → ℕ)) j = 0 := by
        rw [sub_single_apply_ne α (Ne.symm hij), hj]
      simp [hi, hj, hsub]
    · have hsub_i : (α - (Pi.single i 1 : Fin d → ℕ)) j ≠ 0 := by
        rw [sub_single_apply_ne α (Ne.symm hij)]; exact hj
      have hsub_j : (α - (Pi.single j 1 : Fin d → ℕ)) i ≠ 0 := by
        rw [sub_single_apply_ne α hij]; exact hi
      let β : Fin d → ℕ := α - (Pi.single i 1 : Fin d → ℕ) - (Pi.single j 1 : Fin d → ℕ)
      have hαi : α - (Pi.single i 1 : Fin d → ℕ) = β + (Pi.single j 1 : Fin d → ℕ) :=
        (sub_single_add_single hsub_i).symm
      have hαj : α - (Pi.single j 1 : Fin d → ℕ) = β + (Pi.single i 1 : Fin d → ℕ) := by
        dsimp [β]; rw [sub_single_comm α i j]; exact (sub_single_add_single hsub_j).symm
      have hL : multishiftTuple A i (multishiftTuple A j x) α =
          (A.weight i (β + Pi.single j 1)) ((A.weight j β) (x β)) := by
        simp only [multishiftTuple_apply, hi, ↓reduceIte, hαi, add_single_sub_single,
          add_single_ne_zero]
      have hR : multishiftTuple A j (multishiftTuple A i x) α =
          (A.weight j (β + Pi.single i 1)) ((A.weight i β) (x β)) := by
        simp only [multishiftTuple_apply, hj, ↓reduceIte, hαj, add_single_sub_single,
          add_single_ne_zero]
      rw [hL, hR]
      exact DFunLike.congr_fun (A.comm_step i j β) (x β)

end Multishift

/-! ### Hilbert space $\mathcal{H}^2(\mathscr{B})$ of $H$-valued formal power series -/

section WeightedFormalSeries

/-- The Hilbert space $\mathcal{H}^2(\mathscr{B})$ of $H$-valued formal power series
$\sum_{\alpha \in \mathbb{N}^d} x_\alpha z^\alpha$ with
$\sum_\alpha \|B_\alpha x_\alpha\|^2 < \infty$, where `B : (Fin d → ℕ) → (H ≃L[ℂ] H)` is a
multisequence of bounded invertible operators on `H`. -/
@[ext]
structure WeightedFormalSeries {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) where
  /-- The coefficient `x_\alpha` of `z^\alpha` in the formal power series. -/
  coeff : (Fin d → ℕ) → H
  /-- Square-summability of the weighted coefficients `(B α) (coeff α)`. -/
  mem_ell2 : Memℓp (fun α ↦ B α (coeff α)) 2

namespace WeightedFormalSeries

section Instances

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : (Fin d → ℕ) → (H ≃L[ℂ] H)}

/-- Injectivity of coefficient extraction on `WeightedFormalSeries B`. -/
theorem coeff_injective : Function.Injective (WeightedFormalSeries.coeff (B := B)) :=
  fun _ _ h ↦ WeightedFormalSeries.ext h

/-- Zero formal power series. -/
instance : Zero (WeightedFormalSeries B) where
  zero :=
    { coeff := 0
      mem_ell2 := by simpa using zero_mem_ℓp' (α := Fin d → ℕ) (E := fun _ ↦ H) (p := 2) }

/-- Pointwise addition of formal power series in `WeightedFormalSeries B`. -/
instance : Add (WeightedFormalSeries B) where
  add f g :=
    { coeff := f.coeff + g.coeff
      mem_ell2 := by simpa [Pi.add_def, map_add] using f.mem_ell2.add g.mem_ell2 }

/-- Pointwise negation of formal power series in `WeightedFormalSeries B`. -/
instance : Neg (WeightedFormalSeries B) where
  neg f :=
    { coeff := -f.coeff
      mem_ell2 := by simpa [Pi.neg_def, map_neg] using f.mem_ell2.neg }

/-- Pointwise subtraction of formal power series in `WeightedFormalSeries B`. -/
instance : Sub (WeightedFormalSeries B) where
  sub f g :=
    { coeff := f.coeff - g.coeff
      mem_ell2 := by simpa [Pi.sub_def, map_sub] using f.mem_ell2.sub g.mem_ell2 }

/-- Pointwise complex scalar multiplication on `WeightedFormalSeries B`. -/
instance : SMul ℂ (WeightedFormalSeries B) where
  smul c f :=
    { coeff := c • f.coeff
      mem_ell2 := by simpa [Pi.smul_def, map_smul] using f.mem_ell2.const_smul c }

/-- Pointwise natural-number scalar multiplication on `WeightedFormalSeries B`. -/
instance : SMul ℕ (WeightedFormalSeries B) where
  smul n f :=
    { coeff := n • f.coeff
      mem_ell2 := by
        simpa [Pi.smul_def, map_nsmul, Nat.cast_smul_eq_nsmul] using
          f.mem_ell2.const_smul (n : ℂ) }

/-- Pointwise integer scalar multiplication on `WeightedFormalSeries B`. -/
instance : SMul ℤ (WeightedFormalSeries B) where
  smul z f :=
    { coeff := z • f.coeff
      mem_ell2 := by
        simpa [Pi.smul_def, map_zsmul, Int.cast_smul_eq_zsmul] using
          f.mem_ell2.const_smul (z : ℂ) }

@[simp] theorem zero_coeff : (0 : WeightedFormalSeries B).coeff = 0 := rfl
@[simp] theorem add_coeff (f g : WeightedFormalSeries B) : (f + g).coeff = f.coeff + g.coeff := rfl
@[simp] theorem neg_coeff (f : WeightedFormalSeries B) : (-f).coeff = -f.coeff := rfl
@[simp] theorem sub_coeff (f g : WeightedFormalSeries B) : (f - g).coeff = f.coeff - g.coeff := rfl
@[simp] theorem smul_coeff (c : ℂ) (f : WeightedFormalSeries B) :
    (c • f).coeff = c • f.coeff := rfl

/-- Additive commutative group structure on `WeightedFormalSeries B`. -/
instance : AddCommGroup (WeightedFormalSeries B) :=
  fast_instance% coeff_injective.addCommGroup WeightedFormalSeries.coeff zero_coeff add_coeff
    neg_coeff sub_coeff (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `WeightedFormalSeries B`. -/
instance : Module ℂ (WeightedFormalSeries B) :=
  fast_instance% coeff_injective.module ℂ
    { toFun := WeightedFormalSeries.coeff
      map_zero' := zero_coeff
      map_add' := add_coeff }
    smul_coeff

variable (B) in
/-- The canonical linear equivalence identifying $\mathcal{H}^2(\mathscr{B})$ with
$\ell^2_H(\mathbb{N}^d)$ via `f ↦ (α ↦ B α (f.coeff α))`. -/
@[expose] def toLp : WeightedFormalSeries B ≃ₗ[ℂ] lp (fun _ : Fin d → ℕ ↦ H) 2 where
  toFun f := ⟨fun α ↦ B α (f.coeff α), f.mem_ell2⟩
  invFun x := { coeff := fun α ↦ (B α).symm (x α), mem_ell2 := by simpa using lp.memℓp x }
  map_add' f g := by
    ext α
    change B α ((f + g).coeff α) = (⟨fun α ↦ B α (f.coeff α), f.mem_ell2⟩ +
      ⟨fun α ↦ B α (g.coeff α), g.mem_ell2⟩ : lp (fun _ : Fin d → ℕ ↦ H) 2) α
    rw [lp.coeFn_add, Pi.add_apply]; simp
  map_smul' c f := by
    ext α
    change B α ((c • f).coeff α) =
      (c • (⟨fun α ↦ B α (f.coeff α), f.mem_ell2⟩ : lp (fun _ : Fin d → ℕ ↦ H) 2)) α
    rw [lp.coeFn_smul, Pi.smul_apply]; simp
  left_inv f := by ext α; simp
  right_inv x := by ext α; simp

@[simp] theorem toLp_apply_apply (f : WeightedFormalSeries B) (α : Fin d → ℕ) :
    toLp B f α = B α (f.coeff α) := rfl
@[simp] theorem toLp_symm_coeff (x : lp (fun _ : Fin d → ℕ ↦ H) 2) :
    ((toLp B).symm x).coeff = fun α ↦ (B α).symm (x α) := rfl

/-- Normed additive commutative group structure on `WeightedFormalSeries B` induced by `toLp B`.
-/
instance : NormedAddCommGroup (WeightedFormalSeries B) :=
  fast_instance% NormedAddCommGroup.induced (WeightedFormalSeries B)
    (lp (fun _ : Fin d → ℕ ↦ H) 2) (toLp B).toAddMonoidHom (toLp B).injective

/-- Complex normed space structure on `WeightedFormalSeries B`. -/
instance : NormedSpace ℂ (WeightedFormalSeries B) where
  norm_smul_le c f := by
    change ‖toLp B (c • f)‖ ≤ ‖c‖ * ‖toLp B f‖; rw [map_smul]; exact norm_smul_le c (toLp B f)

/-- Complex inner product space structure on `WeightedFormalSeries B`. -/
instance : InnerProductSpace ℂ (WeightedFormalSeries B) where
  inner f g := inner ℂ (toLp B f) (toLp B g)
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := ℂ) (toLp B f)
  conj_inner_symm f g := inner_conj_symm (𝕜 := ℂ) (toLp B f) (toLp B g)
  add_left f₁ f₂ g := by
    change inner ℂ (toLp B (f₁ + f₂)) (toLp B g) = _; rw [map_add, inner_add_left]
  smul_left f g c := by
    change inner ℂ (toLp B (c • f)) (toLp B g) = _; rw [map_smul, inner_smul_left]

variable (B) in
/-- The canonical linear isometric equivalence `WeightedFormalSeries B ≃ₗᵢ[ℂ] lp _ 2`. -/
@[expose] def toLpIso : WeightedFormalSeries B ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℕ ↦ H) 2 where
  __ := toLp B
  norm_map' _ := rfl

@[simp] theorem toLpIso_toLinearEquiv : (toLpIso B).toLinearEquiv = toLp B := rfl
@[simp] theorem toLpIso_apply (f : WeightedFormalSeries B) : (toLpIso B f : lp _ 2) = toLp B f :=
  rfl
@[simp] theorem toLpIso_symm_apply (x : lp (fun _ : Fin d → ℕ ↦ H) 2) :
    (toLpIso B).symm x = (toLp B).symm x := rfl
theorem norm_toLp (f : WeightedFormalSeries B) : ‖toLp B f‖ = ‖f‖ := rfl

/-- Completeness of `WeightedFormalSeries B` via `toLpIso B`. -/
instance : CompleteSpace (WeightedFormalSeries B) :=
  (toLpIso B).toIsometryEquiv.completeSpace

end Instances

section SeriesAPI

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : (Fin d → ℕ) → (H ≃L[ℂ] H)}

/-- The weighted squared norms `‖B α (f.coeff α)‖ ^ 2` are summable for every
`f : WeightedFormalSeries B`. -/
theorem summable_norm_sq (f : WeightedFormalSeries B) :
    Summable fun α ↦ ‖B α (f.coeff α)‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (f.mem_ell2.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

/-- Squared norm formula `‖f‖ ^ 2 = ∑' α, ‖B α (f.coeff α)‖ ^ 2` on `WeightedFormalSeries B`. -/
theorem norm_sq_eq_tsum (f : WeightedFormalSeries B) :
    ‖f‖ ^ 2 = ∑' α, ‖B α (f.coeff α)‖ ^ 2 := by
  calc ‖f‖ ^ 2 = ‖toLp B f‖ ^ (2 : ℝ≥0∞).toReal := by simp [norm_toLp]
    _ = ∑' α, ‖toLp B f α‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum (by norm_num) (toLp B f)
    _ = ∑' α, ‖B α (f.coeff α)‖ ^ 2 := by simp

/-- The termwise inner products `⟪B α (f.coeff α), B α (g.coeff α)⟫_ℂ` are summable on
`WeightedFormalSeries B`. -/
theorem summable_inner (f g : WeightedFormalSeries B) :
    Summable fun α ↦ ⟪B α (f.coeff α), B α (g.coeff α)⟫_ℂ := by
  simpa using lp.summable_inner (𝕜 := ℂ) (toLp B f) (toLp B g)

/-- Inner product formula on `WeightedFormalSeries B` as a sum over multi-indices. -/
theorem inner_eq_tsum (f g : WeightedFormalSeries B) :
    ⟪f, g⟫_ℂ = ∑' α, ⟪B α (f.coeff α), B α (g.coeff α)⟫_ℂ :=
  lp.inner_eq_tsum (𝕜 := ℂ) (toLp B f) (toLp B g)

variable (B) in
/-- The monomial embedding `x ↦ x z^\alpha` from `H` into `WeightedFormalSeries B`. -/
@[expose]
def monomial (α : Fin d → ℕ) : H →L[ℂ] WeightedFormalSeries B := by
  classical
  let singleSeries : H → WeightedFormalSeries B := fun x ↦
    { coeff := Pi.single α x
      mem_ell2 := by
        have h : (fun β ↦ B β ((Pi.single α x : (Fin d → ℕ) → H) β)) =
            ⇑(lp.single 2 α (B α x)) := by
          ext β
          rw [lp.coeFn_single]
          by_cases hβα : β = α
          · subst hβα; simp
          · simp [hβα]
        rw [h]
        exact lp.memℓp _ }
  refine LinearMap.mkContinuous
    { toFun := singleSeries
      map_add' := fun x y ↦ by ext β; simp [singleSeries, Pi.single_add]
      map_smul' := fun c x ↦ by ext β; simp [singleSeries, Pi.single_smul] }
    ‖(B α : H →L[ℂ] H)‖ fun x ↦ ?_
  have htoLp : toLp B (singleSeries x) = lp.single 2 α (B α x) := by
    ext β
    rw [toLp_apply_apply, lp.single_apply]
    by_cases hβα : β = α
    · subst hβα; simp [singleSeries]
    · simp [singleSeries, hβα]
  change ‖singleSeries x‖ ≤ ‖(B α : H →L[ℂ] H)‖ * ‖x‖
  rw [← norm_toLp, htoLp, lp.norm_single (by norm_num)]
  exact (B α : H →L[ℂ] H).le_opNorm x

/-- Definitional unfolding of `monomial`. -/
theorem monomial_def (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H) :
    (monomial B α x).coeff = Pi.single α x := by classical rfl

@[simp]
theorem monomial_coeff (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H) :
    (monomial B α x).coeff = Pi.single α x :=
  monomial_def B α x

theorem monomial_coeff_self (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H) :
    (monomial B α x).coeff α = x := by simp

theorem monomial_coeff_ne (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) {α β : Fin d → ℕ} (h : β ≠ α)
    (x : H) : (monomial B α x).coeff β = 0 := by simp [h]

theorem toLp_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H) :
    toLp B (monomial B α x) = lp.single 2 α (B α x) := by
  classical
  ext β
  rw [toLp_apply_apply, monomial_coeff, lp.single_apply]
  by_cases hβα : β = α
  · subst hβα; simp
  · simp [hβα]

/-- Norm of a monomial `x z^\alpha` in `WeightedFormalSeries B`. -/
theorem norm_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H) :
    ‖monomial B α x‖ = ‖B α x‖ := by
  classical
  rw [← norm_toLp, toLp_monomial, lp.norm_single (by norm_num)]

/-- Inner product of a monomial `x z^\alpha` on the left with a series `f`. -/
theorem inner_monomial_left (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H)
    (f : WeightedFormalSeries B) :
    ⟪monomial B α x, f⟫_ℂ = ⟪B α x, B α (f.coeff α)⟫_ℂ := by
  classical
  change ⟪toLp B (monomial B α x), toLp B f⟫_ℂ = _
  rw [toLp_monomial, lp.inner_single_left, toLp_apply_apply]

/-- Inner product of a series `f` with a monomial `x z^\alpha` on the right. -/
theorem inner_monomial_right (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (f : WeightedFormalSeries B)
    (α : Fin d → ℕ) (x : H) :
    ⟪f, monomial B α x⟫_ℂ = ⟪B α (f.coeff α), B α x⟫_ℂ := by
  classical
  change ⟪toLp B f, toLp B (monomial B α x)⟫_ℂ = _
  rw [toLp_monomial, lp.inner_single_right, toLp_apply_apply]

/-- Inner product of two monomials in `WeightedFormalSeries B`. -/
theorem inner_monomial_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α β : Fin d → ℕ) (x y : H) :
    ⟪monomial B α x, monomial B β y⟫_ℂ = if α = β then ⟪B α x, B α y⟫_ℂ else 0 := by
  rw [inner_monomial_left, monomial_coeff]
  by_cases h : α = β
  · subst h; simp
  · simp [h]

/-- Every element `f` of `WeightedFormalSeries B` is the unconditional norm-convergent sum of its
monomials `monomial B α (f.coeff α)`. -/
theorem hasSum_monomial_coeff (f : WeightedFormalSeries B) :
    HasSum (fun α ↦ monomial B α (f.coeff α)) f := by
  classical
  have h := (lp.hasSum_single (E := fun _ : Fin d → ℕ ↦ H) (p := 2) (by norm_num)
    (toLp B f)).map (toLpIso B).symm.toLinearMap (toLpIso B).symm.continuous
  convert h using 1
  · funext α
    apply (toLpIso B).injective
    simp [toLp_monomial]
  · exact ((toLpIso B).symm_apply_apply f).symm

variable (B) in
/-- Continuous coefficient extraction `f ↦ f.coeff α` on `WeightedFormalSeries B`. -/
@[expose]
def evalCoeff (α : Fin d → ℕ) : WeightedFormalSeries B →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.coeff α
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖((B α).symm : H →L[ℂ] H)‖ fun f ↦ by
      have h1 : ‖B α (f.coeff α)‖ ≤ ‖f‖ := by
        simpa [norm_toLp] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toLp B f) α
      have h2 : ‖f.coeff α‖ ≤ ‖((B α).symm : H →L[ℂ] H)‖ * ‖B α (f.coeff α)‖ := by
        simpa using ((B α).symm : H →L[ℂ] H).le_opNorm (B α (f.coeff α))
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

/-- Definitional unfolding of `evalCoeff`. -/
theorem evalCoeff_def (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    (f : WeightedFormalSeries B) : evalCoeff B α f = f.coeff α := rfl

@[simp]
theorem evalCoeff_apply (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    (f : WeightedFormalSeries B) : evalCoeff B α f = f.coeff α := rfl

/-- Norm bound `‖B α (f.coeff α)‖ ≤ ‖f‖` for every `f : WeightedFormalSeries B`. -/
theorem norm_evalCoeff_apply_le (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    (f : WeightedFormalSeries B) : ‖B α (f.coeff α)‖ ≤ ‖f‖ := by
  simpa [norm_toLp] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toLp B f) α

variable (B) in
/-- The submodule of `H`-valued polynomials in `WeightedFormalSeries B`. -/
@[expose]
def polynomialSubmodule : Submodule ℂ (WeightedFormalSeries B) :=
  Submodule.span ℂ { f : WeightedFormalSeries B | ∃ α x, f = monomial B α x }

/-- Every monomial `x z^\alpha` lies in `polynomialSubmodule B`. -/
theorem monomial_mem_polynomialSubmodule (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (α : Fin d → ℕ) (x : H) : monomial B α x ∈ polynomialSubmodule B :=
  Submodule.subset_span ⟨α, x, rfl⟩

/-- `H`-valued polynomials are dense in `WeightedFormalSeries B`. -/
theorem polynomialSubmodule_topologicalClosure (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) :
    (polynomialSubmodule B).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine mem_closure_of_tendsto (hasSum_monomial_coeff f) (Filter.Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun α _ ↦ monomial_mem_polynomialSubmodule B α (f.coeff α)

variable (B) in
/-- The homogeneous subspace $\mathcal{H}_\alpha = \{ x z^\alpha : x \in H \}$ of
`WeightedFormalSeries B`. -/
@[expose]
def homogeneousSubspace (α : Fin d → ℕ) : Submodule ℂ (WeightedFormalSeries B) :=
  LinearMap.range (monomial B α).toLinearMap

/-- Membership in `homogeneousSubspace B α`. -/
theorem mem_homogeneousSubspace_iff (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    {f : WeightedFormalSeries B} :
    f ∈ homogeneousSubspace B α ↔ ∃ x : H, f = monomial B α x := by
  simp [homogeneousSubspace, eq_comm]

theorem mem_homogeneousSubspace_iff_eq_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    {f : WeightedFormalSeries B} :
    f ∈ homogeneousSubspace B α ↔ f = monomial B α (f.coeff α) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ by rw [h]; exact LinearMap.mem_range_self _ _⟩
  obtain ⟨x, rfl⟩ := (mem_homogeneousSubspace_iff B α).mp hf; simp

theorem monomial_mem_homogeneousSubspace (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    (x : H) : monomial B α x ∈ homogeneousSubspace B α :=
  LinearMap.mem_range_self _ x

/-- Each homogeneous subspace `homogeneousSubspace B α` is closed in `WeightedFormalSeries B`. -/
theorem isClosed_homogeneousSubspace (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) :
    IsClosed (homogeneousSubspace B α : Set (WeightedFormalSeries B)) := by
  let P : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B :=
    ContinuousLinearMap.id ℂ (WeightedFormalSeries B) - (monomial B α).comp (evalCoeff B α)
  have hker : homogeneousSubspace B α = LinearMap.ker P.toLinearMap := by
    ext f
    rw [mem_homogeneousSubspace_iff_eq_monomial, LinearMap.mem_ker]
    simp [P, sub_eq_zero]
  rw [hker]
  exact P.isClosed_ker

/-- Each homogeneous subspace `homogeneousSubspace B α` is complete in `WeightedFormalSeries B`.
-/
instance completeSpace_homogeneousSubspace (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) :
    CompleteSpace (homogeneousSubspace B α) :=
  (isClosed_homogeneousSubspace B α).completeSpace_coe

variable (B) in
/-- The canonical continuous linear equivalence between `H` and `homogeneousSubspace B α`. -/
@[expose]
def homogeneousEquiv (α : Fin d → ℕ) : H ≃L[ℂ] homogeneousSubspace B α :=
  ContinuousLinearEquiv.equivOfInverse'
    ((monomial B α).codRestrict (homogeneousSubspace B α) (monomial_mem_homogeneousSubspace B α))
    ((evalCoeff B α).comp (homogeneousSubspace B α).subtypeL)
    (ContinuousLinearMap.ext fun ⟨f, hf⟩ ↦ Subtype.ext <| by
      change (monomial B α (f.coeff α) : WeightedFormalSeries B) = f
      exact ((mem_homogeneousSubspace_iff_eq_monomial B α).mp hf).symm)
    (ContinuousLinearMap.ext fun x ↦ by simp)

@[simp]
theorem coe_homogeneousEquiv_apply (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ) (x : H) :
    ((homogeneousEquiv B α x : homogeneousSubspace B α) : WeightedFormalSeries B) =
      monomial B α x := rfl

@[simp]
theorem homogeneousEquiv_symm_apply (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (α : Fin d → ℕ)
    (u : homogeneousSubspace B α) :
    (homogeneousEquiv B α).symm u = (u : WeightedFormalSeries B).coeff α := rfl

/-- Orthogonal projection of `f` onto `homogeneousSubspace B α` equals `monomial B α (f.coeff α)`.
-/
theorem starProjection_homogeneousSubspace_apply (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (α : Fin d → ℕ) (f : WeightedFormalSeries B) :
    (homogeneousSubspace B α).starProjection f = monomial B α (f.coeff α) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (monomial_mem_homogeneousSubspace B α (f.coeff α)) fun w hw ↦ ?_
  obtain ⟨y, rfl⟩ := (mem_homogeneousSubspace_iff B α).mp hw
  rw [inner_sub_left, inner_monomial_right, inner_monomial_monomial, ite_eq_left_iff.mpr (by simp),
    sub_self]

@[simp]
theorem starProjection_homogeneousSubspace_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (α β : Fin d → ℕ) (x : H) :
    (homogeneousSubspace B α).starProjection (monomial B β x) =
      if α = β then monomial B α x else 0 := by
  rw [starProjection_homogeneousSubspace_apply, monomial_coeff]
  by_cases h : α = β
  · subst h; simp
  · simp [h]

theorem orthogonalProjectionOnto_homogeneousSubspace_apply (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (α : Fin d → ℕ) (f : WeightedFormalSeries B) :
    (homogeneousSubspace B α).orthogonalProjectionOnto f = homogeneousEquiv B α (f.coeff α) := by
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, starProjection_homogeneousSubspace_apply,
    coe_homogeneousEquiv_apply]

/-- Distinct homogeneous subspaces are pairwise orthogonal. -/
theorem isOrtho_homogeneousSubspace (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) {α β : Fin d → ℕ}
    (h : α ≠ β) : (homogeneousSubspace B α).IsOrtho (homogeneousSubspace B β) := by
  intro u hu v hv
  obtain ⟨x, rfl⟩ := (mem_homogeneousSubspace_iff B α).mp hu
  obtain ⟨y, rfl⟩ := (mem_homogeneousSubspace_iff B β).mp hv
  rw [inner_monomial_monomial, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h.symm)]

/-- The family of homogeneous subspaces `{mathcal H_\alpha}` forms an orthogonal family. -/
theorem orthogonalFamily_homogeneousSubspace (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) :
    OrthogonalFamily ℂ (fun α ↦ ↥(homogeneousSubspace B α))
      (fun α ↦ (homogeneousSubspace B α).subtypeₗᵢ) :=
  fun _ _ h u v ↦ (isOrtho_homogeneousSubspace B h).inner_eq u.2 v.2

/-- Orthogonal decomposition $\mathcal{H}^2(\mathscr{B}) = \bigoplus_{\alpha \in \mathbb{N}^d}
\mathcal{H}_\alpha$. -/
theorem hasSum_starProjection_homogeneousSubspace (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (f : WeightedFormalSeries B) :
    HasSum (fun α ↦ (homogeneousSubspace B α).starProjection f) f := by
  simpa only [starProjection_homogeneousSubspace_apply] using hasSum_monomial_coeff f

end SeriesAPI
end WeightedFormalSeries
end WeightedFormalSeries

/-! ### Coordinate multiplication $\mathscr{M}_z$, unitary model, and adjoint/block invertibility -/

section FormalCoordMul
variable {d : ℕ} {H : Type*} [Zero H]

/-- Formal coordinate multiplication by `z_j` on coefficient multisequences: shifts index `α` to
`α - ε_j` when `α j ≠ 0`, and evaluates to `0` when `α j = 0`. -/
@[expose] def formalCoordMul (j : Fin d) (c : (Fin d → ℕ) → H) (α : Fin d → ℕ) : H :=
  if α j = 0 then 0 else c (α - Pi.single j 1)

/-- Definitional unfolding of `InnerProductSpace.formalCoordMul`. -/
theorem formalCoordMul_def (j : Fin d) (c : (Fin d → ℕ) → H) (α : Fin d → ℕ) :
    formalCoordMul j c α = if α j = 0 then 0 else c (α - Pi.single j 1) := rfl

@[simp] theorem formalCoordMul_apply_zero (j : Fin d) (c : (Fin d → ℕ) → H) {α : Fin d → ℕ}
    (h : α j = 0) : formalCoordMul j c α = 0 := by simp [formalCoordMul_def, h]

@[simp] theorem formalCoordMul_apply_ne_zero (j : Fin d) (c : (Fin d → ℕ) → H) {α : Fin d → ℕ}
    (h : α j ≠ 0) : formalCoordMul j c α = c (α - Pi.single j 1) := by simp [formalCoordMul_def, h]

theorem formalCoordMul_add_single (j : Fin d) (c : (Fin d → ℕ) → H) (α : Fin d → ℕ) :
    formalCoordMul j c (α + Pi.single j 1) = c α := by
  rw [formalCoordMul_apply_ne_zero j c (add_single_ne_zero α j), add_single_sub_single]
end FormalCoordMul

section CoordMul

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Predicate asserting that coordinate multiplication by `z_j` defines a bounded linear operator
on `WeightedFormalSeries B` for every coordinate `j : Fin d`. -/
@[expose]
def IsBoundedCoordMul (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) : Prop :=
  ∀ j : Fin d, ∃ T : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B,
    ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
      (T f).coeff α = formalCoordMul j f.coeff α

/-- Definitional unfolding of `InnerProductSpace.IsBoundedCoordMul`. -/
theorem isBoundedCoordMul_def (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) :
    IsBoundedCoordMul B ↔
      ∀ j : Fin d, ∃ T : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B,
        ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
          (T f).coeff α = formalCoordMul j f.coeff α := Iff.rfl

@[simp, grind =]
theorem isBoundedCoordMul_iff (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) :
    IsBoundedCoordMul B ↔
      ∀ j : Fin d, ∃ T : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B,
        ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
          (T f).coeff α = formalCoordMul j f.coeff α := Iff.rfl

/-- Norm-supremum characterization of boundedness of coordinate multiplication on
`WeightedFormalSeries B`. -/
theorem isBoundedCoordMul_iff_bddAbove (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) :
    IsBoundedCoordMul B ↔ ∀ j : Fin d,
      BddAbove (Set.range fun α : Fin d → ℕ ↦
        ‖(B (α + Pi.single j 1) : H →L[ℂ] H) ∘L ((B α).symm : H →L[ℂ] H)‖) := by
  constructor
  · intro hB j
    obtain ⟨T, hT⟩ := hB j
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨α, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    let f : WeightedFormalSeries B := WeightedFormalSeries.monomial B α ((B α).symm y)
    have hTf : T f = WeightedFormalSeries.monomial B (α + Pi.single j 1) ((B α).symm y) := by
      ext β
      rw [hT f β, WeightedFormalSeries.monomial_coeff, WeightedFormalSeries.monomial_coeff]
      exact single_shift_eq_single j α β (fun _ v ↦ v) (fun _ ↦ rfl) ((B α).symm y)
    have hnormf : ‖f‖ = ‖y‖ := by
      dsimp [f]; rw [WeightedFormalSeries.norm_monomial, ContinuousLinearEquiv.apply_symm_apply]
    have hnormTf :
        ‖(B (α + Pi.single j 1) : H →L[ℂ] H) (((B α).symm : H →L[ℂ] H) y)‖ = ‖T f‖ := by
      rw [hTf, WeightedFormalSeries.norm_monomial]; rfl
    calc ‖((B (α + Pi.single j 1) : H →L[ℂ] H) ∘L ((B α).symm : H →L[ℂ] H)) y‖
        = ‖(B (α + Pi.single j 1) : H →L[ℂ] H) (((B α).symm : H →L[ℂ] H) y)‖ := rfl
      _ = ‖T f‖ := hnormTf
      _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
      _ = ‖T‖ * ‖y‖ := by rw [hnormf]
  · intro hbdd j
    let W : (Fin d → ℕ) → (H →L[ℂ] H) :=
      fun α ↦ (B (α + Pi.single j 1) : H →L[ℂ] H) ∘L ((B α).symm : H →L[ℂ] H)
    let U : WeightedFormalSeries B ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℕ ↦ H) 2 :=
      WeightedFormalSeries.toLpIso B
    let T : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B :=
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L
        lpShift j W (hbdd j) ∘L U.toLinearIsometry.toContinuousLinearMap
    refine ⟨T, fun f α ↦ ?_⟩
    have hT : (T f).coeff α = (B α).symm ((lpShift j W (hbdd j) (U f)) α) := rfl
    rw [hT, lpShift_apply]
    by_cases hα : α j = 0
    · simp [hα]
    · simp only [hα, ↓reduceIte, formalCoordMul_apply_ne_zero j _ hα]
      have hW : W (α - Pi.single j 1) (U f (α - Pi.single j 1)) =
          B (α - Pi.single j 1 + Pi.single j 1) (f.coeff (α - Pi.single j 1)) := by
        change (B (α - Pi.single j 1 + Pi.single j 1)
          ((B (α - Pi.single j 1)).symm (B (α - Pi.single j 1) (f.coeff (α - Pi.single j 1))))) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [hW, sub_single_add_single hα, ContinuousLinearEquiv.symm_apply_apply]

/-- The bounded $d$-tuple of coordinate multiplication operators $\mathscr{M}_z =
(\mathscr{M}_{z_1}, \ldots, \mathscr{M}_{z_d})$ on `WeightedFormalSeries B`. -/
@[expose]
def coordMulTuple (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B) :
    Fin d → (WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B) :=
  fun j ↦ (hB j).choose

/-- Definitional unfolding of `InnerProductSpace.coordMulTuple`. -/
theorem coordMulTuple_def (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) : coordMulTuple B hB j = (hB j).choose := rfl

@[simp]
theorem coordMulTuple_coeff (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (f : WeightedFormalSeries B) (α : Fin d → ℕ) :
    (coordMulTuple B hB j f).coeff α = formalCoordMul j f.coeff α :=
  (hB j).choose_spec f α

/-- Uniqueness characterization of `coordMulTuple B hB j`. -/
theorem coordMulTuple_eq (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B) (j : Fin d)
    {T : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B}
    (hT : ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
      (T f).coeff α = formalCoordMul j f.coeff α) :
    T = coordMulTuple B hB j := by
  ext f α; rw [hT f α, coordMulTuple_coeff]

@[simp]
theorem coordMulTuple_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (α : Fin d → ℕ) (x : H) :
    coordMulTuple B hB j (WeightedFormalSeries.monomial B α x) =
      WeightedFormalSeries.monomial B (α + Pi.single j 1) x := by
  ext β
  rw [coordMulTuple_coeff, WeightedFormalSeries.monomial_coeff,
    WeightedFormalSeries.monomial_coeff]
  exact single_shift_eq_single j α β (fun _ v ↦ v) (fun _ ↦ rfl) x

/-- The coordinate multiplication operators on `WeightedFormalSeries B` pairwise commute. -/
theorem commute_coordMulTuple (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (i j : Fin d) :
    Commute (coordMulTuple B hB i) (coordMulTuple B hB j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  rw [Commute, SemiconjBy]
  ext f α
  change (coordMulTuple B hB i (coordMulTuple B hB j f)).coeff α =
    (coordMulTuple B hB j (coordMulTuple B hB i f)).coeff α
  rw [coordMulTuple_coeff, coordMulTuple_coeff]
  by_cases hi : α i = 0
  · by_cases hj : α j = 0
    · simp [hi, hj]
    · have hsub : (α - (Pi.single j 1 : Fin d → ℕ)) i = 0 := by
        rw [sub_single_apply_ne α hij, hi]
      simp [hi, hj, hsub]
  · by_cases hj : α j = 0
    · have hsub : (α - (Pi.single i 1 : Fin d → ℕ)) j = 0 := by
        rw [sub_single_apply_ne α (Ne.symm hij), hj]
      simp [hi, hj, hsub]
    · have hsub_i : (α - (Pi.single i 1 : Fin d → ℕ)) j ≠ 0 := by
        rw [sub_single_apply_ne α (Ne.symm hij)]; exact hj
      have hsub_j : (α - (Pi.single j 1 : Fin d → ℕ)) i ≠ 0 := by
        rw [sub_single_apply_ne α hij]; exact hi
      rw [formalCoordMul_apply_ne_zero i _ hi, formalCoordMul_apply_ne_zero j _ hj,
        coordMulTuple_coeff, coordMulTuple_coeff, formalCoordMul_apply_ne_zero j _ hsub_i,
        formalCoordMul_apply_ne_zero i _ hsub_j, sub_single_comm α i j]

end CoordMul

section TruncIdx

private def truncIdx {d : ℕ} (α : Fin d → ℕ) (k : ℕ) : Fin d → ℕ :=
  fun i ↦ if (i : ℕ) < k then α i else 0

private lemma truncIdx_full {d : ℕ} (α : Fin d → ℕ) : truncIdx α d = α := by
  ext i; simp [truncIdx, i.isLt]

private lemma truncIdx_succ {d : ℕ} (α : Fin d → ℕ) {k : ℕ} (hk : k < d) :
    truncIdx α (k + 1) = truncIdx α k + (α ⟨k, hk⟩) • (Pi.single ⟨k, hk⟩ 1 : Fin d → ℕ) := by
  ext i
  simp only [truncIdx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
  · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hik.ne (congrArg Fin.val h)
    simp [hik, Nat.lt_succ_of_lt hik, hne]
  · have heq : i = ⟨k, hk⟩ := Fin.ext hik; subst heq; simp
  · have h1 : ¬ (i : ℕ) < k + 1 := by omega
    have h2 : ¬ (i : ℕ) < k := by omega
    have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hik.ne' (congrArg Fin.val h)
    simp [h1, h2, hne]

private lemma truncIdx_add_single_of_le {d : ℕ} (α : Fin d → ℕ) {j : Fin d} {k : ℕ}
    (hk : k ≤ (j : ℕ)) :
    truncIdx (α + (Pi.single j 1 : Fin d → ℕ)) k = truncIdx α k := by
  ext i; simp only [truncIdx]
  split_ifs with hi
  · have hij : i ≠ j := fun h ↦ by omega
    simp [hij]
  · rfl

private lemma truncIdx_add_single_of_gt {d : ℕ} (α : Fin d → ℕ) {j : Fin d} {k : ℕ}
    (hk : (j : ℕ) < k) :
    truncIdx (α + (Pi.single j 1 : Fin d → ℕ)) k =
      truncIdx α k + (Pi.single j 1 : Fin d → ℕ) := by
  ext i; simp only [truncIdx, Pi.add_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp [hk]
  · simp [hij]

end TruncIdx

section MomentModel

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def stepProd (A : OperatorMultishiftWeights d H) (j : Fin d) (α : Fin d → ℕ) :
    ℕ → (H ≃L[ℂ] H)
  | 0 => ContinuousLinearEquiv.refl ℂ H
  | n + 1 => (stepProd A j α n).trans (A.weight j (α + n • (Pi.single j 1 : Fin d → ℕ)))

private lemma stepProd_comm (A : OperatorMultishiftWeights d H) (i j : Fin d) (α : Fin d → ℕ)
    (n : ℕ) :
    (A.weight i α).trans (stepProd A j (α + (Pi.single i 1 : Fin d → ℕ)) n) =
      (stepProd A j α n).trans (A.weight i (α + n • (Pi.single j 1 : Fin d → ℕ))) := by
  induction n with
  | zero =>
    rw [stepProd, zero_smul, add_zero]
    exact ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
  | succ n ih =>
    have hstep := A.comm_step i j (α + n • (Pi.single j 1 : Fin d → ℕ))
    have hstep' :
        (A.weight i (α + n • (Pi.single j 1 : Fin d → ℕ))).trans
          (A.weight j (α + (Pi.single i 1 : Fin d → ℕ) + n • (Pi.single j 1 : Fin d → ℕ))) =
        (A.weight j (α + n • (Pi.single j 1 : Fin d → ℕ))).trans
          (A.weight i (α + (n + 1) • (Pi.single j 1 : Fin d → ℕ))) := by
      ext x
      have hx := DFunLike.congr_fun hstep x
      have hcomm1 : α + (Pi.single i 1 : Fin d → ℕ) + n • (Pi.single j 1 : Fin d → ℕ) =
          α + n • (Pi.single j 1 : Fin d → ℕ) + (Pi.single i 1 : Fin d → ℕ) :=
        add_right_comm _ _ _
      have hcomm2 : α + (n + 1) • (Pi.single j 1 : Fin d → ℕ) =
          α + n • (Pi.single j 1 : Fin d → ℕ) + (Pi.single j 1 : Fin d → ℕ) := by
        rw [add_smul, one_smul, add_assoc]
      rw [hcomm1, hcomm2]
      exact hx.symm
    have hassoc : ∀ (a b c : H ≃L[ℂ] H), a.trans (b.trans c) = (a.trans b).trans c :=
      fun _ _ _ ↦ ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
    change (A.weight i α).trans
        ((stepProd A j (α + (Pi.single i 1 : Fin d → ℕ)) n).trans
          (A.weight j (α + (Pi.single i 1 : Fin d → ℕ) + n • (Pi.single j 1 : Fin d → ℕ)))) =
      ((stepProd A j α n).trans
        (A.weight j (α + n • (Pi.single j 1 : Fin d → ℕ)))).trans
          (A.weight i (α + (n + 1) • (Pi.single j 1 : Fin d → ℕ)))
    rw [hassoc, ih, ← hassoc, hstep', hassoc]

private def momentAux (A : OperatorMultishiftWeights d H) : ℕ → (Fin d → ℕ) → (H ≃L[ℂ] H)
  | 0, _ => ContinuousLinearEquiv.refl ℂ H
  | k + 1, α =>
    if h : k < d then
      (momentAux A k α).trans (stepProd A ⟨k, h⟩ (truncIdx α k) (α ⟨k, h⟩))
    else
      momentAux A k α

private lemma momentAux_zero (A : OperatorMultishiftWeights d H) (k : ℕ) :
    momentAux A k 0 = ContinuousLinearEquiv.refl ℂ H := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [momentAux]
    split_ifs with hk
    · rw [ih]; exact ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
    · exact ih

private lemma momentAux_add_single_of_le (A : OperatorMultishiftWeights d H) (α : Fin d → ℕ)
    {j : Fin d} {k : ℕ} (hk : k ≤ (j : ℕ)) :
    momentAux A k (α + (Pi.single j 1 : Fin d → ℕ)) = momentAux A k α := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [momentAux]
    split_ifs with hkd
    · have hk_lt : k < (j : ℕ) := Nat.lt_of_succ_le hk
      have hne : (⟨k, hkd⟩ : Fin d) ≠ j := fun h ↦ hk_lt.ne (congrArg Fin.val h)
      rw [ih hk_lt.le, truncIdx_add_single_of_le α hk_lt.le]; simp [hne]
    · exact ih (Nat.le_of_succ_le hk)

private lemma momentAux_add_single_of_gt (A : OperatorMultishiftWeights d H) (α : Fin d → ℕ)
    {j : Fin d} {k : ℕ} (hk : (j : ℕ) < k) (hkd : k ≤ d) :
    momentAux A k (α + (Pi.single j 1 : Fin d → ℕ)) =
      (momentAux A k α).trans (A.weight j (truncIdx α k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk_lt_d : k < d := Nat.lt_of_succ_le hkd
    have hL : momentAux A (k + 1) (α + (Pi.single j 1 : Fin d → ℕ)) =
        (momentAux A k (α + (Pi.single j 1 : Fin d → ℕ))).trans
          (stepProd A ⟨k, hk_lt_d⟩ (truncIdx (α + (Pi.single j 1 : Fin d → ℕ)) k)
            ((α + (Pi.single j 1 : Fin d → ℕ)) ⟨k, hk_lt_d⟩)) := by
      dsimp [momentAux]; split_ifs; rfl
    have hR : momentAux A (k + 1) α =
        (momentAux A k α).trans (stepProd A ⟨k, hk_lt_d⟩ (truncIdx α k) (α ⟨k, hk_lt_d⟩)) := by
      dsimp [momentAux]; split_ifs; rfl
    have hassoc : ∀ (a b c : H ≃L[ℂ] H), a.trans (b.trans c) = (a.trans b).trans c :=
      fun _ _ _ ↦ ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
    rw [hL, hR]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hjk | hjk
    · have hne : j ≠ ⟨k, hk_lt_d⟩ := fun h ↦ hjk.ne (congrArg Fin.val h)
      have hcoord : (α + (Pi.single j 1 : Fin d → ℕ)) ⟨k, hk_lt_d⟩ = α ⟨k, hk_lt_d⟩ := by
        simp [hne.symm]
      rw [ih hjk hk_lt_d.le, truncIdx_add_single_of_gt α hjk, hcoord,
        ← hassoc, stepProd_comm, hassoc, ← truncIdx_succ α hk_lt_d]
    · have hj_eq : (⟨k, hk_lt_d⟩ : Fin d) = j := Fin.ext hjk.symm
      rw [momentAux_add_single_of_le A α hjk.ge, truncIdx_add_single_of_le α hjk.ge, hj_eq,
        Pi.add_apply, Pi.single_eq_same, stepProd, hassoc]
      congr 1; rw [truncIdx_succ α hk_lt_d, hj_eq]

/-- Moment weights `B_\alpha` associated with an operator-valued multishift `A`, satisfying
`B_0 = I` and `B_{\alpha + \varepsilon_j} = A^{(j)}_\alpha B_\alpha`. -/
def momentWeights (A : OperatorMultishiftWeights d H) (α : Fin d → ℕ) : H ≃L[ℂ] H :=
  momentAux A d α

@[simp]
theorem momentWeights_zero (A : OperatorMultishiftWeights d H) :
    momentWeights A 0 = ContinuousLinearEquiv.refl ℂ H := by
  exact momentAux_zero A d

/-- Recursion identity `momentWeights A (α + ε_j) = (momentWeights A α).trans (A.weight j α)`. -/
theorem momentWeights_add_single (A : OperatorMultishiftWeights d H) (α : Fin d → ℕ) (j : Fin d) :
    momentWeights A (α + Pi.single j 1) = (momentWeights A α).trans (A.weight j α) := by
  dsimp [momentWeights]
  rw [momentAux_add_single_of_gt A α j.isLt le_rfl, truncIdx_full]

/-- Operator-composition form of the moment recursion
`B_{\alpha + \varepsilon_j} = A^{(j)}_\alpha \circ B_\alpha`. -/
theorem toContinuousLinearMap_momentWeights_add_single (A : OperatorMultishiftWeights d H)
    (α : Fin d → ℕ) (j : Fin d) :
    (momentWeights A (α + Pi.single j 1) : H →L[ℂ] H) =
      (A.weight j α : H →L[ℂ] H) ∘L (momentWeights A α : H →L[ℂ] H) := by
  rw [momentWeights_add_single]
  rfl

/-- Coordinate multiplication is bounded on `WeightedFormalSeries (momentWeights A)`. -/
theorem isBoundedCoordMul_momentWeights (A : OperatorMultishiftWeights d H) :
    IsBoundedCoordMul (momentWeights A) := by
  rw [isBoundedCoordMul_iff_bddAbove]
  intro j
  have heq : (fun α : Fin d → ℕ ↦
      ‖(momentWeights A (α + Pi.single j 1) : H →L[ℂ] H) ∘L
        ((momentWeights A α).symm : H →L[ℂ] H)‖) =
      fun α : Fin d → ℕ ↦ ‖(A.weight j α : H →L[ℂ] H)‖ := by
    funext α
    rw [toContinuousLinearMap_momentWeights_add_single, ContinuousLinearMap.comp_assoc]
    have hid : (momentWeights A α : H →L[ℂ] H) ∘L ((momentWeights A α).symm : H →L[ℂ] H) =
        ContinuousLinearMap.id ℂ H := by
      ext x; simp
    rw [hid, ContinuousLinearMap.comp_id]
  rw [heq]
  exact A.bdd_norm j

/-- An operator-valued multishift on $\ell^2_H(\mathbb{N}^d)$ is unitarily equivalent to the
coordinate multiplication tuple on $\mathcal{H}^2(\mathscr{B})$ for `B = momentWeights A`. -/
theorem areUnitarilyEquivalentTuple_multishiftTuple (A : OperatorMultishiftWeights d H) :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple
      (multishiftTuple A)
      (coordMulTuple (momentWeights A) (isBoundedCoordMul_momentWeights A)) := by
  let U : lp (fun _ : Fin d → ℕ ↦ H) 2 ≃ₗᵢ[ℂ] WeightedFormalSeries (momentWeights A) :=
    (WeightedFormalSeries.toLpIso (momentWeights A)).symm
  refine ⟨U, fun j ↦ ?_⟩
  ext x α
  change (U (multishiftTuple A j x)).coeff α =
    (coordMulTuple (momentWeights A) (isBoundedCoordMul_momentWeights A) j (U x)).coeff α
  rw [coordMulTuple_coeff]
  have hUcoeff : ∀ y : lp (fun _ : Fin d → ℕ ↦ H) 2, ∀ γ : Fin d → ℕ,
      (U y).coeff γ = (momentWeights A γ).symm (y γ) := fun _ _ ↦ rfl
  rw [hUcoeff, multishiftTuple_apply]
  by_cases hα : α j = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte, formalCoordMul_apply_ne_zero j _ hα, hUcoeff]
    let β : Fin d → ℕ := α - Pi.single j 1
    have hαβ : α = β + (Pi.single j 1 : Fin d → ℕ) := (sub_single_add_single hα).symm
    conv_lhs => rw [hαβ]
    rw [momentWeights_add_single A β j, ContinuousLinearEquiv.symm_trans_apply,
      add_single_sub_single, ContinuousLinearEquiv.symm_apply_apply]

end MomentModel

section GramOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The invertible Gram operator `T^* T : H ≃L[ℂ] H` associated with a continuous linear
equivalence `T : H ≃L[ℂ] H`. -/
@[expose] def gramOp (T : H ≃L[ℂ] H) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.equivOfInverse'
    ((T : H →L[ℂ] H).adjoint ∘L (T : H →L[ℂ] H))
    ((T.symm : H →L[ℂ] H) ∘L (T.symm : H →L[ℂ] H).adjoint)
    (ContinuousLinearMap.ext fun x ↦ by
      have hadj : ((T.symm : H →L[ℂ] H) ∘L (T : H →L[ℂ] H)).adjoint =
          ContinuousLinearMap.id ℂ H := by
        have hcomp : (T.symm : H →L[ℂ] H) ∘L (T : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
          ext y; simp
        rw [hcomp, ContinuousLinearMap.adjoint_id]
      change (T : H →L[ℂ] H).adjoint ((T : H →L[ℂ] H)
          ((T.symm : H →L[ℂ] H) ((T.symm : H →L[ℂ] H).adjoint x))) = x
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp, hadj,
        ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun x ↦ by
      have hadj : (T.symm : H →L[ℂ] H).adjoint ∘L (T : H →L[ℂ] H).adjoint =
          ContinuousLinearMap.id ℂ H := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have hcomp : (T : H →L[ℂ] H) ∘L (T.symm : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
          ext y; simp
        rw [hcomp, ContinuousLinearMap.adjoint_id]
      change (T.symm : H →L[ℂ] H) (((T.symm : H →L[ℂ] H).adjoint ∘L
          (T : H →L[ℂ] H).adjoint) ((T : H →L[ℂ] H) x)) = x
      rw [hadj, ContinuousLinearMap.id_apply]
      simp)

theorem gramOp_coe (T : H ≃L[ℂ] H) :
    (gramOp T : H →L[ℂ] H) = (T : H →L[ℂ] H).adjoint ∘L (T : H →L[ℂ] H) := rfl
theorem gramOp_coe_star (T : H ≃L[ℂ] H) :
    (gramOp T : H →L[ℂ] H) = star (T : H →L[ℂ] H) * (T : H →L[ℂ] H) := rfl
@[simp] theorem gramOp_apply (T : H ≃L[ℂ] H) (x : H) :
    gramOp T x = (T : H →L[ℂ] H).adjoint (T x) := rfl
theorem gramOp_symm_coe (T : H ≃L[ℂ] H) :
    ((gramOp T).symm : H →L[ℂ] H) = (T.symm : H →L[ℂ] H) ∘L (T.symm : H →L[ℂ] H).adjoint := rfl
theorem inner_gramOp (T : H ≃L[ℂ] H) (x y : H) : ⟪gramOp T x, y⟫_ℂ = ⟪T x, T y⟫_ℂ := by
  rw [gramOp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
theorem inner_right_gramOp (T : H ≃L[ℂ] H) (x y : H) : ⟪x, gramOp T y⟫_ℂ = ⟪T x, T y⟫_ℂ := by
  rw [gramOp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

end GramOp

section Lemma21

variable {d : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint of coordinate multiplication `M_{z_j}` acting on monomials `x z^\alpha`. -/
theorem coordMulTuple_adjoint_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (j : Fin d) (α : Fin d → ℕ) (x : H) :
    (coordMulTuple B hB j).adjoint (WeightedFormalSeries.monomial B α x) =
      if α j = 0 then 0
      else WeightedFormalSeries.monomial B (α - Pi.single j 1)
        ((gramOp (B (α - Pi.single j 1))).symm (gramOp (B α) x)) := by
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WeightedFormalSeries.inner_monomial_right,
    coordMulTuple_coeff]
  by_cases hα : α j = 0
  · simp [hα]
  · simp only [hα, ↓reduceIte, formalCoordMul_apply_ne_zero j _ hα,
      WeightedFormalSeries.inner_monomial_right]
    rw [← inner_right_gramOp (B (α - Pi.single j 1)), ContinuousLinearEquiv.apply_symm_apply,
      inner_right_gramOp (B α)]

@[simp]
theorem coordMulTuple_adjoint_monomial_zero (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (j : Fin d) {α : Fin d → ℕ} (hα : α j = 0) (x : H) :
    (coordMulTuple B hB j).adjoint (WeightedFormalSeries.monomial B α x) = 0 := by
  rw [coordMulTuple_adjoint_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd hα h)]

theorem coordMulTuple_adjoint_monomial_ne_zero (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (j : Fin d) {α : Fin d → ℕ} (hα : α j ≠ 0) (x : H) :
    (coordMulTuple B hB j).adjoint (WeightedFormalSeries.monomial B α x) =
      WeightedFormalSeries.monomial B (α - Pi.single j 1)
        ((gramOp (B (α - Pi.single j 1))).symm (gramOp (B α) x)) := by
  rw [coordMulTuple_adjoint_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]

@[simp]
theorem coordMulTuple_adjoint_monomial_add_single (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (j : Fin d) (α : Fin d → ℕ) (x : H) :
    (coordMulTuple B hB j).adjoint (WeightedFormalSeries.monomial B (α + Pi.single j 1) x) =
      WeightedFormalSeries.monomial B α
        ((gramOp (B α)).symm (gramOp (B (α + Pi.single j 1)) x)) := by
  rw [coordMulTuple_adjoint_monomial_ne_zero B hB j (add_single_ne_zero α j),
    add_single_sub_single]

/-- Compressed coordinate multiplication
`P_{\mathcal{H}_{\alpha + \varepsilon_j}} \mathscr{M}_{z_j}|_{\mathcal{H}_\alpha}`
mapping `homogeneousSubspace B α` to `homogeneousSubspace B (α + Pi.single j 1)`. -/
@[expose]
def homogeneousCoordMul (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (α : Fin d → ℕ) :
    WeightedFormalSeries.homogeneousSubspace B α →L[ℂ]
      WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1) :=
  (WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1)).orthogonalProjectionOnto ∘L
    coordMulTuple B hB j ∘L
      (WeightedFormalSeries.homogeneousSubspace B α).subtypeL

/-- Definitional unfolding of `InnerProductSpace.homogeneousCoordMul`. -/
theorem homogeneousCoordMul_def (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (α : Fin d → ℕ) :
    homogeneousCoordMul B hB j α =
      (WeightedFormalSeries.homogeneousSubspace B
          (α + Pi.single j 1)).orthogonalProjectionOnto ∘L
        coordMulTuple B hB j ∘L
          (WeightedFormalSeries.homogeneousSubspace B α).subtypeL :=
  rfl

theorem homogeneousCoordMul_apply (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (α : Fin d → ℕ) (u : WeightedFormalSeries.homogeneousSubspace B α) :
    homogeneousCoordMul B hB j α u =
      WeightedFormalSeries.homogeneousEquiv B (α + Pi.single j 1)
        ((u : WeightedFormalSeries B).coeff α) := by
  apply Subtype.ext
  rw [homogeneousCoordMul_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_orthogonalProjectionOnto_apply]
  have hu : (u : WeightedFormalSeries B) =
      WeightedFormalSeries.monomial B α ((u : WeightedFormalSeries B).coeff α) :=
    (WeightedFormalSeries.mem_homogeneousSubspace_iff_eq_monomial B α).mp u.2
  conv_lhs => rw [hu, coordMulTuple_monomial]
  rw [WeightedFormalSeries.starProjection_homogeneousSubspace_monomial,
    ite_eq_left_iff.mpr (by simp), WeightedFormalSeries.coe_homogeneousEquiv_apply]

/-- The bounded invertible linear equivalence realizing `homogeneousCoordMul B hB j α`. -/
@[expose]
def homogeneousCoordMulEquiv (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (α : Fin d → ℕ) :
    WeightedFormalSeries.homogeneousSubspace B α ≃L[ℂ]
      WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1) :=
  ContinuousLinearEquiv.equivOfInverse'
    (homogeneousCoordMul B hB j α)
    (((WeightedFormalSeries.homogeneousEquiv B α :
        H →L[ℂ] WeightedFormalSeries.homogeneousSubspace B α)) ∘L
      ((WeightedFormalSeries.homogeneousEquiv B (α + Pi.single j 1)).symm :
        WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1) →L[ℂ] H))
    (ContinuousLinearMap.ext fun v ↦ Subtype.ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, homogeneousCoordMul_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        WeightedFormalSeries.coe_homogeneousEquiv_apply,
        WeightedFormalSeries.homogeneousEquiv_symm_apply,
        WeightedFormalSeries.coe_homogeneousEquiv_apply,
        WeightedFormalSeries.monomial_coeff_self, ContinuousLinearMap.id_apply]
      exact ((WeightedFormalSeries.mem_homogeneousSubspace_iff_eq_monomial B
        (α + Pi.single j 1)).mp v.2).symm)
    (ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, homogeneousCoordMul_apply,
        WeightedFormalSeries.coe_homogeneousEquiv_apply,
        WeightedFormalSeries.homogeneousEquiv_symm_apply,
        WeightedFormalSeries.coe_homogeneousEquiv_apply,
        WeightedFormalSeries.monomial_coeff_self, ContinuousLinearMap.id_apply]
      exact ((WeightedFormalSeries.mem_homogeneousSubspace_iff_eq_monomial B α).mp u.2).symm)

/-- The underlying continuous linear map of `homogeneousCoordMulEquiv B hB j α` equals
`homogeneousCoordMul B hB j α`. -/
theorem toContinuousLinearMap_homogeneousCoordMulEquiv (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (j : Fin d) (α : Fin d → ℕ) :
    (homogeneousCoordMulEquiv B hB j α :
      WeightedFormalSeries.homogeneousSubspace B α →L[ℂ]
        WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1)) =
      homogeneousCoordMul B hB j α :=
  rfl

/-- Compressed coordinate multiplication `P_{\mathcal{H}_{\alpha + \varepsilon_j}}
\mathscr{M}_{z_j}|_{\mathcal{H}_\alpha}` is bounded and invertible. -/
theorem homogeneousCoordMul_isUnit (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (j : Fin d) (α : Fin d → ℕ) :
    ∃ e : WeightedFormalSeries.homogeneousSubspace B α ≃L[ℂ]
        WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1),
      (e : WeightedFormalSeries.homogeneousSubspace B α →L[ℂ]
        WeightedFormalSeries.homogeneousSubspace B (α + Pi.single j 1)) =
        homogeneousCoordMul B hB j α :=
  ⟨homogeneousCoordMulEquiv B hB j α, toContinuousLinearMap_homogeneousCoordMulEquiv B hB j α⟩

end Lemma21

end InnerProductSpace

end Papers.arxiv_2401_12144
