module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Paupa, Piotr M. Sołtan,
   "Invariants of the quantum graph of the partial trace", arXiv:2408.16858 (v1),
   https://arxiv.org/abs/2408.16858v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_16858.OperatorSystemGraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantum Graph Invariants: Independence Number, Zero-Error Capacity, and Lovász Functions

This module formalizes the four numerical invariants of a quantum graph (operator subsystem
$S \subset B(\mathscr{H})$ on a finite-dimensional complex Hilbert space $\mathscr{H}$) from
Section 1 of Wojciech Paupa and Piotr M. Sołtan, *Invariants of the quantum graph of the partial
trace* (`arXiv:2408.16858v1`), under standard Lean axioms:

1. **Iterated tensor powers and strong powers** (`iterTensorPos`, `strongPowerPos`,
   `iterTensorPosAddEquiv`, `strongPowerPos_add`).
2. **Independence number** $\alpha(S)$ (`IsIndependentSet`, `independenceNumber`,
   `isGreatest_independenceNumber`, `independenceNumber_strongProduct_ge`).
3. **Zero-error capacity** $C_0(S)$ (`zeroErrorCapacity`, `tendsto_zeroErrorCapacity`).
4. **Lovász function** $\vartheta(S)$ (`lovaszThetaSet`, `lovaszTheta`, `isGreatest_lovaszTheta`,
   `lovaszTheta_strongProduct_top_comm`).
5. **Quantum Lovász function** $\tilde{\vartheta}(S)$ (`quantumLovaszTheta`).

## Main declarations

- `Papers.arxiv_2408_16858.iterTensorPos`
- `Papers.arxiv_2408_16858.strongPowerPos`
- `Papers.arxiv_2408_16858.IsIndependentSet`
- `Papers.arxiv_2408_16858.independenceNumber`
- `Papers.arxiv_2408_16858.zeroErrorCapacity`
- `Papers.arxiv_2408_16858.tendsto_zeroErrorCapacity`
- `Papers.arxiv_2408_16858.lovaszThetaSet`
- `Papers.arxiv_2408_16858.lovaszTheta`
- `Papers.arxiv_2408_16858.isGreatest_lovaszTheta`
- `Papers.arxiv_2408_16858.quantumLovaszTheta`

## Source correspondence

- `main.tex`, Definition 1.1 (lines 120–136).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct Topology

universe u

/-! ### Unitary transport and Hilbert–Schmidt duality helpers -/

section UnitaryTransport

variable {H₁ H₂ H₃ H₄ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄] [FiniteDimensional ℂ H₄]

private theorem norm_conjStarAlgEquiv_le (U : H₁ ≃ₗᵢ[ℂ] H₂) (X : H₁ →L[ℂ] H₁) :
    ‖U.conjStarAlgEquiv X‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun y ↦ ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.norm_map]
  calc ‖X (U.symm y)‖ ≤ ‖X‖ * ‖U.symm y‖ := X.le_opNorm _
    _ = ‖X‖ * ‖y‖ := by rw [U.symm.norm_map]

private theorem norm_conjStarAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) (X : H₁ →L[ℂ] H₁) :
    ‖U.conjStarAlgEquiv X‖ = ‖X‖ := by
  refine le_antisymm (norm_conjStarAlgEquiv_le U X) ?_
  have heq : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv X) = X := by ext x; simp
  calc ‖X‖ = ‖U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv X)‖ := by rw [heq]
    _ ≤ ‖U.conjStarAlgEquiv X‖ := norm_conjStarAlgEquiv_le U.symm _

private theorem nonneg_conjStarAlgEquiv_of_nonneg (U : H₁ ≃ₗᵢ[ℂ] H₂) {X : H₁ →L[ℂ] H₁}
    (hX : 0 ≤ X) : 0 ≤ U.conjStarAlgEquiv X := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  rw [map_mul, map_star]; exact star_mul_self_nonneg _

private theorem nonneg_conjStarAlgEquiv_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (X : H₁ →L[ℂ] H₁) :
    0 ≤ U.conjStarAlgEquiv X ↔ 0 ≤ X := by
  refine ⟨fun h ↦ ?_, nonneg_conjStarAlgEquiv_of_nonneg U⟩
  have heq : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv X) = X := by ext x; simp
  rw [← heq]; exact nonneg_conjStarAlgEquiv_of_nonneg U.symm h

private theorem conjStarAlgEquiv_symm_eq (U : H₁ ≃ₗᵢ[ℂ] H₂) (Y : H₂ →L[ℂ] H₂) :
    (U.symm.toContinuousLinearMap ∘L Y) ∘L U.toContinuousLinearMap =
      U.symm.conjStarAlgEquiv Y := by
  ext x; simp

private theorem conjStarAlgEquiv_mem_mapOperatorSubsystem_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) (A : H₁ →L[ℂ] H₁) :
    U.conjStarAlgEquiv A ∈ mapOperatorSubsystem U S ↔ A ∈ S := by
  rw [mem_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq]
  have heq : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv A) = A := by ext x; simp
  rw [heq]

private theorem conjStarAlgEquiv_ketBra (U : H₁ ≃ₗᵢ[ℂ] H₂) (ξ η : H₁) :
    U.conjStarAlgEquiv (ketBra ξ η) = ketBra (U ξ) (U η) := by
  ext y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ketBra_apply, ketBra_apply,
    map_smul, U.inner_map_eq_flip]

private theorem hilbertSchmidtInner_conjStarAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (A B : H₁ →L[ℂ] H₁) :
    hilbertSchmidtInner (U.conjStarAlgEquiv A) (U.conjStarAlgEquiv B) =
      hilbertSchmidtInner A B := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def, ← map_star, ← map_mul]
  exact opTrace_conj_linearIsometryEquiv U (star A * B)

private theorem hilbertSchmidtInner_conjStarAlgEquiv_left (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (A : H₁ →L[ℂ] H₁) (Y : H₂ →L[ℂ] H₂) :
    hilbertSchmidtInner (U.conjStarAlgEquiv A) Y =
      hilbertSchmidtInner A (U.symm.conjStarAlgEquiv Y) := by
  have heq : U.conjStarAlgEquiv (U.symm.conjStarAlgEquiv Y) = Y := by ext y; simp
  conv_lhs => rw [← heq]
  exact hilbertSchmidtInner_conjStarAlgEquiv U A (U.symm.conjStarAlgEquiv Y)

private theorem hilbertSchmidtInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → H₁ →L[ℂ] H₁) (A : H₁ →L[ℂ] H₁) :
    hilbertSchmidtInner (∑ i ∈ s, f i) A = ∑ i ∈ s, hilbertSchmidtInner (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, hilbertSchmidtInner_add_left, ih]

private theorem exists_hilbertSchmidtInner_eq_linearMap (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] ℂ) :
    ∃ Y : H₁ →L[ℂ] H₁, ∀ A : H₁ →L[ℂ] H₁, hilbertSchmidtInner Y A = φ A := by
  let b := stdOrthonormalBasis ℂ H₁
  refine ⟨∑ i, ∑ j, star (φ (ketBra (b i) (b j))) • ketBra (b i) (b j), fun A ↦ ?_⟩
  have hL : hilbertSchmidtInner (∑ i, ∑ j, star (φ (ketBra (b i) (b j))) •
      ketBra (b i) (b j)) A = ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ * φ (ketBra (b i) (b j)) := by
    simp only [hilbertSchmidtInner_sum_left, hilbertSchmidtInner_smul_left, star_star,
      hilbertSchmidtInner_ketBra_left]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hL]
  conv_rhs => rw [eq_sum_ketBra_orthonormalBasis b b A]
  simp [map_sum, map_smul, smul_eq_mul]

private theorem hsOrthogonal_hsOrthogonal (M : Submodule ℂ (H₁ →L[ℂ] H₁)) :
    hsOrthogonal (hsOrthogonal M) = M := by
  apply le_antisymm
  · intro X hX
    by_contra hXM
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hXM inferInstance
    obtain ⟨Y, hY⟩ := exists_hilbertSchmidtInner_eq_linearMap φ
    have hY_orth : Y ∈ hsOrthogonal M := by
      rw [mem_hsOrthogonal_iff]; intro A hA
      have hmem : φ A ∈ Submodule.map φ M := Submodule.mem_map_of_mem hA
      rw [hφ_ker, Submodule.mem_bot] at hmem
      rw [← hilbertSchmidtInner_conj_symm, hY A, hmem, star_zero]
    have hYX := mem_hsOrthogonal_iff.mp hX Y hY_orth
    rw [hY X] at hYX; exact hφ_ne hYX
  · intro X hX
    rw [mem_hsOrthogonal_iff]; intro Y hY
    rw [← hilbertSchmidtInner_conj_symm, mem_hsOrthogonal_iff.mp hY X hX, star_zero]

private theorem eq_of_hsOrthogonal_eq {S₁ S₂ : OperatorSubsystem (H₁ →L[ℂ] H₁)}
    (h : hsOrthogonal S₁.carrier = hsOrthogonal S₂.carrier) : S₁ = S₂ := by
  have hc : S₁.carrier = S₂.carrier := by
    rw [← hsOrthogonal_hsOrthogonal S₁.carrier, h, hsOrthogonal_hsOrthogonal S₂.carrier]
  exact OperatorSubsystem.ext fun X ↦ by
    rw [← OperatorSubsystem.mem_carrier, hc, OperatorSubsystem.mem_carrier]

/-- Transporting an operator subsystem along the identity linear isometry leaves it unchanged. -/
@[simp]
theorem mapOperatorSubsystem_refl (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    mapOperatorSubsystem (LinearIsometryEquiv.refl ℂ H₁) S = S := by
  ext X
  rw [mem_mapOperatorSubsystem_iff]
  have h : ((LinearIsometryEquiv.refl ℂ H₁).symm.toContinuousLinearMap ∘L X) ∘L
      (LinearIsometryEquiv.refl ℂ H₁).toContinuousLinearMap = X := by
    ext x; simp
  rw [h]

/-- Transporting an operator subsystem along a composition equals sequential transport. -/
theorem mapOperatorSubsystem_trans (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : H₂ ≃ₗᵢ[ℂ] H₃)
    (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    mapOperatorSubsystem (U.trans V) S = mapOperatorSubsystem V (mapOperatorSubsystem U S) := by
  ext Z
  rw [mem_mapOperatorSubsystem_iff, mem_mapOperatorSubsystem_iff, mem_mapOperatorSubsystem_iff]
  have h : ((U.trans V).symm.toContinuousLinearMap ∘L Z) ∘L (U.trans V).toContinuousLinearMap =
      (U.symm.toContinuousLinearMap ∘L
        ((V.symm.toContinuousLinearMap ∘L Z) ∘L V.toContinuousLinearMap)) ∘L
        U.toContinuousLinearMap := by ext x; simp
  rw [h]

/-- Transporting a strong product along `TensorProduct.congrIsometry U₁ U₂` distributes across
the two factors. -/
theorem mapOperatorSubsystem_congrIsometry
    (U₁ : H₁ ≃ₗᵢ[ℂ] H₃) (U₂ : H₂ ≃ₗᵢ[ℂ] H₄)
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    mapOperatorSubsystem (TensorProduct.congrIsometry U₁ U₂) (strongProduct S₁ S₂) =
      strongProduct (mapOperatorSubsystem U₁ S₁) (mapOperatorSubsystem U₂ S₂) := by
  refine eq_of_hsOrthogonal_eq (Submodule.ext fun X ↦ ?_)
  rw [mem_hsOrthogonal_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq,
    mem_hsOrthogonal_strongProduct_iff, mem_hsOrthogonal_strongProduct_iff]
  have hmapL (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
      (TensorProduct.congrIsometry U₁ U₂).conjStarAlgEquiv (TensorProduct.mapL A B) =
        TensorProduct.mapL (U₁.conjStarAlgEquiv A) (U₂.conjStarAlgEquiv B) := by
    apply ContinuousLinearMap.ext; intro z
    refine TensorProduct.inductionOn z (fun x y ↦ ?_)
      (fun u v hu hv ↦ by simp [map_add, hu, hv])
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, TensorProduct.congrIsometry_symm,
      TensorProduct.congrIsometry_apply, TensorProduct.congrIsometry_apply,
      TensorProduct.congr_tmul, TensorProduct.mapL_tmul, TensorProduct.mapL_tmul,
      TensorProduct.congr_tmul]
    simp
  constructor
  · intro h A' hA' B' hB'
    rw [mem_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq] at hA' hB'
    have heqA : U₁.conjStarAlgEquiv (U₁.symm.conjStarAlgEquiv A') = A' := by ext x; simp
    have heqB : U₂.conjStarAlgEquiv (U₂.symm.conjStarAlgEquiv B') = B' := by ext x; simp
    rw [← heqA, ← heqB, ← hmapL, hilbertSchmidtInner_conjStarAlgEquiv_left]
    exact h _ hA' _ hB'
  · intro h A hA B hB
    rw [← hilbertSchmidtInner_conjStarAlgEquiv_left, hmapL]
    exact h _ ((conjStarAlgEquiv_mem_mapOperatorSubsystem_iff U₁ S₁ A).mpr hA) _
      ((conjStarAlgEquiv_mem_mapOperatorSubsystem_iff U₂ S₂ B).mpr hB)

end UnitaryTransport

/-! ### Reassociation and commutation of strong products -/

section StrongProductSymmetry

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]

private theorem mem_hsOrthogonal_strongProduct_left_iff
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂))
    (S₃ : OperatorSubsystem (H₃ →L[ℂ] H₃))
    (X : ((H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃) →L[ℂ] ((H₁ ⊗[ℂ] H₂) ⊗[ℂ] H₃)) :
    X ∈ hsOrthogonal (strongProduct (strongProduct S₁ S₂) S₃).carrier ↔
      ∀ A ∈ S₁, ∀ B ∈ S₂, ∀ C ∈ S₃,
        hilbertSchmidtInner (TensorProduct.mapL (TensorProduct.mapL A B) C) X = 0 := by
  rw [mem_hsOrthogonal_strongProduct_iff]
  refine ⟨fun h A hA B hB C hC ↦ h _ (mem_strongProduct_tmul hA hB) C hC, fun h AB hAB C hC ↦ ?_⟩
  let φ : ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ star (hilbertSchmidtInner (TensorProduct.mapL M C) X)
      map_add' := fun M₁ M₂ ↦ by
        rw [TensorProduct.mapL_add_left, hilbertSchmidtInner_add_left, star_add]
      map_smul' := fun c M ↦ by
        rw [TensorProduct.mapL_smul_left, hilbertSchmidtInner_smul_left, star_mul', star_star,
          RingHom.id_apply, smul_eq_mul] }
  obtain ⟨Y, hY⟩ := exists_hilbertSchmidtInner_eq_linearMap φ
  have hY_orth : Y ∈ hsOrthogonal (strongProduct S₁ S₂).carrier := by
    rw [mem_hsOrthogonal_strongProduct_iff]; intro A hA B hB
    rw [← hilbertSchmidtInner_conj_symm, hY]
    simpa [φ] using h A hA B hB C hC
  have h0 := mem_hsOrthogonal_iff.mp hY_orth AB hAB
  rw [← hilbertSchmidtInner_conj_symm, hY] at h0
  simpa [φ] using h0

private theorem mem_hsOrthogonal_strongProduct_right_iff
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂))
    (S₃ : OperatorSubsystem (H₃ →L[ℂ] H₃))
    (X : (H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃)) →L[ℂ] (H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃))) :
    X ∈ hsOrthogonal (strongProduct S₁ (strongProduct S₂ S₃)).carrier ↔
      ∀ A ∈ S₁, ∀ B ∈ S₂, ∀ C ∈ S₃,
        hilbertSchmidtInner (TensorProduct.mapL A (TensorProduct.mapL B C)) X = 0 := by
  rw [mem_hsOrthogonal_strongProduct_iff]
  refine ⟨fun h A hA B hB C hC ↦ h A hA _ (mem_strongProduct_tmul hB hC), fun h A hA BC hBC ↦ ?_⟩
  let φ : ((H₂ ⊗[ℂ] H₃) →L[ℂ] (H₂ ⊗[ℂ] H₃)) →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ star (hilbertSchmidtInner (TensorProduct.mapL A M) X)
      map_add' := fun M₁ M₂ ↦ by
        rw [TensorProduct.mapL_add_right, hilbertSchmidtInner_add_left, star_add]
      map_smul' := fun c M ↦ by
        rw [TensorProduct.mapL_smul_right, hilbertSchmidtInner_smul_left, star_mul', star_star,
          RingHom.id_apply, smul_eq_mul] }
  obtain ⟨Y, hY⟩ := exists_hilbertSchmidtInner_eq_linearMap φ
  have hY_orth : Y ∈ hsOrthogonal (strongProduct S₂ S₃).carrier := by
    rw [mem_hsOrthogonal_strongProduct_iff]; intro B hB C hC
    rw [← hilbertSchmidtInner_conj_symm, hY]
    simpa [φ] using h A hA B hB C hC
  have h0 := mem_hsOrthogonal_iff.mp hY_orth BC hBC
  rw [← hilbertSchmidtInner_conj_symm, hY] at h0
  simpa [φ] using h0

/-- Transporting a triple strong product along `TensorProduct.assocIsometry` reassociates its
factors. -/
theorem mapOperatorSubsystem_assocIsometry
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂))
    (S₃ : OperatorSubsystem (H₃ →L[ℂ] H₃)) :
    mapOperatorSubsystem (TensorProduct.assocIsometry ℂ H₁ H₂ H₃)
        (strongProduct (strongProduct S₁ S₂) S₃) =
      strongProduct S₁ (strongProduct S₂ S₃) := by
  let α := TensorProduct.assocIsometry ℂ H₁ H₂ H₃
  refine eq_of_hsOrthogonal_eq (Submodule.ext fun X ↦ ?_)
  rw [mem_hsOrthogonal_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq,
    mem_hsOrthogonal_strongProduct_left_iff, mem_hsOrthogonal_strongProduct_right_iff]
  have hconj (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) (C : H₃ →L[ℂ] H₃) :
      α.conjStarAlgEquiv (TensorProduct.mapL (TensorProduct.mapL A B) C) =
        TensorProduct.mapL A (TensorProduct.mapL B C) := by
    apply ContinuousLinearMap.ext; intro z
    refine TensorProduct.inductionOn z (fun x yz ↦ ?_)
      (fun u v hu hv ↦ by simp [map_add, hu, hv])
    refine TensorProduct.inductionOn yz (fun y z' ↦ by simp [α])
      (fun u v hu hv ↦ by simp [TensorProduct.tmul_add, map_add, hu, hv])
  constructor <;> intro h A hA B hB C hC
  · rw [← hconj A B C, hilbertSchmidtInner_conjStarAlgEquiv_left]; exact h A hA B hB C hC
  · rw [← hilbertSchmidtInner_conjStarAlgEquiv_left, hconj A B C]; exact h A hA B hB C hC

/-- Transporting a strong product along `TensorProduct.commIsometry` swaps its factors. -/
theorem mapOperatorSubsystem_commIsometry
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    mapOperatorSubsystem (TensorProduct.commIsometry ℂ H₁ H₂) (strongProduct S₁ S₂) =
      strongProduct S₂ S₁ := by
  let σ := TensorProduct.commIsometry ℂ H₁ H₂
  refine eq_of_hsOrthogonal_eq (Submodule.ext fun X ↦ ?_)
  rw [mem_hsOrthogonal_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq,
    mem_hsOrthogonal_strongProduct_iff, mem_hsOrthogonal_strongProduct_iff]
  have hconj (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
      σ.conjStarAlgEquiv (TensorProduct.mapL A B) = TensorProduct.mapL B A := by
    apply ContinuousLinearMap.ext; intro z
    refine TensorProduct.inductionOn z (fun y x ↦ by simp [σ])
      (fun u v hu hv ↦ by simp [map_add, hu, hv])
  constructor <;> intro h
  · intro B hB A hA
    rw [← hconj A B, hilbertSchmidtInner_conjStarAlgEquiv_left]; exact h A hA B hB
  · intro A hA B hB
    rw [← hilbertSchmidtInner_conjStarAlgEquiv_left, hconj A B]; exact h B hB A hA

end StrongProductSymmetry

/-! ### 1. Iterated tensor powers and strong powers -/

section IteratedPowers

/-- Bundled $(k + 1)$-fold tensor power $\mathscr{H}^{\otimes (k + 1)}$ together with its
Hilbert-space and finite-dimensionality instances. -/
@[expose] noncomputable def iterTensorPosRec (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    ℕ → Σ' (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E),
      FiniteDimensional ℂ E
  | 0 => ⟨H, inferInstance, inferInstance, inferInstance⟩
  | k + 1 =>
    let d := iterTensorPosRec H k
    let _ := d.2.1
    let _ := d.2.2.1
    let _ := d.2.2.2
    ⟨d.1 ⊗[ℂ] H, inferInstance, inferInstance, inferInstance⟩

private noncomputable local instance instNormedAddCommGroupIterTensorPosRec (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    NormedAddCommGroup (iterTensorPosRec H k).1 :=
  (iterTensorPosRec H k).2.1

private noncomputable local instance instInnerProductSpaceIterTensorPosRec (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    InnerProductSpace ℂ (iterTensorPosRec H k).1 :=
  (iterTensorPosRec H k).2.2.1

private noncomputable local instance instFiniteDimensionalIterTensorPosRec (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    FiniteDimensional ℂ (iterTensorPosRec H k).1 :=
  (iterTensorPosRec H k).2.2.2

/-- The $(k + 1)$-fold iterated Hilbert-space tensor power $\mathscr{H}^{\otimes (k + 1)}$
($0 \mapsto \mathscr{H}$, $k + 1 \mapsto \mathscr{H}^{\otimes (k + 1)} \otimes \mathscr{H}$). -/
@[expose] noncomputable def iterTensorPos (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) : Type u :=
  (iterTensorPosRec H k).1

/-- `NormedAddCommGroup` structure on `iterTensorPos H k`. -/
noncomputable scoped instance instNormedAddCommGroupIterTensorPos (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    NormedAddCommGroup (iterTensorPos H k) :=
  (iterTensorPosRec H k).2.1

/-- `InnerProductSpace ℂ` structure on `iterTensorPos H k`. -/
noncomputable scoped instance instInnerProductSpaceIterTensorPos (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    InnerProductSpace ℂ (iterTensorPos H k) :=
  (iterTensorPosRec H k).2.2.1

/-- `FiniteDimensional ℂ` structure on `iterTensorPos H k`. -/
noncomputable scoped instance instFiniteDimensionalIterTensorPos (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    FiniteDimensional ℂ (iterTensorPos H k) :=
  (iterTensorPosRec H k).2.2.2

/-- Base isometric identification `iterTensorPos H 0 ≃ₗᵢ[ℂ] H`. -/
noncomputable def iterTensorPosZeroEquiv (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    iterTensorPos H 0 ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.refl ℂ H

/-- Inductive isometric identification
`iterTensorPos H (k + 1) ≃ₗᵢ[ℂ] iterTensorPos H k ⊗[ℂ] H`. -/
noncomputable def iterTensorPosSuccEquiv (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (k : ℕ) :
    iterTensorPos H (k + 1) ≃ₗᵢ[ℂ] iterTensorPos H k ⊗[ℂ] H :=
  LinearIsometryEquiv.refl ℂ (iterTensorPos H k ⊗[ℂ] H)

/-- Associativity equivalence `iterTensorPos H (a + b + 1) ≃ₗᵢ[ℂ] iterTensorPos H a ⊗[ℂ]
iterTensorPos H b`, corresponding to $(a + 1) + (b + 1) = (a + b + 1) + 1$ tensor factors. -/
noncomputable def iterTensorPosAddEquiv (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    (a b : ℕ) → iterTensorPos H (a + b + 1) ≃ₗᵢ[ℂ] iterTensorPos H a ⊗[ℂ] iterTensorPos H b
  | a, 0 => LinearIsometryEquiv.refl ℂ (iterTensorPos H a ⊗[ℂ] H)
  | a, b + 1 =>
    ((iterTensorPosAddEquiv H a b).rTensor H).trans
      (TensorProduct.assocIsometry ℂ (iterTensorPos H a) (iterTensorPos H b) H)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every iterated tensor power of a nontrivial finite-dimensional Hilbert space is nontrivial. -/
theorem nontrivial_iterTensorPos [Nontrivial H] (k : ℕ) : Nontrivial (iterTensorPos H k) := by
  induction k with
  | zero => exact ‹Nontrivial H›
  | succ k _ =>
    obtain ⟨x, hx⟩ := exists_ne (0 : iterTensorPos H k)
    obtain ⟨y, hy⟩ := exists_ne (0 : H)
    refine ⟨⟨(x ⊗ₜ[ℂ] y : iterTensorPos H k ⊗[ℂ] H), 0, fun h0 ↦ ?_⟩⟩
    change (x ⊗ₜ[ℂ] y : iterTensorPos H k ⊗[ℂ] H) = 0 at h0
    have hn : ‖(x ⊗ₜ[ℂ] y : iterTensorPos H k ⊗[ℂ] H)‖ = 0 :=
      (congrArg norm h0).trans norm_zero
    rw [TensorProduct.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hn
    exact hn.elim hx hy

/-- Dimension of the $(k + 1)$-fold tensor power:
$\dim(\mathscr{H}^{\otimes (k + 1)}) = (\dim \mathscr{H})^{k + 1}$. -/
theorem finrank_iterTensorPos (k : ℕ) :
    Module.finrank ℂ (iterTensorPos H k) = Module.finrank ℂ H ^ (k + 1) := by
  induction k with
  | zero =>
    change Module.finrank ℂ H = Module.finrank ℂ H ^ 1
    rw [pow_one]
  | succ k ih =>
    change Module.finrank ℂ (iterTensorPos H k ⊗[ℂ] H) = Module.finrank ℂ H ^ (k + 2)
    rw [Module.finrank_tensorProduct, ih, ← pow_succ]

/-- The $(k + 1)$-fold strong power $S^{\otimes (k + 1)}$ of an operator subsystem
$S \subset B(\mathscr{H})$ ($0 \mapsto S$, $k + 1 \mapsto S^{\otimes (k + 1)} \otimes S$). -/
noncomputable def strongPowerPos (S : OperatorSubsystem (H →L[ℂ] H)) :
    (k : ℕ) → OperatorSubsystem (iterTensorPos H k →L[ℂ] iterTensorPos H k)
  | 0 => S
  | k + 1 => strongProduct (strongPowerPos S k) S

/-- Transporting `strongPowerPos S 0` along `iterTensorPosZeroEquiv H` yields `S`. -/
@[simp] theorem mapOperatorSubsystem_iterTensorPosZeroEquiv
    (S : OperatorSubsystem (H →L[ℂ] H)) :
    mapOperatorSubsystem (iterTensorPosZeroEquiv H) (strongPowerPos S 0) = S := by
  exact mapOperatorSubsystem_refl S

/-- Transporting `strongPowerPos S (k + 1)` along `iterTensorPosSuccEquiv H k` yields
`strongProduct (strongPowerPos S k) S`. -/
@[simp] theorem mapOperatorSubsystem_iterTensorPosSuccEquiv
    (S : OperatorSubsystem (H →L[ℂ] H)) (k : ℕ) :
    mapOperatorSubsystem (iterTensorPosSuccEquiv H k) (strongPowerPos S (k + 1)) =
      strongProduct (strongPowerPos S k) S := by
  exact mapOperatorSubsystem_refl (strongProduct (strongPowerPos S k) S)

/-- Reassociation of iterated strong powers:
$S^{\otimes (a + b + 2)} \cong S^{\otimes (a + 1)} \otimes S^{\otimes (b + 1)}$. -/
theorem strongPowerPos_add (S : OperatorSubsystem (H →L[ℂ] H)) (a : ℕ) :
    ∀ b : ℕ, strongPowerPos S (a + b + 1) =
      mapOperatorSubsystem (iterTensorPosAddEquiv H a b).symm
        (strongProduct (strongPowerPos S a) (strongPowerPos S b))
  | 0 => (mapOperatorSubsystem_refl _).symm
  | b + 1 => by
    let e := iterTensorPosAddEquiv H a b
    let assoc := TensorProduct.assocIsometry ℂ (iterTensorPos H a) (iterTensorPos H b) H
    change strongProduct (strongPowerPos S (a + b + 1)) S = _
    rw [strongPowerPos_add S a b]
    conv_lhs => arg 2; rw [← mapOperatorSubsystem_refl S]
    rw [← mapOperatorSubsystem_congrIsometry e.symm (LinearIsometryEquiv.refl ℂ H)]
    have hassoc : strongProduct (strongProduct (strongPowerPos S a) (strongPowerPos S b)) S =
        mapOperatorSubsystem assoc.symm
          (strongProduct (strongPowerPos S a) (strongProduct (strongPowerPos S b) S)) := by
      have hsymm := congrArg (mapOperatorSubsystem assoc.symm)
        (mapOperatorSubsystem_assocIsometry (strongPowerPos S a) (strongPowerPos S b) S)
      rw [← mapOperatorSubsystem_trans, LinearIsometryEquiv.self_trans_symm,
        mapOperatorSubsystem_refl] at hsymm
      exact hsymm
    rw [hassoc, ← mapOperatorSubsystem_trans]
    rfl

/-- Functorial lift of a linear isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂` to iterated tensor
powers `iterTensorPos H₁ k ≃ₗᵢ[ℂ] iterTensorPos H₂ k`. -/
noncomputable def iterTensorPosMap {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (k : ℕ) → iterTensorPos H₁ k ≃ₗᵢ[ℂ] iterTensorPos H₂ k
  | 0 => U
  | k + 1 => TensorProduct.congrIsometry (iterTensorPosMap U k) U

/-- Transporting `strongPowerPos S k` along `iterTensorPosMap U k` equals `strongPowerPos` of the
transported operator system. -/
theorem strongPowerPos_mapOperatorSubsystem {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    ∀ k : ℕ, strongPowerPos (mapOperatorSubsystem U S) k =
      mapOperatorSubsystem (iterTensorPosMap U k) (strongPowerPos S k)
  | 0 => rfl
  | k + 1 => by
    change strongProduct (strongPowerPos (mapOperatorSubsystem U S) k)
        (mapOperatorSubsystem U S) =
      mapOperatorSubsystem (TensorProduct.congrIsometry (iterTensorPosMap U k) U)
        (strongProduct (strongPowerPos S k) S)
    rw [strongPowerPos_mapOperatorSubsystem U S k, mapOperatorSubsystem_congrIsometry]

end IteratedPowers

/-! ### 2. Independence number $\alpha(S)$ -/

section IndependenceNumber

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- An indexed system $\{\eta_1, \dots, \eta_N\} \subset \mathscr{H}$ is an *independent set*
for an operator system $S \subset B(\mathscr{H})$ if it is orthonormal and
$|\eta_p\rangle\langle\eta_q| \in S^\perp$ for all distinct $p \neq q$. -/
def IsIndependentSet (S : OperatorSubsystem (H →L[ℂ] H)) {N : ℕ} (η : Fin N → H) : Prop :=
  Orthonormal ℂ η ∧ ∀ p q : Fin N, p ≠ q → ketBra (η p) (η q) ∈ hsOrthogonal S.carrier

/-- Definitional equality expanding `IsIndependentSet`. -/
theorem isIndependentSet_def (S : OperatorSubsystem (H →L[ℂ] H)) {N : ℕ} (η : Fin N → H) :
    IsIndependentSet S η =
      (Orthonormal ℂ η ∧ ∀ p q : Fin N, p ≠ q → ketBra (η p) (η q) ∈ hsOrthogonal S.carrier) := by
  rfl

/-- Characterization of `IsIndependentSet`. -/
@[simp, grind =]
theorem isIndependentSet_iff (S : OperatorSubsystem (H →L[ℂ] H)) {N : ℕ} (η : Fin N → H) :
    IsIndependentSet S η ↔
      Orthonormal ℂ η ∧ ∀ p q : Fin N, p ≠ q → ketBra (η p) (η q) ∈ hsOrthogonal S.carrier := by
  rfl

/-- Every independent set of cardinality $N$ satisfies $N \le \dim \mathscr{H}$. -/
theorem card_le_finrank_of_isIndependentSet {S : OperatorSubsystem (H →L[ℂ] H)} {N : ℕ}
    {η : Fin N → H} (hη : IsIndependentSet S η) : N ≤ Module.finrank ℂ H := by
  simpa using hη.1.linearIndependent.fintype_card_le_finrank

/-- The *independence number* $\alpha(S)$ of an operator system $S \subset B(\mathscr{H})$ is the
maximal cardinality of an independent orthonormal system for $S$. -/
noncomputable def independenceNumber (S : OperatorSubsystem (H →L[ℂ] H)) : ℕ :=
  sSup { N : ℕ | ∃ η : Fin N → H, IsIndependentSet S η }

/-- Definitional equality expanding `independenceNumber`. -/
theorem independenceNumber_def (S : OperatorSubsystem (H →L[ℂ] H)) :
    independenceNumber S = sSup { N : ℕ | ∃ η : Fin N → H, IsIndependentSet S η } := by
  rfl

/-- The set of cardinalities of independent sets for $S$ is bounded above by
$\dim \mathscr{H}$. -/
theorem bddAbove_independenceSet (S : OperatorSubsystem (H →L[ℂ] H)) :
    BddAbove { N : ℕ | ∃ η : Fin N → H, IsIndependentSet S η } :=
  ⟨Module.finrank ℂ H, fun _ ⟨_, hη⟩ ↦ card_le_finrank_of_isIndependentSet hη⟩

/-- The independence number $\alpha(S)$ is the greatest cardinality of an independent set for
$S$. -/
theorem isGreatest_independenceNumber (S : OperatorSubsystem (H →L[ℂ] H)) :
    IsGreatest { N : ℕ | ∃ η : Fin N → H, IsIndependentSet S η } (independenceNumber S) := by
  have hne : ({ N : ℕ | ∃ η : Fin N → H, IsIndependentSet S η }).Nonempty :=
    ⟨0, Fin.elim0, (isIndependentSet_iff S _).mpr ⟨Orthonormal.of_isEmpty _, fun p ↦ p.elim0⟩⟩
  exact ⟨Nat.sSup_mem hne (bddAbove_independenceSet S),
    fun _ h ↦ le_csSup (bddAbove_independenceSet S) h⟩

/-- Every independent set of size $N$ satisfies $N \le \alpha(S)$. -/
theorem le_independenceNumber {S : OperatorSubsystem (H →L[ℂ] H)} {N : ℕ} {η : Fin N → H}
    (hη : IsIndependentSet S η) : N ≤ independenceNumber S :=
  (isGreatest_independenceNumber S).2 ⟨η, hη⟩

/-- On any nontrivial finite-dimensional Hilbert space, $\alpha(S) \ge 1$. -/
theorem one_le_independenceNumber [Nontrivial H] (S : OperatorSubsystem (H →L[ℂ] H)) :
    1 ≤ independenceNumber S := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let u : H := ((‖x‖ : ℂ)⁻¹) • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine le_independenceNumber (η := fun _ : Fin 1 ↦ u) ?_
  rw [isIndependentSet_iff, orthonormal_iff_ite]
  refine ⟨fun p q ↦ ?_, fun p q hpq ↦ absurd (Subsingleton.elim p q) hpq⟩
  rw [Subsingleton.elim p q, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    inner_self_eq_norm_sq_to_K, hu]
  simp

/-- The independence number is bounded above by the ambient dimension:
$\alpha(S) \le \dim \mathscr{H}$. -/
theorem independenceNumber_le_finrank (S : OperatorSubsystem (H →L[ℂ] H)) :
    independenceNumber S ≤ Module.finrank ℂ H := by
  obtain ⟨η, hη⟩ := (isGreatest_independenceNumber S).1
  exact card_le_finrank_of_isIndependentSet hη

private theorem isIndependentSet_map {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) {N : ℕ} (η : Fin N → H₁)
    (hη : IsIndependentSet S η) :
    IsIndependentSet (mapOperatorSubsystem U S) (U ∘ η) := by
  rw [isIndependentSet_iff] at hη ⊢
  refine ⟨hη.1.comp_linearIsometryEquiv U, fun p q hpq ↦ ?_⟩
  change ketBra (U (η p)) (U (η q)) ∈ hsOrthogonal (mapOperatorSubsystem U S).carrier
  rw [mem_hsOrthogonal_mapOperatorSubsystem_iff, ← conjStarAlgEquiv_ketBra U,
    conjStarAlgEquiv_symm_eq]
  have heq : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv (ketBra (η p) (η q))) =
      ketBra (η p) (η q) := by ext x; simp
  rw [heq]
  exact hη.2 p q hpq

/-- Transporting an operator system along a linear isometric equivalence preserves its independence
number. -/
theorem independenceNumber_mapOperatorSubsystem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    independenceNumber (mapOperatorSubsystem U S) = independenceNumber S := by
  apply le_antisymm
  · obtain ⟨η, hη⟩ := (isGreatest_independenceNumber (mapOperatorSubsystem U S)).1
    have hη' := isIndependentSet_map U.symm (mapOperatorSubsystem U S) η hη
    have hS : mapOperatorSubsystem U.symm (mapOperatorSubsystem U S) = S := by
      rw [← mapOperatorSubsystem_trans, LinearIsometryEquiv.self_trans_symm,
        mapOperatorSubsystem_refl]
    rw [hS] at hη'; exact le_independenceNumber hη'
  · obtain ⟨η, hη⟩ := (isGreatest_independenceNumber S).1
    exact le_independenceNumber (isIndependentSet_map U S η hη)

/-- Supermultiplicativity of the independence number under the strong product:
$\alpha(S_1) \alpha(S_2) \le \alpha(S_1 \otimes S_2)$. -/
theorem independenceNumber_strongProduct_ge {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    independenceNumber S₁ * independenceNumber S₂ ≤ independenceNumber (strongProduct S₁ S₂) := by
  obtain ⟨η, hη⟩ := (isGreatest_independenceNumber S₁).1
  obtain ⟨ζ, hζ⟩ := (isGreatest_independenceNumber S₂).1
  let e := (finProdFinEquiv (m := independenceNumber S₁) (n := independenceNumber S₂)).symm
  refine le_independenceNumber (η := fun i ↦ η (e i).1 ⊗ₜ[ℂ] ζ (e i).2) ?_
  rw [isIndependentSet_iff]
  refine ⟨(hη.1.tmul hζ.1).comp e e.injective, fun i j hij ↦ ?_⟩
  rw [mem_hsOrthogonal_strongProduct_iff]; intro A hA B hB
  change hilbertSchmidtInner (TensorProduct.mapL A B)
    (ketBra (η (e i).1 ⊗ₜ[ℂ] ζ (e i).2) (η (e j).1 ⊗ₜ[ℂ] ζ (e j).2)) = 0
  rw [← mapL_ketBra, hilbertSchmidtInner_mapL]
  have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
  rcases ne_or_eq (e i).1 (e j).1 with h1 | h1
  · rw [mem_hsOrthogonal_iff.mp (hη.2 _ _ h1) A hA, zero_mul]
  · rw [mem_hsOrthogonal_iff.mp (hζ.2 _ _ (fun h2 ↦ hne (Prod.ext h1 h2))) B hB, mul_zero]

end IndependenceNumber

/-! ### 3. Zero-error capacity $C_0(S)$ -/

section ZeroErrorCapacity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The *zero-error capacity* $C_0(S) = \lim_{m \to \infty} \frac{1}{m} \log \alpha(S^{\otimes m})$
of an operator system $S \subset B(\mathscr{H})$. -/
noncomputable def zeroErrorCapacity (S : OperatorSubsystem (H →L[ℂ] H)) : ℝ :=
  Filter.limUnder Filter.atTop (fun m : ℕ ↦
    if m = 0 then 0 else Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ))

/-- Definitional equality expanding `zeroErrorCapacity`. -/
theorem zeroErrorCapacity_def (S : OperatorSubsystem (H →L[ℂ] H)) :
    zeroErrorCapacity S = Filter.limUnder Filter.atTop (fun m : ℕ ↦
      if m = 0 then 0 else Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ)) := by
  rfl

/-- Fekete convergence for the zero-error capacity: on any nontrivial finite-dimensional Hilbert
space, $\frac{1}{m} \log \alpha(S^{\otimes m})$ converges to $C_0(S)$ as $m \to \infty$. -/
theorem tendsto_zeroErrorCapacity [Nontrivial H] (S : OperatorSubsystem (H →L[ℂ] H)) :
    Filter.Tendsto (fun m : ℕ ↦
      Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ))
      Filter.atTop (𝓝 (zeroErrorCapacity S)) := by
  let a : ℕ → ℝ := fun m ↦ -Real.log (independenceNumber (strongPowerPos S (m - 1)))
  have hpos_alpha (m : ℕ) : 1 ≤ independenceNumber (strongPowerPos S m) := by
    have := nontrivial_iterTensorPos (H := H) m
    exact one_le_independenceNumber (strongPowerPos S m)
  have ha_sub : Subadditive.PosSubadditive a := by
    intro m n hm hn
    let m' := m - 1; let n' := n - 1
    have hmn : m + n - 1 = m' + n' + 1 := by omega
    have hmul_nat : independenceNumber (strongPowerPos S m') *
        independenceNumber (strongPowerPos S n') ≤
        independenceNumber (strongPowerPos S (m + n - 1)) := by
      rw [hmn, strongPowerPos_add, independenceNumber_mapOperatorSubsystem]
      exact independenceNumber_strongProduct_ge _ _
    have hpm : (0 : ℝ) < independenceNumber (strongPowerPos S m') := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_of_gt (hpos_alpha m'))
    have hpn : (0 : ℝ) < independenceNumber (strongPowerPos S n') := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_of_gt (hpos_alpha n'))
    have hmul_real : (independenceNumber (strongPowerPos S m') : ℝ) *
        (independenceNumber (strongPowerPos S n') : ℝ) ≤
        (independenceNumber (strongPowerPos S (m + n - 1)) : ℝ) := by
      exact_mod_cast hmul_nat
    have hlog := Real.log_le_log (mul_pos hpm hpn) hmul_real
    rw [Real.log_mul hpm.ne' hpn.ne'] at hlog
    dsimp only [a]; linarith
  have ha_bdd : ∀ m : ℕ, 1 ≤ m →
      (-Real.log (Module.finrank ℂ H)) * (m : ℝ) ≤ a m ∧ a m ≤ 0 * (m : ℝ) := by
    intro m hm
    have h1 : (1 : ℝ) ≤ independenceNumber (strongPowerPos S (m - 1)) := by
      exact_mod_cast hpos_alpha (m - 1)
    have hle_fin : (independenceNumber (strongPowerPos S (m - 1)) : ℝ) ≤
        (Module.finrank ℂ H : ℝ) ^ m := by
      have h1' := independenceNumber_le_finrank (strongPowerPos S (m - 1))
      rw [finrank_iterTensorPos, Nat.sub_add_cancel hm] at h1'
      exact_mod_cast h1'
    have hlog_nonneg := Real.log_nonneg h1
    have hlog_le : Real.log (independenceNumber (strongPowerPos S (m - 1))) ≤
        (m : ℝ) * Real.log (Module.finrank ℂ H) :=
      (Real.log_le_log (by linarith) hle_fin).trans_eq (Real.log_pow _ m)
    dsimp only [a]; constructor <;> linarith
  obtain ⟨L, -, hL⟩ := Subadditive.tendsto_div_of_pos_of_bdd ha_sub ha_bdd
  have hneg : Filter.Tendsto (fun m : ℕ ↦
      Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ))
      Filter.atTop (𝓝 (-L)) := by
    have heq : (fun m : ℕ ↦ Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ)) =
        fun m : ℕ ↦ -(a m / (m : ℝ)) := by ext m; dsimp only [a]; ring
    rw [heq]; exact hL.neg
  have hif : Filter.Tendsto (fun m : ℕ ↦
      if m = 0 then 0 else Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ))
      Filter.atTop (𝓝 (-L)) :=
    hneg.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ by
      dsimp only; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hm)])
  rw [zeroErrorCapacity_def, hif.limUnder_eq]; exact hneg

/-- If $\frac{1}{m} \log \alpha(S^{\otimes m}) \to c$ as $m \to \infty$, then $C_0(S) = c$. -/
theorem zeroErrorCapacity_eq_of_tendsto (S : OperatorSubsystem (H →L[ℂ] H)) {c : ℝ}
    (hc : Filter.Tendsto (fun m : ℕ ↦
      Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ))
      Filter.atTop (𝓝 c)) :
    zeroErrorCapacity S = c :=
  (hc.congr' ((Filter.eventually_ge_atTop 1).mono fun _m hm ↦
    (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hm)).symm)).limUnder_eq

/-- Transporting an operator system along a linear isometric equivalence preserves its zero-error
capacity. -/
theorem zeroErrorCapacity_mapOperatorSubsystem {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    zeroErrorCapacity (mapOperatorSubsystem U S) = zeroErrorCapacity S := by
  have hseq : (fun m : ℕ ↦ if m = 0 then 0 else
      Real.log (independenceNumber (strongPowerPos (mapOperatorSubsystem U S) (m - 1))) /
        (m : ℝ)) =
      (fun m : ℕ ↦ if m = 0 then 0 else
        Real.log (independenceNumber (strongPowerPos S (m - 1))) / (m : ℝ)) := by
    ext m; split_ifs with hm
    · rfl
    · rw [strongPowerPos_mapOperatorSubsystem U S (m - 1), independenceNumber_mapOperatorSubsystem]
  rw [zeroErrorCapacity_def, zeroErrorCapacity_def, hseq]

end ZeroErrorCapacity

/-! ### 4. Lovász function $\vartheta(S)$ -/

section LovaszTheta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The feasible set $\{\|\mathds{1} + T\| \mid T \in S^\perp,\, \mathds{1} + T \ge 0\}$ defining
the Lovász function $\vartheta(S)$. -/
def lovaszThetaSet (S : OperatorSubsystem (H →L[ℂ] H)) : Set ℝ :=
  { r : ℝ | ∃ T ∈ hsOrthogonal S.carrier, 0 ≤ 1 + T ∧ r = ‖1 + T‖ }

/-- Definitional equality expanding `lovaszThetaSet`. -/
theorem lovaszThetaSet_def (S : OperatorSubsystem (H →L[ℂ] H)) :
    lovaszThetaSet S = { r : ℝ | ∃ T ∈ hsOrthogonal S.carrier, 0 ≤ 1 + T ∧ r = ‖1 + T‖ } := by
  rfl

/-- Membership characterization for `lovaszThetaSet`. -/
@[simp, grind =]
theorem mem_lovaszThetaSet_iff {S : OperatorSubsystem (H →L[ℂ] H)} {r : ℝ} :
    r ∈ lovaszThetaSet S ↔ ∃ T ∈ hsOrthogonal S.carrier, 0 ≤ 1 + T ∧ r = ‖1 + T‖ := by
  rfl

private theorem norm_one_add_le_finrank {S : OperatorSubsystem (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : T ∈ hsOrthogonal S.carrier) (hpos : 0 ≤ 1 + T) :
    ‖1 + T‖ ≤ Module.finrank ℂ H := by
  have hle := norm_le_re_opTrace_of_nonneg hpos
  have htr : opTrace (1 + T) = (Module.finrank ℂ H : ℂ) := by
    rw [opTrace_add, opTrace_one, opTrace_eq_zero_of_mem_hsOrthogonal hT, add_zero]
  rwa [htr, Complex.natCast_re] at hle

/-- The feasible set `lovaszThetaSet S` is always nonempty (witnessed by $T = 0$). -/
theorem lovaszThetaSet_nonempty (S : OperatorSubsystem (H →L[ℂ] H)) :
    (lovaszThetaSet S).Nonempty :=
  ⟨‖(1 : H →L[ℂ] H)‖, 0, (hsOrthogonal S.carrier).zero_mem, by simp, by simp⟩

/-- Every element of `lovaszThetaSet S` is bounded above by $\dim \mathscr{H}$. -/
theorem bddAbove_lovaszThetaSet (S : OperatorSubsystem (H →L[ℂ] H)) :
    BddAbove (lovaszThetaSet S) :=
  ⟨(Module.finrank ℂ H : ℝ), fun _ ⟨_, hT, hpos, hr⟩ ↦
    hr ▸ norm_one_add_le_finrank hT hpos⟩

/-- The *Lovász function* $\vartheta(S) = \max\{\|\mathds{1} + T\| \mid T \in S^\perp,\,
\mathds{1} + T \ge 0\}$ of an operator system $S \subset B(\mathscr{H})$. -/
noncomputable def lovaszTheta (S : OperatorSubsystem (H →L[ℂ] H)) : ℝ :=
  sSup (lovaszThetaSet S)

/-- Definitional equality expanding `lovaszTheta`. -/
theorem lovaszTheta_def (S : OperatorSubsystem (H →L[ℂ] H)) :
    lovaszTheta S = sSup (lovaszThetaSet S) := by
  rfl

/-- Any feasible $T \in S^\perp$ with $\mathds{1} + T \ge 0$ satisfies
$\|\mathds{1} + T\| \le \vartheta(S)$. -/
theorem le_lovaszTheta {S : OperatorSubsystem (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : T ∈ hsOrthogonal S.carrier) (hpos : 0 ≤ 1 + T) :
    ‖1 + T‖ ≤ lovaszTheta S :=
  le_csSup (bddAbove_lovaszThetaSet S) ⟨T, hT, hpos, rfl⟩

/-- Upper-bound principle for `lovaszTheta`. -/
theorem lovaszTheta_le_of_forall {S : OperatorSubsystem (H →L[ℂ] H)} {c : ℝ}
    (hc : ∀ T ∈ hsOrthogonal S.carrier, 0 ≤ 1 + T → ‖1 + T‖ ≤ c) :
    lovaszTheta S ≤ c :=
  csSup_le (lovaszThetaSet_nonempty S) fun _ ⟨T, hT, hpos, hr⟩ ↦ hr ▸ hc T hT hpos

/-- Attainment of the Lovász maximum: $\vartheta(S)$ belongs to `lovaszThetaSet S` and is its
greatest element. -/
theorem isGreatest_lovaszTheta (S : OperatorSubsystem (H →L[ℂ] H)) :
    IsGreatest (lovaszThetaSet S) (lovaszTheta S) := by
  let K : Set (H →L[ℂ] H) :=
    { T | T ∈ hsOrthogonal S.carrier ∧ 0 ≤ 1 + T ∧ ‖1 + T‖ ≤ (Module.finrank ℂ H : ℝ) }
  have hK_eq : K = (hsOrthogonal S.carrier : Set (H →L[ℂ] H)) ∩
      ({ T : H →L[ℂ] H | 0 ≤ 1 + T } ∩
        { T : H →L[ℂ] H | ‖1 + T‖ ≤ (Module.finrank ℂ H : ℝ) }) := by ext T; rfl
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact (Submodule.isClosed_of_finiteDimensional _).inter
      ((CStarAlgebra.isClosed_nonneg.preimage (continuous_const.add continuous_id)).inter
        (isClosed_Iic.preimage (continuous_norm.comp (continuous_const.add continuous_id))))
  have hK_sub : K ⊆ Metric.closedBall (0 : H →L[ℂ] H) ((Module.finrank ℂ H : ℝ) + 1) := by
    intro T hT; rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖T‖ = ‖(1 + T) - 1‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖1 + T‖ + ‖(1 : H →L[ℂ] H)‖ := norm_sub_le _ _
      _ ≤ (Module.finrank ℂ H : ℝ) + 1 :=
        add_le_add hT.2.2 (ContinuousLinearMap.norm_id_le (E := H))
  have hproper : ProperSpace (H →L[ℂ] H) := FiniteDimensional.proper_rclike ℂ (H →L[ℂ] H)
  have hK_compact : IsCompact K :=
    (ProperSpace.isCompact_closedBall (0 : H →L[ℂ] H) _).of_isClosed_subset hK_closed hK_sub
  have h0_mem : (0 : H →L[ℂ] H) ∈ K := ⟨(hsOrthogonal S.carrier).zero_mem, by simp, by
    simpa using norm_one_add_le_finrank (S := S) (hsOrthogonal S.carrier).zero_mem (by simp)⟩
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := hK_compact.exists_isMaxOn ⟨0, h0_mem⟩
    (continuous_norm.comp (continuous_const.add continuous_id)).continuousOn
  have hgreatest : IsGreatest (lovaszThetaSet S) ‖1 + T₀‖ :=
    ⟨⟨T₀, hT₀_mem.1, hT₀_mem.2.1, rfl⟩, fun _ ⟨T, hT_orth, hT_pos, hr⟩ ↦
      hr ▸ hT₀_max ⟨hT_orth, hT_pos, norm_one_add_le_finrank hT_orth hT_pos⟩⟩
  rw [lovaszTheta_def, hgreatest.csSup_eq]; exact hgreatest

/-- Nonnegativity of the Lovász function: $0 \le \vartheta(S)$. -/
theorem lovaszTheta_nonneg (S : OperatorSubsystem (H →L[ℂ] H)) : 0 ≤ lovaszTheta S := by
  obtain ⟨T, -, -, hT⟩ := (isGreatest_lovaszTheta S).1
  rw [hT]; exact norm_nonneg _

/-- Dimension upper bound for the Lovász function: $\vartheta(S) \le \dim \mathscr{H}$. -/
theorem lovaszTheta_le_finrank (S : OperatorSubsystem (H →L[ℂ] H)) :
    lovaszTheta S ≤ Module.finrank ℂ H :=
  lovaszTheta_le_of_forall fun _ hT hpos ↦ norm_one_add_le_finrank hT hpos

/-- Transporting an operator system along a linear isometric equivalence preserves
$\vartheta(S)$. -/
theorem lovaszTheta_mapOperatorSubsystem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    lovaszTheta (mapOperatorSubsystem U S) = lovaszTheta S := by
  have hset : lovaszThetaSet (mapOperatorSubsystem U S) = lovaszThetaSet S := by
    ext r; simp only [mem_lovaszThetaSet_iff]; constructor
    · rintro ⟨T, hT_orth, hT_pos, rfl⟩
      refine ⟨U.symm.conjStarAlgEquiv T, ?_, ?_, ?_⟩
      · rwa [mem_hsOrthogonal_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq] at hT_orth
      · rwa [← map_one U.symm.conjStarAlgEquiv, ← map_add, nonneg_conjStarAlgEquiv_iff]
      · rw [← map_one U.symm.conjStarAlgEquiv, ← map_add, norm_conjStarAlgEquiv]
    · rintro ⟨T, hT_orth, hT_pos, rfl⟩
      refine ⟨U.conjStarAlgEquiv T, ?_, ?_, ?_⟩
      · rw [mem_hsOrthogonal_mapOperatorSubsystem_iff, conjStarAlgEquiv_symm_eq]
        have heq : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv T) = T := by ext x; simp
        rwa [heq]
      · rwa [← map_one U.conjStarAlgEquiv, ← map_add, nonneg_conjStarAlgEquiv_iff]
      · rw [← map_one U.conjStarAlgEquiv, ← map_add, norm_conjStarAlgEquiv]
  rw [lovaszTheta_def, lovaszTheta_def, hset]

/-- Symmetry of the Lovász function under swapping strong-product factors:
$\vartheta(S_1 \otimes S_2) = \vartheta(S_2 \otimes S_1)$. -/
theorem lovaszTheta_strongProduct_comm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    lovaszTheta (strongProduct S₁ S₂) = lovaszTheta (strongProduct S₂ S₁) := by
  rw [← mapOperatorSubsystem_commIsometry S₁ S₂, lovaszTheta_mapOperatorSubsystem]

/-- Commutation invariance of $\vartheta$ for tensoring with a full matrix algebra:
$\vartheta(B(\mathscr{H}_2) \otimes S) = \vartheta(S \otimes B(\mathscr{H}_2))$. -/
theorem lovaszTheta_strongProduct_top_comm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    lovaszTheta (strongProduct (⊤ : OperatorSubsystem (H₂ →L[ℂ] H₂)) S) =
      lovaszTheta (strongProduct S (⊤ : OperatorSubsystem (H₂ →L[ℂ] H₂))) :=
  lovaszTheta_strongProduct_comm _ _

end LovaszTheta

/-! ### 5. Quantum Lovász function $\tilde{\vartheta}(S)$ -/

section QuantumLovaszTheta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The *quantum Lovász function*
$\tilde{\vartheta}(S) = \sup_{m \in \mathbb{N}_+} \vartheta(B(\mathbb{C}^m) \otimes S)$
of an operator system $S \subset B(\mathscr{H})$. -/
noncomputable def quantumLovaszTheta (S : OperatorSubsystem (H →L[ℂ] H)) : ℝ :=
  ⨆ m : ℕ+, lovaszTheta (strongProduct
    (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) S)

/-- Definitional equality expanding `quantumLovaszTheta`. -/
theorem quantumLovaszTheta_def (S : OperatorSubsystem (H →L[ℂ] H)) :
    quantumLovaszTheta S = ⨆ m : ℕ+, lovaszTheta (strongProduct
      (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) S) := by
  rfl

/-- Lower-bound principle for `quantumLovaszTheta` when the amplified Lovász values are bounded
above. -/
theorem le_quantumLovaszTheta (S : OperatorSubsystem (H →L[ℂ] H))
    (hbdd : BddAbove (Set.range fun m : ℕ+ ↦ lovaszTheta (strongProduct
      (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) S)))
    (m : ℕ+) :
    lovaszTheta (strongProduct
      (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) S) ≤
      quantumLovaszTheta S := by
  rw [quantumLovaszTheta_def]; exact le_ciSup hbdd m

/-- Upper-bound principle for `quantumLovaszTheta`. -/
theorem quantumLovaszTheta_le_of_forall (S : OperatorSubsystem (H →L[ℂ] H)) {c : ℝ}
    (hc : ∀ m : ℕ+, lovaszTheta (strongProduct
      (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) S) ≤ c) :
    quantumLovaszTheta S ≤ c := by
  rw [quantumLovaszTheta_def]; exact ciSup_le hc

/-- Transporting an operator system along a linear isometric equivalence preserves
$\tilde{\vartheta}(S)$. -/
theorem quantumLovaszTheta_mapOperatorSubsystem {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (S : OperatorSubsystem (H₁ →L[ℂ] H₁)) :
    quantumLovaszTheta (mapOperatorSubsystem U S) = quantumLovaszTheta S := by
  have hterm (m : ℕ+) :
      lovaszTheta (strongProduct
        (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
        (mapOperatorSubsystem U S)) =
      lovaszTheta (strongProduct
        (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))) S) := by
    let Em := EuclideanSpace ℂ (Fin m)
    have heq : strongProduct (⊤ : OperatorSubsystem (Em →L[ℂ] Em)) (mapOperatorSubsystem U S) =
        mapOperatorSubsystem (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℂ Em) U)
          (strongProduct (⊤ : OperatorSubsystem (Em →L[ℂ] Em)) S) := by
      rw [mapOperatorSubsystem_congrIsometry, mapOperatorSubsystem_refl]
    rw [heq, lovaszTheta_mapOperatorSubsystem]
  rw [quantumLovaszTheta_def, quantumLovaszTheta_def]
  simp_rw [hterm]

end QuantumLovaszTheta

end Papers.arxiv_2408_16858
