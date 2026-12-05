/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03086.ChoiIsomorphism
public import Papers.arxiv_2408_03086.GKSIsomorphism

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Time-Dependent Open-System Evolution and Non-Diagonal Lindblad Reduction

Formalization of the first half of Subsection 6.2 of
`GCI_8.tex` (arXiv:2408.03086) under standard Lean axioms:
complete positivity, trace preservation, and Hermiticity preservation of the reduced open-system
evolution map; adapted Hilbert–Schmidt orthonormal bases with $F_0 = \mathbbm{1}/\sqrt{N}$ and
their traceless orthocomplement; Cartesian decomposition into the Hamiltonian and dissipative
parts (including disproof and repair of the missing $1/\sqrt{N}$ factor in );
trace-annihilation identification of $G$ and the non-diagonal GKSL form; and the Hermitian
principal $(N^2 - 1) \times (N^2 - 1)$ GKS submatrix.

## Main declarations

- **Open-system reduced dynamics**: `openSystemEvolutionOp_one`,
  `isCompletelyPositive_openSystemEvolutionOp`,
  `isHermiticityPreserving_openSystemEvolutionOp`,
  `isTracePreservingOp_openSystemEvolutionOp`,
  `openSystemEvolutionOp_properties_of_isDensityOp`.
- **Adapted orthonormal basis**: `tracelessOpSubspace`, `isSelfAdjoint_pauliOpONB`,
  `IsAdaptedHSOrthonormalBasis`, `IsAdaptedHSOrthonormalBasis.nontrivial`, `pauliAdaptedONB`,
  `isAdaptedHSOrthonormalBasis_pauliAdaptedONB`,
  `exists_isAdaptedHSOrthonormalBasis`, `hsInner_adapted_none`,
  `trace_adapted_some_eq_zero`, `hs_sum_repr_traceless`,
  `isHSOrthonormal_and_span_adapted_some`, `apply_eq_adapted_gks_split`.
- **Cartesian decomposition,  repair, non-diagonal GKSL form, and submatrix**:
  `lindbladAuxFPrinted`, `lindbladAuxF`, `lindbladTildeG`,
  `lindbladHamiltonian`, `lindbladOpG`, `lindbladCartesian_decomp`,
  `trace_lindbladHamiltonian_eq_zero`, `isSelfAdjoint_lindbladOpG`,
  `apply_eq_commutator_add_anticommutator_add_sum`,
  `trace_apply_eq_trace_lindbladOpG_add`,
  `lindbladOpG_eq_neg_half_sum_of_trace_hermitian_eq_zero`,
  `lindbladOpG_eq_neg_half_sum`, `apply_eq_nondiag_lindblad`,
  `erratum_3b_lindbladAuxFPrinted_counterexample`,
  `lindbladSubmatrix`, `isHermitian_lindbladSubmatrix`.

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.2,
 (`openSystemEvolutionOp_one`, `isCompletelyPositive_openSystemEvolutionOp`,
`isHermiticityPreserving_openSystemEvolutionOp`, `isTracePreservingOp_openSystemEvolutionOp`,
`openSystemEvolutionOp_properties_of_isDensityOp`),
 and  (`apply_eq_adapted_gks_split`),
 (`hsInner_adapted_none`, `trace_adapted_some_eq_zero`,
`isHSOrthonormal_and_span_adapted_some`),  (`lindbladAuxF`,
`lindbladAuxFPrinted`, `lindbladTildeG`, `lindbladHamiltonian`, `lindbladCartesian_decomp`,
`trace_lindbladHamiltonian_eq_zero`, `erratum_3b_lindbladAuxFPrinted_counterexample`),
 (`lindbladOpG`, `isSelfAdjoint_lindbladOpG`),
(`apply_eq_commutator_add_anticommutator_add_sum`),
(`trace_apply_eq_trace_lindbladOpG_add`),
(`lindbladOpG_eq_neg_half_sum_of_trace_hermitian_eq_zero`, `lindbladOpG_eq_neg_half_sum`),
 (`apply_eq_nondiag_lindblad`), and  (`lindbladSubmatrix`,
`isHermitian_lindbladSubmatrix`).

## Formalization notes

- Equation  prints $F(t) := \sum_{1 \le \alpha < N^2} \mathsf{k}^{\alpha 0}(t)
  F_\alpha$, omitting the factor $1/\sqrt{N}$ present in  and ,
  causing  to scale the linear generator terms by $\sqrt{N}$; `lindbladAuxF`
  incorporates $1/\sqrt{N}$ and `erratum_3b_lindbladAuxFPrinted_counterexample` witnesses the
  $\sqrt{2}$ discrepancy on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Open-system reduced dynamics -/

section OpenSystemReducedDynamics
variable {H H_E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]

private def ketRight (w : H_E) : H →ₗ[ℂ] (H ⊗[ℂ] H_E) :=
  (TensorProduct.mk ℂ H H_E).flip w

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ H_E] in
private lemma ketRight_apply (w : H_E) (ψ : H) :
    ketRight (H := H) w ψ = ψ ⊗ₜ[ℂ] w := by rfl

private lemma ketRight_adjoint_tmul (w u : H_E) (φ : H) :
    (ketRight (H := H) w).adjoint (φ ⊗ₜ[ℂ] u) = ⟪w, u⟫_ℂ • φ := by
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [LinearMap.adjoint_inner_right, ketRight_apply, TensorProduct.inner_tmul, inner_smul_right,
    mul_comm]

private lemma partialTraceTwo_eq_sum_ketRight {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℂ H_E) (X : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
    partialTraceTwo X = ∑ j, (ketRight (f j)).adjoint ∘ₗ X ∘ₗ ketRight (f j) := by
  induction X using forall_bipartite_of_tensorMap with
  | htmul A B =>
    ext ψ
    simp only [partialTraceTwo_tensorMap, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, ketRight_apply, TensorProduct.map_tmul, ketRight_adjoint_tmul]
    rw [← Finset.sum_smul, LinearMap.trace_eq_sum_inner B f]
  | hadd X Y hX hY =>
    simp only [map_add, hX, hY, LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]

private lemma tensorMap_one_eq_sum_ketRight {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℂ H_E) (ρ₀ : H →ₗ[ℂ] H) :
    TensorProduct.map ρ₀ (1 : H_E →ₗ[ℂ] H_E) =
      ∑ k, ketRight (f k) ∘ₗ ρ₀ ∘ₗ (ketRight (f k)).adjoint := by
  refine TensorProduct.ext' fun φ u ↦ ?_
  simp only [TensorProduct.map_tmul, Module.End.one_eq_id, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, ketRight_adjoint_tmul, map_smul, ketRight_apply]
  simp_rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, f.sum_repr' u]

private lemma exists_comp_star_self_of_isPositive {ρE : H_E →ₗ[ℂ] H_E} (hρE : ρE.IsPositive) :
    ∃ R : H_E →ₗ[ℂ] H_E, R ∘ₗ star R = ρE := by
  classical
  let f := stdOrthonormalBasis ℂ H_E
  have hM : (opToMatrix f ρE).PosSemidef := (posSemidef_opToMatrix_iff f ρE).mpr hρE
  let hH := hM.isHermitian
  let V : Matrix (Fin (Module.finrank ℂ H_E)) (Fin (Module.finrank ℂ H_E)) ℂ :=
    (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let D : Matrix (Fin (Module.finrank ℂ H_E)) (Fin (Module.finrank ℂ H_E)) ℂ :=
    Matrix.diagonal fun l ↦ ((Real.sqrt (hH.eigenvalues l) : ℝ) : ℂ)
  let B := V * D
  have hDD : D * star D = Matrix.diagonal fun l ↦ (hH.eigenvalues l : ℂ) := by
    ext l m
    have hstarD : star D = D := by
      ext a b
      by_cases hab : a = b <;> simp [D, hab, eq_comm]
    rw [hstarD, Matrix.diagonal_mul_diagonal]
    by_cases hlm : l = m
    · subst hlm
      simp only [Matrix.diagonal_apply_eq]
      exact_mod_cast Real.mul_self_sqrt (hM.eigenvalues_nonneg l)
    · simp [Matrix.diagonal_apply_ne _ hlm]
  have hBB : B * star B = opToMatrix f ρE := by
    have hmul : B * star B = V * Matrix.diagonal (fun l ↦ (hH.eigenvalues l : ℂ)) * star V := by
      dsimp only [B]
      rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD, ← Matrix.mul_assoc]
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    exact hmul.trans hspec.symm
  refine ⟨(opToMatrix f).symm B, ?_⟩
  change (opToMatrix f).symm B * star ((opToMatrix f).symm B) = ρE
  rw [← map_star, ← map_mul, hBB, StarAlgEquiv.symm_apply_apply]

/-- At initial identity evolution $U = 1$ with a unit-trace environment operator $\rho_E$, the
reduced open-system evolution map `openSystemEvolutionOp 1 ρE` is the identity superoperator. -/
theorem openSystemEvolutionOp_one {ρE : H_E →ₗ[ℂ] H_E} (hρE : ρE.trace ℂ H_E = 1) :
    openSystemEvolutionOp (1 : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) ρE = LinearMap.id := by
  refine LinearMap.ext fun ρ₀ ↦ ?_
  rw [openSystemEvolutionOp_apply, star_one, Module.End.one_eq_id, LinearMap.id_comp,
    LinearMap.comp_id, partialTraceTwo_tensorMap, hρE, one_smul, LinearMap.id_apply]

/-- For every bipartite operator $U$ on $\mathcal{H} \otimes \mathcal{H}_E$ and every positive
environment operator $\rho_E$ on $\mathcal{H}_E$, the reduced evolution map
`openSystemEvolutionOp U ρE` is completely positive. -/
theorem isCompletelyPositive_openSystemEvolutionOp
    (U : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) {ρE : H_E →ₗ[ℂ] H_E} (hρE : ρE.IsPositive) :
    IsCompletelyPositive (openSystemEvolutionOp U ρE) := by
  obtain ⟨R, hR⟩ := exists_comp_star_self_of_isPositive hρE
  let f := stdOrthonormalBasis ℂ H_E
  let K : Fin (Module.finrank ℂ H_E) × Fin (Module.finrank ℂ H_E) → H →ₗ[ℂ] H :=
    fun p ↦ (ketRight (f p.1)).adjoint ∘ₗ U ∘ₗ TensorProduct.map 1 R ∘ₗ ketRight (f p.2)
  have hstar (p : Fin (Module.finrank ℂ H_E) × Fin (Module.finrank ℂ H_E)) :
      star (K p) = (ketRight (f p.2)).adjoint ∘ₗ
        TensorProduct.map 1 (star R) ∘ₗ star U ∘ₗ ketRight (f p.1) := by
    have hadj1 : (TensorProduct.map (1 : H →ₗ[ℂ] H) R).adjoint = TensorProduct.map 1 (star R) := by
      rw [← LinearMap.star_eq_adjoint, ← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul,
        star_one, tensorOpEquiv_tmul]
    rw [LinearMap.star_eq_adjoint]
    dsimp only [K]
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint, hadj1, ← LinearMap.star_eq_adjoint]
    rfl
  have heq : openSystemEvolutionOp U ρE = krausSumOp K := by
    ext ρ₀ ψ
    rw [openSystemEvolutionOp_apply, ← hR, partialTraceTwo_eq_sum_ketRight f, krausSumOp_apply,
      Fintype.sum_prod_type]
    simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : TensorProduct.map ρ₀ (R ∘ₗ star R) =
        TensorProduct.map 1 R ∘ₗ TensorProduct.map ρ₀ 1 ∘ₗ TensorProduct.map 1 (star R) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      simp [Module.End.one_eq_id]
    rw [hsplit, tensorMap_one_eq_sum_ketRight f ρ₀]
    simp_rw [hstar]
    simp only [K, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [heq]
  exact isCompletelyPositive_krausSumOp K

/-- For any bipartite operator $U$ and self-adjoint environment operator $\rho_E$,
`openSystemEvolutionOp U ρE` is Hermiticity-preserving. -/
theorem isHermiticityPreserving_openSystemEvolutionOp
    (U : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) {ρE : H_E →ₗ[ℂ] H_E} (hρE : IsSelfAdjoint ρE) :
    IsHermiticityPreserving (openSystemEvolutionOp U ρE) := by
  rw [isHermiticityPreserving_iff_map_star]
  intro X
  rw [openSystemEvolutionOp_apply, openSystemEvolutionOp_apply, ← partialTraceTwo_star]
  congr 1
  have hmap : star (TensorProduct.map X ρE) = TensorProduct.map (star X) ρE := by
    rw [← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul, hρE.star_eq, tensorOpEquiv_tmul]
  change U * TensorProduct.map (star X) ρE * star U = star (U * TensorProduct.map X ρE * star U)
  rw [star_mul, star_mul, star_star, hmap, mul_assoc]

/-- If $U$ is unitary on $\mathcal{H} \otimes \mathcal{H}_E$ and $\mathrm{Tr}(\rho_E) = 1$, then
`openSystemEvolutionOp U ρE` is trace-preserving. -/
theorem isTracePreservingOp_openSystemEvolutionOp
    {U : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hU : IsUnitaryOp U)
    {ρE : H_E →ₗ[ℂ] H_E} (hρE : ρE.trace ℂ H_E = 1) :
    IsTracePreservingOp (openSystemEvolutionOp U ρE) := by
  rw [isTracePreservingOp_iff]
  intro X
  rw [openSystemEvolutionOp_apply, trace_partialTraceTwo]
  have hcomm : (U ∘ₗ TensorProduct.map X ρE ∘ₗ star U).trace ℂ (H ⊗[ℂ] H_E) =
      ((star U ∘ₗ U) ∘ₗ TensorProduct.map X ρE).trace ℂ (H ⊗[ℂ] H_E) := by
    change ((U * TensorProduct.map X ρE) * star U).trace ℂ (H ⊗[ℂ] H_E) =
      (star U * (U * TensorProduct.map X ρE)).trace ℂ (H ⊗[ℂ] H_E)
    rw [LinearMap.trace_mul_comm]
  rw [hcomm, ((isUnitaryOp_iff U).mp hU).1, Module.End.one_eq_id, LinearMap.id_comp,
    trace_tensorOpEquiv_tmul, hρE, mul_one]

/-- When $U$ is unitary and $\rho_E$ is a density operator, `openSystemEvolutionOp U ρE` is
completely positive, trace-preserving, and Hermiticity-preserving, has positive semidefinite GKS
matrix in any Hilbert–Schmidt orthonormal basis, and maps density operators to density
operators. -/
theorem openSystemEvolutionOp_properties_of_isDensityOp {α : Type*}
    {F : α → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    {U : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hU : IsUnitaryOp U)
    {ρE : H_E →ₗ[ℂ] H_E} (hρE : IsDensityOp ρE) :
    IsCompletelyPositive (openSystemEvolutionOp U ρE) ∧
      IsTracePreservingOp (openSystemEvolutionOp U ρE) ∧
      IsHermiticityPreserving (openSystemEvolutionOp U ρE) ∧
      (gksMatrix F (openSystemEvolutionOp U ρE)).PosSemidef ∧
      ∀ {ρ₀ : H →ₗ[ℂ] H}, IsDensityOp ρ₀ → IsDensityOp (openSystemEvolutionOp U ρE ρ₀) := by
  obtain ⟨hposE, htrE⟩ := (isDensityOp_iff ρE).mp hρE
  have hcp := isCompletelyPositive_openSystemEvolutionOp U hposE
  have htp := isTracePreservingOp_openSystemEvolutionOp hU htrE
  have hhp := isHermiticityPreserving_openSystemEvolutionOp U hposE.isSelfAdjoint
  have hpsd := (isCompletelyPositive_iff_posSemidef_gksMatrix hF _).mp hcp
  refine ⟨hcp, htp, hhp, hpsd, fun {ρ₀} hρ₀ ↦ ?_⟩
  obtain ⟨hpos₀, htr₀⟩ := (isDensityOp_iff ρ₀).mp hρ₀
  exact (isDensityOp_iff _).mpr
    ⟨hcp.isPositive hpos₀, ((isTracePreservingOp_iff _).mp htp ρ₀).trans htr₀⟩

end OpenSystemReducedDynamics

/-! ### 2. Adapted orthonormal basis with $F_0 = \mathbbm{1}/\sqrt{N}$ -/

section TracelessSubspace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- The complex subspace $\mathcal{A}_0 \subseteq L(\mathcal{H})$ of linear operators with
vanishing trace. -/
def tracelessOpSubspace : Submodule ℂ (H →ₗ[ℂ] H) :=
  LinearMap.ker (LinearMap.trace ℂ H)

theorem tracelessOpSubspace_def :
    tracelessOpSubspace H = LinearMap.ker (LinearMap.trace ℂ H) := by rfl

@[simp, grind =] theorem mem_tracelessOpSubspace_iff (X : H →ₗ[ℂ] H) :
    X ∈ tracelessOpSubspace H ↔ X.trace ℂ H = 0 := by rfl

end TracelessSubspace

section AdaptedBasis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Every operator in the single-qubit normalized Pauli basis `pauliOpONB` is self-adjoint. -/
@[simp] theorem isSelfAdjoint_pauliOpONB (α : Fin 4) : IsSelfAdjoint (pauliOpONB α) := by
  rw [IsSelfAdjoint, pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat α), ← map_star]
  congr 1
  exact (isHermitian_pauliONBMat α).eq

/-- An `Option ι₀`-indexed family `F : Option ι₀ → H →ₗ[ℂ] H` on a finite-dimensional complex
Hilbert space is an adapted Hilbert–Schmidt orthonormal basis if it is a Hilbert–Schmidt
orthonormal basis with $F_0 = \mathbbm{1}/\sqrt{\dim \mathcal{H}}$. -/
@[expose] def IsAdaptedHSOrthonormalBasis {ι₀ : Type*}
    (F : Option ι₀ → H →ₗ[ℂ] H) : Prop :=
  IsHSOrthonormalBasis F ∧
    F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H)

theorem isAdaptedHSOrthonormalBasis_def {ι₀ : Type*}
    (F : Option ι₀ → H →ₗ[ℂ] H) :
    IsAdaptedHSOrthonormalBasis F =
      (IsHSOrthonormalBasis F ∧
        F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H)) := by rfl

@[simp, grind =] theorem isAdaptedHSOrthonormalBasis_iff {ι₀ : Type*}
    (F : Option ι₀ → H →ₗ[ℂ] H) :
    IsAdaptedHSOrthonormalBasis F ↔
      IsHSOrthonormalBasis F ∧
        F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) := by rfl

/-- Every adapted Hilbert–Schmidt orthonormal basis witnesses nontriviality of $\mathcal{H}$. -/
theorem IsAdaptedHSOrthonormalBasis.nontrivial {ι₀ : Type*}
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) : Nontrivial H := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h0 : F none = 0 := Subsingleton.elim _ _
  have h1 : hsInner (F none) (F none) = 1 := hF.1.1.1 none
  rw [h0, hsInner_def, star_zero, LinearMap.zero_comp, map_zero] at h1
  exact zero_ne_one h1

/-- The single-qubit adapted Pauli Hilbert–Schmidt orthonormal basis indexed by `Option (Fin 3)`,
sending `none` to $\mathbbm{1}/\sqrt{2}$ and `some j` to $\sigma_{j+1}/\sqrt{2}$. -/
def pauliAdaptedONB (a : Option (Fin 3)) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Option.elim a (pauliOpONB 0) fun i ↦ pauliOpONB i.succ

theorem pauliAdaptedONB_def (a : Option (Fin 3)) :
    pauliAdaptedONB a = Option.elim a (pauliOpONB 0) fun i ↦ pauliOpONB i.succ := by rfl

@[simp, grind =] theorem pauliAdaptedONB_none : pauliAdaptedONB none = pauliOpONB 0 := by rfl

@[simp, grind =] theorem pauliAdaptedONB_some (i : Fin 3) :
    pauliAdaptedONB (some i) = pauliOpONB i.succ := by rfl

/-- The single-qubit Pauli basis `pauliAdaptedONB` is an adapted Hilbert–Schmidt orthonormal
basis on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isAdaptedHSOrthonormalBasis_pauliAdaptedONB :
    IsAdaptedHSOrthonormalBasis pauliAdaptedONB := by
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card (Option (Fin 3)) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) ^ 2 := by simp
    refine (isHSOrthonormalBasis_iff_card pauliAdaptedONB).mpr
      ⟨(isHSOrthonormal_iff_ite pauliAdaptedONB).mpr fun a b ↦ ?_, hcard⟩
    have hon := (isHSOrthonormal_iff_ite pauliOpONB).mp isHSOrthonormalBasis_pauliOpONB.1
    rcases a with _ | i <;> rcases b with _ | j
    · simpa using hon 0 0
    · simpa [(Fin.succ_ne_zero j).symm] using hon 0 j.succ
    · simpa [Fin.succ_ne_zero i] using hon i.succ 0
    · simpa [Fin.succ_inj] using hon i.succ j.succ
  · ext x
    simp [pauliAdaptedONB_none, pauliOpONB_apply, finrank_euclideanSpace]

/-- Every nontrivial finite-dimensional complex Hilbert space $\mathcal{H}$ admits an adapted
Hilbert–Schmidt orthonormal basis indexed by `Option (Fin (finrank ℂ H ^ 2 - 1))`. -/
theorem exists_isAdaptedHSOrthonormalBasis [Nontrivial H] :
    ∃ F : Option (Fin (Module.finrank ℂ H ^ 2 - 1)) → H →ₗ[ℂ] H,
      IsAdaptedHSOrthonormalBasis F := by
  classical
  let N := Module.finrank ℂ H
  have hNpos : 0 < N := Module.finrank_pos
  have hNsq : 1 ≤ N ^ 2 := by nlinarith
  let e := stdOrthonormalBasis ℂ H
  let G0 := matrixUnitBasis e
  have hG0 : IsHSOrthonormalBasis G0 := isHSOrthonormalBasis_matrixUnitBasis e
  have hcardG0 : Fintype.card (Fin N × Fin N) = Fintype.card (Fin (N ^ 2)) := by
    simp [sq]
  let σ : Fin (N ^ 2) ≃ Fin N × Fin N := (Fintype.equivOfCardEq hcardG0).symm
  let G : Fin (N ^ 2) → H →ₗ[ℂ] H := G0 ∘ σ
  have hG : IsHSOrthonormalBasis G := by
    refine (isHSOrthonormalBasis_iff_card G).mpr
      ⟨(isHSOrthonormal_iff_ite G).mpr fun i j ↦ ?_, by simp [N]⟩
    simp [G, (isHSOrthonormal_iff_ite G0).mp hG0.1, σ.injective.eq_iff]
  let Φ : (H →ₗ[ℂ] H) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (N ^ 2)) :=
    hG.toBasis.equivFun.trans (EuclideanSpace.equiv (Fin (N ^ 2)) ℂ).symm.toLinearEquiv
  have hΦ_apply (X : H →ₗ[ℂ] H) (i : Fin (N ^ 2)) : Φ X i = hsInner (G i) X := by
    change hG.toBasis.repr X i = hsInner (G i) X
    exact hs_sum_repr_unique hG (by simpa [hG.coe_toBasis] using (hG.toBasis.sum_repr X).symm) i
  have hΦ_inner (X Y : H →ₗ[ℂ] H) : ⟪Φ X, Φ Y⟫_ℂ = hsInner X Y := by
    rw [PiLp.inner_apply]
    conv_rhs => rw [← hs_sum_repr hG X, ← hs_sum_repr hG Y]
    simp only [hΦ_apply, RCLike.inner_apply, hsInner_sum_left, hsInner_sum_right,
      hsInner_smul_left, hsInner_smul_right, (isHSOrthonormal_iff_ite G).mp hG.1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let F0 : H →ₗ[ℂ] H := ((Real.sqrt N : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H)
  have hF0_norm : hsInner F0 F0 = 1 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    have htr1 : (1 : H →ₗ[ℂ] H).trace ℂ H = (N : ℂ) := by
      rw [Module.End.one_eq_id, LinearMap.trace_id]
    have hsq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
    rw [hsInner_smul_left, hsInner_smul_right, hsInner_one_left, htr1]
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_assoc, hsq]
    exact inv_mul_cancel₀ hN0
  let v0 : EuclideanSpace ℂ (Fin (N ^ 2)) := Φ F0
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have : ⟪v0, v0⟫_ℂ = 0 := by simp [h0]
    rw [hΦ_inner, hF0_norm] at this
    exact one_ne_zero this
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin (N ^ 2))) := ℂ ∙ v0
  have hdimS : Module.finrank ℂ S = 1 := finrank_span_singleton hv0_ne
  have hdimOrth : Module.finrank ℂ (Sᗮ) = N ^ 2 - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [hdimS, finrank_euclideanSpace, Fintype.card_fin] at hsum
    omega
  let bOrth : OrthonormalBasis (Fin (N ^ 2 - 1)) ℂ (Sᗮ) :=
    (stdOrthonormalBasis ℂ (Sᗮ)).reindex (finCongr hdimOrth)
  let F : Option (Fin (N ^ 2 - 1)) → H →ₗ[ℂ] H
    | none => F0
    | some α => Φ.symm (bOrth α : EuclideanSpace ℂ (Fin (N ^ 2)))
  refine ⟨F, ⟨(isHSOrthonormalBasis_iff_card F).mpr ⟨(isHSOrthonormal_iff_ite F).mpr ?_, ?_⟩, rfl⟩⟩
  · intro a b
    rcases a with _ | α <;> rcases b with _ | β
    · simpa [F] using hF0_norm
    · rw [← hΦ_inner]
      simp only [F, LinearEquiv.apply_symm_apply, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal' S (bOrth β)).mp (bOrth β).2 v0
          (Submodule.mem_span_singleton_self v0))
    · rw [← hΦ_inner]
      simp only [F, LinearEquiv.apply_symm_apply, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal' S (bOrth α)).mp (bOrth α).2 v0
        (Submodule.mem_span_singleton_self v0)
    · rw [← hΦ_inner]
      simp only [F, LinearEquiv.apply_symm_apply, Option.some.injEq]
      rw [← Submodule.coe_inner, bOrth.inner_eq_ite]
  · simp only [Fintype.card_option, Fintype.card_fin]
    change N ^ 2 - 1 + 1 = N ^ 2
    omega

/-- Pairing with the zeroth basis element $F_0 = \mathbbm{1}/\sqrt{N}$ computes $1/\sqrt{N}$ times
the operator trace and equals the Kronecker delta with `none`. -/
theorem hsInner_adapted_none {ι₀ : Type*}
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) (a : Option ι₀) :
    hsInner (F none) (F a) =
        ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) * (F a).trace ℂ H ∧
      hsInner (F none) (F a) = if a = none then 1 else 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rw [hF.2, hsInner_smul_left, hsInner_one_left]
    simp
  · have hon := (isHSOrthonormal_iff_ite F).mp hF.1.1 none a
    simpa [eq_comm] using hon

/-- In an adapted Hilbert–Schmidt orthonormal basis, every non-initial basis operator
$F_{\mathrm{some}\,\alpha}$ has vanishing trace. -/
theorem trace_adapted_some_eq_zero {ι₀ : Type*}
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) (α : ι₀) :
    (F (some α)).trace ℂ H = 0 := by
  have := hF.nontrivial
  obtain ⟨h1, h2⟩ := hsInner_adapted_none hF (some α)
  simp only [reduceCtorEq, ↓reduceIte] at h2
  rw [h2] at h1
  have hsqrt : (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)).ne'
  exact (mul_eq_zero.mp h1.symm).resolve_left hsqrt

/-- In an adapted Hilbert–Schmidt orthonormal basis, every traceless operator expands uniquely in
the remaining basis operators $\{F_{\mathrm{some}\,\alpha}\}$. -/
theorem hs_sum_repr_traceless {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {X : H →ₗ[ℂ] H} (hX : X.trace ℂ H = 0) :
    ∑ α : ι₀, hsInner (F (some α)) X • F (some α) = X := by
  have hrep := hs_sum_repr hF.1 X
  rw [Fintype.sum_option] at hrep
  have h0 : hsInner (F none) X = 0 := by
    rw [hF.2, hsInner_smul_left, hsInner_one_left, hX, mul_zero]
  simpa [h0] using hrep

/-- The non-initial elements $\{F_{\mathrm{some}\,\alpha}\}$ of an adapted Hilbert–Schmidt
orthonormal basis are Hilbert–Schmidt orthonormal and span `tracelessOpSubspace H`. -/
theorem isHSOrthonormal_and_span_adapted_some {ι₀ : Type*}
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) :
    IsHSOrthonormal (fun α ↦ F (some α)) ∧
      Submodule.span ℂ (Set.range fun α ↦ F (some α)) = tracelessOpSubspace H := by
  classical
  have : Fintype (Option ι₀) := FiniteDimensional.fintypeBasisIndex hF.1.toBasis
  have : Finite ι₀ := Finite.of_injective (Option.some : ι₀ → Option ι₀) (Option.some_injective ι₀)
  cases nonempty_fintype ι₀
  refine ⟨(isHSOrthonormal_iff_ite _).mpr fun α β ↦ ?_, le_antisymm ?_ fun X hX ↦ ?_⟩
  · simpa using (isHSOrthonormal_iff_ite F).mp hF.1.1 (some α) (some β)
  · rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact (mem_tracelessOpSubspace_iff _).mpr (trace_adapted_some_eq_zero hF α)
  · rw [← hs_sum_repr_traceless hF ((mem_tracelessOpSubspace_iff X).mp hX)]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Splitting the GKS expansion of a superoperator $\mathcal{K}$ in an adapted Hilbert–Schmidt
orthonormal basis into its $\alpha, \beta = 0$ and $\alpha, \beta > 0$ terms. -/
theorem apply_eq_adapted_gks_split {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (ρ : H →ₗ[ℂ] H) :
    𝒦 ρ = (gksMatrix F 𝒦 none none / (Module.finrank ℂ H : ℂ)) • ρ +
      ∑ α : ι₀, (gksMatrix F 𝒦 (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
        (F (some α) ∘ₗ ρ) +
      ∑ β : ι₀, (gksMatrix F 𝒦 none (some β) / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
        (ρ ∘ₗ star (F (some β))) +
      ∑ α : ι₀, ∑ β : ι₀, gksMatrix F 𝒦 (some α) (some β) •
        (F (some α) ∘ₗ ρ ∘ₗ star (F (some β))) := by
  rw [eq_sum_gksMatrix hF.1 𝒦 ρ, Fintype.sum_option]
  simp_rw [Fintype.sum_option]
  rw [Finset.sum_add_distrib]
  have hstar0 : star (F none) = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) := by
    rw [hF.2, star_smul, star_one]
    simp
  have hsq : ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) *
      ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) = (Module.finrank ℂ H : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Module.finrank ℂ H))
  have h00 : gksMatrix F 𝒦 none none • (F none ∘ₗ ρ ∘ₗ star (F none)) =
      (gksMatrix F 𝒦 none none / (Module.finrank ℂ H : ℂ)) • ρ := by
    ext v
    rw [hstar0, hF.2]
    simp only [Module.End.one_eq_id, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_smul, smul_smul, div_eq_mul_inv, hsq]
  have hα0 (α : ι₀) : gksMatrix F 𝒦 (some α) none • (F (some α) ∘ₗ ρ ∘ₗ star (F none)) =
      (gksMatrix F 𝒦 (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
        (F (some α) ∘ₗ ρ) := by
    ext v
    rw [hstar0]
    simp only [Module.End.one_eq_id, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_smul, smul_smul, div_eq_mul_inv]
  have h0β (β : ι₀) : gksMatrix F 𝒦 none (some β) • (F none ∘ₗ ρ ∘ₗ star (F (some β))) =
      (gksMatrix F 𝒦 none (some β) / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
        (ρ ∘ₗ star (F (some β))) := by
    ext v
    rw [hF.2]
    simp only [Module.End.one_eq_id, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, smul_smul, div_eq_mul_inv]
  rw [h00]
  simp_rw [hα0, h0β]
  abel

end AdaptedBasis

/-! ### 3. Cartesian decomposition,  repair, and non-diagonal GKSL form -/

section LindbladAuxDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The printed unscaled auxiliary operator
$F_{\mathrm{printed}} = \sum_{\alpha \ge 1} \mathsf{k}^{\alpha 0} F_\alpha$, omitting the factor
$1/\sqrt{\dim \mathcal{H}}$. -/
def lindbladAuxFPrinted {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) : H →ₗ[ℂ] H :=
  ∑ α : ι₀, k (some α) none • F (some α)

theorem lindbladAuxFPrinted_def {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    lindbladAuxFPrinted F k = ∑ α : ι₀, k (some α) none • F (some α) := by rfl

/-- The normalized auxiliary operator
$F = \sum_{\alpha \ge 1} (\mathsf{k}^{\alpha 0}/\sqrt{\dim \mathcal{H}})\, F_\alpha$. -/
def lindbladAuxF {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) : H →ₗ[ℂ] H :=
  ∑ α : ι₀, (k (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) • F (some α)

theorem lindbladAuxF_def {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    lindbladAuxF F k =
      ∑ α : ι₀,
        (k (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) • F (some α) := by rfl

end LindbladAuxDefs

section CartesianAndNonDiagonalLindblad
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Self-adjoint real part $\widetilde{G} = \tfrac{1}{2}(F + F^*)$ of `lindbladAuxF F k`. -/
def lindbladTildeG {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) : H →ₗ[ℂ] H :=
  (2⁻¹ : ℂ) • (lindbladAuxF F k + star (lindbladAuxF F k))

theorem lindbladTildeG_def {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    lindbladTildeG F k = (2⁻¹ : ℂ) • (lindbladAuxF F k + star (lindbladAuxF F k)) := by rfl

/-- Self-adjoint effective Hamiltonian $H = \tfrac{\mathrm{i}}{2}(F - F^*)$ satisfying
$F = \widetilde{G} - \mathrm{i} H$. -/
def lindbladHamiltonian {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) : H →ₗ[ℂ] H :=
  (Complex.I * 2⁻¹) • (lindbladAuxF F k - star (lindbladAuxF F k))

theorem lindbladHamiltonian_def {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    lindbladHamiltonian F k =
      (Complex.I * 2⁻¹) • (lindbladAuxF F k - star (lindbladAuxF F k)) := by rfl

/-- Anticommutator operator
$G = \widetilde{G} + \mathsf{k}^{00}/(2\dim\mathcal{H})\,\mathbbm{1}$. -/
def lindbladOpG {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) : H →ₗ[ℂ] H :=
  lindbladTildeG F k + (k none none / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H)

theorem lindbladOpG_def {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    lindbladOpG F k =
      lindbladTildeG F k +
        (k none none / (2 * (Module.finrank ℂ H : ℂ))) • (1 : H →ₗ[ℂ] H) := by rfl

/-- Cartesian decomposition $F = \widetilde{G} - \mathrm{i} H$ with self-adjoint operators
$\widetilde{G}$ and $H$. -/
theorem lindbladCartesian_decomp {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    IsSelfAdjoint (lindbladTildeG F k) ∧
      IsSelfAdjoint (lindbladHamiltonian F k) ∧
      lindbladAuxF F k = lindbladTildeG F k - Complex.I • lindbladHamiltonian F k := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    rw [IsSelfAdjoint, lindbladTildeG_def, star_smul, star_add, star_star, add_comm, h2]
  · have hc : star (Complex.I * (2⁻¹ : ℂ)) = -(Complex.I * 2⁻¹) := by simp
    rw [IsSelfAdjoint, lindbladHamiltonian_def, star_smul, star_sub, star_star, hc, ← neg_sub,
      smul_neg, neg_smul, neg_neg]
  · refine LinearMap.ext fun v ↦ ?_
    have hI : Complex.I * (Complex.I * 2⁻¹) = -(2⁻¹ : ℂ) := by
      calc Complex.I * (Complex.I * 2⁻¹) = (Complex.I * Complex.I) * 2⁻¹ := by ring
        _ = -(2⁻¹ : ℂ) := by simp [Complex.I_mul_I]
    simp only [lindbladTildeG_def, lindbladHamiltonian_def, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.add_apply, smul_smul, hI]
    module

/-- In an adapted Hilbert–Schmidt orthonormal basis, `lindbladHamiltonian F k` has vanishing
trace. -/
theorem trace_lindbladHamiltonian_eq_zero {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    (lindbladHamiltonian F k).trace ℂ H = 0 := by
  have htrF : (lindbladAuxF F k).trace ℂ H = 0 := by
    rw [lindbladAuxF_def, map_sum]
    exact Finset.sum_eq_zero fun α _ ↦ by
      rw [map_smul, trace_adapted_some_eq_zero hF α, smul_zero]
  have htrStar : (star (lindbladAuxF F k)).trace ℂ H = 0 := by
    have h1 : (star (lindbladAuxF F k)).trace ℂ H = hsInner (lindbladAuxF F k) 1 := by
      rw [hsInner_def, Module.End.one_eq_id, LinearMap.comp_id]
    rw [h1, hsInner_one_right, htrF, star_zero]
  rw [lindbladHamiltonian_def, map_smul, map_sub, htrF, htrStar, sub_zero, smul_zero]

/-- When the GKS matrix $k$ is Hermitian, `lindbladOpG F k` is self-adjoint. -/
theorem isSelfAdjoint_lindbladOpG {ι₀ : Type*} [Fintype ι₀] (F : Option ι₀ → H →ₗ[ℂ] H)
    {k : Matrix (Option ι₀) (Option ι₀) ℂ} (hk : k.IsHermitian) :
    IsSelfAdjoint (lindbladOpG F k) := by
  refine (lindbladCartesian_decomp F k).1.add ?_
  have hk00 : star (k none none) = k none none := by
    simpa using congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M none none) hk.eq
  have hcoeff : star (k none none / (2 * (Module.finrank ℂ H : ℂ))) =
      k none none / (2 * (Module.finrank ℂ H : ℂ)) := by
    rw [star_div₀, hk00]
    simp
  rw [IsSelfAdjoint, star_smul, star_one, hcoeff]

/-- Intermediate Hamiltonian-plus-anticommutator form of a Hermiticity-preserving superoperator
$\mathcal{K}$ in an adapted Hilbert–Schmidt orthonormal basis. -/
theorem apply_eq_commutator_add_anticommutator_add_sum {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving 𝒦) (ρ : H →ₗ[ℂ] H) :
    let k := gksMatrix F 𝒦
    𝒦 ρ = -(Complex.I • (lindbladHamiltonian F k ∘ₗ ρ - ρ ∘ₗ lindbladHamiltonian F k)) +
      (lindbladOpG F k ∘ₗ ρ + ρ ∘ₗ lindbladOpG F k) +
      ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) • (F (some α) ∘ₗ ρ ∘ₗ star (F (some β))) := by
  intro k
  have hk : k.IsHermitian := (isHermiticityPreserving_iff_isHermitian_gksMatrix hF.1 𝒦).mp hHP
  have hleft : ∑ α : ι₀, (k (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
      (F (some α) ∘ₗ ρ) = lindbladAuxF F k ∘ₗ ρ := by
    refine LinearMap.ext fun v ↦ ?_
    simp [lindbladAuxF_def]
  have hright : ∑ β : ι₀, (k none (some β) / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
      (ρ ∘ₗ star (F (some β))) = ρ ∘ₗ star (lindbladAuxF F k) := by
    have hstarF : star (lindbladAuxF F k) =
        ∑ β : ι₀, (k none (some β) / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
          star (F (some β)) := by
      rw [lindbladAuxF_def, star_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hk0β : star (k (some β) none) = k none (some β) := by
        simpa using congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M none (some β)) hk.eq
      rw [star_smul, star_div₀, hk0β]
      simp
    refine LinearMap.ext fun v ↦ ?_
    rw [hstarF]
    simp [map_sum]
  have hlin : (k none none / (Module.finrank ℂ H : ℂ)) • ρ +
      lindbladAuxF F k ∘ₗ ρ + ρ ∘ₗ star (lindbladAuxF F k) =
      -(Complex.I • (lindbladHamiltonian F k ∘ₗ ρ - ρ ∘ₗ lindbladHamiltonian F k)) +
        (lindbladOpG F k ∘ₗ ρ + ρ ∘ₗ lindbladOpG F k) := by
    obtain ⟨hG, hH, hdecomp⟩ := lindbladCartesian_decomp F k
    have hstarDecomp : star (lindbladAuxF F k) =
        lindbladTildeG F k + Complex.I • lindbladHamiltonian F k := by
      rw [hdecomp, star_sub, hG.star_eq, star_smul, hH.star_eq]
      simp [sub_eq_add_neg]
    rw [hstarDecomp, hdecomp, lindbladOpG_def]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.id_apply, map_add, map_smul]
    module
  rw [apply_eq_adapted_gks_split hF 𝒦 ρ]
  change (k none none / (Module.finrank ℂ H : ℂ)) • ρ +
      (∑ α : ι₀, (k (some α) none / (Real.sqrt (Module.finrank ℂ H) : ℂ)) • (F (some α) ∘ₗ ρ)) +
      (∑ β : ι₀, (k none (some β) / (Real.sqrt (Module.finrank ℂ H) : ℂ)) •
        (ρ ∘ₗ star (F (some β)))) +
      (∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) • (F (some α) ∘ₗ ρ ∘ₗ star (F (some β)))) = _
  rw [hleft, hright, hlin]

/-- Trace identity expressing $\mathrm{Tr}(\mathcal{K}\rho)$ as
$\mathrm{Tr}((2G + \sum_{\alpha,\beta \ge 1} \mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha)\rho)$. -/
theorem trace_apply_eq_trace_lindbladOpG_add {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving 𝒦) (ρ : H →ₗ[ℂ] H) :
    (𝒦 ρ).trace ℂ H =
      (((2 : ℂ) • lindbladOpG F (gksMatrix F 𝒦) +
        ∑ α : ι₀, ∑ β : ι₀, gksMatrix F 𝒦 (some α) (some β) •
          (star (F (some β)) ∘ₗ F (some α))) ∘ₗ ρ).trace ℂ H := by
  let k := gksMatrix F 𝒦
  rw [apply_eq_commutator_add_anticommutator_add_sum hF hHP ρ]
  have hcomm : (-(Complex.I • (lindbladHamiltonian F k ∘ₗ ρ -
      ρ ∘ₗ lindbladHamiltonian F k))).trace ℂ H = 0 := by
    rw [map_neg, map_smul, map_sub]
    have h := LinearMap.trace_mul_comm ℂ (lindbladHamiltonian F k) ρ
    change -(Complex.I • ((lindbladHamiltonian F k * ρ).trace ℂ H -
      (ρ * lindbladHamiltonian F k).trace ℂ H)) = 0
    rw [h, sub_self, smul_zero, neg_zero]
  have hanti : (lindbladOpG F k ∘ₗ ρ + ρ ∘ₗ lindbladOpG F k).trace ℂ H =
      (((2 : ℂ) • lindbladOpG F k) ∘ₗ ρ).trace ℂ H := by
    rw [map_add, LinearMap.smul_comp, map_smul]
    have h := LinearMap.trace_mul_comm ℂ ρ (lindbladOpG F k)
    change (lindbladOpG F k * ρ).trace ℂ H + (ρ * lindbladOpG F k).trace ℂ H =
      2 • (lindbladOpG F k * ρ).trace ℂ H
    rw [h, two_smul]
  have hsum : (∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
      (F (some α) ∘ₗ ρ ∘ₗ star (F (some β)))).trace ℂ H =
      ((∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
        (star (F (some β)) ∘ₗ F (some α))) ∘ₗ ρ).trace ℂ H := by
    have hsum_op : (∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
          (star (F (some β)) ∘ₗ F (some α))) ∘ₗ ρ =
        ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
          ((star (F (some β)) ∘ₗ F (some α)) ∘ₗ ρ) := by
      refine LinearMap.ext fun v ↦ ?_
      simp
    rw [hsum_op, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    change ((F (some α) * ρ) * star (F (some β))).trace ℂ H =
      (star (F (some β)) * F (some α) * ρ).trace ℂ H
    rw [LinearMap.trace_mul_comm, mul_assoc]
  rw [map_add, map_add, hcomm, zero_add, hanti, hsum, ← map_add, ← LinearMap.add_comp]

/-- If $\mathrm{Tr}(\mathcal{K}\rho) = 0$ for every self-adjoint $\rho \in \mathsf{B}(\mathcal{H})$,
then $G = -\tfrac{1}{2} \sum_{\alpha,\beta \ge 1} \mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha$. -/
theorem lindbladOpG_eq_neg_half_sum_of_trace_hermitian_eq_zero {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving 𝒦)
    (htr : ∀ ρ ∈ hermitianSubspace H, (𝒦 ρ).trace ℂ H = 0) :
    lindbladOpG F (gksMatrix F 𝒦) =
      -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, gksMatrix F 𝒦 (some α) (some β) •
        (star (F (some β)) ∘ₗ F (some α))) := by
  let k := gksMatrix F 𝒦
  have hk : k.IsHermitian := (isHermiticityPreserving_iff_isHermitian_gksMatrix hF.1 𝒦).mp hHP
  let S : H →ₗ[ℂ] H := ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) • (star (F (some β)) ∘ₗ F (some α))
  let M : H →ₗ[ℂ] H := (2 : ℂ) • lindbladOpG F k + S
  have hS : IsSelfAdjoint S := by
    rw [IsSelfAdjoint]
    dsimp only [S]
    simp_rw [star_sum, star_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hkαβ : star (k (some α) (some β)) = k (some β) (some α) := by
      simpa using congrArg (fun A : Matrix (Option ι₀) (Option ι₀) ℂ ↦ A (some β) (some α)) hk.eq
    change star (k (some α) (some β)) • star (star (F (some β)) * F (some α)) =
      k (some β) (some α) • (star (F (some α)) * F (some β))
    rw [hkαβ, star_mul, star_star]
  have hM_sa : IsSelfAdjoint M := by
    refine IsSelfAdjoint.add ?_ hS
    rw [IsSelfAdjoint, star_smul, (isSelfAdjoint_lindbladOpG F hk).star_eq]
    simp
  have hM0 : M = 0 := by
    rw [← hsInner_self_eq_zero_iff, hsInner_def, hM_sa.star_eq]
    exact (trace_apply_eq_trace_lindbladOpG_add hF hHP M).symm.trans
      (htr M ((mem_hermitianSubspace_iff M).mpr hM_sa))
  refine LinearMap.ext fun v ↦ ?_
  have hv := congrArg (fun T : H →ₗ[ℂ] H ↦ (2⁻¹ : ℂ) • T v) hM0
  simp only [M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_add,
    smul_smul, smul_zero] at hv
  have h2 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  rw [h2, one_smul] at hv
  exact eq_neg_of_add_eq_zero_left hv

/-- When $\mathcal{K}$ is Hermiticity-preserving and trace-annihilating, $G = -\tfrac{1}{2}
\sum_{\alpha,\beta \ge 1} \mathsf{k}^{\alpha\beta} F_\beta^* F_\alpha$. -/
theorem lindbladOpG_eq_neg_half_sum {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving 𝒦)
    (hTA : IsTraceAnnihilatingOp 𝒦) :
    lindbladOpG F (gksMatrix F 𝒦) =
      -((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, gksMatrix F 𝒦 (some α) (some β) •
        (star (F (some β)) ∘ₗ F (some α))) :=
  lindbladOpG_eq_neg_half_sum_of_trace_hermitian_eq_zero hF hHP fun ρ _ ↦
    (isTraceAnnihilatingOp_iff 𝒦).mp hTA ρ

/-- Non-diagonal GKSL representation of a Hermiticity-preserving, trace-annihilating superoperator
$\mathcal{K}$ in an adapted Hilbert–Schmidt orthonormal basis. -/
theorem apply_eq_nondiag_lindblad {ι₀ : Type*} [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    {𝒦 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hHP : IsHermiticityPreserving 𝒦)
    (hTA : IsTraceAnnihilatingOp 𝒦) (ρ : H →ₗ[ℂ] H) :
    let k := gksMatrix F 𝒦
    𝒦 ρ = -(Complex.I • (lindbladHamiltonian F k ∘ₗ ρ - ρ ∘ₗ lindbladHamiltonian F k)) +
      ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
        (F (some α) ∘ₗ ρ ∘ₗ star (F (some β)) -
          (2⁻¹ : ℂ) • ((star (F (some β)) ∘ₗ F (some α)) ∘ₗ ρ +
            ρ ∘ₗ (star (F (some β)) ∘ₗ F (some α)))) := by
  intro k
  have hsplit := apply_eq_commutator_add_anticommutator_add_sum hF hHP ρ
  dsimp only at hsplit
  rw [hsplit, lindbladOpG_eq_neg_half_sum hF hHP hTA]
  change -(Complex.I • (lindbladHamiltonian F k ∘ₗ ρ - ρ ∘ₗ lindbladHamiltonian F k)) +
      ((-((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
          (star (F (some β)) ∘ₗ F (some α)))) ∘ₗ ρ +
        ρ ∘ₗ (-((2⁻¹ : ℂ) • ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) •
          (star (F (some β)) ∘ₗ F (some α))))) +
      ∑ α : ι₀, ∑ β : ι₀, k (some α) (some β) • (F (some α) ∘ₗ ρ ∘ₗ star (F (some β))) = _
  rw [add_assoc]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, map_neg, map_smul, map_sum, Finset.smul_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  module

end CartesianAndNonDiagonalLindblad

section Erratum3b

/-- On `EuclideanSpace ℂ (Fin 2)` with the adapted Pauli basis `pauliAdaptedONB`, unitary
Liouvillian $\mathcal{K}(\rho) = -\mathrm{i}[F_3, \rho]$, and pure density state
$\rho_+ = \tfrac{1}{2}(\mathbbm{1} + \sigma_1)$, the unscaled operator `lindbladAuxFPrinted` omits
$1/\sqrt{2}$, scaling the commutator-plus-anticommutator expansion by $\sqrt{2}$ so that it fails
to equal $\mathcal{K}(\rho_+)$. -/
theorem erratum_3b_lindbladAuxFPrinted_counterexample :
    let H2 := EuclideanSpace ℂ (Fin 2)
    let e2 := EuclideanSpace.basisFun (Fin 2) ℂ
    let F := pauliAdaptedONB
    let F3 := F (some 2)
    let 𝒦 : (H2 →ₗ[ℂ] H2) →ₗ[ℂ] (H2 →ₗ[ℂ] H2) :=
      { toFun ρ := -(Complex.I • (F3 ∘ₗ ρ - ρ ∘ₗ F3))
        map_add' _ _ := by
          refine LinearMap.ext fun v ↦ ?_
          simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.comp_apply, LinearMap.add_apply, map_add]
          module
        map_smul' _ _ := by
          refine LinearMap.ext fun v ↦ ?_
          simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.comp_apply, map_smul, RingHom.id_apply]
          module }
    let k := gksMatrix F 𝒦
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i _ ↦ if i = 0 then ((Real.sqrt 2 : ℂ)⁻¹) else 0
    let ρ : H2 →ₗ[ℂ] H2 := (opToMatrix e2).symm (Rᴴ * R)
    let H_printed : H2 →ₗ[ℂ] H2 :=
      (Complex.I * 2⁻¹) • (lindbladAuxFPrinted F k - star (lindbladAuxFPrinted F k))
    let G_printed : H2 →ₗ[ℂ] H2 :=
      (2⁻¹ : ℂ) • (lindbladAuxFPrinted F k + star (lindbladAuxFPrinted F k)) +
        (k none none / (2 * (Module.finrank ℂ H2 : ℂ))) • (1 : H2 →ₗ[ℂ] H2)
    let rhs_printed : H2 →ₗ[ℂ] H2 :=
      -(Complex.I • (H_printed ∘ₗ ρ - ρ ∘ₗ H_printed)) + (G_printed ∘ₗ ρ + ρ ∘ₗ G_printed) +
        ∑ α : Fin 3, ∑ β : Fin 3, k (some α) (some β) • (F (some α) ∘ₗ ρ ∘ₗ star (F (some β)))
    IsHermiticityPreserving 𝒦 ∧
      IsTraceAnnihilatingOp 𝒦 ∧
      IsDensityOp ρ ∧
      lindbladAuxFPrinted F k = (Real.sqrt 2 : ℂ) • lindbladAuxF F k ∧
      rhs_printed = (Real.sqrt 2 : ℂ) • 𝒦 ρ ∧
      rhs_printed ≠ 𝒦 ρ := by
  intro H2 e2 F F3 𝒦 k R ρ H_printed G_printed rhs_printed
  have hF : IsAdaptedHSOrthonormalBasis F := isAdaptedHSOrthonormalBasis_pauliAdaptedONB
  have hF3_sa : IsSelfAdjoint F3 := isSelfAdjoint_pauliOpONB 3
  have hF0_sa : IsSelfAdjoint (F none) := isSelfAdjoint_pauliOpONB 0
  have hHP : IsHermiticityPreserving 𝒦 := by
    rw [isHermiticityPreserving_iff_map_star]
    intro X
    change -(Complex.I • (F3 * star X - star X * F3)) =
      star (-(Complex.I • (F3 * X - X * F3)))
    rw [star_neg, star_smul, star_sub, star_mul, star_mul, hF3_sa.star_eq]
    refine LinearMap.ext fun v ↦ ?_
    simp only [Complex.star_def, Complex.conj_I, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    module
  have hTA : IsTraceAnnihilatingOp 𝒦 := by
    rw [isTraceAnnihilatingOp_iff]
    intro X
    change (-(Complex.I • (F3 * X - X * F3))).trace ℂ H2 = 0
    rw [map_neg, map_smul, map_sub, LinearMap.trace_mul_comm, sub_self, smul_zero, neg_zero]
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹ := by
    calc ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
        = ((Real.sqrt 2 : ℂ) * Real.sqrt 2)⁻¹ := (mul_inv _ _).symm
      _ = ((2 : ℝ) : ℂ)⁻¹ := by norm_cast; rw [Real.mul_self_sqrt (by norm_num)]
      _ = 2⁻¹ := by norm_num
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hRR_entry (p q : Fin 2) : (Rᴴ * R) p q = 2⁻¹ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.of_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, map_zero, zero_mul, add_zero, hs2]
  have hρ : IsDensityOp ρ := by
    rw [isDensityOp_iff]
    refine ⟨?_, ?_⟩
    · rw [← posSemidef_opToMatrix_iff e2, StarAlgEquiv.apply_symm_apply]
      exact Matrix.posSemidef_conjTranspose_mul_self R
    · rw [← trace_opToMatrix e2, StarAlgEquiv.apply_symm_apply, Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, hRR_entry]
      norm_num
  let m : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ :=
    Matrix.of fun a b ↦
      if a = some 2 ∧ b = none then -Complex.I * Real.sqrt 2
      else if a = none ∧ b = some 2 then Complex.I * Real.sqrt 2
      else 0
  have hk_eq : k = m := by
    dsimp only [k]
    rw [gksMatrix_eq_iff hF.1]
    intro X
    have hF0 : F none = ((Real.sqrt 2 : ℂ)⁻¹) • (1 : H2 →ₗ[ℂ] H2) := by
      simpa [finrank_euclideanSpace] using hF.2
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option, Fin.sum_univ_three]
    simp only [m, Matrix.of_apply, Fin.isValue, Option.some.injEq, reduceCtorEq, and_self,
      and_false, false_and, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, zero_smul, add_zero, zero_add]
    rw [hF0_sa.star_eq, hF3_sa.star_eq, hF0]
    refine LinearMap.ext fun v ↦ ?_
    simp only [𝒦, F3, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, map_smul, smul_smul]
    have hmul1 : (-Complex.I * Real.sqrt 2) * (Real.sqrt 2 : ℂ)⁻¹ = -Complex.I := by
      rw [mul_assoc, mul_inv_cancel₀ hsqrt2_ne, mul_one]
    have hmul2 : (Complex.I * Real.sqrt 2) * (Real.sqrt 2 : ℂ)⁻¹ = Complex.I := by
      rw [mul_assoc, mul_inv_cancel₀ hsqrt2_ne, mul_one]
    rw [hmul1, hmul2]
    module
  have hAuxRep : lindbladAuxF F k = (-Complex.I) • F3 := by
    rw [lindbladAuxF_def, hk_eq, Fin.sum_univ_three]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, m, Matrix.of_apply,
      Fin.isValue, Option.some.injEq, reduceCtorEq, and_true, false_and,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, zero_div,
      zero_smul, zero_add]
    rw [mul_div_cancel_right₀ _ hsqrt2_ne]
  have hAuxPrint : lindbladAuxFPrinted F k = (-Complex.I * Real.sqrt 2) • F3 := by
    rw [lindbladAuxFPrinted_def, hk_eq, Fin.sum_univ_three]
    simp [m, Matrix.of_apply, F3]
  have hscale : lindbladAuxFPrinted F k = (Real.sqrt 2 : ℂ) • lindbladAuxF F k := by
    rw [hAuxPrint, hAuxRep, smul_smul]
    congr 1
    ring
  have hHp : H_printed = (Real.sqrt 2 : ℂ) • F3 := by
    dsimp only [H_printed]
    rw [hAuxPrint, star_smul, hF3_sa.star_eq, ← sub_smul, smul_smul]
    congr 1
    simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    calc (Complex.I * 2⁻¹) * (-Complex.I * Real.sqrt 2 - Complex.I * Real.sqrt 2)
        = -(Complex.I * Complex.I) * Real.sqrt 2 := by ring
      _ = (Real.sqrt 2 : ℂ) := by simp [Complex.I_mul_I]
  have hGp : G_printed = 0 := by
    dsimp only [G_printed]
    have hk00 : k none none = 0 := by rw [hk_eq]; simp [m]
    rw [hAuxPrint, hk00, star_smul, hF3_sa.star_eq, zero_div, zero_smul, add_zero, ← add_smul,
      smul_smul]
    have hc : (2⁻¹ : ℂ) * (-Complex.I * Real.sqrt 2 + star (-Complex.I * Real.sqrt 2)) = 0 := by
      simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      ring
    rw [hc, zero_smul]
  have hrhs : rhs_printed = (Real.sqrt 2 : ℂ) • 𝒦 ρ := by
    have hsub0 : ∑ α : Fin 3, ∑ β : Fin 3, k (some α) (some β) •
        (F (some α) ∘ₗ ρ ∘ₗ star (F (some β))) = 0 := by
      rw [hk_eq]
      exact Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by simp [m]
    dsimp only [rhs_printed]
    rw [hHp, hGp, hsub0]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.zero_comp, LinearMap.comp_zero, add_zero, 𝒦, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_smul]
    module
  have hKρ_entry : opToMatrix e2 (𝒦 ρ) 0 1 = -Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    have hF3_mat : opToMatrix e2 F3 = pauliONBMat 3 := by
      change opToMatrix e2 ((opToMatrix e2).symm (pauliONBMat 3)) = pauliONBMat 3
      exact StarAlgEquiv.apply_symm_apply _ _
    have hP00 : TauCeti.pauli ![0, 0, 1] 0 0 = 1 := by simp [TauCeti.pauli_apply]
    have hP01 : TauCeti.pauli ![0, 0, 1] 0 1 = 0 := by simp [TauCeti.pauli_apply]
    have hP11 : TauCeti.pauli ![0, 0, 1] 1 1 = -1 := by simp [TauCeti.pauli_apply]
    change opToMatrix e2 (-(Complex.I • (F3 * ρ - ρ * F3))) 0 1 = _
    rw [map_neg, map_smul, map_sub, map_mul, map_mul, hF3_mat,
      show opToMatrix e2 ρ = Rᴴ * R from StarAlgEquiv.apply_symm_apply _ _]
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, hRR_entry, pauliONBMat_three, hP00, hP01, hP11, smul_eq_mul]
    ring
  refine ⟨hHP, hTA, hρ, hscale, hrhs, ?_⟩
  rw [hrhs]
  intro heq
  have hentry := congrArg (fun T : H2 →ₗ[ℂ] H2 ↦ opToMatrix e2 T 0 1) heq
  simp only [map_smul, Matrix.smul_apply, hKρ_entry, smul_eq_mul] at hentry
  have h1 : (Real.sqrt 2 : ℂ) * (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) = -Complex.I := by
    calc (Real.sqrt 2 : ℂ) * (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹)
        = -Complex.I * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = -Complex.I := by rw [mul_inv_cancel₀ hsqrt2_ne, mul_one]
  rw [h1] at hentry
  have him := congrArg Complex.im hentry
  simp only [Complex.neg_im, Complex.I_im, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
    zero_mul, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal, zero_add] at him
  have hpos : (Real.sqrt 2)⁻¹ ≠ 1 := by
    intro hinv
    have hsq2 : Real.sqrt 2 = 1 := inv_eq_one.mp hinv
    have : (Real.sqrt 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsq2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
    norm_num at this
  have hdiv : Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ := by
    rw [div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr (by norm_num)).ne', one_div]
  rw [hdiv] at him
  exact hpos (by linarith)

end Erratum3b

/-! ### 4. Principal $(N^2 - 1) \times (N^2 - 1)$ GKS submatrix -/

section Submatrix

/-- The $(N^2 - 1) \times (N^2 - 1)$ principal submatrix $(k_{\mathrm{some}\,\alpha,
\mathrm{some}\,\beta})$ of an `Option ι₀`-indexed GKS matrix. -/
def lindbladSubmatrix {ι₀ : Type*} (k : Matrix (Option ι₀) (Option ι₀) ℂ) : Matrix ι₀ ι₀ ℂ :=
  Matrix.of fun α β ↦ k (some α) (some β)

theorem lindbladSubmatrix_def {ι₀ : Type*} (k : Matrix (Option ι₀) (Option ι₀) ℂ) :
    lindbladSubmatrix k = Matrix.of fun α β ↦ k (some α) (some β) := by rfl

@[simp, grind =] theorem lindbladSubmatrix_apply {ι₀ : Type*}
    (k : Matrix (Option ι₀) (Option ι₀) ℂ) (α β : ι₀) :
    lindbladSubmatrix k α β = k (some α) (some β) := by rfl

/-- If $k$ is Hermitian, then its principal submatrix `lindbladSubmatrix k` is Hermitian. -/
theorem isHermitian_lindbladSubmatrix {ι₀ : Type*} {k : Matrix (Option ι₀) (Option ι₀) ℂ}
    (hk : k.IsHermitian) : (lindbladSubmatrix k).IsHermitian := by
  ext α β
  simpa using congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M (some α) (some β)) hk.eq

end Submatrix

end Papers.arxiv_2408_03086
