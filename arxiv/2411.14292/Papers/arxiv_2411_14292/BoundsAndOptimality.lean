module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v2), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.LinkProduct
public import PaperLib.InformationTheory.QuantumEntropy.MaxRelativeEntropy
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2411_14292.Setup

import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Error Bounds, Max-Relative Entropy Duality, Unified Optimality, and Naive Repetition

General theoretical framework for hypothesis testing of symmetry in quantum dynamics from
`arXiv:2411.14292v2` (`PRA_v2.tex`).

## Main declarations

* **Optimal Type-II error probabilities**: `optTypeIIError`, `optTypeIIErrorICO`,
  `optTypeIIErrorSeq`, `optTypeIIErrorPar`, `optTypeIIError_le_of_mem`, `optTypeIIError_nonneg`,
  `optTypeIIError_le_one`, `optTypeIIErrorICO_le_optTypeIIErrorSeq`,
  `optTypeIIErrorSeq_le_optTypeIIErrorPar`, `optTypeIIErrorPar_succ_le`,
  `optTypeIIErrorSeq_succ_le`, `optTypeIIErrorICO_succ_le`.
* **Performance operator expectation & common eigenstates**: `stateProj`, `stateChoiTest`,
  `expectation_abs_sq_eq_trace_performanceOp`, `expectation_abs_sq_eq_re_trace_performanceOp`,
  `IsCommonEigenstate`, `isCommonEigenstate_iff_expectation_eq_one`,
  `isCommonEigenstate_iff_trace_performanceOp_eq_one`,
  `isCommonEigenstate_iff_forall_mem_support`.
* **Parallel protocol & upper bound**: `measureChannel`, `measureChannel_apply`,
  `choiOperator_measureChannel`, `parallelProtocolComb_apply_eq_measureChannel`,
  `theorem_parallel_protocol`, `upperBoundZero`, `upperBoundZero_eq_sInf_isCommonEigenstate`,
  `optTypeIIError_zero_le_upperBoundZero`, `exists_upperBoundZero_attained`.
* **SDP & max-relative entropy lower bound**: `lowerBoundPrimal`, `lowerBoundDual`,
  `lowerBoundPrimal_eq_lowerBoundDual`, `exists_lowerBoundPrimal_attained`,
  `exists_lowerBoundDual_attained`, `lowerBound_le_optTypeIIError`,
  `theorem_maxRelativeEntropy_lower_bound`, `exists_maxRelativeEntropy_haarUnitary_lower_bound`.
* **Unified optimality condition**: `optTypeIIError_le_one_sub_mul_zero`,
  `unified_bounds_sandwich`, `unified_optimality_of_exists_parallelComb`, `unified_optimality_eq`,
  `unified_optimality_of_commonEigenstate`.
* **General naive repetition protocol**: `andPostprocessChannel`, `andPostprocessChannel_apply`,
  `andPostprocessChannel_piKronecker`, `tensorProductState`, `norm_tensorProductState`,
  `inner_tensorProductState`, `unitaryTensorPow_mulVec_tensorProductState`,
  `isCommonEigenstate_tensorProductState`, `naiveRepetition_protocol`.

## Source correspondence

From `arXiv:2411.14292v2` (`PRA_v2.tex`):
* Eqs. (3)–(4) (L555, L563–565): `optTypeIIError`, `optTypeIIErrorICO`, `optTypeIIErrorSeq`,
  `optTypeIIErrorPar`.
* `\label{thm:trE}` (Eq. (S16), L1567–1584): `expectation_abs_sq_eq_trace_performanceOp`.
* `\label{cor:common_es_alpha}` (Eq. (S19), L1585–1590):
  `isCommonEigenstate_iff_trace_performanceOp_eq_one`, `isCommonEigenstate_iff_expectation_eq_one`,
  `isCommonEigenstate_iff_forall_mem_support`.
* Theorem 2 / App. Theorem (Eqs. (7)–(8), (S20)–(S22), L587–601, L1594–1617):
  `measureChannel`, `choiOperator_measureChannel`, `parallelProtocolComb_apply_eq_measureChannel`,
  `theorem_parallel_protocol`.
* `\label{thm:upper_bound_main}` / App. Corollary (Eq. (6), L576–586, L1619–1625):
  `upperBoundZero`, `optTypeIIError_zero_le_upperBoundZero`, `exists_upperBoundZero_attained`.
* `\label{lem:lower_bound_ep}` & Theorem 3 (Eqs. (9)–(10), (S47)–(S53), L605–619, L1862–1892):
  `lowerBoundPrimal`, `lowerBoundDual`, `lowerBoundPrimal_eq_lowerBoundDual`,
  `lowerBound_le_optTypeIIError`, `theorem_maxRelativeEntropy_lower_bound`,
  `exists_maxRelativeEntropy_haarUnitary_lower_bound`.
* App. §IV Propositions & Corollary (L1895–1953): `optTypeIIError_le_one_sub_mul_zero`,
  `unified_bounds_sandwich`, `unified_optimality_eq`, `unified_optimality_of_exists_parallelComb`.
* App. §II.D Proposition (Eq. (S36), L1758–1774): `andPostprocessChannel`,
  `andPostprocessChannel_piKronecker`, `tensorProductState`, `naiveRepetition_protocol`.

## Formalization Notes

* Theorem 2 (Eqs. (7) and (S20)): under the Choi convention of Eq. (S1), the Choi operator of
  `measureChannel ψ hψ` requires entrywise conjugation on $|\psi\rangle\langle\psi|$
  (`(stateProj ψ).map star ⊗ₖ |0⟩⟨0| + (1 - (stateProj ψ).map star) ⊗ₖ |1⟩⟨1|`).
* App. Lemma `lem:lower_bound_ep` (Eq. (S48)): formalized with the dual constraint
  $\Omega_{\mu_1}^{(m)} - t \Omega_{\mu_0}^{(m)} \succeq 0$ matching Eq. (10) and Eq. (S53).
* App. §II.D Proposition (Eq. (S36)): formalized with the AND postprocessing formula
  $|1\rangle\langle 1| + (\prod_j \langle 0 | \rho_j | 0 \rangle) Z$.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_14292

open MeasureTheory
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Private Helpers -/

section PrivateHelpers

private lemma norm_unitary_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (ψ : EuclideanSpace ℂ α) :
    ‖WithLp.toLp 2 (W *ᵥ ψ.ofLp)‖ = ‖ψ‖ := by
  have hnorm (v : EuclideanSpace ℂ α) : ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := by
    simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, Complex.conj_mul']
  have hunit : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hsq : ‖WithLp.toLp 2 (W *ᵥ ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := Complex.ofReal_injective <| by
    rw [hnorm, hnorm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
      Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ ψ.ofLp)), norm_nonneg ψ]

private lemma norm_sub_inner_smul_sq {α : Type*} [Fintype α]
    {ψ v : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) :
    ‖v - ⟪ψ, v⟫_ℂ • ψ‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 := by
  have h1 : ((‖v - ⟪ψ, v⟫_ℂ • ψ‖ ^ 2 : ℝ) : ℂ) =
      ⟪v - ⟪ψ, v⟫_ℂ • ψ, v - ⟪ψ, v⟫_ℂ • ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  have hpp : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hvp : ⟪v, ψ⟫_ℂ = (starRingEnd ℂ) ⟪ψ, v⟫_ℂ := (inner_conj_symm v ψ).symm
  have hmul : (starRingEnd ℂ) ⟪ψ, v⟫_ℂ * ⟪ψ, v⟫_ℂ = ((‖⟪ψ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, hvv, hpp, hvp, Complex.ofReal_sub]
  linear_combination -hmul

private lemma exists_smul_iff_norm_inner_sq_eq_one {α : Type*} [Fintype α]
    {ψ v : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) :
    (∃ c : ℂ, v = c • ψ) ↔ ‖⟪ψ, v⟫_ℂ‖ ^ 2 = 1 := by
  refine ⟨?_, fun h ↦ ⟨⟪ψ, v⟫_ℂ, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    have hc : ‖c‖ = 1 := by simpa [norm_smul, hψ] using hv
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp [hc]
  · have h0 : ‖v - ⟪ψ, v⟫_ℂ • ψ‖ ^ 2 = 0 := by rw [norm_sub_inner_smul_sq hψ, hv, h]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

private lemma posSemidef_single_diag {α : Type*} [Finite α] [DecidableEq α] (x₀ : α) :
    (Matrix.single x₀ x₀ (1 : ℂ)).PosSemidef := by
  let e : α → ℂ := fun i ↦ if x₀ = i then 1 else 0
  have heq : Matrix.single x₀ x₀ (1 : ℂ) = Matrix.vecMulVec e (star e) := by
    ext i j; by_cases hi : x₀ = i <;> by_cases hj : x₀ = j <;>
      simp [e, Matrix.single_apply, Matrix.vecMulVec_apply, hi, hj]
  exact heq ▸ Matrix.posSemidef_vecMulVec_self_star e

private lemma one_sub_vecMulVec_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) :
    (1 - Matrix.vecMulVec v.ofLp (star v.ofLp)).PosSemidef := by
  have hherm : (1 - Matrix.vecMulVec v.ofLp (star v.ofLp)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1; ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  let xE : EuclideanSpace ℂ α := WithLp.toLp 2 x
  have hnorm_sq : star x ⬝ᵥ x = ((‖xE‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum,
      Complex.ofReal_pow, xE]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, Complex.conj_mul']
  have hquad : star x ⬝ᵥ (Matrix.vecMulVec v.ofLp (star v.ofLp) *ᵥ x) =
      ((‖⟪v, xE⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hfac : star x ⬝ᵥ (Matrix.vecMulVec v.ofLp (star v.ofLp) *ᵥ x) =
        star (star v.ofLp ⬝ᵥ x) * (star v.ofLp ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdot : star v.ofLp ⬝ᵥ x = ⟪v, xE⟫_ℂ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm, xE]
    rw [hfac, hdot, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm_sq, hquad,
    ← Complex.ofReal_sub, ← norm_sub_inner_smul_sq hv, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, (Complex.ofReal_im _).symm⟩

private def traceMulRightCLM {α : Type*} [Fintype α] (B : Matrix α α ℂ) :
    Matrix α α ℂ →L[ℂ] ℂ where
  toFun A := (A * B).trace
  map_add' A₁ A₂ := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]
  cont := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const

private lemma continuous_inner_unitaryTensorPow {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ) := by
  have heq : (fun U : Matrix.unitaryGroup d ℂ ↦
      ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ) =
      fun U : Matrix.unitaryGroup d ℂ ↦ ∑ i : Fin m → d, star (ψ.ofLp i) *
        ∑ j : Fin m → d, unitaryTensorPow m (U : Matrix d d ℂ) i j * ψ.ofLp j :=
    funext fun U ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, Complex.star_def]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [heq]
  have hU : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      unitaryTensorPow m (U : Matrix d d ℂ)) :=
    (continuous_unitaryTensorPow (d := d) m).comp continuous_subtype_val
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
    continuous_finsetSum _ fun j _ ↦ (hU.matrix_elem i j).mul continuous_const

end PrivateHelpers

/-! ### 1. Optimal Type-II Error Probabilities and Comb Hierarchy -/

section OptimalTypeIIError

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The constant-accept comb has Type-I error `0` under any measure `μ₀`. -/
@[simp] theorem typeIError_constAcceptComb [Nonempty d]
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) :
    typeIError μ₀ m (constAcceptComb d m) = 0 := by
  simp [typeIError_def, combApplyUnitary_constAcceptComb]

/-- The constant-accept comb has Type-II error `1` under any probability measure `μ₁`. -/
@[simp] theorem typeIIError_constAcceptComb [Nonempty d]
    (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₁] (m : ℕ) :
    typeIIError μ₁ m (constAcceptComb d m) = 1 := by
  simp [typeIIError_def, combApplyUnitary_constAcceptComb]

/-- The constant-reject comb has Type-I error `1` under any probability measure `μ₀`. -/
@[simp] theorem typeIError_constRejectComb [Nonempty d]
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] (m : ℕ) :
    typeIError μ₀ m (constRejectComb d m) = 1 := by
  simp [typeIError_def, combApplyUnitary_constRejectComb]

/-- The constant-reject comb has Type-II error `0` under any measure `μ₁`. -/
@[simp] theorem typeIIError_constRejectComb [Nonempty d]
    (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) :
    typeIIError μ₁ m (constRejectComb d m) = 0 := by
  simp [typeIIError_def, combApplyUnitary_constRejectComb]

/-- Linearity of `typeIError` under real linear combinations of combs. -/
theorem typeIError_add_smul {m : ℕ} (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₀]
    (a b : ℝ) (J₁ J₂ : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIError μ₀ m (a • J₁ + b • J₂) = a * typeIError μ₀ m J₁ + b * typeIError μ₀ m J₂ := by
  rw [typeIError_eq_linkProduct, typeIError_eq_linkProduct, typeIError_eq_linkProduct,
    Matrix.linkProductLeft_add_right, Matrix.linkProductLeft_smul_right,
    Matrix.linkProductLeft_smul_right, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

/-- Linearity of `typeIIError` under real linear combinations of combs. -/
theorem typeIIError_add_smul {m : ℕ} (μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁]
    (a b : ℝ) (J₁ J₂ : Matrix (CombIndex d m) (CombIndex d m) ℂ) :
    typeIIError μ₁ m (a • J₁ + b • J₂) = a * typeIIError μ₁ m J₁ + b * typeIIError μ₁ m J₂ := by
  rw [typeIIError_eq_linkProduct, typeIIError_eq_linkProduct, typeIIError_eq_linkProduct,
    Matrix.linkProductLeft_add_right, Matrix.linkProductLeft_smul_right,
    Matrix.linkProductLeft_smul_right, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

/-- Optimal average Type-II error probability over a comb family `S` with Type-I error `≤ ε`
(Eqs. (3)–(4)). -/
def optTypeIIError {m : ℕ} (S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ))
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (ε : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ J ∈ S, typeIError μ₀ m J ≤ ε ∧ v = typeIIError μ₁ m J}

/-- Definitional expansion of `optTypeIIError`. -/
theorem optTypeIIError_def {m : ℕ} (S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ))
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (ε : ℝ) :
    optTypeIIError S μ₀ μ₁ ε =
      sInf {v : ℝ | ∃ J ∈ S, typeIError μ₀ m J ≤ ε ∧ v = typeIIError μ₁ m J} := by rfl

/-- Optimal Type-II error $\beta_\epsilon^{(m)}$ over all `m`-slot quantum combs (ICO). -/
def optTypeIIErrorICO (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : ℝ :=
  optTypeIIError {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsQuantumComb J} μ₀ μ₁ ε

/-- Definitional expansion of `optTypeIIErrorICO`. -/
theorem optTypeIIErrorICO_def (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) :
    optTypeIIErrorICO μ₀ μ₁ m ε =
      optTypeIIError {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsQuantumComb J} μ₀ μ₁ ε := by
  rfl

/-- Optimal Type-II error over all sequential (adaptive) `m`-slot quantum combs. -/
def optTypeIIErrorSeq (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : ℝ :=
  optTypeIIError {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsSequentialComb J} μ₀ μ₁ ε

/-- Definitional expansion of `optTypeIIErrorSeq`. -/
theorem optTypeIIErrorSeq_def (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) :
    optTypeIIErrorSeq μ₀ μ₁ m ε =
      optTypeIIError {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsSequentialComb J} μ₀ μ₁ ε :=
  by rfl

/-- Optimal Type-II error over all parallel `m`-slot quantum combs. -/
def optTypeIIErrorPar (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : ℝ :=
  optTypeIIError {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsParallelComb J} μ₀ μ₁ ε

/-- Definitional expansion of `optTypeIIErrorPar`. -/
theorem optTypeIIErrorPar_def (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) :
    optTypeIIErrorPar μ₀ μ₁ m ε =
      optTypeIIError {J : Matrix (CombIndex d m) (CombIndex d m) ℂ | IsParallelComb J} μ₀ μ₁ ε :=
  by rfl

private lemma bddBelow_optTypeIIError_set {m : ℕ}
    {S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)} (hS : ∀ J ∈ S, IsQuantumComb J)
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] (ε : ℝ) :
    BddBelow {v : ℝ | ∃ J ∈ S, typeIError μ₀ m J ≤ ε ∧ v = typeIIError μ₁ m J} :=
  ⟨0, fun _ ⟨J, hJS, _, hv⟩ ↦ hv ▸ typeIIError_nonneg μ₁ (hS J hJS)⟩

/-- Any feasible comb `J ∈ S` with `typeIError μ₀ m J ≤ ε` upper-bounds `optTypeIIError S`. -/
theorem optTypeIIError_le_of_mem {m : ℕ}
    {S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)} (hS : ∀ J ∈ S, IsQuantumComb J)
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] {ε : ℝ}
    {J : Matrix (CombIndex d m) (CombIndex d m) ℂ} (hJS : J ∈ S) (hα : typeIError μ₀ m J ≤ ε) :
    optTypeIIError S μ₀ μ₁ ε ≤ typeIIError μ₁ m J :=
  csInf_le (bddBelow_optTypeIIError_set hS μ₀ μ₁ ε) ⟨J, hJS, hα, rfl⟩

/-- `optTypeIIError` is nonnegative for any subfamily of quantum combs and finite `μ₁`. -/
theorem optTypeIIError_nonneg {m : ℕ}
    {S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)} (hS : ∀ J ∈ S, IsQuantumComb J)
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] (ε : ℝ) :
    0 ≤ optTypeIIError S μ₀ μ₁ ε :=
  Real.sInf_nonneg fun _ ⟨J, hJS, _, hv⟩ ↦ hv ▸ typeIIError_nonneg μ₁ (hS J hJS)

/-- `optTypeIIError` is at most `1` for any subfamily of quantum combs and probability `μ₁`. -/
theorem optTypeIIError_le_one {m : ℕ}
    {S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)} (hS : ∀ J ∈ S, IsQuantumComb J)
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₁] (ε : ℝ) :
    optTypeIIError S μ₀ μ₁ ε ≤ 1 := by
  by_cases hne : {v : ℝ | ∃ J ∈ S, typeIError μ₀ m J ≤ ε ∧ v = typeIIError μ₁ m J}.Nonempty
  · obtain ⟨_, J, hJS, hα, rfl⟩ := hne
    exact (optTypeIIError_le_of_mem hS μ₀ μ₁ hJS hα).trans (typeIIError_le_one μ₁ (hS J hJS))
  · rw [optTypeIIError_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    exact zero_le_one

/-- Monotonicity of `optTypeIIError` under inclusion of comb families. -/
theorem optTypeIIError_anti_set {m : ℕ}
    {S₁ S₂ : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)} (hsub : S₁ ⊆ S₂)
    (hS₂ : ∀ J ∈ S₂, IsQuantumComb J) (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] {ε : ℝ} (hfeas : ∃ J ∈ S₁, typeIError μ₀ m J ≤ ε) :
    optTypeIIError S₂ μ₀ μ₁ ε ≤ optTypeIIError S₁ μ₀ μ₁ ε := by
  obtain ⟨J₀, hJ₀, hα₀⟩ := hfeas
  exact csInf_le_csInf (bddBelow_optTypeIIError_set hS₂ μ₀ μ₁ ε)
    ⟨typeIIError μ₁ m J₀, J₀, hJ₀, hα₀, rfl⟩
    fun _ ⟨J, hJS, hα, hv⟩ ↦ ⟨J, hsub hJS, hα, hv⟩

/-- General combs (ICO) achieve Type-II error at most that of sequential combs. -/
theorem optTypeIIErrorICO_le_optTypeIIErrorSeq [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    optTypeIIErrorICO μ₀ μ₁ m ε ≤ optTypeIIErrorSeq μ₀ μ₁ m ε :=
  optTypeIIError_anti_set (S₁ := {J | IsSequentialComb J}) (S₂ := {J | IsQuantumComb J})
    (fun _ h ↦ h.isQuantumComb) (fun _ h ↦ h) μ₀ μ₁
    ⟨constAcceptComb d m, (isParallelComb_constAcceptComb d m).isSequentialComb, by simpa using hε⟩

/-- Sequential combs achieve Type-II error at most that of parallel combs. -/
theorem optTypeIIErrorSeq_le_optTypeIIErrorPar [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    optTypeIIErrorSeq μ₀ μ₁ m ε ≤ optTypeIIErrorPar μ₀ μ₁ m ε :=
  optTypeIIError_anti_set (S₁ := {J | IsParallelComb J}) (S₂ := {J | IsSequentialComb J})
    (fun _ h ↦ h.isSequentialComb) (fun _ h ↦ h.isQuantumComb) μ₀ μ₁
    ⟨constAcceptComb d m, isParallelComb_constAcceptComb d m, by simpa using hε⟩

/-- General combs (ICO) achieve Type-II error at most that of parallel combs. -/
theorem optTypeIIErrorICO_le_optTypeIIErrorPar [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] (m : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    optTypeIIErrorICO μ₀ μ₁ m ε ≤ optTypeIIErrorPar μ₀ μ₁ m ε :=
  (optTypeIIErrorICO_le_optTypeIIErrorSeq μ₀ μ₁ m hε).trans
    (optTypeIIErrorSeq_le_optTypeIIErrorPar μ₀ μ₁ m hε)

private lemma optTypeIIError_succ_le_of_discard [Nonempty d] {m : ℕ}
    {S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)}
    {S' : Set (Matrix (CombIndex d (m + 1)) (CombIndex d (m + 1)) ℂ)}
    (hS' : ∀ J ∈ S', IsQuantumComb J) (hAcc : constAcceptComb d m ∈ S)
    (hlift : ∀ J ∈ S, ∀ x₀ : d, discardLastSlotComb J x₀ ∈ S')
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₁] {ε : ℝ} (hε : 0 ≤ ε) :
    optTypeIIError S' μ₀ μ₁ ε ≤ optTypeIIError S μ₀ μ₁ ε := by
  obtain ⟨x₀⟩ := ‹Nonempty d›
  refine csInf_le_csInf (bddBelow_optTypeIIError_set hS' μ₀ μ₁ ε)
    ⟨typeIIError μ₁ m (constAcceptComb d m), constAcceptComb d m, hAcc, by simpa using hε, rfl⟩ ?_
  rintro _ ⟨J, hJ, hα, rfl⟩
  exact ⟨discardLastSlotComb J x₀, hlift J hJ x₀, by rwa [typeIError_discardLastSlotComb],
    (typeIIError_discardLastSlotComb μ₁ J x₀).symm⟩

/-- Adding an unused query slot cannot increase `optTypeIIErrorPar`. -/
theorem optTypeIIErrorPar_succ_le [Nonempty d] (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    optTypeIIErrorPar μ₀ μ₁ (m + 1) ε ≤ optTypeIIErrorPar μ₀ μ₁ m ε :=
  optTypeIIError_succ_le_of_discard (S := {J | IsParallelComb J}) (S' := {J | IsParallelComb J})
    (fun _ h ↦ h.isQuantumComb) (isParallelComb_constAcceptComb d m)
    (fun _ h ↦ isParallelComb_discardLastSlotComb h) μ₀ μ₁ hε

/-- Adding an unused query slot cannot increase `optTypeIIErrorSeq`. -/
theorem optTypeIIErrorSeq_succ_le [Nonempty d] (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    optTypeIIErrorSeq μ₀ μ₁ (m + 1) ε ≤ optTypeIIErrorSeq μ₀ μ₁ m ε :=
  optTypeIIError_succ_le_of_discard (S := {J | IsSequentialComb J}) (S' := {J | IsSequentialComb J})
    (fun _ h ↦ h.isQuantumComb) (isParallelComb_constAcceptComb d m).isSequentialComb
    (fun _ h ↦ isSequentialComb_discardLastSlotComb h) μ₀ μ₁ hε

/-- Adding an unused query slot cannot increase `optTypeIIErrorICO`. -/
theorem optTypeIIErrorICO_succ_le [Nonempty d] (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    optTypeIIErrorICO μ₀ μ₁ (m + 1) ε ≤ optTypeIIErrorICO μ₀ μ₁ m ε :=
  optTypeIIError_succ_le_of_discard (S := {J | IsQuantumComb J}) (S' := {J | IsQuantumComb J})
    (fun _ h ↦ h) (isParallelComb_constAcceptComb d m).isQuantumComb
    (fun _ h ↦ isQuantumComb_discardLastSlotComb h) μ₀ μ₁ hε

end OptimalTypeIIError

/-! ### 2. Lemma `thm:trE` and Corollary `cor:common_es_alpha` -/

section StateProjectorAndCommonEigenstate

/-- Rank-one projector $|\psi\rangle\langle\psi|$ associated with `ψ : EuclideanSpace ℂ α`. -/
def stateProj {α : Type*} (ψ : EuclideanSpace ℂ α) : Matrix α α ℂ :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)

/-- Definitional expansion of `stateProj`. -/
theorem stateProj_def {α : Type*} (ψ : EuclideanSpace ℂ α) :
    stateProj ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by rfl

@[simp, grind =] theorem stateProj_apply {α : Type*} (ψ : EuclideanSpace ℂ α) (i j : α) :
    stateProj ψ i j = ψ.ofLp i * star (ψ.ofLp j) := by rfl

/-- Entrywise complex conjugate of `stateProj ψ` equals `vecMulVec (star ψ) ψ`. -/
theorem stateProj_map_star {α : Type*} (ψ : EuclideanSpace ℂ α) :
    (stateProj ψ).map star = Matrix.vecMulVec (star ψ.ofLp) ψ.ofLp := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- `stateProj ψ` is positive semidefinite on any finite index type. -/
theorem stateProj_posSemidef {α : Type*} [Finite α] (ψ : EuclideanSpace ℂ α) :
    (stateProj ψ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ.ofLp

/-- Trace of `stateProj ψ` equals `‖ψ‖ ^ 2`. -/
theorem trace_stateProj {α : Type*} [Fintype α] (ψ : EuclideanSpace ℂ α) :
    (stateProj ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, stateProj_apply, EuclideanSpace.norm_sq_eq,
    Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Tensor-product Choi test operator $|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|$
paired with $\Omega_\mu^{(m)}$. -/
def stateChoiTest {α : Type*} (ψ : EuclideanSpace ℂ α) : Matrix (α × α) (α × α) ℂ :=
  (stateProj ψ).map star ⊗ₖ stateProj ψ

/-- Definitional expansion of `stateChoiTest`. -/
theorem stateChoiTest_def {α : Type*} (ψ : EuclideanSpace ℂ α) :
    stateChoiTest ψ = (stateProj ψ).map star ⊗ₖ stateProj ψ := by rfl

@[simp, grind =] theorem stateChoiTest_apply {α : Type*} (ψ : EuclideanSpace ℂ α)
    (p q : α × α) :
    stateChoiTest ψ p q = star (ψ.ofLp p.1) * ψ.ofLp q.1 * (ψ.ofLp p.2 * star (ψ.ofLp q.2)) := by
  simp [stateChoiTest_def]

/-- The `|0⟩⟨0|` block of `parallelProtocolComb ψ` equals `stateChoiTest ψ`. -/
theorem combZeroBlock_parallelProtocolComb_eq_stateChoiTest {d : Type*} [DecidableEq d] {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) :
    combZeroBlock (parallelProtocolComb ψ) = stateChoiTest ψ := by
  rw [combZeroBlock_parallelProtocolComb, stateChoiTest_def, stateProj_map_star, stateProj_def]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Lemma `thm:trE` (Eq. (S16)):** for any finite measure `μ` on `U(d)` and any state `ψ`,
$\mathbb{E}_{U \sim \mu} |\langle \psi | U^{\otimes m} | \psi \rangle|^2
  = \mathrm{Tr}[\Omega_\mu^{(m)} (|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|)]$.
-/
theorem expectation_abs_sq_eq_trace_performanceOp (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    ((∫ U : Matrix.unitaryGroup d ℂ,
        ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) =
      (performanceOp μ m * stateChoiTest ψ).trace := by
  rw [performanceOp_def, show ((∫ U : Matrix.unitaryGroup d ℂ,
      Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ)) ∂μ) * stateChoiTest ψ).trace =
      traceMulRightCLM (stateChoiTest ψ) (∫ U : Matrix.unitaryGroup d ℂ,
        Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ)) ∂μ) from rfl,
    ← (traceMulRightCLM (stateChoiTest ψ)).integral_comp_comm
      (integrable_choiRankOne_unitaryTensorPow μ m)]
  have hpoint (U : Matrix.unitaryGroup d ℂ) :
      traceMulRightCLM (stateChoiTest ψ)
          (Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ))) =
        ((‖⟪ψ, WithLp.toLp 2
            (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    change (Matrix.choiRankOne (unitaryTensorPow m (U : Matrix d d ℂ)) *
        ((Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec ψ.ofLp (star ψ.ofLp))).trace = _
    rw [Matrix.trace_choiRankOne_mul_kronecker_conj_vecMulVec, ← Complex.ofReal_pow]
    have hdot : star ψ.ofLp ⬝ᵥ (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp) =
        ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot]
  simp_rw [hpoint]
  exact (integral_ofReal (f := fun U : Matrix.unitaryGroup d ℂ ↦
    ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2)).symm

/-- Real-part form of Lemma `thm:trE` (Eq. (S16)). -/
theorem expectation_abs_sq_eq_re_trace_performanceOp (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    ∫ U : Matrix.unitaryGroup d ℂ,
        ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 ∂μ =
      (performanceOp μ m * stateChoiTest ψ).trace.re := by
  simpa using congrArg Complex.re (expectation_abs_sq_eq_trace_performanceOp μ ψ)

/-- A state `ψ` is a common eigenstate of the `m`-th tensor powers of `μ`-almost every unitary. -/
def IsCommonEigenstate (μ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → d)) : Prop :=
  ∀ᵐ (U : Matrix.unitaryGroup d ℂ) ∂μ,
    ∃ c : ℂ, unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp = c • ψ.ofLp

/-- Definitional expansion of `IsCommonEigenstate`. -/
theorem isCommonEigenstate_def (μ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → d)) :
    IsCommonEigenstate μ m ψ =
      (∀ᵐ (U : Matrix.unitaryGroup d ℂ) ∂μ,
        ∃ c : ℂ, unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp = c • ψ.ofLp) := by rfl

/-- Characterization of `IsCommonEigenstate`. -/
theorem isCommonEigenstate_iff (μ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → d)) :
    IsCommonEigenstate μ m ψ ↔
      ∀ᵐ (U : Matrix.unitaryGroup d ℂ) ∂μ,
        ∃ c : ℂ, unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp = c • ψ.ofLp := Iff.rfl

private lemma isCommonEigenstate_pointwise_iff {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → d)}
    (hψ : ‖ψ‖ = 1) (U : Matrix.unitaryGroup d ℂ) :
    (∃ c : ℂ, unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp = c • ψ.ofLp) ↔
      ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 = 1 := by
  have hv : ‖WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)‖ = 1 := by
    rw [norm_unitary_mulVec (unitaryTensorPow_mem_unitaryGroup m U.2) ψ, hψ]
  rw [← exists_smul_iff_norm_inner_sq_eq_one hψ hv]
  exact exists_congr fun c ↦
    ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ funext fun i ↦ congrArg (fun v ↦ v.ofLp i) h⟩

/-- **Corollary `cor:common_es_alpha` (expectation form, Eq. (S19)):** for a probability measure `μ`
and normalized `ψ`, `IsCommonEigenstate μ m ψ` iff
$\mathbb{E}_{U \sim \mu} |\langle \psi | U^{\otimes m} | \psi \rangle|^2 = 1$. -/
theorem isCommonEigenstate_iff_expectation_eq_one (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) :
    IsCommonEigenstate μ m ψ ↔
      ∫ U : Matrix.unitaryGroup d ℂ,
        ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 ∂μ = 1 := by
  let g : Matrix.unitaryGroup d ℂ → ℝ := fun U ↦
    ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2
  have hg_cont : Continuous g := (continuous_norm.comp (continuous_inner_unitaryTensorPow ψ)).pow 2
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_le (U : Matrix.unitaryGroup d ℂ) : g U ≤ 1 := by
    have hv : ‖WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)‖ = 1 := by
      rw [norm_unitary_mulVec (unitaryTensorPow_mem_unitaryGroup m U.2) ψ, hψ]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ
      (WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp))
    rw [hψ, hv, mul_one] at hcs
    nlinarith [norm_nonneg ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ]
  have hint_sub : ∫ U, (1 - g U) ∂μ = 1 - ∫ U, g U ∂μ := by
    rw [integral_sub (integrable_const (1 : ℝ)) hg_int, integral_const, probReal_univ, one_smul]
  have hae_iff : (∀ᵐ U ∂μ, g U = 1) ↔ ∫ U, g U ∂μ = 1 := by
    have h0 := integral_eq_zero_iff_of_nonneg (fun U ↦ sub_nonneg.mpr (hg_le U))
      ((integrable_const (1 : ℝ)).sub hg_int)
    rw [hint_sub, sub_eq_zero, eq_comm] at h0
    rw [h0]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun U ↦ by
      simp only [Pi.zero_apply]; constructor <;> intro h <;> linarith)
  rw [← hae_iff, isCommonEigenstate_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun U ↦
    isCommonEigenstate_pointwise_iff hψ U)

/-- **Corollary `cor:common_es_alpha` (trace form, Eq. (S19)):** for a probability measure `μ` and
normalized `ψ`, `IsCommonEigenstate μ m ψ` iff
$\mathrm{Tr}[\Omega_\mu^{(m)} (|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|)] = 1$.
-/
theorem isCommonEigenstate_iff_trace_performanceOp_eq_one (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) :
    IsCommonEigenstate μ m ψ ↔ (performanceOp μ m * stateChoiTest ψ).trace = 1 := by
  rw [isCommonEigenstate_iff_expectation_eq_one μ hψ,
    ← expectation_abs_sq_eq_trace_performanceOp μ ψ, ← Complex.ofReal_one, Complex.ofReal_inj]

/-- Support characterization of `IsCommonEigenstate`: a normalized `ψ` is a common eigenstate of
`U^⊗m` for `μ`-a.e. `U` iff it is an eigenstate of `U^⊗m` for every `U ∈ μ.support`. -/
theorem isCommonEigenstate_iff_forall_mem_support (μ : Measure (Matrix.unitaryGroup d ℂ)) {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) :
    IsCommonEigenstate μ m ψ ↔
      ∀ U ∈ μ.support, ∃ c : ℂ, unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp = c • ψ.ofLp := by
  let S : Set (Matrix.unitaryGroup d ℂ) :=
    {U | ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 = 1}
  have hS_closed : IsClosed S := isClosed_eq
    ((continuous_norm.comp (continuous_inner_unitaryTensorPow ψ)).pow 2) continuous_const
  have hmem (U : Matrix.unitaryGroup d ℂ) :
      (∃ c : ℂ, unitaryTensorPow m (U : Matrix d d ℂ) *ᵥ ψ.ofLp = c • ψ.ofLp) ↔ U ∈ S :=
    isCommonEigenstate_pointwise_iff hψ U
  refine ⟨fun h U hU ↦ (hmem U).mpr (Measure.support_subset_of_isClosed hS_closed
      (Filter.Eventually.mono h fun V hV ↦ (hmem V).mp hV) hU),
    fun h ↦ Filter.Eventually.mono Measure.support_mem_ae fun U hU ↦ h U hU⟩

end StateProjectorAndCommonEigenstate

/-! ### 3. Theorem 2 (`measureChannel`, Parallel Protocol) and Theorem 1 (`upperBoundZero`) -/

section ParallelProtocolAndUpperBound

variable {d : Type*} [Fintype d] [DecidableEq d]

private def measureLinearMap {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    CStarMatrix (Fin m → d) (Fin m → d) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun a b ↦
    if a = 0 ∧ b = 0 then (CStarMatrix.ofMatrix.symm X * stateProj ψ).trace
    else if a = 1 ∧ b = 1 then (CStarMatrix.ofMatrix.symm X * (1 - stateProj ψ)).trace
    else 0)
  map_add' X Y := by
    have hadd : CStarMatrix.ofMatrix.symm (X + Y) =
        CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y := rfl
    ext a b
    by_cases h0 : a = 0 ∧ b = 0
    · simp [h0, hadd, Matrix.add_mul]
    · by_cases h1 : a = 1 ∧ b = 1 <;> simp [h0, h1, hadd, Matrix.add_mul]
  map_smul' c X := by
    have hsmul : CStarMatrix.ofMatrix.symm (c • X) = c • CStarMatrix.ofMatrix.symm X := rfl
    ext a b
    by_cases h0 : a = 0 ∧ b = 0
    · simp [h0, hsmul]
    · by_cases h1 : a = 1 ∧ b = 1 <;> simp [h0, h1, hsmul]

private lemma choiOperator_measureLinearMap {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    QuantumInformation.choiOperator (measureLinearMap ψ) =
      (stateProj ψ).map star ⊗ₖ Matrix.single (0 : Fin 2) 0 1 +
        (1 - (stateProj ψ).map star) ⊗ₖ Matrix.single (1 : Fin 2) 1 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have htr (A : Matrix (Fin m → d) (Fin m → d) ℂ) :
      (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i j) * A).trace = A j i := by
    simpa [CStarMatrix.stdBasis_def] using Matrix.trace_single_mul i j (1 : ℂ) A
  have hone : (1 - stateProj ψ) j i = (1 - (stateProj ψ).map star) i j := by
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, stateProj_apply,
      star_mul, star_star, eq_comm, mul_comm]
  fin_cases a <;> fin_cases b <;>
    simp [QuantumInformation.choiOperator_apply, measureLinearMap, htr, hone,
      Matrix.kroneckerMap_apply, mul_comm]

/-- Projective binary measurement quantum channel $\mathcal{M}_\psi$ measuring
$\{|\psi\rangle\langle\psi|, I - |\psi\rangle\langle\psi|\}$ for a normalized state `ψ`. -/
def measureChannel {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) (hψ : ‖ψ‖ = 1) :
    QuantumInformation.QuantumChannel (Fin m → d) (Fin 2) :=
  QuantumInformation.QuantumChannel.mk
    (CompletelyPositiveMap.ofChoiNonneg (measureLinearMap ψ) (by
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef,
        ← QuantumInformation.choiOperator_eq_blockNonUnitalStarAlgEquiv,
        choiOperator_measureLinearMap]
      let ψConj : EuclideanSpace ℂ (Fin m → d) := WithLp.toLp 2 (star ψ.ofLp)
      have hψConj : ‖ψConj‖ = 1 := by
        have hsq : ‖ψConj‖ ^ 2 = ‖ψ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, ψConj]
        nlinarith [norm_nonneg ψConj, norm_nonneg ψ, hψ]
      have hP : ((stateProj ψ).map star).PosSemidef := by
        rw [stateProj_map_star]
        simpa [star_star] using Matrix.posSemidef_vecMulVec_self_star (star ψ.ofLp)
      have hQ : (1 - (stateProj ψ).map star).PosSemidef := by
        rw [stateProj_map_star]
        simpa [ψConj, star_star] using one_sub_vecMulVec_posSemidef hψConj
      exact (hP.kronecker (posSemidef_single_diag (0 : Fin 2))).add
        (hQ.kronecker (posSemidef_single_diag (1 : Fin 2)))))
    (fun X ↦ by
      change CStarMatrix.trace (measureLinearMap ψ X) = CStarMatrix.trace X
      have htr : CStarMatrix.trace (measureLinearMap ψ X) =
          (CStarMatrix.ofMatrix.symm X * stateProj ψ).trace +
            (CStarMatrix.ofMatrix.symm X * (1 - stateProj ψ)).trace := by
        simp [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two, measureLinearMap]
      rw [htr, ← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      rfl)

/-- Entrywise evaluation of `measureChannel ψ hψ`. -/
theorem measureChannel_apply {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) (hψ : ‖ψ‖ = 1)
    (X : CStarMatrix (Fin m → d) (Fin m → d) ℂ) (a b : Fin 2) :
    measureChannel ψ hψ X a b =
      if a = 0 ∧ b = 0 then (CStarMatrix.ofMatrix.symm X * stateProj ψ).trace
      else if a = 1 ∧ b = 1 then (CStarMatrix.ofMatrix.symm X * (1 - stateProj ψ)).trace
      else 0 := by rfl

/-- **Repaired Theorem 2 Choi operator (Eqs. (7) and (S20)):**
$\mathcal{J}_{\mathcal{M}_\psi} = |\psi\rangle\langle\psi|^* \otimes |0\rangle\langle 0|
  + (I - |\psi\rangle\langle\psi|^*) \otimes |1\rangle\langle 1|$.
For real `ψ`, `(stateProj ψ).map star = stateProj ψ`, matching the source formula; for complex
states, entrywise complex conjugation is required under Eq. (S1). -/
theorem choiOperator_measureChannel {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) (hψ : ‖ψ‖ = 1) :
    QuantumInformation.choiOperator (measureChannel ψ hψ).toCP.toLinearMap =
      (stateProj ψ).map star ⊗ₖ Matrix.single (0 : Fin 2) 0 1 +
        (1 - (stateProj ψ).map star) ⊗ₖ Matrix.single (1 : Fin 2) 1 1 :=
  choiOperator_measureLinearMap ψ

private lemma combApplyUnitary_parallelProtocolComb_offDiag {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → d)) (U : Matrix d d ℂ) {a b : Fin 2} (hab : a ≠ b) :
    combApplyUnitary (parallelProtocolComb ψ) U a b = 0 := by
  simp only [combApplyUnitary_def, combEval_def, parallelProtocolComb_def,
    Matrix.linkProductLeft_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- Evaluating `parallelProtocolComb ψ` on any unitary `U` equals applying `measureChannel ψ hψ`
to $U^{\otimes m} |\psi\rangle\langle\psi| U^{\dagger \otimes m}$. -/
theorem parallelProtocolComb_apply_eq_measureChannel {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (U : Matrix.unitaryGroup d ℂ) :
    combApplyUnitary (parallelProtocolComb ψ) (U : Matrix d d ℂ) =
      CStarMatrix.ofMatrix.symm (measureChannel ψ hψ
        (CStarMatrix.ofMatrix (unitaryTensorPow m (U : Matrix d d ℂ) * stateProj ψ *
          (unitaryTensorPow m (U : Matrix d d ℂ))ᴴ))) := by
  set W : Matrix (Fin m → d) (Fin m → d) ℂ := unitaryTensorPow m (U : Matrix d d ℂ)
  set v : (Fin m → d) → ℂ := W *ᵥ ψ.ofLp
  have hconj : W * stateProj ψ * Wᴴ = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.mul_apply, stateProj_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, v, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr0 : (W * stateProj ψ * Wᴴ * stateProj ψ).trace =
      (‖⟪ψ, WithLp.toLp 2 v⟫_ℂ‖ : ℂ) ^ 2 := by
    rw [hconj]
    have hfac : (Matrix.vecMulVec v (star v) * stateProj ψ).trace =
        (star ψ.ofLp ⬝ᵥ v) * star (star ψ.ofLp ⬝ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        stateProj_apply, dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdot : star ψ.ofLp ⬝ᵥ v = ⟪ψ, WithLp.toLp 2 v⟫_ℂ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hfac, hdot, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have htr1 : (W * stateProj ψ * Wᴴ).trace = 1 := by
    have hunit : Wᴴ * W = 1 := by
      simpa [W, Matrix.star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem (unitaryTensorPow_mem_unitaryGroup m U.2)
    rw [Matrix.trace_mul_cycle, hunit, Matrix.one_mul, trace_stateProj, hψ]; norm_num
  ext a b
  rw [CStarMatrix.ofMatrix_symm_apply, measureChannel_apply]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, and_self, ↓reduceIte, Equiv.symm_apply_apply, htr0,
      combApplyUnitary_parallelProtocolComb_zero_zero, W, v]
  · simp [combApplyUnitary_parallelProtocolComb_offDiag ψ (U : Matrix d d ℂ) zero_ne_one]
  · simp [combApplyUnitary_parallelProtocolComb_offDiag ψ (U : Matrix d d ℂ) one_ne_zero]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, Equiv.symm_apply_apply,
      Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr1, htr0,
      combApplyUnitary_parallelProtocolComb_one_one hψ U, W, v]

/-- Type-I error of `parallelProtocolComb ψ` vanishes for any normalized common eigenstate `ψ`. -/
theorem typeIError_parallelProtocolComb (μ₀ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → d)}
    (hψ : ‖ψ‖ = 1) (heig : IsCommonEigenstate μ₀ m ψ) :
    typeIError μ₀ m (parallelProtocolComb ψ) = 0 := by
  have h1 := one_sub_typeIError_eq_re_trace_mul_zeroBlock μ₀
    (isParallelComb_parallelProtocolComb hψ).isQuantumComb
  rw [combZeroBlock_parallelProtocolComb_eq_stateChoiTest,
    (isCommonEigenstate_iff_trace_performanceOp_eq_one μ₀ hψ).mp heig, Complex.one_re] at h1
  linarith

/-- Type-II error of `parallelProtocolComb ψ` equals
$\mathrm{Re}\,\mathrm{Tr}[\Omega_{\mu_1}^{(m)}
  (|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|)]$. -/
theorem typeIIError_parallelProtocolComb (μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    typeIIError μ₁ m (parallelProtocolComb ψ) =
      (performanceOp μ₁ m * stateChoiTest ψ).trace.re := by
  rw [typeIIError_eq_re_trace_mul_zeroBlock, combZeroBlock_parallelProtocolComb_eq_stateChoiTest]

/-- Complex-valued Type-II error identity for `parallelProtocolComb ψ`. -/
theorem typeIIError_parallelProtocolComb_coe (μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] {m : ℕ} (ψ : EuclideanSpace ℂ (Fin m → d)) :
    ((typeIIError μ₁ m (parallelProtocolComb ψ) : ℝ) : ℂ) =
      (performanceOp μ₁ m * stateChoiTest ψ).trace := by
  rw [typeIIError_parallelProtocolComb, ← expectation_abs_sq_eq_re_trace_performanceOp μ₁ ψ,
    expectation_abs_sq_eq_trace_performanceOp μ₁ ψ]

/-- **Theorem 2 (Main text & App. §II.A):** for any normalized common eigenstate `ψ` of `μ₀`,
`parallelProtocolComb ψ` is a parallel comb with Type-I error `0` and average Type-II error
$\mathrm{Tr}[\Omega_{\mu_1}^{(m)} (|\psi\rangle\langle\psi|^* \otimes |\psi\rangle\langle\psi|)]$.
-/
theorem theorem_parallel_protocol (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁] {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (heig : IsCommonEigenstate μ₀ m ψ) :
    IsParallelComb (parallelProtocolComb ψ) ∧
      typeIError μ₀ m (parallelProtocolComb ψ) = 0 ∧
      typeIIError μ₁ m (parallelProtocolComb ψ) =
        (performanceOp μ₁ m * stateChoiTest ψ).trace.re ∧
      ((typeIIError μ₁ m (parallelProtocolComb ψ) : ℝ) : ℂ) =
        (performanceOp μ₁ m * stateChoiTest ψ).trace :=
  ⟨isParallelComb_parallelProtocolComb hψ, typeIError_parallelProtocolComb μ₀ hψ heig,
    typeIIError_parallelProtocolComb μ₁ ψ, typeIIError_parallelProtocolComb_coe μ₁ ψ⟩

/-- Zero-Type-I-error common-eigenstate upper bound $\beta_{up}^{(m)}$ (Theorem 1, Eq. (6)). -/
def upperBoundZero (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin m → d),
    ‖ψ‖ = 1 ∧ (performanceOp μ₀ m * stateChoiTest ψ).trace = 1 ∧
      v = (performanceOp μ₁ m * stateChoiTest ψ).trace.re}

/-- Definitional expansion of `upperBoundZero`. -/
theorem upperBoundZero_def (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) :
    upperBoundZero μ₀ μ₁ m =
      sInf {v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin m → d),
        ‖ψ‖ = 1 ∧ (performanceOp μ₀ m * stateChoiTest ψ).trace = 1 ∧
          v = (performanceOp μ₁ m * stateChoiTest ψ).trace.re} := by rfl

/-- Equivalent `IsCommonEigenstate` formulation of `upperBoundZero` (Theorem 1). -/
theorem upperBoundZero_eq_sInf_isCommonEigenstate (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] (m : ℕ) :
    upperBoundZero μ₀ μ₁ m =
      sInf {v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin m → d),
        ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ ∧
          v = (performanceOp μ₁ m * stateChoiTest ψ).trace.re} := by
  rw [upperBoundZero_def]; congr 1; ext v
  exact exists_congr fun ψ ↦ and_congr_right fun hψ ↦
    and_congr_left fun _ ↦ (isCommonEigenstate_iff_trace_performanceOp_eq_one μ₀ hψ).symm

private lemma bddBelow_upperBoundZero_set (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ₁] (m : ℕ) :
    BddBelow {v : ℝ | ∃ ψ : EuclideanSpace ℂ (Fin m → d),
      ‖ψ‖ = 1 ∧ (performanceOp μ₀ m * stateChoiTest ψ).trace = 1 ∧
        v = (performanceOp μ₁ m * stateChoiTest ψ).trace.re} :=
  ⟨0, fun _ ⟨ψ, _, _, hv⟩ ↦ by
    rw [hv, ← expectation_abs_sq_eq_re_trace_performanceOp μ₁ ψ]
    exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Any normalized common eigenstate `ψ` of `μ₀` upper-bounds `upperBoundZero μ₀ μ₁ m`. -/
theorem upperBoundZero_le_of_isCommonEigenstate (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁] {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (heig : IsCommonEigenstate μ₀ m ψ) :
    upperBoundZero μ₀ μ₁ m ≤ (performanceOp μ₁ m * stateChoiTest ψ).trace.re :=
  csInf_le (bddBelow_upperBoundZero_set μ₀ μ₁ m)
    ⟨ψ, hψ, (isCommonEigenstate_iff_trace_performanceOp_eq_one μ₀ hψ).mp heig, rfl⟩

/-- Any normalized common eigenstate `ψ` of `μ₀` upper-bounds `optTypeIIErrorPar μ₀ μ₁ m 0`. -/
theorem optTypeIIErrorPar_zero_le_of_isCommonEigenstate (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁] {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (heig : IsCommonEigenstate μ₀ m ψ) :
    optTypeIIErrorPar μ₀ μ₁ m 0 ≤ (performanceOp μ₁ m * stateChoiTest ψ).trace.re := by
  rw [← typeIIError_parallelProtocolComb μ₁ ψ]
  exact optTypeIIError_le_of_mem (S := {J | IsParallelComb J}) (fun _ h ↦ h.isQuantumComb) μ₀ μ₁
    (isParallelComb_parallelProtocolComb hψ) (typeIError_parallelProtocolComb μ₀ hψ heig).le

/-- **Theorem 1 (Main text & App. Corollary L1619):** whenever `μ₀` admits a normalized common
eigenstate on `m` slots, `optTypeIIErrorPar μ₀ μ₁ m 0 ≤ upperBoundZero μ₀ μ₁ m`. -/
theorem optTypeIIError_zero_le_upperBoundZero (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁] {m : ℕ}
    (hex : ∃ ψ : EuclideanSpace ℂ (Fin m → d), ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ) :
    optTypeIIErrorPar μ₀ μ₁ m 0 ≤ upperBoundZero μ₀ μ₁ m := by
  rw [upperBoundZero_eq_sInf_isCommonEigenstate μ₀ μ₁ m]
  obtain ⟨ψ₀, hψ₀, heig₀⟩ := hex
  refine le_csInf ⟨(performanceOp μ₁ m * stateChoiTest ψ₀).trace.re, ψ₀, hψ₀, heig₀, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, heig, rfl⟩
  exact optTypeIIErrorPar_zero_le_of_isCommonEigenstate μ₀ μ₁ hψ heig

/-- Compact attainment of `upperBoundZero`: whenever `μ₀` admits a normalized common eigenstate on
`m` slots, the infimum `upperBoundZero μ₀ μ₁ m` is attained. -/
theorem exists_upperBoundZero_attained (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁] {m : ℕ}
    (hex : ∃ ψ : EuclideanSpace ℂ (Fin m → d), ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ) :
    ∃ ψ : EuclideanSpace ℂ (Fin m → d), ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ ∧
      (performanceOp μ₁ m * stateChoiTest ψ).trace.re = upperBoundZero μ₀ μ₁ m := by
  have hcont_test : Continuous (stateChoiTest (α := Fin m → d)) :=
    continuous_matrix fun p q ↦ by
      simp only [stateChoiTest_apply]
      have hcoord (k : Fin m → d) := PiLp.continuous_apply 2 (fun _ : Fin m → d ↦ ℂ) k
      exact ((continuous_star.comp (hcoord p.1)).mul (hcoord q.1)).mul
        ((hcoord p.2).mul (continuous_star.comp (hcoord q.2)))
  have hcont_tr (μ : Measure (Matrix.unitaryGroup d ℂ)) :
      Continuous (fun ψ : EuclideanSpace ℂ (Fin m → d) ↦
        (performanceOp μ m * stateChoiTest ψ).trace) :=
    continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
      continuous_const.mul (hcont_test.matrix_elem q p)
  let K : Set (EuclideanSpace ℂ (Fin m → d)) :=
    Metric.sphere 0 1 ∩ {ψ | (performanceOp μ₀ m * stateChoiTest ψ).trace = 1}
  have hK_compact : IsCompact K :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin m → d)) 1).inter_right
      (isClosed_eq (hcont_tr μ₀) continuous_const)
  have hK_nonempty : K.Nonempty := by
    obtain ⟨ψ, hψ, heig⟩ := hex
    exact ⟨ψ, by simpa [mem_sphere_zero_iff_norm] using hψ,
      (isCommonEigenstate_iff_trace_performanceOp_eq_one μ₀ hψ).mp heig⟩
  obtain ⟨ψ₀, hψ₀K, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty
    (Complex.continuous_re.comp (hcont_tr μ₁)).continuousOn
  have hψ₀_norm : ‖ψ₀‖ = 1 := by simpa [K, mem_sphere_zero_iff_norm] using hψ₀K.1
  have hψ₀_eig : IsCommonEigenstate μ₀ m ψ₀ :=
    (isCommonEigenstate_iff_trace_performanceOp_eq_one μ₀ hψ₀_norm).mpr hψ₀K.2
  refine ⟨ψ₀, hψ₀_norm, hψ₀_eig, le_antisymm ?_
    (upperBoundZero_le_of_isCommonEigenstate μ₀ μ₁ hψ₀_norm hψ₀_eig)⟩
  rw [upperBoundZero_def]
  refine le_csInf ⟨(performanceOp μ₁ m * stateChoiTest ψ₀).trace.re, ψ₀, hψ₀_norm, hψ₀K.2, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, htr, rfl⟩
  exact hmin ⟨by simpa [mem_sphere_zero_iff_norm] using hψ, htr⟩

end ParallelProtocolAndUpperBound

/-! ### 4. Lemma `lem:lower_bound_ep` and Theorem 3 (Max-Relative Entropy Lower Bound) -/

section LowerBoundAndMaxRelativeEntropy

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Primal SDP lower bound $\beta_{\epsilon,low}^{(m)}$ relaxing comb constraints to `C ⪰ 0`
(App. Lemma `lem:lower_bound_ep`, Eq. (S47)). -/
def lowerBoundPrimal (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : ℝ :=
  Matrix.sdpPrimalVal (performanceOp μ₀ m) (performanceOp μ₁ m) (1 - ε)

/-- Definitional expansion of `lowerBoundPrimal`. -/
theorem lowerBoundPrimal_def (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) :
    lowerBoundPrimal μ₀ μ₁ m ε =
      Matrix.sdpPrimalVal (performanceOp μ₀ m) (performanceOp μ₁ m) (1 - ε) := by rfl

/-- Dual SDP lower bound $\max \{(1 - \epsilon) t : \Omega_{\mu_1}^{(m)} - t \Omega_{\mu_0}^{(m)}
\succeq 0\}$ (Eq. (10) and App. Eq. (S53)). -/
def lowerBoundDual (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) : ℝ :=
  Matrix.sdpDualVal (performanceOp μ₀ m) (performanceOp μ₁ m) (1 - ε)

/-- Definitional expansion of `lowerBoundDual`. -/
theorem lowerBoundDual_def (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) (m : ℕ) (ε : ℝ) :
    lowerBoundDual μ₀ μ₁ m ε =
      Matrix.sdpDualVal (performanceOp μ₀ m) (performanceOp μ₁ m) (1 - ε) := by rfl

/-- **Strong SDP duality (App. Lemma `lem:lower_bound_ep`, corrected dual Eq. (10) / Eq. (S53)):**
`lowerBoundPrimal μ₀ μ₁ m ε = lowerBoundDual μ₀ μ₁ m ε` for `ε ≤ 1`. -/
theorem lowerBoundPrimal_eq_lowerBoundDual [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    lowerBoundPrimal μ₀ μ₁ m ε = lowerBoundDual μ₀ μ₁ m ε :=
  (performanceOp_posSemidef μ₀ m).sdpPrimalVal_eq_sdpDualVal
    (performanceOp_ne_zero μ₀ m) (performanceOp_posSemidef μ₁ m) (sub_nonneg.mpr hε)

/-- Attainment of the primal SDP lower bound `lowerBoundPrimal`. -/
theorem exists_lowerBoundPrimal_attained [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    ∃ C : Matrix ((Fin m → d) × (Fin m → d)) ((Fin m → d) × (Fin m → d)) ℂ,
      C.PosSemidef ∧ 1 - ε ≤ (performanceOp μ₀ m * C).trace.re ∧
        (performanceOp μ₁ m * C).trace.re = lowerBoundPrimal μ₀ μ₁ m ε :=
  (performanceOp_posSemidef μ₀ m).exists_sdpPrimalVal_attained
    (performanceOp_ne_zero μ₀ m) (performanceOp_posSemidef μ₁ m) (sub_nonneg.mpr hε)

/-- Attainment of the dual SDP lower bound `lowerBoundDual`. -/
theorem exists_lowerBoundDual_attained [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ (performanceOp μ₁ m - t • performanceOp μ₀ m).PosSemidef ∧
      (1 - ε) * t = lowerBoundDual μ₀ μ₁ m ε :=
  (performanceOp_posSemidef μ₀ m).exists_sdpDualVal_attained
    (performanceOp_ne_zero μ₀ m) (performanceOp_posSemidef μ₁ m) (sub_nonneg.mpr hε)

/-- Homogeneity of `lowerBoundDual` in `1 - ε`:
`lowerBoundDual μ₀ μ₁ m ε = (1 - ε) * lowerBoundDual μ₀ μ₁ m 0`. -/
theorem lowerBoundDual_eq_one_sub_mul_zero [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    lowerBoundDual μ₀ μ₁ m ε = (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 := by
  simpa only [lowerBoundDual_def, sub_zero] using
    (performanceOp_posSemidef μ₀ m).sdpDualVal_eq_mul_sdpDualVal_one
      (performanceOp_ne_zero μ₀ m) (performanceOp_posSemidef μ₁ m) (sub_nonneg.mpr hε)

/-- **Lemma `lem:lower_bound_ep` (lower bound inequality):** for `0 ≤ ε`,
`lowerBoundPrimal μ₀ μ₁ m ε ≤ optTypeIIErrorICO μ₀ μ₁ m ε`. -/
theorem lowerBound_le_optTypeIIError [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    lowerBoundPrimal μ₀ μ₁ m ε ≤ optTypeIIErrorICO μ₀ μ₁ m ε := by
  rw [optTypeIIErrorICO_def, optTypeIIError_def]
  refine le_csInf ⟨typeIIError μ₁ m (constAcceptComb d m), constAcceptComb d m,
      (isParallelComb_constAcceptComb d m).isQuantumComb, by simpa using hε0, rfl⟩ ?_
  rintro _ ⟨J, hJ, hα, rfl⟩
  rw [lowerBoundPrimal_def, Matrix.sdpPrimalVal_def]
  refine csInf_le ⟨0, fun _ ⟨_, hC, _, hv⟩ ↦ hv ▸ by
      simpa using (performanceOp_posSemidef μ₁ m).mul_le_re_trace_mul_of_sub_posSemidef
        (P := 0) (c := 0) (t := 0) hC (by simpa using performanceOp_posSemidef μ₁ m)
        le_rfl (by simp)⟩
    ⟨combZeroBlock J, posSemidef_combZeroBlock hJ.1, ?_, typeIIError_eq_re_trace_mul_zeroBlock μ₁ J⟩
  change 1 - ε ≤ (performanceOp μ₀ m * combZeroBlock J).trace.re
  rw [← one_sub_typeIError_eq_re_trace_mul_zeroBlock μ₀ hJ]; linarith

/-- Dual SDP lower bound on `optTypeIIErrorICO` for `0 ≤ ε ≤ 1`. -/
theorem lowerBoundDual_le_optTypeIIErrorICO [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    lowerBoundDual μ₀ μ₁ m ε ≤ optTypeIIErrorICO μ₀ μ₁ m ε := by
  rw [← lowerBoundPrimal_eq_lowerBoundDual μ₀ μ₁ m hε1]
  exact lowerBound_le_optTypeIIError μ₀ μ₁ m hε0

/-- Exact identification of `lowerBoundDual` with `(1 - ε) * 2^{-D_max(Ω_{μ₀} ‖ Ω_{μ₁})}`
(Theorem 3, Eq. (9)). -/
theorem lowerBoundDual_eq_mul_invTwoPowMaxRelativeEntropy [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    lowerBoundDual μ₀ μ₁ m ε =
      (1 - ε) * Matrix.invTwoPowMaxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) :=
  (performanceOp_posSemidef μ₀ m).sdpDualVal_eq_mul_invTwoPowMaxRelativeEntropy
    (performanceOp_ne_zero μ₀ m) (performanceOp_posSemidef μ₁ m) (sub_nonneg.mpr hε)

/-- **Theorem 3 (Quantum max-relative entropy lower bound, Eq. (9)):** for `0 ≤ ε ≤ 1`,
$(1 - \epsilon)\, 2^{-D_{\max}(\Omega_{\mu_0}^{(m)} \| \Omega_{\mu_1}^{(m)})}
  \le \beta_\epsilon^{(m)}$. -/
theorem theorem_maxRelativeEntropy_lower_bound [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * Matrix.invTwoPowMaxRelativeEntropy (performanceOp μ₀ m) (performanceOp μ₁ m) ≤
      optTypeIIErrorICO μ₀ μ₁ m ε := by
  rw [← lowerBoundDual_eq_mul_invTwoPowMaxRelativeEntropy μ₀ μ₁ m hε1]
  exact lowerBoundDual_le_optTypeIIErrorICO μ₀ μ₁ m hε0 hε1

/-- Against `haarUnitaryMeasure d`, the max-relative entropy
$D_{\max}(\Omega_{\mu_0}^{(m)} \| \Omega_{\mu_U}^{(m)})$ is never `⊤`. -/
theorem maxRelativeEntropy_performanceOp_haarUnitary_ne_top
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ₀] (m : ℕ) :
    Matrix.maxRelativeEntropy (performanceOp μ₀ m)
      (performanceOp (haarUnitaryMeasure d) m) ≠ ⊤ := by
  rw [ne_eq, (performanceOp_posSemidef μ₀ m).maxRelativeEntropy_eq_top_iff
    (performanceOp_posSemidef (haarUnitaryMeasure d) m), not_not]
  exact ker_performanceOp_haarUnitary_le μ₀ m

/-- Against `haarUnitaryMeasure d`, the max-relative entropy
$D_{\max}(\Omega_{\mu_0}^{(m)} \| \Omega_{\mu_U}^{(m)})$ is never `⊥`. -/
theorem maxRelativeEntropy_performanceOp_haarUnitary_ne_bot [Nonempty d]
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] (m : ℕ) :
    Matrix.maxRelativeEntropy (performanceOp μ₀ m)
      (performanceOp (haarUnitaryMeasure d) m) ≠ ⊥ :=
  (performanceOp_posSemidef μ₀ m).maxRelativeEntropy_ne_bot_of_ne_zero
    (performanceOp_ne_zero μ₀ m) _

/-- Finite real-exponent form of Theorem 3 (Eq. (9)) against `haarUnitaryMeasure d`: there exists
`r : ℝ` (`0 ≤ r`) with $D_{\max}(\Omega_{\mu_0}^{(m)} \| \Omega_{\mu_U}^{(m)}) = r$ and
$\beta_{\epsilon,low}^{(m)} = (1 - \epsilon) / 2^r \le \beta_\epsilon^{(m)}$. -/
theorem exists_maxRelativeEntropy_haarUnitary_lower_bound [Nonempty d]
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] (m : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧
      Matrix.maxRelativeEntropy (performanceOp μ₀ m)
        (performanceOp (haarUnitaryMeasure d) m) = (r : EReal) ∧
      lowerBoundDual μ₀ (haarUnitaryMeasure d) m ε = (1 - ε) / (2 : ℝ) ^ r ∧
      (1 - ε) / (2 : ℝ) ^ r ≤ optTypeIIErrorICO μ₀ (haarUnitaryMeasure d) m ε := by
  set D := Matrix.maxRelativeEntropy (performanceOp μ₀ m) (performanceOp (haarUnitaryMeasure d) m)
  have hD : D = (D.toReal : EReal) :=
    (EReal.coe_toReal (maxRelativeEntropy_performanceOp_haarUnitary_ne_top μ₀ m)
      (maxRelativeEntropy_performanceOp_haarUnitary_ne_bot μ₀ m)).symm
  have hD_nn : 0 ≤ D :=
    (performanceOp_posSemidef μ₀ m).maxRelativeEntropy_nonneg_of_trace_eq
      (performanceOp_ne_zero μ₀ m) (by rw [trace_performanceOp, trace_performanceOp])
  have hr_nn : 0 ≤ D.toReal := by rw [hD, EReal.coe_nonneg] at hD_nn; exact hD_nn
  have hdiv : lowerBoundDual μ₀ (haarUnitaryMeasure d) m ε = (1 - ε) / (2 : ℝ) ^ D.toReal := by
    rw [lowerBoundDual_eq_mul_invTwoPowMaxRelativeEntropy μ₀ (haarUnitaryMeasure d) m hε1,
      Matrix.invTwoPowMaxRelativeEntropy_eq_one_div_of_eq_coe hD, mul_one_div]
  exact ⟨D.toReal, hr_nn, hD, hdiv,
    hdiv ▸ lowerBoundDual_le_optTypeIIErrorICO μ₀ (haarUnitaryMeasure d) m hε0 hε1⟩

end LowerBoundAndMaxRelativeEntropy

/-! ### 5. Section IV: Unified Optimality Condition -/

section UnifiedOptimality

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Section IV Proposition (L1898–1936):** for any convex subfamily `S` of quantum combs
containing `constRejectComb d m` and a zero-Type-I-error comb,
$\beta_\epsilon^{(m)} \le (1 - \epsilon) \beta_0^{(m)}$ for all `ε ∈ [0, 1]`. -/
theorem optTypeIIError_le_one_sub_mul_zero [Nonempty d] {m : ℕ}
    {S : Set (Matrix (CombIndex d m) (CombIndex d m) ℂ)}
    (hS_comb : ∀ J ∈ S, IsQuantumComb J) (hS_conv : Convex ℝ S)
    (hRej : constRejectComb d m ∈ S)
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (hFeas0 : ∃ J ∈ S, typeIError μ₀ m J ≤ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    optTypeIIError S μ₀ μ₁ ε ≤ (1 - ε) * optTypeIIError S μ₀ μ₁ 0 := by
  rcases hε1.eq_or_lt with rfl | hεlt
  · rw [sub_self, zero_mul]
    simpa using optTypeIIError_le_of_mem hS_comb μ₀ μ₁ hRej
      (by simp : typeIError μ₀ m (constRejectComb d m) ≤ 1)
  · have hpos : 0 < 1 - ε := sub_pos.mpr hεlt
    rw [← div_le_iff₀' hpos, optTypeIIError_def]
    obtain ⟨Jinit, hJinit, hαinit⟩ := hFeas0
    refine le_csInf ⟨typeIIError μ₁ m Jinit, Jinit, hJinit, hαinit, rfl⟩ ?_
    rintro _ ⟨J₀, hJ₀, hα₀, rfl⟩
    rw [div_le_iff₀' hpos]
    let J := (1 - ε) • J₀ + ε • constRejectComb d m
    have hαJ : typeIError μ₀ m J ≤ ε := by
      rw [typeIError_add_smul, typeIError_constRejectComb, mul_one]; nlinarith
    have hβJ : typeIIError μ₁ m J = (1 - ε) * typeIIError μ₁ m J₀ := by
      rw [typeIIError_add_smul, typeIIError_constRejectComb, mul_zero, add_zero]
    rw [← hβJ]
    exact optTypeIIError_le_of_mem hS_comb μ₀ μ₁
      (hS_conv hJ₀ hRej hpos.le hε0 (sub_add_cancel 1 ε)) hαJ

/-- Specialization of `optTypeIIError_le_one_sub_mul_zero` to general (ICO) combs. -/
theorem optTypeIIErrorICO_le_one_sub_mul_zero [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    optTypeIIErrorICO μ₀ μ₁ m ε ≤ (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 :=
  optTypeIIError_le_one_sub_mul_zero (S := {J | IsQuantumComb J}) (fun _ h ↦ h)
    (convex_setOf_isQuantumComb d m) (isParallelComb_constRejectComb d m).isQuantumComb μ₀ μ₁
    ⟨constAcceptComb d m, (isParallelComb_constAcceptComb d m).isQuantumComb, by simp⟩ hε0 hε1

/-- Specialization of `optTypeIIError_le_one_sub_mul_zero` to sequential combs. -/
theorem optTypeIIErrorSeq_le_one_sub_mul_zero [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    optTypeIIErrorSeq μ₀ μ₁ m ε ≤ (1 - ε) * optTypeIIErrorSeq μ₀ μ₁ m 0 :=
  optTypeIIError_le_one_sub_mul_zero (S := {J | IsSequentialComb J}) (fun _ h ↦ h.isQuantumComb)
    (convex_setOf_isSequentialComb d m) (isParallelComb_constRejectComb d m).isSequentialComb μ₀ μ₁
    ⟨constAcceptComb d m, (isParallelComb_constAcceptComb d m).isSequentialComb, by simp⟩ hε0 hε1

/-- Specialization of `optTypeIIError_le_one_sub_mul_zero` to parallel combs. -/
theorem optTypeIIErrorPar_le_one_sub_mul_zero [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    optTypeIIErrorPar μ₀ μ₁ m ε ≤ (1 - ε) * optTypeIIErrorPar μ₀ μ₁ m 0 :=
  optTypeIIError_le_one_sub_mul_zero (S := {J | IsParallelComb J}) (fun _ h ↦ h.isQuantumComb)
    (convex_setOf_isParallelComb d m) (isParallelComb_constRejectComb d m) μ₀ μ₁
    ⟨constAcceptComb d m, isParallelComb_constAcceptComb d m, by simp⟩ hε0 hε1

/-- **Section IV Proposition (L1939–1949):** unified sandwich inequality across all comb classes
for `ε ∈ [0, 1]` whenever `μ₀` admits a normalized common eigenstate on `m` slots. -/
theorem unified_bounds_sandwich [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hex : ∃ ψ : EuclideanSpace ℂ (Fin m → d), ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ) :
    (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 ≤ optTypeIIErrorICO μ₀ μ₁ m ε ∧
      optTypeIIErrorICO μ₀ μ₁ m ε ≤ optTypeIIErrorSeq μ₀ μ₁ m ε ∧
      optTypeIIErrorSeq μ₀ μ₁ m ε ≤ optTypeIIErrorPar μ₀ μ₁ m ε ∧
      optTypeIIErrorPar μ₀ μ₁ m ε ≤ (1 - ε) * upperBoundZero μ₀ μ₁ m := by
  refine ⟨?_, optTypeIIErrorICO_le_optTypeIIErrorSeq μ₀ μ₁ m hε0,
    optTypeIIErrorSeq_le_optTypeIIErrorPar μ₀ μ₁ m hε0, ?_⟩
  · rw [← lowerBoundDual_eq_one_sub_mul_zero μ₀ μ₁ m hε1]
    exact lowerBoundDual_le_optTypeIIErrorICO μ₀ μ₁ m hε0 hε1
  · exact (optTypeIIErrorPar_le_one_sub_mul_zero μ₀ μ₁ m hε0 hε1).trans
      (mul_le_mul_of_nonneg_left (optTypeIIError_zero_le_upperBoundZero μ₀ μ₁ hex)
        (sub_nonneg.mpr hε1))

/-- **Unified optimality from a matching zero-error parallel comb:** if some parallel comb `J` has
`typeIError μ₀ m J = 0` and `typeIIError μ₁ m J = lowerBoundDual μ₀ μ₁ m 0`, then for every
`ε ∈ [0, 1]`, parallel, sequential, and ICO combs all attain `(1 - ε) * lowerBoundDual μ₀ μ₁ m 0`.
-/
theorem unified_optimality_of_exists_parallelComb [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ}
    (hex : ∃ J : Matrix (CombIndex d m) (CombIndex d m) ℂ,
      IsParallelComb J ∧ typeIError μ₀ m J = 0 ∧ typeIIError μ₁ m J = lowerBoundDual μ₀ μ₁ m 0)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = optTypeIIErrorSeq μ₀ μ₁ m ε ∧
      optTypeIIErrorSeq μ₀ μ₁ m ε = optTypeIIErrorICO μ₀ μ₁ m ε ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 := by
  obtain ⟨J, hJ, hα, hβ⟩ := hex
  have hPar0 : optTypeIIErrorPar μ₀ μ₁ m 0 ≤ lowerBoundDual μ₀ μ₁ m 0 :=
    hβ ▸ optTypeIIError_le_of_mem (S := {J | IsParallelComb J}) (fun _ h ↦ h.isQuantumComb)
      μ₀ μ₁ hJ hα.le
  have hLB0 := lowerBoundDual_le_optTypeIIErrorICO μ₀ μ₁ m le_rfl zero_le_one
  have hHier0 := optTypeIIErrorICO_le_optTypeIIErrorPar μ₀ μ₁ m le_rfl
  have hICO0 : optTypeIIErrorICO μ₀ μ₁ m 0 = lowerBoundDual μ₀ μ₁ m 0 := by linarith
  have hLBe : (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 ≤ optTypeIIErrorICO μ₀ μ₁ m ε := by
    rw [← lowerBoundDual_eq_one_sub_mul_zero μ₀ μ₁ m hε.2]
    exact lowerBoundDual_le_optTypeIIErrorICO μ₀ μ₁ m hε.1 hε.2
  have hIS := optTypeIIErrorICO_le_optTypeIIErrorSeq μ₀ μ₁ m hε.1
  have hSP := optTypeIIErrorSeq_le_optTypeIIErrorPar μ₀ μ₁ m hε.1
  have hUBe : optTypeIIErrorPar μ₀ μ₁ m ε ≤ (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 :=
    (optTypeIIErrorPar_le_one_sub_mul_zero μ₀ μ₁ m hε.1 hε.2).trans
      (mul_le_mul_of_nonneg_left hPar0 (sub_nonneg.mpr hε.2))
  rw [hICO0]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Section IV Corollary (L1950–1953):** when `lowerBoundDual μ₀ μ₁ m 0 = upperBoundZero μ₀ μ₁ m`
and `μ₀` admits a common eigenstate on `m` slots, parallel, sequential, and ICO combs all attain
`(1 - ε) * lowerBoundDual μ₀ μ₁ m 0` for every `ε ∈ [0, 1]`. -/
theorem unified_optimality_eq [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ}
    (hex : ∃ ψ : EuclideanSpace ℂ (Fin m → d), ‖ψ‖ = 1 ∧ IsCommonEigenstate μ₀ m ψ)
    (heq : lowerBoundDual μ₀ μ₁ m 0 = upperBoundZero μ₀ μ₁ m)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = optTypeIIErrorSeq μ₀ μ₁ m ε ∧
      optTypeIIErrorSeq μ₀ μ₁ m ε = optTypeIIErrorICO μ₀ μ₁ m ε ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 := by
  obtain ⟨ψ, hψ, heig, hval⟩ := exists_upperBoundZero_attained μ₀ μ₁ hex
  refine unified_optimality_of_exists_parallelComb μ₀ μ₁ ⟨parallelProtocolComb ψ,
    isParallelComb_parallelProtocolComb hψ, typeIError_parallelProtocolComb μ₀ hψ heig, ?_⟩ hε
  rw [typeIIError_parallelProtocolComb, hval, heq]

/-- Specialization of `unified_optimality_of_exists_parallelComb` for a single explicit normalized
common eigenstate `ψ` matching `lowerBoundDual μ₀ μ₁ m 0`. -/
theorem unified_optimality_of_commonEigenstate [Nonempty d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → d)} (hψ : ‖ψ‖ = 1) (heig : IsCommonEigenstate μ₀ m ψ)
    (hmatch : (performanceOp μ₁ m * stateChoiTest ψ).trace.re = lowerBoundDual μ₀ μ₁ m 0)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * optTypeIIErrorICO μ₀ μ₁ m 0 ∧
      optTypeIIErrorPar μ₀ μ₁ m ε = optTypeIIErrorSeq μ₀ μ₁ m ε ∧
      optTypeIIErrorSeq μ₀ μ₁ m ε = optTypeIIErrorICO μ₀ μ₁ m ε ∧
      optTypeIIErrorICO μ₀ μ₁ m ε = (1 - ε) * lowerBoundDual μ₀ μ₁ m 0 :=
  unified_optimality_of_exists_parallelComb μ₀ μ₁
    ⟨parallelProtocolComb ψ, isParallelComb_parallelProtocolComb hψ,
      typeIError_parallelProtocolComb μ₀ hψ heig,
      by rw [typeIIError_parallelProtocolComb, hmatch]⟩ hε

end UnifiedOptimality

/-! ### 6. Section II.D: Classical-AND Postprocessing and General Naive Repetition -/

section NaiveRepetition

private def andPostprocessLinearMap (s : ℕ) :
    CStarMatrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun X :=
    X (fun _ ↦ 0) (fun _ ↦ 0) • CStarMatrix.stdBasis (0 : Fin 2) 0 +
      (CStarMatrix.trace X - X (fun _ ↦ 0) (fun _ ↦ 0)) • CStarMatrix.stdBasis (1 : Fin 2) 1
  map_add' X Y := by
    simp only [CStarMatrix.add_apply, CStarMatrix.trace_add, sub_eq_add_neg, neg_add, add_smul]
    abel
  map_smul' c X := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.trace_smul, RingHom.id_apply,
      smul_add, smul_smul, mul_sub]

/-- Classical-AND `s`-qubit to single-qubit quantum channel accepting iff all `s` input qubits are
in $|0\rangle$ (repaired App. §II.D Eq. (S36)). -/
def andPostprocessChannel (s : ℕ) :
    QuantumInformation.QuantumChannel (Fin s → Fin 2) (Fin 2) :=
  QuantumInformation.QuantumChannel.mk
    (CompletelyPositiveMap.ofChoiNonneg (andPostprocessLinearMap s) (by
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef,
        ← QuantumInformation.choiOperator_eq_blockNonUnitalStarAlgEquiv]
      let diagFn : (Fin s → Fin 2) × Fin 2 → ℂ := fun p ↦
        if (p.1 = (fun _ ↦ 0) ∧ p.2 = 0) ∨ (p.1 ≠ (fun _ ↦ 0) ∧ p.2 = 1) then 1 else 0
      have hchoi : QuantumInformation.choiOperator (andPostprocessLinearMap s) =
          Matrix.diagonal diagFn := by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [QuantumInformation.choiOperator_apply, andPostprocessLinearMap,
          LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.add_apply, CStarMatrix.smul_apply,
          smul_eq_mul, CStarMatrix.stdBasis_apply, CStarMatrix.trace_stdBasis,
          Matrix.diagonal_apply, Prod.mk.injEq, diagFn]
        fin_cases a <;> fin_cases b
        · by_cases hi : i = (fun _ ↦ 0) <;> by_cases hj : j = (fun _ ↦ 0)
          · subst hi hj; simp
          · simp [hi, hj, Ne.symm]
          · simp [hi, hj]
          · by_cases hij : i = j <;> simp [hi, hj, hij]
        · simp
        · simp
        · by_cases hij : i = j
          · subst hij; by_cases hi : i = (fun _ ↦ 0) <;> simp [hi]
          · by_cases hi : i = (fun _ ↦ 0) <;> by_cases hj : j = (fun _ ↦ 0) <;>
              simp [hij, hi, hj, Ne.symm]
      rw [hchoi]
      refine Matrix.PosSemidef.diagonal fun p ↦ ?_
      dsimp only [diagFn]; split_ifs <;> norm_num))
    (fun X ↦ by
      change CStarMatrix.trace (andPostprocessLinearMap s X) = CStarMatrix.trace X
      simp [andPostprocessLinearMap])

/-- Pointwise evaluation of `andPostprocessChannel s`. -/
theorem andPostprocessChannel_apply (s : ℕ)
    (X : CStarMatrix (Fin s → Fin 2) (Fin s → Fin 2) ℂ) :
    andPostprocessChannel s X =
      X (fun _ ↦ 0) (fun _ ↦ 0) • CStarMatrix.stdBasis (0 : Fin 2) 0 +
        (CStarMatrix.trace X - X (fun _ ↦ 0) (fun _ ↦ 0)) • CStarMatrix.stdBasis (1 : Fin 2) 1 := by
  rfl

/-- **Repaired Eq. (S36) product-state identity:** applying `andPostprocessChannel s` to the tensor
product of `s` single-qubit density matrices `ρ j` produces
$|1\rangle\langle 1| + (\prod_j \langle 0 | \rho_j | 0 \rangle) Z$. -/
theorem andPostprocessChannel_piKronecker (s : ℕ)
    (ρ : Fin s → Matrix (Fin 2) (Fin 2) ℂ) (hρ : ∀ j, (ρ j).IsDensityMatrix) :
    CStarMatrix.ofMatrix.symm
        (andPostprocessChannel s (CStarMatrix.ofMatrix (Matrix.piKronecker ρ))) =
      Matrix.single (1 : Fin 2) 1 (1 : ℂ) +
        (∏ j : Fin s, ρ j 0 0) • QuantumInformation.pauliZMat.map Complex.ofReal := by
  have htr : (Matrix.piKronecker ρ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.piKronecker_apply]
    rw [← Fintype.prod_sum fun j b ↦ ρ j b b]
    exact Finset.prod_eq_one fun j _ ↦ (hρ j).trace
  ext a b
  rw [CStarMatrix.ofMatrix_symm_apply, andPostprocessChannel_apply]
  simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.stdBasis_apply,
    CStarMatrix.trace_ofMatrix, CStarMatrix.ofMatrix_apply, Matrix.piKronecker_apply, htr,
    Matrix.add_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.map_apply]
  fin_cases a <;> fin_cases b <;> simp [sub_eq_add_neg]

/-- Tensor product state $\bigotimes_{j=0}^{s-1} |\psi_j\rangle$ on `Fin (∑ j, ms j) → d`,
indexed via `finSigmaFinEquiv`. -/
def tensorProductState {d : Type*} {s : ℕ} {ms : Fin s → ℕ}
    (ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d)) :
    EuclideanSpace ℂ (Fin (∑ j : Fin s, ms j) → d) :=
  WithLp.toLp 2 fun x ↦
    ∏ j : Fin s, (ψs j).ofLp (fun k : Fin (ms j) ↦ x (finSigmaFinEquiv ⟨j, k⟩))

/-- Coordinate evaluation of `tensorProductState`. -/
@[simp, grind =] theorem tensorProductState_apply {d : Type*} {s : ℕ} {ms : Fin s → ℕ}
    (ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d)) (x : Fin (∑ j : Fin s, ms j) → d) :
    (tensorProductState ψs).ofLp x =
      ∏ j : Fin s, (ψs j).ofLp (fun k : Fin (ms j) ↦ x (finSigmaFinEquiv ⟨j, k⟩)) := by rfl

private def blockTupleEquiv (d : Type*) {s : ℕ} (ms : Fin s → ℕ) :
    (Fin (∑ j : Fin s, ms j) → d) ≃ (∀ j : Fin s, Fin (ms j) → d) where
  toFun x j k := x (finSigmaFinEquiv ⟨j, k⟩)
  invFun f i := let p := finSigmaFinEquiv.symm i; f p.1 p.2
  left_inv x := funext fun i ↦ by dsimp only; rw [Sigma.eta, Equiv.apply_symm_apply]
  right_inv f := funext fun j ↦ funext fun k ↦ by dsimp only; rw [Equiv.symm_apply_apply]

private lemma blockTupleEquiv_symm_slice {d : Type*} {s : ℕ} {ms : Fin s → ℕ}
    (f : ∀ j : Fin s, Fin (ms j) → d) (j : Fin s) :
    (fun k : Fin (ms j) ↦ (blockTupleEquiv d ms).symm f (finSigmaFinEquiv ⟨j, k⟩)) = f j :=
  funext fun k ↦ congrFun (congrFun ((blockTupleEquiv d ms).apply_symm_apply f) j) k

/-- Norm multiplicativity of `tensorProductState`: `‖⨂ j, ψs j‖ = ∏ j, ‖ψs j‖`. -/
theorem norm_tensorProductState {d : Type*} [Fintype d] {s : ℕ} {ms : Fin s → ℕ}
    (ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d)) :
    ‖tensorProductState ψs‖ = ∏ j : Fin s, ‖ψs j‖ := by
  have hsq : ‖tensorProductState ψs‖ ^ 2 = (∏ j : Fin s, ‖ψs j‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    simp_rw [tensorProductState_apply, norm_prod, ← Finset.prod_pow]
    rw [← Equiv.sum_comp (blockTupleEquiv d ms).symm]
    simp_rw [blockTupleEquiv_symm_slice, ← Fintype.prod_sum fun j y ↦ ‖(ψs j).ofLp y‖ ^ 2]
    exact Finset.prod_congr rfl fun j _ ↦ (EuclideanSpace.norm_sq_eq (ψs j)).symm
  nlinarith [norm_nonneg (tensorProductState ψs),
    Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (ψs j)]

/-- Inner product multiplicativity of `tensorProductState`. -/
theorem inner_tensorProductState {d : Type*} [Fintype d] {s : ℕ} {ms : Fin s → ℕ}
    (φs ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d)) :
    ⟪tensorProductState φs, tensorProductState ψs⟫_ℂ = ∏ j : Fin s, ⟪φs j, ψs j⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensorProductState_apply, map_prod]
  rw [← Equiv.sum_comp (blockTupleEquiv d ms).symm]
  simp_rw [blockTupleEquiv_symm_slice, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum fun j y ↦ (ψs j).ofLp y * (starRingEnd ℂ) ((φs j).ofLp y)]

/-- Factorized action of `unitaryTensorPow (∑ j, ms j) U` on `tensorProductState ψs`. -/
theorem unitaryTensorPow_mulVec_tensorProductState {d : Type*} [Fintype d] {s : ℕ}
    {ms : Fin s → ℕ} (U : Matrix d d ℂ)
    (ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d)) :
    unitaryTensorPow (∑ j : Fin s, ms j) U *ᵥ (tensorProductState ψs).ofLp =
      (tensorProductState (fun j ↦
        WithLp.toLp 2 (unitaryTensorPow (ms j) U *ᵥ (ψs j).ofLp))).ofLp := by
  funext x
  simp only [Matrix.mulVec, dotProduct, unitaryTensorPow_apply, tensorProductState_apply]
  have hprod (y : Fin (∑ j : Fin s, ms j) → d) :
      (∏ i : Fin (∑ j : Fin s, ms j), U (x i) (y i)) =
        ∏ j : Fin s, ∏ k : Fin (ms j),
          U (x (finSigmaFinEquiv ⟨j, k⟩)) (y (finSigmaFinEquiv ⟨j, k⟩)) := by
    rw [← Equiv.prod_comp finSigmaFinEquiv fun i ↦ U (x i) (y i), Fintype.prod_sigma]
  simp_rw [hprod]
  rw [← Equiv.sum_comp (blockTupleEquiv d ms).symm]
  have hsimp (f : ∀ j : Fin s, Fin (ms j) → d) :
      (∏ j : Fin s, ∏ k : Fin (ms j),
          U (x (finSigmaFinEquiv ⟨j, k⟩))
            ((blockTupleEquiv d ms).symm f (finSigmaFinEquiv ⟨j, k⟩))) *
        (∏ j : Fin s, (ψs j).ofLp (fun k ↦
          (blockTupleEquiv d ms).symm f (finSigmaFinEquiv ⟨j, k⟩))) =
        ∏ j : Fin s, (∏ k : Fin (ms j), U (x (finSigmaFinEquiv ⟨j, k⟩)) (f j k)) *
          (ψs j).ofLp (f j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp_rw [blockTupleEquiv_symm_slice,
        show ∀ k, (blockTupleEquiv d ms).symm f (finSigmaFinEquiv ⟨j, k⟩) = f j k from
          fun k ↦ congrFun (blockTupleEquiv_symm_slice f j) k]
  simp_rw [hsimp, ← Fintype.prod_sum fun j y ↦
    (∏ k : Fin (ms j), U (x (finSigmaFinEquiv ⟨j, k⟩)) (y k)) * (ψs j).ofLp y]

/-- Tensor product of common eigenstates of `μ₀` is a common eigenstate on `∑ j, ms j` slots. -/
theorem isCommonEigenstate_tensorProductState {d : Type*} [Fintype d] [DecidableEq d]
    (μ₀ : Measure (Matrix.unitaryGroup d ℂ)) {s : ℕ} {ms : Fin s → ℕ}
    {ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d)}
    (heigs : ∀ j : Fin s, IsCommonEigenstate μ₀ (ms j) (ψs j)) :
    IsCommonEigenstate μ₀ (∑ j : Fin s, ms j) (tensorProductState ψs) := by
  have hall : ∀ᵐ (U : Matrix.unitaryGroup d ℂ) ∂μ₀, ∀ j : Fin s, ∃ c : ℂ,
      unitaryTensorPow (ms j) (U : Matrix d d ℂ) *ᵥ (ψs j).ofLp = c • (ψs j).ofLp :=
    ae_all_iff.mpr heigs
  refine Filter.Eventually.mono hall fun U hU ↦ ?_
  choose cs hcs using hU
  refine ⟨∏ j : Fin s, cs j, ?_⟩
  rw [unitaryTensorPow_mulVec_tensorProductState]
  funext x
  simp only [tensorProductState_apply, hcs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- **Section II.D General Naive Repetition Proposition (L1758–1774, repaired Eq. (S36)):**
running `s` independent common-eigenstate parallel protocols on `ms j` slots and combining their
outputs with `andPostprocessChannel s` implements `parallelProtocolComb` on `tensorProductState ψs`
over `M = ∑ j, ms j` slots, achieving zero Type-I error and Type-II error
$\mathrm{Tr}[\Omega_{\mu_1}^{(M)} (|\psi\rangle\langle\psi|^* \otimes
|\psi\rangle\langle\psi|)]$. -/
theorem naiveRepetition_protocol {d : Type*} [Fintype d] [DecidableEq d]
    (μ₀ μ₁ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ₀] [IsFiniteMeasure μ₁]
    (s : ℕ) (ms : Fin s → ℕ)
    (ψs : ∀ j : Fin s, EuclideanSpace ℂ (Fin (ms j) → d))
    (hψs : ∀ j : Fin s, ‖ψs j‖ = 1)
    (heigs : ∀ j : Fin s, IsCommonEigenstate μ₀ (ms j) (ψs j)) :
    let M : ℕ := ∑ j : Fin s, ms j
    let ψProd : EuclideanSpace ℂ (Fin M → d) := tensorProductState ψs
    ‖ψProd‖ = 1 ∧
      IsCommonEigenstate μ₀ M ψProd ∧
      (∀ U : Matrix.unitaryGroup d ℂ,
        CStarMatrix.ofMatrix.symm (andPostprocessChannel s (CStarMatrix.ofMatrix
          (Matrix.piKronecker fun j : Fin s ↦
            CStarMatrix.ofMatrix.symm (measureChannel (ψs j) (hψs j)
              (CStarMatrix.ofMatrix (unitaryTensorPow (ms j) (U : Matrix d d ℂ) *
                stateProj (ψs j) * (unitaryTensorPow (ms j) (U : Matrix d d ℂ))ᴴ)))))) =
          combApplyUnitary (parallelProtocolComb ψProd) (U : Matrix d d ℂ)) ∧
      typeIError μ₀ M (parallelProtocolComb ψProd) = 0 ∧
      typeIIError μ₁ M (parallelProtocolComb ψProd) =
        (performanceOp μ₁ M * stateChoiTest ψProd).trace.re := by
  intro M ψProd
  have hψProd : ‖ψProd‖ = 1 := by
    dsimp only [ψProd, M]; rw [norm_tensorProductState]; exact Finset.prod_eq_one fun j _ ↦ hψs j
  have heigProd : IsCommonEigenstate μ₀ M ψProd :=
    isCommonEigenstate_tensorProductState μ₀ heigs
  refine ⟨hψProd, heigProd, fun U ↦ ?_,
    typeIError_parallelProtocolComb μ₀ hψProd heigProd,
    typeIIError_parallelProtocolComb μ₁ ψProd⟩
  let ρ : Fin s → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    CStarMatrix.ofMatrix.symm (measureChannel (ψs j) (hψs j)
      (CStarMatrix.ofMatrix (unitaryTensorPow (ms j) (U : Matrix d d ℂ) *
        stateProj (ψs j) * (unitaryTensorPow (ms j) (U : Matrix d d ℂ))ᴴ)))
  have hρ_eq (j : Fin s) :
      ρ j = combApplyUnitary (parallelProtocolComb (ψs j)) (U : Matrix d d ℂ) :=
    (parallelProtocolComb_apply_eq_measureChannel (hψs j) U).symm
  have hρ_dm (j : Fin s) : (ρ j).IsDensityMatrix := by
    rw [hρ_eq j]
    exact (isParallelComb_parallelProtocolComb (hψs j)).isQuantumComb
      |>.isDensityMatrix_combApplyUnitary U
  have hprod00 : (∏ j : Fin s, ρ j 0 0) =
      (‖⟪ψProd, WithLp.toLp 2
        (unitaryTensorPow M (U : Matrix d d ℂ) *ᵥ ψProd.ofLp)⟫_ℂ‖ : ℂ) ^ 2 := by
    have hinner :
        ⟪ψProd, WithLp.toLp 2 (unitaryTensorPow M (U : Matrix d d ℂ) *ᵥ ψProd.ofLp)⟫_ℂ =
          ∏ j : Fin s, ⟪ψs j, WithLp.toLp 2
            (unitaryTensorPow (ms j) (U : Matrix d d ℂ) *ᵥ (ψs j).ofLp)⟫_ℂ := by
      dsimp only [ψProd, M]
      rw [unitaryTensorPow_mulVec_tensorProductState, inner_tensorProductState]
    rw [hinner, norm_prod, Complex.ofReal_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [hρ_eq j, combApplyUnitary_parallelProtocolComb_zero_zero]
  change CStarMatrix.ofMatrix.symm
    (andPostprocessChannel s (CStarMatrix.ofMatrix (Matrix.piKronecker ρ))) = _
  rw [andPostprocessChannel_piKronecker s ρ hρ_dm, hprod00]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [combApplyUnitary_parallelProtocolComb_zero_zero]
  · simp [combApplyUnitary_parallelProtocolComb_offDiag ψProd (U : Matrix d d ℂ) zero_ne_one]
  · simp [combApplyUnitary_parallelProtocolComb_offDiag ψProd (U : Matrix d d ℂ) one_ne_zero]
  · simp [combApplyUnitary_parallelProtocolComb_one_one hψProd U, sub_eq_add_neg]

end NaiveRepetition

end Papers.arxiv_2411_14292
