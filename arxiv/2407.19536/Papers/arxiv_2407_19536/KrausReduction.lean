module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.QuantumChannelNorms
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Papers.arxiv_2407_19536.SeriesAndKraus
import Papers.arxiv_2407_19536.UnitaryProperties
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Iterative Sequences, Kraus Operators, and Unital Quantum Channel of Unitary Reduction

This module formalizes Section 2.4 (`Relation to Kraus operators`, lines 1332-1507) of
`paper.v2.tex` using standard Lean axioms:

1. Iterative sequences `iterPhi0`, `iterPhi1` satisfying recurrence `(2.52)` (`eq:1.53`) and
   converging to a solution of `ReductionSystem` with
   `∑' k, iterPhi0 U Ω k ψ₀ = unitaryReduction U Ω ψ₀`.
2. Kraus operators `krausOp` (`(2.55)` / `eq:1.55`) summing coherently to `unitaryReduction U Ω`.
3. Proposition 6 (`pr:10`) and `(2.56)` (`eq:1.56`): finite-step norm conservation `(2.57)`
   (line 1403), decay of `‖iterPhi1 U Ω k ψ₀‖ → 0`, norm-squared identity `(2.58)` (line 1411),
   coherent-vs-incoherent norm identity `(2.59)` (line 1423), and completeness
   `∑' k, A_k† A_k = I`.
4. Associated quantum channel `krausChannel` (`(2.60)` / `eq:2.59`) and POVM `krausPOVM` (`(2.61)`,
   lines 1442-1446).
5. Proposition 7 (`pr:11`): adjoint formula `(krausOp U Ω k).adjoint = krausOp U.symm Ω.symm k`,
   unitality `krausChannel U Ω id = id`, and the adjoint coherent sum `(unitaryReduction U Ω).symm`.

## Source correspondence

* `paper.v2.tex` Section 2.4 (`Relation to Kraus operators`, lines 1332-1507): `(2.52)` (`eq:1.53`),
  `(2.55)` (`eq:1.55`), Proposition 6 (`pr:10`, `(2.56)` / `eq:1.56`, `(2.57)`-`(2.59)` at lines
  1402-1426), channel `(2.60)` (`eq:2.59`) and POVM `(2.61)` (lines 1441-1447), and Proposition 7
  (`pr:11`, `(2.62)`-`(2.64)` at lines 1467-1487), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped CStarAlgebra ComplexOrder InnerProductSpace
open Filter Topology

section IterativeSequences

section IterativeDefs

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Iterative `F₁`-component sequence associated with unitary reduction (`k = 0` is the first
step). -/
noncomputable def iterPhi1 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ℕ → ↥H₁ᗮ → F₁
  | 0, ψ₀ => block10 U H₁ F₁ ψ₀
  | k + 1, ψ₀ => block11 U Ω (iterPhi1 U Ω k ψ₀)

/-- Initial value of `iterPhi1`: `iterPhi1 U Ω 0 ψ₀ = block10 U H₁ F₁ ψ₀`. -/
@[simp]
theorem iterPhi1_zero (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) : iterPhi1 U Ω 0 ψ₀ = block10 U H₁ F₁ ψ₀ := by rfl

/-- Step relation for `iterPhi1`: `iterPhi1 U Ω (k + 1) ψ₀ = block11 U Ω (iterPhi1 U Ω k ψ₀)`. -/
@[simp]
theorem iterPhi1_succ (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    iterPhi1 U Ω (k + 1) ψ₀ = block11 U Ω (iterPhi1 U Ω k ψ₀) := by rfl

/-- Iterative `F₁ᗮ`-component sequence associated with unitary reduction (`k = 0` is the first
step). -/
noncomputable def iterPhi0 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ℕ → ↥H₁ᗮ → ↥F₁ᗮ
  | 0, ψ₀ => block00 U H₁ F₁ ψ₀
  | k + 1, ψ₀ => block01 U Ω (iterPhi1 U Ω k ψ₀)

/-- Initial value of `iterPhi0`: `iterPhi0 U Ω 0 ψ₀ = block00 U H₁ F₁ ψ₀`. -/
@[simp]
theorem iterPhi0_zero (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) : iterPhi0 U Ω 0 ψ₀ = block00 U H₁ F₁ ψ₀ := by rfl

/-- Step relation for `iterPhi0`: `iterPhi0 U Ω (k + 1) ψ₀ = block01 U Ω (iterPhi1 U Ω k ψ₀)`. -/
@[simp]
theorem iterPhi0_succ (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    iterPhi0 U Ω (k + 1) ψ₀ = block01 U Ω (iterPhi1 U Ω k ψ₀) := by rfl

/-- Closed-form power expression for `iterPhi1 U Ω k ψ₀`. -/
theorem iterPhi1_eq_pow (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    iterPhi1 U Ω k ψ₀ = (((block11 U Ω) ^ k) ∘L block10 U H₁ F₁) ψ₀ := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [iterPhi1_succ, ih, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rfl

/-- Closed-form power expression for `iterPhi0 U Ω (k + 1) ψ₀`. -/
theorem iterPhi0_succ_eq_pow (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    iterPhi0 U Ω (k + 1) ψ₀ =
      (block01 U Ω ∘L ((block11 U Ω) ^ k) ∘L block10 U H₁ F₁) ψ₀ := by
  rw [iterPhi0_succ, iterPhi1_eq_pow]; rfl

/-- Initial step of the iterative recurrence:
`U (ψ₀ : H) = (iterPhi0 U Ω 0 ψ₀ : F) + (iterPhi1 U Ω 0 ψ₀ : F)`. -/
theorem unitary_apply_eq_iterPhi0_add_iterPhi1 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    U (ψ₀ : H) = (iterPhi0 U Ω 0 ψ₀ : F) + (iterPhi1 U Ω 0 ψ₀ : F) := by
  have h := (F₁.starProjection_add_starProjection_orthogonal (U (ψ₀ : H))).symm
  rw [F₁.starProjection_apply, F₁ᗮ.starProjection_apply, add_comm] at h
  rw [iterPhi0_zero, iterPhi1_zero, block00_apply, block10_apply]
  exact h

/-- Inductive step of the iterative recurrence:
`U (Ω (iterPhi1 U Ω k ψ₀) : H) = (iterPhi0 U Ω (k + 1) ψ₀ : F) + (iterPhi1 U Ω (k + 1) ψ₀ : F)`.
-/
theorem unitary_loop_iterPhi1_eq_add (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    U (Ω (iterPhi1 U Ω k ψ₀) : H) =
      (iterPhi0 U Ω (k + 1) ψ₀ : F) + (iterPhi1 U Ω (k + 1) ψ₀ : F) := by
  have h := (F₁.starProjection_add_starProjection_orthogonal (U (Ω (iterPhi1 U Ω k ψ₀) : H))).symm
  rw [F₁.starProjection_apply, F₁ᗮ.starProjection_apply, add_comm] at h
  rw [iterPhi0_succ, iterPhi1_succ, block01_apply, block11_apply, loopOp_apply]
  exact h

end IterativeDefs

section IterativeSeries

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Summability of the internal iterative sequence `iterPhi1 U Ω · ψ₀`. -/
theorem summable_iterPhi1 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) : Summable (fun k : ℕ ↦ iterPhi1 U Ω k ψ₀) := by
  have := FiniteDimensional.completeSpace ℂ F₁
  have hnorm : Summable (fun k : ℕ ↦ ‖iterPhi1 U Ω k ψ₀‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_norm_block11_pow_comp_block10 U Ω).mul_right ‖ψ₀‖)
    rw [iterPhi1_eq_pow]
    exact ContinuousLinearMap.le_opNorm _ ψ₀
  exact hnorm.of_norm

/-- Summability of the external iterative sequence `iterPhi0 U Ω · ψ₀`. -/
theorem summable_iterPhi0 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) : Summable (fun k : ℕ ↦ iterPhi0 U Ω k ψ₀) := by
  rw [← summable_nat_add_iff 1]
  have hnorm : Summable (fun k : ℕ ↦ ‖iterPhi0 U Ω (k + 1) ψ₀‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_norm_kraus_term U Ω).mul_right ‖ψ₀‖)
    rw [iterPhi0_succ_eq_pow]
    exact ContinuousLinearMap.le_opNorm _ ψ₀
  exact hnorm.of_norm

/-- The series `∑' k, iterPhi0 U Ω k ψ₀` converges to `unitaryReduction U Ω ψ₀`. -/
theorem tsum_iterPhi0_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ∑' k : ℕ, iterPhi0 U Ω k ψ₀ = unitaryReduction U Ω ψ₀ := by
  rw [(summable_iterPhi0 U Ω ψ₀).tsum_eq_zero_add, iterPhi0_zero]
  simp_rw [iterPhi0_succ_eq_pow]
  exact (unitaryReduction_apply_eq_tsum U Ω ψ₀).symm

/-- The infinite sums of `iterPhi0` and `iterPhi1` satisfy `ReductionSystem`. -/
theorem reductionSystem_tsum_iterPhi (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ReductionSystem U Ω ψ₀ (Ω (∑' k : ℕ, iterPhi1 U Ω k ψ₀))
      (∑' k : ℕ, iterPhi0 U Ω k ψ₀) (∑' k : ℕ, iterPhi1 U Ω k ψ₀) := by
  have hsum1 := summable_iterPhi1 U Ω ψ₀
  have hsum0 := summable_iterPhi0 U Ω ψ₀
  rw [reductionSystem_iff_block]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hsum0.tsum_eq_zero_add, iterPhi0_zero]
    congr 1
    simpa [iterPhi0_succ] using ((block01 U Ω).map_tsum hsum1).symm
  · rw [sub_apply, ContinuousLinearMap.id_apply, ← block11_def]
    have hsplit := hsum1.tsum_eq_zero_add
    rw [iterPhi1_zero] at hsplit
    have hloop : (∑' k : ℕ, iterPhi1 U Ω (k + 1) ψ₀) =
        block11 U Ω (∑' k : ℕ, iterPhi1 U Ω k ψ₀) := by
      simpa [iterPhi1_succ] using ((block11 U Ω).map_tsum hsum1).symm
    rw [hloop] at hsplit
    exact sub_eq_of_eq_add hsplit

end IterativeSeries

end IterativeSequences

section KrausOperators

section KrausDefs

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The `(k + 1)`-th Kraus operator `F₁ᗮ.orthogonalProjectionOnto ∘L (extLoopOp U Ω ^ k) ∘L
(U ∘L H₁ᗮ.subtypeL)` mapping `↥H₁ᗮ` to `↥F₁ᗮ`. -/
noncomputable def krausOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) : ↥H₁ᗮ →L[ℂ] ↥F₁ᗮ :=
  F₁ᗮ.orthogonalProjectionOnto ∘L (extLoopOp U Ω ^ k) ∘L ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL)

/-- Unapplied definitional equality for `krausOp U Ω k`. -/
theorem krausOp_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) :
    krausOp U Ω k =
      F₁ᗮ.orthogonalProjectionOnto ∘L (extLoopOp U Ω ^ k) ∘L ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL) :=
  by rfl

/-- Pointwise evaluation of `krausOp U Ω k`. -/
@[simp]
theorem krausOp_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    krausOp U Ω k ψ₀ = F₁ᗮ.orthogonalProjectionOnto ((extLoopOp U Ω ^ k) (U (ψ₀ : H))) := by
  rfl

/-- Base case `k = 0` of `krausOp`: `krausOp U Ω 0 = block00 U H₁ F₁`. -/
@[simp]
theorem krausOp_zero (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : krausOp U Ω 0 = block00 U H₁ F₁ := by
  ext1 ψ₀
  simp [krausOp_apply, ContinuousLinearMap.one_def, block00_apply]

/-- Recursive block formula for `krausOp U Ω (m + 1)`. -/
@[simp]
theorem krausOp_succ (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (m : ℕ) :
    krausOp U Ω (m + 1) = block01 U Ω ∘L ((block11 U Ω) ^ m) ∘L block10 U H₁ F₁ := by
  ext1 ψ₀
  rw [krausOp_apply, block01_comp_block11_pow_comp_block10_apply]

/-- Each Kraus operator reproduces the corresponding term of `iterPhi0`. -/
theorem krausOp_apply_eq_iterPhi0 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    krausOp U Ω k ψ₀ = iterPhi0 U Ω k ψ₀ := by
  cases k with
  | zero => rw [krausOp_zero, iterPhi0_zero]
  | succ m => rw [krausOp_succ, iterPhi0_succ_eq_pow]

private theorem opNorm_extLoopOp_le_one (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : ‖extLoopOp U Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  rw [extLoopOp_apply, one_mul, U.norm_map]
  rw [Submodule.norm_coe, Ω.norm_map]
  exact F₁.norm_orthogonalProjectionOnto_apply_le φ

private theorem opNorm_pow_le_one_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 1) : ∀ k : ℕ, ‖T ^ k‖ ≤ 1
  | 0 => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | k + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.opNorm_comp_le T (T ^ k)).trans
      ((mul_le_mul hT (opNorm_pow_le_one_of hT k) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))

/-- Every Kraus operator is a contraction (`‖krausOp U Ω k‖ ≤ 1`). -/
theorem opNorm_krausOp_le_one (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) : ‖krausOp U Ω k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ₀ ↦ ?_
  rw [krausOp_apply, one_mul]
  refine (F₁ᗮ.norm_orthogonalProjectionOnto_apply_le _).trans ?_
  refine ((extLoopOp U Ω ^ k).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_right (opNorm_pow_le_one_of (opNorm_extLoopOp_le_one U Ω) k)
    (norm_nonneg _)).trans ?_
  rw [one_mul, U.norm_map]
  exact le_rfl

end KrausDefs

section KrausSeries

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The sequence of operator norms `‖krausOp U Ω k‖` is summable. -/
theorem summable_norm_krausOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Summable (fun k : ℕ ↦ ‖krausOp U Ω k‖) := by
  rw [← summable_nat_add_iff 1]
  simpa [krausOp_succ] using summable_norm_kraus_term U Ω

/-- The sequence `‖krausOp U Ω k‖ ^ 2` is summable. -/
theorem summable_norm_sq_krausOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Summable (fun k : ℕ ↦ ‖krausOp U Ω k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (summable_norm_krausOp U Ω)
  have h1 := opNorm_krausOp_le_one U Ω k
  nlinarith [norm_nonneg (krausOp U Ω k)]

/-- The Kraus operator series `krausOp U Ω` is summable in the operator norm topology. -/
theorem summable_krausOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Summable (krausOp U Ω) :=
  (summable_norm_krausOp U Ω).of_norm

/-- The coherent sum of the Kraus operators equals `unitaryReduction U Ω`. -/
theorem tsum_krausOp_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ∑' k : ℕ, krausOp U Ω k = (unitaryReduction U Ω).toContinuousLinearMap := by
  rw [(summable_krausOp U Ω).tsum_eq_zero_add, krausOp_zero]
  simpa [krausOp_succ] using (unitaryReduction_toContinuousLinearMap_eq_tsum U Ω).symm

end KrausSeries

end KrausOperators

section KrausCompleteness

section FiniteNormConservation

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- First-step Pythagorean identity:
`‖ψ₀‖ ^ 2 = ‖iterPhi0 U Ω 0 ψ₀‖ ^ 2 + ‖iterPhi1 U Ω 0 ψ₀‖ ^ 2`. -/
theorem norm_sq_eq_iterPhi_zero (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ‖ψ₀‖ ^ 2 = ‖iterPhi0 U Ω 0 ψ₀‖ ^ 2 + ‖iterPhi1 U Ω 0 ψ₀‖ ^ 2 := by
  have horth : ⟪(iterPhi0 U Ω 0 ψ₀ : F), (iterPhi1 U Ω 0 ψ₀ : F)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((iterPhi0 U Ω 0 ψ₀).2 _ (iterPhi1 U Ω 0 ψ₀).2)
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← unitary_apply_eq_iterPhi0_add_iterPhi1 U Ω ψ₀, U.norm_map] at hsq
  simpa only [sq, Submodule.norm_coe] using hsq

/-- Inductive-step Pythagorean identity for `iterPhi0` and `iterPhi1`. -/
theorem norm_sq_iterPhi1_eq_succ (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    ‖iterPhi1 U Ω k ψ₀‖ ^ 2 =
      ‖iterPhi0 U Ω (k + 1) ψ₀‖ ^ 2 + ‖iterPhi1 U Ω (k + 1) ψ₀‖ ^ 2 := by
  have horth : ⟪(iterPhi0 U Ω (k + 1) ψ₀ : F), (iterPhi1 U Ω (k + 1) ψ₀ : F)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((iterPhi0 U Ω (k + 1) ψ₀).2 _ (iterPhi1 U Ω (k + 1) ψ₀).2)
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← unitary_loop_iterPhi1_eq_add U Ω k ψ₀, U.norm_map] at hsq
  have hΩ : ‖(Ω (iterPhi1 U Ω k ψ₀) : H)‖ = ‖iterPhi1 U Ω k ψ₀‖ := Ω.norm_map _
  rw [hΩ] at hsq
  simpa only [sq, Submodule.norm_coe] using hsq

/-- Finite-step norm identity:
`‖ψ₀‖ ^ 2 = ∑ j ∈ Finset.range (k + 1), ‖iterPhi0 U Ω j ψ₀‖ ^ 2 + ‖iterPhi1 U Ω k ψ₀‖ ^ 2`. -/
theorem norm_sq_eq_sum_iterPhi0_add_iterPhi1 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    ‖ψ₀‖ ^ 2 =
      (∑ j ∈ Finset.range (k + 1), ‖iterPhi0 U Ω j ψ₀‖ ^ 2) + ‖iterPhi1 U Ω k ψ₀‖ ^ 2 := by
  induction k with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    exact norm_sq_eq_iterPhi_zero U Ω ψ₀
  | succ k ih =>
    rw [ih, norm_sq_iterPhi1_eq_succ U Ω k ψ₀, Finset.sum_range_succ _ (k + 1)]
    ring

/-- Summability of `‖iterPhi0 U Ω k ψ₀‖ ^ 2`. -/
theorem summable_norm_sq_iterPhi0 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) : Summable (fun k : ℕ ↦ ‖iterPhi0 U Ω k ψ₀‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖ψ₀‖ ^ 2) (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    have h := norm_sq_eq_sum_iterPhi0_add_iterPhi1 U Ω k ψ₀
    linarith [sq_nonneg ‖iterPhi1 U Ω k ψ₀‖]

/-- Summability of `‖krausOp U Ω k ψ₀‖ ^ 2`. -/
theorem summable_norm_sq_krausOp_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    Summable (fun k : ℕ ↦ ‖krausOp U Ω k ψ₀‖ ^ 2) := by
  simpa only [krausOp_apply_eq_iterPhi0] using summable_norm_sq_iterPhi0 U Ω ψ₀

end FiniteNormConservation

section AsymptoticAndCompleteness

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The internal loop iterate decays to zero in norm: `‖iterPhi1 U Ω k ψ₀‖ → 0`. -/
theorem tendsto_norm_iterPhi1 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    Filter.Tendsto (fun k : ℕ ↦ ‖iterPhi1 U Ω k ψ₀‖) Filter.atTop (nhds 0) := by
  have hz : Filter.Tendsto (fun k : ℕ ↦ iterPhi1 U Ω k ψ₀) Filter.atTop (nhds 0) := by
    simpa [Nat.cofinite_eq_atTop] using (summable_iterPhi1 U Ω ψ₀).tendsto_cofinite_zero
  simpa [Function.comp_def] using (continuous_norm.tendsto 0).comp hz

/-- Norm-squared conservation for the iterative output series:
`∑' k, ‖iterPhi0 U Ω k ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2`. -/
theorem tsum_norm_sq_iterPhi0 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ∑' k : ℕ, ‖iterPhi0 U Ω k ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
  have hsum := summable_norm_sq_iterPhi0 U Ω ψ₀
  have ht0 : Filter.Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), ‖iterPhi0 U Ω j ψ₀‖ ^ 2)
      Filter.atTop (nhds (∑' k : ℕ, ‖iterPhi0 U Ω k ψ₀‖ ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ ‖iterPhi1 U Ω k ψ₀‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((continuous_pow 2).tendsto 0).comp (tendsto_norm_iterPhi1 U Ω ψ₀)
  have hconst_fn (k : ℕ) :
      (∑ j ∈ Finset.range (k + 1), ‖iterPhi0 U Ω j ψ₀‖ ^ 2) + ‖iterPhi1 U Ω k ψ₀‖ ^ 2 =
        ‖ψ₀‖ ^ 2 :=
    (norm_sq_eq_sum_iterPhi0_add_iterPhi1 U Ω k ψ₀).symm
  have hconst : Filter.Tendsto
      (fun k : ℕ ↦
        (∑ j ∈ Finset.range (k + 1), ‖iterPhi0 U Ω j ψ₀‖ ^ 2) + ‖iterPhi1 U Ω k ψ₀‖ ^ 2)
      Filter.atTop (nhds (‖ψ₀‖ ^ 2)) := by
    simp_rw [hconst_fn]
    exact tendsto_const_nhds
  simpa using tendsto_nhds_unique (ht0.add ht1) hconst

/-- Norm-squared conservation for Kraus operators:
`∑' k, ‖krausOp U Ω k ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2`. -/
theorem tsum_norm_sq_krausOp_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ∑' k : ℕ, ‖krausOp U Ω k ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
  simp only [krausOp_apply_eq_iterPhi0]
  exact tsum_norm_sq_iterPhi0 U Ω ψ₀

/-- Coherent-versus-incoherent norm identity:
`‖∑' k, iterPhi0 U Ω k ψ₀‖ ^ 2 = ∑' k, ‖iterPhi0 U Ω k ψ₀‖ ^ 2`. -/
theorem norm_sq_tsum_iterPhi0 (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ψ₀ : ↥H₁ᗮ) :
    ‖∑' k : ℕ, iterPhi0 U Ω k ψ₀‖ ^ 2 = ∑' k : ℕ, ‖iterPhi0 U Ω k ψ₀‖ ^ 2 := by
  rw [tsum_iterPhi0_eq U Ω ψ₀, (unitaryReduction U Ω).norm_map ψ₀, tsum_norm_sq_iterPhi0 U Ω ψ₀]

/-- Summability of `(krausOp U Ω k).adjoint ∘L krausOp U Ω k`. -/
theorem summable_krausOp_adjoint_comp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    Summable (fun k : ℕ ↦ (krausOp U Ω k).adjoint ∘L krausOp U Ω k) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_norm_sq_krausOp U Ω)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map, sq]

/-- Kraus completeness identity:
`∑' k, (krausOp U Ω k).adjoint ∘L krausOp U Ω k = ContinuousLinearMap.id ℂ ↥H₁ᗮ`. -/
theorem tsum_krausOp_adjoint_comp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ∑' k : ℕ, (krausOp U Ω k).adjoint ∘L krausOp U Ω k = ContinuousLinearMap.id ℂ ↥H₁ᗮ := by
  set S : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ := ∑' k : ℕ, (krausOp U Ω k).adjoint ∘L krausOp U Ω k
  have hsum := summable_krausOp_adjoint_comp U Ω
  have hinner : ∀ ψ₀ : ↥H₁ᗮ, ⟪S ψ₀, ψ₀⟫_ℂ = ⟪ContinuousLinearMap.id ℂ ↥H₁ᗮ ψ₀, ψ₀⟫_ℂ := by
    intro ψ₀
    have hhas :
        HasSum (fun k : ℕ ↦ ((krausOp U Ω k).adjoint ∘L krausOp U Ω k) ψ₀) (S ψ₀) :=
      hsum.hasSum.map (ContinuousLinearMap.apply ℂ ↥H₁ᗮ ψ₀).toAddMonoidHom
        (ContinuousLinearMap.apply ℂ ↥H₁ᗮ ψ₀).continuous
    have hinner_has :
        HasSum (fun k : ℕ ↦ ⟪ψ₀, ((krausOp U Ω k).adjoint ∘L krausOp U Ω k) ψ₀⟫_ℂ)
          ⟪ψ₀, S ψ₀⟫_ℂ :=
      hhas.map (innerSL ℂ ψ₀).toAddMonoidHom (innerSL ℂ ψ₀).continuous
    have hcon : ⟪ψ₀, S ψ₀⟫_ℂ = ⟪ψ₀, ContinuousLinearMap.id ℂ ↥H₁ᗮ ψ₀⟫_ℂ := by
      rw [← hinner_has.tsum_eq]
      have hterm (k : ℕ) :
          ⟪ψ₀, ((krausOp U Ω k).adjoint ∘L krausOp U Ω k) ψ₀⟫_ℂ =
            ((‖krausOp U Ω k ψ₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        norm_cast
      have hsum_real :
          (∑' k : ℕ, ⟪ψ₀, ((krausOp U Ω k).adjoint ∘L krausOp U Ω k) ψ₀⟫_ℂ) =
            ((∑' k : ℕ, ‖krausOp U Ω k ψ₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        exact tsum_congr fun k ↦ hterm k
      rw [hsum_real, tsum_norm_sq_krausOp_apply U Ω ψ₀, ContinuousLinearMap.id_apply,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← inner_conj_symm (S ψ₀) ψ₀, hcon, inner_conj_symm]
  have hzero : ∀ ψ₀ : ↥H₁ᗮ, ⟪(S - ContinuousLinearMap.id ℂ ↥H₁ᗮ) ψ₀, ψ₀⟫_ℂ = 0 := by
    intro ψ₀
    rw [sub_apply, inner_sub_left, hinner ψ₀, sub_self]
  have hlin : (S - ContinuousLinearMap.id ℂ ↥H₁ᗮ).toLinearMap = 0 :=
    (inner_map_self_eq_zero (S - ContinuousLinearMap.id ℂ ↥H₁ᗮ).toLinearMap).mp hzero
  exact sub_eq_zero.mp (ContinuousLinearMap.coe_inj.mp hlin)

end AsymptoticAndCompleteness

end KrausCompleteness

section KrausQuantumChannelAndPOVM

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Norm-summability of the Kraus superoperator terms `‖superop (krausOp U Ω k) ρ‖`. -/
theorem summable_norm_superop_krausOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    Summable (fun k : ℕ ↦ ‖superop (krausOp U Ω k) ρ‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_sq_krausOp U Ω).mul_left ‖ρ‖)
  calc ‖superop (krausOp U Ω k) ρ‖
      = ‖krausOp U Ω k ∘L (ρ ∘L (krausOp U Ω k).adjoint)‖ := by rw [superop_apply]
    _ ≤ ‖krausOp U Ω k‖ * ‖ρ ∘L (krausOp U Ω k).adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖krausOp U Ω k‖ * (‖ρ‖ * ‖(krausOp U Ω k).adjoint‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖ρ‖ * ‖krausOp U Ω k‖ ^ 2 := by
        rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- Summability of the Kraus superoperator series `superop (krausOp U Ω k) ρ`. -/
theorem summable_superop_krausOp (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    Summable (fun k : ℕ ↦ superop (krausOp U Ω k) ρ) :=
  (summable_norm_superop_krausOp U Ω ρ).of_norm

/-- The quantum channel `ρ ↦ ∑' k, krausOp U Ω k ∘L ρ ∘L (krausOp U Ω k).adjoint` induced by the
Kraus operators of unitary reduction. -/
noncomputable def krausChannel (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : QuantumChannel ↥H₁ᗮ ↥F₁ᗮ where
  toCP :=
    { toFun := fun ρ ↦ ∑' k : ℕ, superop (krausOp U Ω k) ρ
      map_add' := fun ρ σ ↦ by
        simp only [map_add]
        exact (summable_superop_krausOp U Ω ρ).tsum_add (summable_superop_krausOp U Ω σ)
      map_smul' := fun c ρ ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact (summable_superop_krausOp U Ω ρ).tsum_const_smul c
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
        intro x
        let S (N : ℕ) := sumCP (Finset.range N) (fun n ↦ superop (krausOp U Ω n))
        have hg (N : ℕ) :
            0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (x i) * ((M.map (S N)) i j) * x j :=
          (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((S N).map_cstarMatrix_nonneg M hM)) x
        have htend_entry (i j : Fin k) :
            Tendsto (fun N : ℕ ↦ (M.map (S N)) i j) atTop
              (𝓝 (∑' n : ℕ, superop (krausOp U Ω n) (M i j))) := by
          simp only [CStarMatrix.map_apply, S, sumCP_apply]
          exact (summable_superop_krausOp U Ω (M i j)).hasSum.tendsto_sum_nat
        change 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
          star (x i) * (∑' n : ℕ, superop (krausOp U Ω n) (M i j)) * x j
        exact ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun j _ ↦
            (tendsto_const_nhds.mul (htend_entry i j)).mul tendsto_const_nhds)
          (Eventually.of_forall hg) }
  trace_preserving' := isTracePreserving_iff.mpr fun ρ ↦ by
    change TauCeti.traceCLM ℂ ↥F₁ᗮ (∑' k : ℕ, superop (krausOp U Ω k) ρ) =
      TauCeti.traceCLM ℂ ↥H₁ᗮ ρ
    rw [(TauCeti.traceCLM ℂ ↥F₁ᗮ).map_tsum (summable_superop_krausOp U Ω ρ)]
    have hterm (k : ℕ) :
        TauCeti.traceCLM ℂ ↥F₁ᗮ (superop (krausOp U Ω k) ρ) =
          TauCeti.traceCLM ℂ ↥H₁ᗮ (ρ ∘L ((krausOp U Ω k).adjoint ∘L krausOp U Ω k)) := by
      rw [superop_apply, TauCeti.traceCLM_apply, TauCeti.traceCLM_apply,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
        ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc]
    simp_rw [hterm]
    let g : (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →L[ℂ] ℂ :=
      (TauCeti.traceCLM ℂ ↥H₁ᗮ).comp (ContinuousLinearMap.compL ℂ ↥H₁ᗮ ↥H₁ᗮ ↥H₁ᗮ ρ)
    have hg : g (∑' k : ℕ, (krausOp U Ω k).adjoint ∘L krausOp U Ω k) =
        ∑' k : ℕ, g ((krausOp U Ω k).adjoint ∘L krausOp U Ω k) :=
      g.map_tsum (summable_krausOp_adjoint_comp U Ω)
    change ∑' k : ℕ, g ((krausOp U Ω k).adjoint ∘L krausOp U Ω k) = _
    rw [← hg, tsum_krausOp_adjoint_comp U Ω]
    change TauCeti.traceCLM ℂ ↥H₁ᗮ (ρ ∘L ContinuousLinearMap.id ℂ ↥H₁ᗮ) = _
    rw [ContinuousLinearMap.comp_id]

/-- Unapplied functional equality defining `krausChannel U Ω`. -/
theorem krausChannel_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    (krausChannel U Ω : (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) → (↥F₁ᗮ →L[ℂ] ↥F₁ᗮ)) =
      fun ρ ↦ ∑' k : ℕ, superop (krausOp U Ω k) ρ := by
  rfl

/-- Pointwise evaluation of `krausChannel U Ω`. -/
@[simp]
theorem krausChannel_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    krausChannel U Ω ρ = ∑' k : ℕ, superop (krausOp U Ω k) ρ := by
  rfl

/-- The POVM element `(krausOp U Ω k).adjoint ∘L krausOp U Ω k` associated with `k + 1` passes
through the loop. -/
noncomputable def krausPOVM (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ :=
  (krausOp U Ω k).adjoint ∘L krausOp U Ω k

/-- Unapplied definitional equality for `krausPOVM U Ω k`. -/
theorem krausPOVM_def (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) :
    krausPOVM U Ω k = (krausOp U Ω k).adjoint ∘L krausOp U Ω k := by
  rfl

/-- Pointwise evaluation of `krausPOVM U Ω k`. -/
@[simp]
theorem krausPOVM_apply (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    krausPOVM U Ω k ψ₀ = (krausOp U Ω k).adjoint (krausOp U Ω k ψ₀) := by
  rfl

/-- Every POVM element `krausPOVM U Ω k` is positive semidefinite. -/
theorem krausPOVM_nonneg (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) : 0 ≤ krausPOVM U Ω k := by
  rw [krausPOVM_def, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (krausOp U Ω k)

/-- The POVM sequence `krausPOVM U Ω` is summable. -/
theorem summable_krausPOVM (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Summable (krausPOVM U Ω) :=
  summable_krausOp_adjoint_comp U Ω

/-- The POVM elements sum to the identity on `↥H₁ᗮ`. -/
theorem tsum_krausPOVM_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ∑' k : ℕ, krausPOVM U Ω k = ContinuousLinearMap.id ℂ ↥H₁ᗮ :=
  tsum_krausOp_adjoint_comp U Ω

/-- Expectation value `⟪ψ₀, krausPOVM U Ω k ψ₀⟫_ℂ = ‖krausOp U Ω k ψ₀‖ ^ 2`. -/
theorem inner_krausPOVM_eq_norm_sq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) (ψ₀ : ↥H₁ᗮ) :
    ⟪ψ₀, krausPOVM U Ω k ψ₀⟫_ℂ = ((‖krausOp U Ω k ψ₀‖ ^ 2 : ℝ) : ℂ) := by
  rw [krausPOVM_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

end KrausQuantumChannelAndPOVM

section UnitalityProposition11

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private lemma linearIsometryEquiv_adjoint {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (V : E ≃ₗᵢ[ℂ] G) :
    (V : E →L[ℂ] G).adjoint = (V.symm : G →L[ℂ] E) := by
  ext1 y
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪V x, y⟫_ℂ = ⟪x, V.symm y⟫_ℂ
  rw [← V.inner_map_map x (V.symm y), V.apply_symm_apply]

private lemma adjoint_pow_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) : ∀ k : ℕ, (T ^ k).adjoint = T.adjoint ^ k
  | 0 => by simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | k + 1 => by
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_pow_clm T k, pow_succ', ContinuousLinearMap.mul_def]

private lemma comp_pow_comp_swap {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℂ E] [NormedSpace ℂ G] (A : G →L[ℂ] E) (B : E →L[ℂ] G) :
    ∀ k : ℕ, A ∘L ((B ∘L A) ^ k) = ((A ∘L B) ^ k) ∘L A
  | 0 => by simp [ContinuousLinearMap.one_def]
  | k + 1 => by
    calc A ∘L ((B ∘L A) ^ (k + 1))
        = (A ∘L B) ∘L (A ∘L ((B ∘L A) ^ k)) := by
          rw [pow_succ', ContinuousLinearMap.mul_def]; simp only [ContinuousLinearMap.comp_assoc]
      _ = (A ∘L B) ∘L (((A ∘L B) ^ k) ∘L A) := by rw [comp_pow_comp_swap A B k]
      _ = ((A ∘L B) ^ (k + 1)) ∘L A := by
          rw [pow_succ', ContinuousLinearMap.mul_def]; simp only [ContinuousLinearMap.comp_assoc]

/-- Adjoint Kraus operator identity: `(krausOp U Ω k).adjoint = krausOp U.symm Ω.symm k`. -/
theorem krausOp_adjoint_eq (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) (k : ℕ) : (krausOp U Ω k).adjoint = krausOp U.symm Ω.symm k := by
  have := FiniteDimensional.completeSpace ℂ H
  have := FiniteDimensional.completeSpace ℂ F
  let A : F →L[ℂ] H := (U.symm : F →L[ℂ] H)
  let B : H →L[ℂ] F :=
    F₁.subtypeL ∘L (Ω.symm : H₁ →L[ℂ] F₁) ∘L H₁.orthogonalProjectionOnto
  have hloop : extLoopOp U Ω = (U : H →L[ℂ] F) ∘L
      (H₁.subtypeL ∘L (Ω : F₁ →L[ℂ] H₁) ∘L F₁.orthogonalProjectionOnto) := by
    ext1 φ
    simp only [ContinuousLinearMap.comp_apply, extLoopOp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype]
    rfl
  have hloop_symm : extLoopOp U.symm Ω.symm = A ∘L B := by
    ext1 ψ
    simp only [A, B, ContinuousLinearMap.comp_apply, extLoopOp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype]
    rfl
  have hloop_adj : (extLoopOp U Ω).adjoint = B ∘L A := by
    rw [hloop, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, linearIsometryEquiv_adjoint U,
      linearIsometryEquiv_adjoint Ω, F₁.adjoint_orthogonalProjectionOnto,
      H₁.adjoint_subtypeL]
    simp only [A, B, ContinuousLinearMap.comp_assoc]
  calc (krausOp U Ω k).adjoint
      = (F₁ᗮ.orthogonalProjectionOnto ∘L (extLoopOp U Ω ^ k) ∘L
          ((U : H →L[ℂ] F) ∘L H₁ᗮ.subtypeL)).adjoint := by rw [krausOp_def]
    _ = H₁ᗮ.orthogonalProjectionOnto ∘L (A ∘L ((B ∘L A) ^ k)) ∘L F₁ᗮ.subtypeL := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_comp, F₁ᗮ.adjoint_orthogonalProjectionOnto,
          H₁ᗮ.adjoint_subtypeL, linearIsometryEquiv_adjoint U, adjoint_pow_clm, hloop_adj]
        simp only [A, B, ContinuousLinearMap.comp_assoc]
    _ = H₁ᗮ.orthogonalProjectionOnto ∘L (((A ∘L B) ^ k) ∘L A) ∘L F₁ᗮ.subtypeL := by
        rw [comp_pow_comp_swap A B k]
    _ = H₁ᗮ.orthogonalProjectionOnto ∘L (extLoopOp U.symm Ω.symm ^ k) ∘L
          ((U.symm : F →L[ℂ] H) ∘L F₁ᗮ.subtypeL) := by
        rw [← hloop_symm]; simp only [A, ContinuousLinearMap.comp_assoc]
    _ = krausOp U.symm Ω.symm k := (krausOp_def U.symm Ω.symm k).symm

/-- Summability of `krausOp U Ω k ∘L (krausOp U Ω k).adjoint`. -/
theorem summable_krausOp_comp_adjoint (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    Summable (fun k : ℕ ↦ krausOp U Ω k ∘L (krausOp U Ω k).adjoint) := by
  have h : (fun k : ℕ ↦ krausOp U Ω k ∘L (krausOp U Ω k).adjoint) =
      fun k : ℕ ↦ (krausOp U.symm Ω.symm k).adjoint ∘L krausOp U.symm Ω.symm k := by
    funext k
    rw [← krausOp_adjoint_eq U Ω k, ContinuousLinearMap.adjoint_adjoint]
  rw [h]
  exact summable_krausOp_adjoint_comp U.symm Ω.symm

/-- Dual Kraus completeness identity:
`∑' k, krausOp U Ω k ∘L (krausOp U Ω k).adjoint = ContinuousLinearMap.id ℂ ↥F₁ᗮ`. -/
theorem tsum_krausOp_comp_adjoint (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ∑' k : ℕ, krausOp U Ω k ∘L (krausOp U Ω k).adjoint = ContinuousLinearMap.id ℂ ↥F₁ᗮ := by
  have h : (fun k : ℕ ↦ krausOp U Ω k ∘L (krausOp U Ω k).adjoint) =
      fun k : ℕ ↦ (krausOp U.symm Ω.symm k).adjoint ∘L krausOp U.symm Ω.symm k := by
    funext k
    rw [← krausOp_adjoint_eq U Ω k, ContinuousLinearMap.adjoint_adjoint]
  rw [h]
  exact tsum_krausOp_adjoint_comp U.symm Ω.symm

/-- The Kraus quantum channel `krausChannel U Ω` is unital. -/
theorem krausChannel_id (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    krausChannel U Ω (ContinuousLinearMap.id ℂ ↥H₁ᗮ) = ContinuousLinearMap.id ℂ ↥F₁ᗮ := by
  rw [krausChannel_apply]
  simp only [superop_apply]
  exact tsum_krausOp_comp_adjoint U Ω

/-- Summability of the adjoint Kraus operator series `(krausOp U Ω k).adjoint`. -/
theorem summable_krausOp_adjoint (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) : Summable (fun k : ℕ ↦ (krausOp U Ω k).adjoint) := by
  simp_rw [krausOp_adjoint_eq]
  exact summable_krausOp U.symm Ω.symm

/-- The coherent sum of the adjoint Kraus operators equals `unitaryReduction U.symm Ω.symm`. -/
theorem tsum_krausOp_adjoint (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ∑' k : ℕ, (krausOp U Ω k).adjoint = (unitaryReduction U.symm Ω.symm).toContinuousLinearMap := by
  simp_rw [krausOp_adjoint_eq]
  exact tsum_krausOp_eq U.symm Ω.symm

/-- The coherent sum of the adjoint Kraus operators equals `(unitaryReduction U Ω).symm`. -/
theorem tsum_krausOp_adjoint_eq_symm (U : H ≃ₗᵢ[ℂ] F) {H₁ : Submodule ℂ H}
    {F₁ : Submodule ℂ F} (Ω : F₁ ≃ₗᵢ[ℂ] H₁) :
    ∑' k : ℕ, (krausOp U Ω k).adjoint =
      (unitaryReduction U Ω).symm.toContinuousLinearMap := by
  rw [tsum_krausOp_adjoint U Ω, unitaryReduction_symm]

end UnitalityProposition11

end Papers.arxiv_2407_19536
