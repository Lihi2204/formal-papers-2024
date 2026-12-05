module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhang, Yiyi Luo, "A preconditioned
   iteration method for solving saddle point problems", arXiv:2404.06061,
   https://arxiv.org/abs/2404.06061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Toeplitz.Symbol
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# MGS Arnoldi Steps, ADI Splitting Convergence, and Toeplitz Numerical Benchmarks

This module formalizes the step-by-step Modified Gram–Schmidt Arnoldi process (Section 3.2.2),
the two-step Alternating Direction Implicit (ADI) splitting and its non-commuting positive-definite
convergence (Section 4.2.4), the symmetric `3`-, `5`-, and `7`-diagonal Toeplitz benchmark
matrices (Section 4.2.4), and the nonsymmetric `128 × 128` tridiagonal Jacobi-preconditioned
benchmark (Section 4.2.5) from Juan Zhang and Yiyi Luo, *"A preconditioned iteration method for
solving saddle point problems"* (`arXiv:2404.06061`), under standard Lean axioms.

## Main declarations

- **MGS Arnoldi Steps 1–4 explicit bridge (Section 3.2.2)**:
  `arnoldi_mgs_steps_eq`.
- **Two-step ADI iteration and convergence (Section 4.2.4)**:
  `adiHalfStep`, `adiHalfStep_def`, `adiStep`, `adiStep_def`, `adiIterMatrix`,
  `adiIterMatrix_def`, `adiPrecondMatrix`, `adiPrecondMatrix_def`, `adiRemainderMatrix`,
  `adiRemainderMatrix_def`, `one_sub_adiIterMatrix`, `adiStep_eq_adiIterMatrix_mulVec_add`,
  `adiStep_fixed_iff`, `isMatrixSplitting_adi`, `splittingIterMatrix_adi`, `splittingStep_adi`,
  `forall_tendsto_adiStep_iterate_iff_spectralRadius_lt_one`, `posDef_adi_convergence`, and
  `exists_adi_noncommuting_fin_two`.
- **Section 4.2.4 banded Toeplitz benchmarks (`3`-, `5`-, and `7`-diagonal matrices)**:
  `sec4Tridiag`, `sec4Tridiag_def`, `sec4Tridiag_posDef`, `sec4Tridiag_128_posDef`,
  `sec4Pentadiag`, `sec4Pentadiag_def`, `sec4Pentadiag_symbol_ge_three`,
  `sec4Pentadiag_posDef`, `sec4Pentadiag_not_strictDiagDom`, `sec4Pentadiag_128_posDef`,
  `sec4Heptadiag`, `sec4Heptadiag_def`, `sec4Heptadiag_symbol_ge_three`, `sec4Heptadiag_posDef`,
  `sec4Heptadiag_not_rowDiagDom`, and `sec4Heptadiag_256_posDef`.
- **Section 4.2.5 nonsymmetric tridiagonal benchmark (`128 × 128`) & Jacobi preconditioning**:
  `sec4NonsymTridiag`, `sec4NonsymTridiag_def`, `sec4NonsymTridiag_diagDominance`,
  `sec4NonsymTridiag_inv_norm_le`, `sec4NonsymTridiag_not_isSymm`,
  `sec4NonsymTridiag_jacobi_convergence`, and `sec4NonsymTridiag_128_benchmark`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2.2, MGS Arnoldi Steps 1–4 (lines 484–501): `arnoldi_mgs_steps_eq`. (At line 498,
  Step 4 writes "the $i$th row and the $(i+1)$th column of $H_{r_k}$", referring to the updated
  upper-Hessenberg column entries `(j, i)` for `j ≤ i` and `(i+1, i)` realized by `arnoldiH`.)
- Section 4.2.4, ADI iteration (lines 847–853): `adiHalfStep`, `adiStep`, `adiIterMatrix`,
  `adiPrecondMatrix`, `adiRemainderMatrix`, `one_sub_adiIterMatrix`, `isMatrixSplitting_adi`,
  `forall_tendsto_adiStep_iterate_iff_spectralRadius_lt_one`, `posDef_adi_convergence`,
  `exists_adi_noncommuting_fin_two`.
- Section 4.2.4, `3`-, `5`-, and `7`-diagonal matrices (lines 858–884): `sec4Tridiag`,
  `sec4Tridiag_128_posDef`, `sec4Pentadiag`, `sec4Pentadiag_128_posDef`, `sec4Heptadiag`,
  `sec4Heptadiag_256_posDef`.
- Section 4.2.5, nonsymmetric `128 × 128` tridiagonal matrix and Jacobi preconditioning
  (lines 916–966): `sec4NonsymTridiag`, `sec4NonsymTridiag_jacobi_convergence`,
  `sec4NonsymTridiag_128_benchmark`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06061

noncomputable section

open Filter Topology
open scoped Matrix RealInnerProductSpace

/-! ### 1. Explicit Bridge for MGS Arnoldi Steps 1–4 -/

section MGSArnoldiSteps

/-- Explicit verification of the Modified Gram–Schmidt Arnoldi process at every non-breaking
step `i : Fin rk` (`1 ≤ rk`):
- Orthonormality of the Arnoldi basis `q_r = arnoldiVec E v r` (`r < rk`);
- **Step 1**: `w := arnoldiRes E v i = E *ᵥ q_i - ∑ j ≤ i, h_{j,i} q_j` with `⟪q_j, w⟫ = 0`;
- **Step 2**: the MGS coefficients match the classical projections `h_{j,i} = ⟪q_j, E q_i⟫`;
- **Step 3**: `h_{i+1,i} = ‖w‖` and `q_{i+1} = ‖w‖⁻¹ • w`;
- **Step 4**: `arnoldiH E v rk` stores `h_{j,i}` on `j ≤ i` and `h_{i+1,i}` on the subdiagonal,
  satisfying `Qᵀ * E * Q = H` and the step equation
  `E q_i = ∑ j ≤ i, h_{j,i} q_j + h_{i+1,i} q_{i+1}`. -/
theorem arnoldi_mgs_steps_eq {I : Type*} [Fintype I] [DecidableEq I]
    (E : Matrix I I ℝ) (v : EuclideanSpace ℝ I) {rk : ℕ} (hrk : 1 ≤ rk)
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace E.toEuclideanLin v rk) = rk) :
    let Q := Matrix.arnoldiQ E v rk
    let H := Matrix.arnoldiH E v rk
    Orthonormal ℝ (fun r : Fin rk ↦ Matrix.arnoldiVec E v r) ∧
      Qᵀ * E * Q = H ∧
      ∀ i : Fin rk,
        let w := Matrix.arnoldiRes E v i.1
        let q : Fin (i.1 + 1) → EuclideanSpace ℝ I := fun s ↦ Matrix.arnoldiVec E v s
        w = E.toEuclideanLin (Matrix.arnoldiVec E v i.1) -
            ∑ j : Fin (i.1 + 1), Matrix.arnoldiColCoeff E v i.1 j • q j ∧
          (∀ j : Fin (i.1 + 1), ⟪q j, w⟫ = 0) ∧
          (∀ j : Fin (i.1 + 1),
            Matrix.arnoldiColCoeff E v i.1 j =
              ⟪q j, E.toEuclideanLin (Matrix.arnoldiVec E v i.1)⟫) ∧
          Matrix.arnoldiSubdiag E v i.1 = ‖w‖ ∧
          Matrix.arnoldiVec E v (i.1 + 1) = (‖w‖ : ℝ)⁻¹ • w ∧
          (∀ j : Fin rk, (hj : j.1 ≤ i.1) →
            H j i = Matrix.arnoldiColCoeff E v i.1 ⟨j.1, Nat.lt_succ_of_le hj⟩) ∧
          (∀ hi1 : i.1 + 1 < rk,
            H ⟨i.1 + 1, hi1⟩ i = Matrix.arnoldiSubdiag E v i.1) ∧
          E.toEuclideanLin (Matrix.arnoldiVec E v i.1) =
            (∑ j : Fin (i.1 + 1), Matrix.arnoldiColCoeff E v i.1 j • q j) +
              Matrix.arnoldiSubdiag E v i.1 • Matrix.arnoldiVec E v (i.1 + 1) := by
  intro Q H
  have horth : Orthonormal ℝ (fun r : Fin rk ↦ Matrix.arnoldiVec E v r) :=
    Matrix.orthonormal_arnoldiVec hdim
  have hgal : Qᵀ * E * Q = H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_arnoldiQ_mul_mul hrk hdim
  refine ⟨horth, hgal, fun i ↦ ?_⟩
  intro w q
  have hqi : Orthonormal ℝ q :=
    horth.comp (Fin.castLE i.2) (Fin.castLE_injective i.2)
  have hw_sub : w = E.toEuclideanLin (Matrix.arnoldiVec E v i.1) -
      ∑ j : Fin (i.1 + 1), Matrix.arnoldiColCoeff E v i.1 j • q j := by
    rw [show w = Matrix.arnoldiRes E v i.1 from rfl, Matrix.arnoldiRes_def,
      InnerProductSpace.mgsFinalRes_eq_sub_sum]
    simp only [Matrix.arnoldiColCoeff_apply]
    rfl
  have hw_orth : ∀ j : Fin (i.1 + 1), ⟪q j, w⟫ = 0 := fun j ↦ by
    rw [show w = Matrix.arnoldiRes E v i.1 from rfl, Matrix.arnoldiRes_def]
    exact InnerProductSpace.inner_mgsFinalRes_eq_zero hqi _ j
  have hcoeff : ∀ j : Fin (i.1 + 1),
      Matrix.arnoldiColCoeff E v i.1 j = ⟪q j, E.toEuclideanLin (Matrix.arnoldiVec E v i.1)⟫ :=
    fun j ↦ by
      rw [Matrix.arnoldiColCoeff_apply]
      exact InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hqi.2 _ j
  have hsub : Matrix.arnoldiSubdiag E v i.1 = ‖w‖ := Matrix.arnoldiSubdiag_def E v i.1
  have hnext : Matrix.arnoldiVec E v (i.1 + 1) = (‖w‖ : ℝ)⁻¹ • w := by
    rw [Matrix.arnoldiVec_succ]
    simp [hsub, w]
  have hHup : ∀ j : Fin rk, (hj : j.1 ≤ i.1) →
      H j i = Matrix.arnoldiColCoeff E v i.1 ⟨j.1, Nat.lt_succ_of_le hj⟩ := fun j hj ↦
    Matrix.arnoldiH_apply_of_le E v hj
  have hHsub : ∀ hi1 : i.1 + 1 < rk,
      H ⟨i.1 + 1, hi1⟩ i = Matrix.arnoldiSubdiag E v i.1 := fun hi1 ↦ by
    change Matrix.arnoldiH E v rk ⟨i.1 + 1, hi1⟩ i = Matrix.arnoldiSubdiag E v i.1
    exact Matrix.arnoldiH_apply_subdiag E v (s := ⟨i.1 + 1, hi1⟩) (c := i) rfl
  refine ⟨hw_sub, hw_orth, hcoeff, hsub, hnext, hHup, hHsub, ?_⟩
  exact Matrix.toEuclideanLin_arnoldiVec_eq E v i.1

end MGSArnoldiSteps

/-! ### 2. ADI Two-Step Splitting and General Convergence Without Commutativity -/

section ADISplitting

section ADICommRing

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- First half-step `x^{k + 1/2} = (H + α • 1)⁻¹ *ᵥ ((α • 1 - S) *ᵥ x + b)` of the two-step
ADI iteration for `(H + S) *ᵥ x = b`. -/
def adiHalfStep (H S : Matrix I I R) (α : R) (b x : I → R) : I → R :=
  (H + α • (1 : Matrix I I R))⁻¹ *ᵥ ((α • (1 : Matrix I I R) - S) *ᵥ x + b)

/-- Definitional equation for `adiHalfStep`. -/
theorem adiHalfStep_def (H S : Matrix I I R) (α : R) (b x : I → R) :
    adiHalfStep H S α b x =
      (H + α • (1 : Matrix I I R))⁻¹ *ᵥ ((α • (1 : Matrix I I R) - S) *ᵥ x + b) := rfl

/-- Full two-step ADI update `x^{k + 1} = (S + α • 1)⁻¹ *ᵥ ((α • 1 - H) *ᵥ x^{k + 1/2} + b)`. -/
def adiStep (H S : Matrix I I R) (α : R) (b x : I → R) : I → R :=
  (S + α • (1 : Matrix I I R))⁻¹ *ᵥ
    ((α • (1 : Matrix I I R) - H) *ᵥ adiHalfStep H S α b x + b)

/-- Definitional equation for `adiStep`. -/
theorem adiStep_def (H S : Matrix I I R) (α : R) (b x : I → R) :
    adiStep H S α b x =
      (S + α • (1 : Matrix I I R))⁻¹ *ᵥ
        ((α • (1 : Matrix I I R) - H) *ᵥ adiHalfStep H S α b x + b) := rfl

/-- Two-step ADI iteration matrix `(S + α • 1)⁻¹ * (α • 1 - H) * (H + α • 1)⁻¹ * (α • 1 - S)`. -/
def adiIterMatrix (H S : Matrix I I R) (α : R) : Matrix I I R :=
  (S + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - H) *
    (H + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - S)

/-- Definitional equation for `adiIterMatrix`. -/
theorem adiIterMatrix_def (H S : Matrix I I R) (α : R) :
    adiIterMatrix H S α =
      (S + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - H) *
        (H + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - S) := rfl

private lemma commute_add_smul_sub (H : Matrix I I R) (α : R) :
    (H + α • (1 : Matrix I I R)) * (α • (1 : Matrix I I R) - H) =
      (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R)) := by
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma inv_mul_sub_comm (H : Matrix I I R) {α : R}
    (hH : IsUnit (H + α • (1 : Matrix I I R))) :
    (H + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - H) =
      (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ := by
  have hHdet : IsUnit (H + α • (1 : Matrix I I R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  calc
    (H + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - H)
        = (H + α • (1 : Matrix I I R))⁻¹ * (α • (1 : Matrix I I R) - H) *
            ((H + α • (1 : Matrix I I R)) * (H + α • (1 : Matrix I I R))⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hHdet, Matrix.mul_one]
    _ = (H + α • (1 : Matrix I I R))⁻¹ *
          ((α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))) *
          (H + α • (1 : Matrix I I R))⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (H + α • (1 : Matrix I I R))⁻¹ *
          ((H + α • (1 : Matrix I I R)) * (α • (1 : Matrix I I R) - H)) *
          (H + α • (1 : Matrix I I R))⁻¹ := by
          rw [← commute_add_smul_sub H α]
    _ = ((H + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))) *
          (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hHdet, Matrix.one_mul]

private lemma adi_prod_sub_prod (H S : Matrix I I R) (α : R) :
    (H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R)) -
        (α • (1 : Matrix I I R) - H) * (α • (1 : Matrix I I R) - S) =
      ((2 : R) * α) • (H + S) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Preconditioned residual identity for two-step ADI (without assuming `H * S = S * H`):
`1 - adiIterMatrix H S α = (2 * α) • ((S + α • 1)⁻¹ * (H + α • 1)⁻¹ * (H + S))`. -/
theorem one_sub_adiIterMatrix {H S : Matrix I I R} {α : R}
    (hH : IsUnit (H + α • (1 : Matrix I I R))) (hS : IsUnit (S + α • (1 : Matrix I I R))) :
    1 - adiIterMatrix H S α =
      ((2 : R) * α) •
        ((S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ * (H + S)) := by
  have hHdet : IsUnit (H + α • (1 : Matrix I I R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hSdet : IsUnit (S + α • (1 : Matrix I I R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS
  have h1 : (1 : Matrix I I R) =
      (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ *
        ((H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R))) := by
    calc
      (1 : Matrix I I R) = (S + α • (1 : Matrix I I R))⁻¹ * (S + α • (1 : Matrix I I R)) :=
        (Matrix.nonsing_inv_mul _ hSdet).symm
      _ = (S + α • (1 : Matrix I I R))⁻¹ *
            ((H + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))) *
            (S + α • (1 : Matrix I I R)) := by
          rw [Matrix.nonsing_inv_mul _ hHdet, Matrix.mul_one]
      _ = (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ *
            ((H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R))) := by
          simp only [Matrix.mul_assoc]
  have hT : adiIterMatrix H S α =
      (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ *
        ((α • (1 : Matrix I I R) - H) * (α • (1 : Matrix I I R) - S)) := by
    rw [adiIterMatrix_def, Matrix.mul_assoc (S + α • (1 : Matrix I I R))⁻¹ _,
      ← inv_mul_sub_comm H hH]
    simp only [Matrix.mul_assoc]
  calc
    1 - adiIterMatrix H S α
        = (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ *
            ((H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R))) -
          (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ *
            ((α • (1 : Matrix I I R) - H) * (α • (1 : Matrix I I R) - S)) := by
          nth_rw 1 [h1]
          rw [hT]
    _ = (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ *
          ((H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R)) -
            (α • (1 : Matrix I I R) - H) * (α • (1 : Matrix I I R) - S)) :=
          (Matrix.mul_sub _ _ _).symm
    _ = ((2 : R) * α) •
          ((S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹ * (H + S)) := by
          rw [adi_prod_sub_prod, Matrix.mul_smul]

/-- Affine representation of `adiStep`:
`adiStep H S α b x = adiIterMatrix H S α *ᵥ x + (2 * α) • ((S + α • 1)⁻¹ * (H + α • 1)⁻¹) *ᵥ b`. -/
theorem adiStep_eq_adiIterMatrix_mulVec_add {H S : Matrix I I R} {α : R}
    (hH : IsUnit (H + α • (1 : Matrix I I R))) (b x : I → R) :
    adiStep H S α b x =
      adiIterMatrix H S α *ᵥ x +
        (((2 : R) * α) •
          ((S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹)) *ᵥ b := by
  have hHdet : IsUnit (H + α • (1 : Matrix I I R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hBsum : (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ + 1 =
      ((2 : R) * α) • (H + α • (1 : Matrix I I R))⁻¹ := by
    calc
      (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ + 1
          = (α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ +
              (H + α • (1 : Matrix I I R)) * (H + α • (1 : Matrix I I R))⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hHdet]
      _ = ((α • (1 : Matrix I I R) - H) + (H + α • (1 : Matrix I I R))) *
            (H + α • (1 : Matrix I I R))⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = (((2 : R) * α) • (1 : Matrix I I R)) * (H + α • (1 : Matrix I I R))⁻¹ := by
            congr 1
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = ((2 : R) * α) • (H + α • (1 : Matrix I I R))⁻¹ := by
            rw [Matrix.smul_mul, Matrix.one_mul]
  rw [adiStep_def, adiHalfStep_def]
  simp only [Matrix.mulVec_add, add_assoc]
  have hadd_b :
      (S + α • (1 : Matrix I I R))⁻¹ *ᵥ
          ((α • (1 : Matrix I I R) - H) *ᵥ ((H + α • (1 : Matrix I I R))⁻¹ *ᵥ b)) +
        (S + α • (1 : Matrix I I R))⁻¹ *ᵥ b =
      (((2 : R) * α) •
          ((S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹)) *ᵥ b := by
    calc
      (S + α • (1 : Matrix I I R))⁻¹ *ᵥ
          ((α • (1 : Matrix I I R) - H) *ᵥ ((H + α • (1 : Matrix I I R))⁻¹ *ᵥ b)) +
        (S + α • (1 : Matrix I I R))⁻¹ *ᵥ b
          = (S + α • (1 : Matrix I I R))⁻¹ *ᵥ
              (((α • (1 : Matrix I I R) - H) * (H + α • (1 : Matrix I I R))⁻¹ + 1) *ᵥ b) := by
            rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add]
            simp only [Matrix.mulVec_mulVec]
      _ = (S + α • (1 : Matrix I I R))⁻¹ *ᵥ
            ((((2 : R) * α) • (H + α • (1 : Matrix I I R))⁻¹) *ᵥ b) := by
            rw [hBsum]
      _ = (((2 : R) * α) •
            ((S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹)) *ᵥ b := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_smul]
  rw [hadd_b, adiIterMatrix_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Fixed points of `adiStep H S α b` coincide with solutions of `(H + S) *ᵥ x = b` whenever
`H + α • 1`, `S + α • 1`, and `2 * α` are units. -/
theorem adiStep_fixed_iff {H S : Matrix I I R} {α : R}
    (hH : IsUnit (H + α • (1 : Matrix I I R))) (hS : IsUnit (S + α • (1 : Matrix I I R)))
    (h2α : IsUnit ((2 : R) * α)) (b x : I → R) :
    adiStep H S α b x = x ↔ (H + S) *ᵥ x = b := by
  have hHdet : IsUnit (H + α • (1 : Matrix I I R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hSdet : IsUnit (S + α • (1 : Matrix I I R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS
  let M_inv : Matrix I I R := (S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹
  let M : Matrix I I R := (H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R))
  have hM_mul : M * M_inv = 1 := by
    dsimp only [M, M_inv]
    calc
      (H + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R)) *
          ((S + α • (1 : Matrix I I R))⁻¹ * (H + α • (1 : Matrix I I R))⁻¹)
          = (H + α • (1 : Matrix I I R)) *
              ((S + α • (1 : Matrix I I R)) * (S + α • (1 : Matrix I I R))⁻¹) *
              (H + α • (1 : Matrix I I R))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hHdet]
  rw [adiStep_eq_adiIterMatrix_mulVec_add hH b x]
  have hsub_iff :
      adiIterMatrix H S α *ᵥ x + (((2 : R) * α) • M_inv) *ᵥ b = x ↔
        (1 - adiIterMatrix H S α) *ᵥ x = (((2 : R) * α) • M_inv) *ᵥ b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    constructor <;> intro h
    · calc
        x - adiIterMatrix H S α *ᵥ x
            = (adiIterMatrix H S α *ᵥ x + (((2 : R) * α) • M_inv) *ᵥ b) -
                adiIterMatrix H S α *ᵥ x := by rw [h]
        _ = (((2 : R) * α) • M_inv) *ᵥ b := add_sub_cancel_left _ _
    · rw [← h]
      exact add_sub_cancel _ _
  rw [hsub_iff, one_sub_adiIterMatrix hH hS, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have hinv : M_inv *ᵥ ((H + S) *ᵥ x) = M_inv *ᵥ b := by
      obtain ⟨u, hu⟩ := h2α
      have h' := congr_arg ((↑u⁻¹ : R) • ·) h
      dsimp only [M_inv] at h' ⊢
      rw [← hu, smul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one] at h'
      simp only [one_smul] at h'
      exact h'
    have hm := congr_arg (M *ᵥ ·) hinv
    rw [Matrix.mulVec_mulVec ((H + S) *ᵥ x) M M_inv, Matrix.mulVec_mulVec b M M_inv,
      hM_mul, Matrix.one_mulVec, Matrix.one_mulVec] at hm
    exact hm
  · intro hx
    rw [hx]

end ADICommRing

section ADIField

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- Stationary ADI preconditioner `(2 * α)⁻¹ • ((H + α • 1) * (S + α • 1))` splitting `H + S`. -/
def adiPrecondMatrix (H S : Matrix I I K) (α : K) : Matrix I I K :=
  ((2 : K) * α)⁻¹ • ((H + α • (1 : Matrix I I K)) * (S + α • (1 : Matrix I I K)))

/-- Definitional equation for `adiPrecondMatrix`. -/
theorem adiPrecondMatrix_def (H S : Matrix I I K) (α : K) :
    adiPrecondMatrix H S α =
      ((2 : K) * α)⁻¹ • ((H + α • (1 : Matrix I I K)) * (S + α • (1 : Matrix I I K))) := rfl

/-- Stationary ADI remainder `(2 * α)⁻¹ • ((α • 1 - H) * (α • 1 - S))` satisfying
`adiPrecondMatrix H S α - adiRemainderMatrix H S α = H + S`. -/
def adiRemainderMatrix (H S : Matrix I I K) (α : K) : Matrix I I K :=
  ((2 : K) * α)⁻¹ • ((α • (1 : Matrix I I K) - H) * (α • (1 : Matrix I I K) - S))

/-- Definitional equation for `adiRemainderMatrix`. -/
theorem adiRemainderMatrix_def (H S : Matrix I I K) (α : K) :
    adiRemainderMatrix H S α =
      ((2 : K) * α)⁻¹ • ((α • (1 : Matrix I I K) - H) * (α • (1 : Matrix I I K) - S)) := rfl

/-- Exact inverse of `adiPrecondMatrix H S α` when `H + α • 1`, `S + α • 1`, and `2 * α` are
invertible: `(adiPrecondMatrix H S α)⁻¹ = (2 * α) • ((S + α • 1)⁻¹ * (H + α • 1)⁻¹)`. -/
theorem adiPrecondMatrix_inv {H S : Matrix I I K} {α : K}
    (hH : IsUnit (H + α • (1 : Matrix I I K))) (hS : IsUnit (S + α • (1 : Matrix I I K)))
    (h2α : (2 : K) * α ≠ 0) :
    (adiPrecondMatrix H S α)⁻¹ =
      ((2 : K) * α) • ((S + α • (1 : Matrix I I K))⁻¹ * (H + α • (1 : Matrix I I K))⁻¹) := by
  have hHdet : IsUnit (H + α • (1 : Matrix I I K)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hSdet : IsUnit (S + α • (1 : Matrix I I K)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS
  refine Matrix.inv_eq_right_inv ?_
  rw [adiPrecondMatrix_def, smul_mul_smul_comm, inv_mul_cancel₀ h2α, one_smul]
  calc
    (H + α • (1 : Matrix I I K)) * (S + α • (1 : Matrix I I K)) *
        ((S + α • (1 : Matrix I I K))⁻¹ * (H + α • (1 : Matrix I I K))⁻¹)
        = (H + α • (1 : Matrix I I K)) *
            ((S + α • (1 : Matrix I I K)) * (S + α • (1 : Matrix I I K))⁻¹) *
            (H + α • (1 : Matrix I I K))⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hHdet]

/-- Matrix-splitting realization of two-step ADI (without assuming `H * S = S * H`):
`(H + S).IsMatrixSplitting (adiPrecondMatrix H S α) (adiRemainderMatrix H S α)`. -/
theorem isMatrixSplitting_adi {H S : Matrix I I K} {α : K}
    (hH : IsUnit (H + α • (1 : Matrix I I K))) (hS : IsUnit (S + α • (1 : Matrix I I K)))
    (h2α : (2 : K) * α ≠ 0) :
    (H + S).IsMatrixSplitting (adiPrecondMatrix H S α) (adiRemainderMatrix H S α) := by
  refine Matrix.isMatrixSplitting_iff.mpr ⟨?_, ?_⟩
  · have hHdet : IsUnit (H + α • (1 : Matrix I I K)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hH
    have hSdet : IsUnit (S + α • (1 : Matrix I I K)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hS
    have hinv : adiPrecondMatrix H S α *
        (((2 : K) * α) • ((S + α • (1 : Matrix I I K))⁻¹ * (H + α • (1 : Matrix I I K))⁻¹)) =
        1 := by
      rw [adiPrecondMatrix_def, smul_mul_smul_comm, inv_mul_cancel₀ h2α, one_smul]
      calc
        (H + α • (1 : Matrix I I K)) * (S + α • (1 : Matrix I I K)) *
            ((S + α • (1 : Matrix I I K))⁻¹ * (H + α • (1 : Matrix I I K))⁻¹)
            = (H + α • (1 : Matrix I I K)) *
                ((S + α • (1 : Matrix I I K)) * (S + α • (1 : Matrix I I K))⁻¹) *
                (H + α • (1 : Matrix I I K))⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hHdet]
    exact isUnit_iff_exists_inv.mpr ⟨_, hinv⟩
  · rw [adiPrecondMatrix_def, adiRemainderMatrix_def, ← smul_sub, adi_prod_sub_prod, smul_smul,
      inv_mul_cancel₀ h2α, one_smul]

/-- The stationary splitting iteration matrix of `(adiPrecondMatrix H S α, adiRemainderMatrix H S
α)` coincides with `adiIterMatrix H S α`. -/
theorem splittingIterMatrix_adi {H S : Matrix I I K} {α : K}
    (hH : IsUnit (H + α • (1 : Matrix I I K))) (hS : IsUnit (S + α • (1 : Matrix I I K)))
    (h2α : (2 : K) * α ≠ 0) :
    Matrix.splittingIterMatrix (adiPrecondMatrix H S α) (adiRemainderMatrix H S α) =
      adiIterMatrix H S α := by
  rw [Matrix.splittingIterMatrix_def, adiPrecondMatrix_inv hH hS h2α, adiRemainderMatrix_def,
    smul_mul_smul_comm, mul_inv_cancel₀ h2α, one_smul, adiIterMatrix_def,
    Matrix.mul_assoc (S + α • (1 : Matrix I I K))⁻¹ _,
    ← Matrix.mul_assoc (H + α • (1 : Matrix I I K))⁻¹ _, inv_mul_sub_comm H hH]
  simp only [Matrix.mul_assoc]

/-- The stationary splitting step of `(adiPrecondMatrix H S α, adiRemainderMatrix H S α)`
coincides with `adiStep H S α`. -/
theorem splittingStep_adi {H S : Matrix I I K} {α : K}
    (hH : IsUnit (H + α • (1 : Matrix I I K))) (hS : IsUnit (S + α • (1 : Matrix I I K)))
    (h2α : (2 : K) * α ≠ 0) (b x : I → K) :
    Matrix.splittingStep (adiPrecondMatrix H S α) (adiRemainderMatrix H S α) b x =
      adiStep H S α b x := by
  rw [Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, splittingIterMatrix_adi hH hS h2α,
    adiPrecondMatrix_inv hH hS h2α, adiStep_eq_adiIterMatrix_mulVec_add hH b x]

end ADIField

section ADIRealConvergence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Spectral-radius equivalence for two-step ADI over `ℝ`** (without `H * S = S * H`):
when `H + α • 1`, `S + α • 1`, and `H + S` are invertible and `α ≠ 0`, `adiStep H S α b`
converges globally to `(H + S)⁻¹ *ᵥ b` iff
`spectralRadius ℂ ((adiIterMatrix H S α).map Complex.ofReal) < 1`. -/
theorem forall_tendsto_adiStep_iterate_iff_spectralRadius_lt_one {H S : Matrix I I ℝ} {α : ℝ}
    (hH : IsUnit (H + α • (1 : Matrix I I ℝ))) (hS : IsUnit (S + α • (1 : Matrix I I ℝ)))
    (hα : α ≠ 0) (hHS : IsUnit (H + S)) :
    (∀ b x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (adiStep H S α b)^[k] x₀) atTop (nhds ((H + S)⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ ((adiIterMatrix H S α).map Complex.ofReal) < 1 := by
  have h2α : (2 : ℝ) * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have hsplit := isMatrixSplitting_adi hH hS h2α
  have hstep : ∀ b : I → ℝ,
      adiStep H S α b =
        Matrix.splittingStep (adiPrecondMatrix H S α) (adiRemainderMatrix H S α) b :=
    fun b ↦ funext fun x ↦ (splittingStep_adi hH hS h2α b x).symm
  simp_rw [hstep,
    Matrix.forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hHS,
    splittingIterMatrix_adi hH hS h2α]

section KelloggL2
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_cayley_lt_one {M : Matrix I I ℝ} (hM : M.PosDef)
    {α : ℝ} (hα : 0 < α) :
    ‖(α • (1 : Matrix I I ℝ) - M) * (M + α • (1 : Matrix I I ℝ))⁻¹‖ < 1 := by
  let U := hM.isHermitian.eigenvectorUnitary
  let ev := hM.isHermitian.eigenvalues
  have hU1 : (U : Matrix I I ℝ) * star (U : Matrix I I ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.prop
  have h1U : star (U : Matrix I I ℝ) * (U : Matrix I I ℝ) = 1 :=
    Unitary.star_mul_self_of_mem U.prop
  have hM_spec : M = (U : Matrix I I ℝ) * Matrix.diagonal ev * star (U : Matrix I I ℝ) := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply] using hM.isHermitian.spectral_theorem
  have hdiag_α : Matrix.diagonal (fun _ : I ↦ α) = α • (1 : Matrix I I ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hα_spec : α • (1 : Matrix I I ℝ) =
      (U : Matrix I I ℝ) * Matrix.diagonal (fun _ ↦ α) * star (U : Matrix I I ℝ) := by
    rw [hdiag_α, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
  have hsub_eq : α • (1 : Matrix I I ℝ) - M =
      (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ α - ev i) * star (U : Matrix I I ℝ) := by
    rw [hα_spec, hM_spec, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hadd_eq : M + α • (1 : Matrix I I ℝ) =
      (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ ev i + α) * star (U : Matrix I I ℝ) := by
    rw [hM_spec, hα_spec, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  have hinv_eq : (M + α • (1 : Matrix I I ℝ))⁻¹ =
      (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ (ev i + α)⁻¹) * star (U : Matrix I I ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hadd_eq]
    have hd : Matrix.diagonal (fun i ↦ ev i + α) * Matrix.diagonal (fun i ↦ (ev i + α)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < ev i + α := add_pos (hM.eigenvalues_pos i) hα
        simp [mul_inv_cancel₀ hpos.ne']
      · simp [hij]
    calc
      (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ ev i + α) * star (U : Matrix I I ℝ) *
          ((U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ (ev i + α)⁻¹) * star (U : Matrix I I ℝ))
          = (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ ev i + α) *
              (star (U : Matrix I I ℝ) * (U : Matrix I I ℝ)) *
              Matrix.diagonal (fun i ↦ (ev i + α)⁻¹) * star (U : Matrix I I ℝ) := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix I I ℝ) *
            (Matrix.diagonal (fun i ↦ ev i + α) * Matrix.diagonal (fun i ↦ (ev i + α)⁻¹)) *
            star (U : Matrix I I ℝ) := by
          rw [h1U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd, Matrix.mul_one, hU1]
  have hprod : (α • (1 : Matrix I I ℝ) - M) * (M + α • (1 : Matrix I I ℝ))⁻¹ =
      (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ (α - ev i) / (ev i + α)) *
        star (U : Matrix I I ℝ) := by
    rw [hsub_eq, hinv_eq]
    calc
      (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ α - ev i) * star (U : Matrix I I ℝ) *
          ((U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ (ev i + α)⁻¹) * star (U : Matrix I I ℝ))
          = (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ α - ev i) *
              (star (U : Matrix I I ℝ) * (U : Matrix I I ℝ)) *
              Matrix.diagonal (fun i ↦ (ev i + α)⁻¹) * star (U : Matrix I I ℝ) := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix I I ℝ) *
            (Matrix.diagonal (fun i ↦ α - ev i) * Matrix.diagonal (fun i ↦ (ev i + α)⁻¹)) *
            star (U : Matrix I I ℝ) := by
          rw [h1U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix I I ℝ) * Matrix.diagonal (fun i ↦ (α - ev i) / (ev i + α)) *
            star (U : Matrix I I ℝ) := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [div_eq_mul_inv]
  rw [hprod, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal, Pi.norm_def, NNReal.coe_lt_one, Finset.sup_lt_iff zero_lt_one]
  intro i _
  rw [← NNReal.coe_lt_one, coe_nnNorm]
  have hev : 0 < ev i := hM.eigenvalues_pos i
  have hden : 0 < ev i + α := add_pos hev hα
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  exact ⟨by linarith, by linarith⟩

end KelloggL2

/-- **Kellogg–Wachspress ADI convergence theorem without commutativity**: for any positive-definite
real matrices `H, S : Matrix I I ℝ` (not assumed to commute) and any `α > 0`, `H + α • 1`,
`S + α • 1`, and `H + S` are invertible, `spectralRadius ℂ ((adiIterMatrix H S α).map
Complex.ofReal) < 1`, and the two-step ADI iteration `adiStep H S α b` converges globally to
`(H + S)⁻¹ *ᵥ b`. -/
theorem posDef_adi_convergence {H S : Matrix I I ℝ} (hH : H.PosDef) (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) :
    IsUnit (H + α • (1 : Matrix I I ℝ)) ∧
      IsUnit (S + α • (1 : Matrix I I ℝ)) ∧
      IsUnit (H + S) ∧
      spectralRadius ℂ ((adiIterMatrix H S α).map Complex.ofReal) < 1 ∧
      ∀ b x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (adiStep H S α b)^[k] x₀) atTop (nhds ((H + S)⁻¹ *ᵥ b)) := by
  have hH_u : IsUnit (H + α • (1 : Matrix I I ℝ)) :=
    (hH.add (Matrix.PosDef.one.smul hα)).isUnit
  have hS_u : IsUnit (S + α • (1 : Matrix I I ℝ)) :=
    (hS.add (Matrix.PosDef.one.smul hα)).isUnit
  have hHS_u : IsUnit (H + S) := (hH.add hS).isUnit
  have hconv : ∀ b x₀ : I → ℝ,
      Tendsto (fun k : ℕ ↦ (adiStep H S α b)^[k] x₀) atTop (nhds ((H + S)⁻¹ *ᵥ b)) := by
    rcases isEmpty_or_nonempty I with hEmpty | hNonempty
    · intro b x₀
      have hconst : (fun k : ℕ ↦ (adiStep H S α b)^[k] x₀) = fun _ ↦ (H + S)⁻¹ *ᵥ b :=
        funext fun _ ↦ Subsingleton.elim _ _
      rw [hconst]
      exact tendsto_const_nhds
    · open scoped Matrix.Norms.L2Operator in
      intro b x₀
      have h2α : (2 : ℝ) * α ≠ 0 := mul_ne_zero two_ne_zero hα.ne'
      have hsplit := isMatrixSplitting_adi hH_u hS_u h2α
      have hSdet : IsUnit (S + α • (1 : Matrix I I ℝ)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hS_u
      let T := adiIterMatrix H S α
      let C_H := (α • (1 : Matrix I I ℝ) - H) * (H + α • (1 : Matrix I I ℝ))⁻¹
      let C_S := (α • (1 : Matrix I I ℝ) - S) * (S + α • (1 : Matrix I I ℝ))⁻¹
      let T' := C_H * C_S
      have hT'_lt : ‖T'‖ < 1 := by
        have hCH := l2_opNorm_cayley_lt_one hH hα
        have hCS := l2_opNorm_cayley_lt_one hS hα
        calc
          ‖T'‖ ≤ ‖C_H‖ * ‖C_S‖ := norm_mul_le C_H C_S
          _ ≤ 1 * ‖C_S‖ := mul_le_mul_of_nonneg_right hCH.le (norm_nonneg _)
          _ = ‖C_S‖ := one_mul _
          _ < 1 := hCS
      have hT_conj : T = (S + α • (1 : Matrix I I ℝ))⁻¹ * T' * (S + α • (1 : Matrix I I ℝ)) := by
        dsimp only [T, T', C_H, C_S]
        rw [adiIterMatrix_def]
        calc
          (S + α • (1 : Matrix I I ℝ))⁻¹ * (α • (1 : Matrix I I ℝ) - H) *
              (H + α • (1 : Matrix I I ℝ))⁻¹ * (α • (1 : Matrix I I ℝ) - S)
              = (S + α • (1 : Matrix I I ℝ))⁻¹ *
                  ((α • (1 : Matrix I I ℝ) - H) * (H + α • (1 : Matrix I I ℝ))⁻¹) *
                  ((α • (1 : Matrix I I ℝ) - S) *
                    ((S + α • (1 : Matrix I I ℝ))⁻¹ * (S + α • (1 : Matrix I I ℝ)))) := by
                rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (S + α • (1 : Matrix I I ℝ))⁻¹ *
                (((α • (1 : Matrix I I ℝ) - H) * (H + α • (1 : Matrix I I ℝ))⁻¹) *
                  ((α • (1 : Matrix I I ℝ) - S) * (S + α • (1 : Matrix I I ℝ))⁻¹)) *
                (S + α • (1 : Matrix I I ℝ)) := by
                simp only [Matrix.mul_assoc]
      have hT_pow : ∀ k : ℕ,
          T ^ k = (S + α • (1 : Matrix I I ℝ))⁻¹ * T' ^ k * (S + α • (1 : Matrix I I ℝ)) :=
        fun k ↦ by
          induction k with
          | zero => simp [Matrix.nonsing_inv_mul _ hSdet]
          | succ k ih =>
            rw [pow_succ, ih, hT_conj, pow_succ]
            calc
              (S + α • (1 : Matrix I I ℝ))⁻¹ * T' ^ k * (S + α • (1 : Matrix I I ℝ)) *
                  ((S + α • (1 : Matrix I I ℝ))⁻¹ * T' * (S + α • (1 : Matrix I I ℝ)))
                  = (S + α • (1 : Matrix I I ℝ))⁻¹ * T' ^ k *
                      ((S + α • (1 : Matrix I I ℝ)) * (S + α • (1 : Matrix I I ℝ))⁻¹) *
                      T' * (S + α • (1 : Matrix I I ℝ)) := by simp only [Matrix.mul_assoc]
              _ = (S + α • (1 : Matrix I I ℝ))⁻¹ * (T' ^ k * T') *
                    (S + α • (1 : Matrix I I ℝ)) := by
                    rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
      let w : EuclideanSpace ℝ I := WithLp.toLp 2 (x₀ - (H + S)⁻¹ *ᵥ b)
      let C0 : ℝ := ‖(S + α • (1 : Matrix I I ℝ))⁻¹‖ * ‖S + α • (1 : Matrix I I ℝ)‖ * ‖w‖
      have hnorm_le : ∀ k : ℕ, ‖(T ^ k).toEuclideanLin w‖ ≤ C0 * ‖T'‖ ^ k := fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [pow_zero, pow_zero, mul_one]
          have h1w : (1 : Matrix I I ℝ).toEuclideanLin w = w :=
            WithLp.ofLp_injective 2 (Matrix.one_mulVec w.ofLp)
          rw [h1w]
          have h1 : (1 : Matrix I I ℝ) =
              (S + α • (1 : Matrix I I ℝ))⁻¹ * (S + α • (1 : Matrix I I ℝ)) :=
            (Matrix.nonsing_inv_mul _ hSdet).symm
          have hle1 : ‖(1 : Matrix I I ℝ)‖ ≤
              ‖(S + α • (1 : Matrix I I ℝ))⁻¹‖ * ‖S + α • (1 : Matrix I I ℝ)‖ := by
            nth_rw 1 [h1]
            exact norm_mul_le _ _
          have hnorm_one : (1 : ℝ) ≤ ‖(1 : Matrix I I ℝ)‖ := by
            simp
          have hle_w : ‖w‖ ≤ ‖(S + α • (1 : Matrix I I ℝ))⁻¹‖ *
              ‖S + α • (1 : Matrix I I ℝ)‖ * ‖w‖ := by
            calc
              ‖w‖ = 1 * ‖w‖ := (one_mul _).symm
              _ ≤ ‖(1 : Matrix I I ℝ)‖ * ‖w‖ :=
                  mul_le_mul_of_nonneg_right hnorm_one (norm_nonneg _)
              _ ≤ (‖(S + α • (1 : Matrix I I ℝ))⁻¹‖ * ‖S + α • (1 : Matrix I I ℝ)‖) * ‖w‖ :=
                  mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
          exact hle_w
        · calc
            ‖(T ^ k).toEuclideanLin w‖ ≤ ‖T ^ k‖ * ‖w‖ := (T ^ k).l2_opNorm_mulVec w
            _ ≤ (‖(S + α • (1 : Matrix I I ℝ))⁻¹‖ * ‖T' ^ k‖ * ‖S + α • (1 : Matrix I I ℝ)‖) *
                  ‖w‖ := by
                  rw [hT_pow k]
                  gcongr
                  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                    (norm_nonneg _))
            _ ≤ (‖(S + α • (1 : Matrix I I ℝ))⁻¹‖ * ‖T'‖ ^ k * ‖S + α • (1 : Matrix I I ℝ)‖) *
                  ‖w‖ := by
                  gcongr
                  exact norm_pow_le' T' (Nat.pos_of_ne_zero hk0)
            _ = C0 * ‖T'‖ ^ k := by dsimp only [C0]; ring
      have hlim_norm : Tendsto (fun k : ℕ ↦ ‖(T ^ k).toEuclideanLin w‖) atTop (nhds 0) := by
        have hrhs : Tendsto (fun k : ℕ ↦ C0 * ‖T'‖ ^ k) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hT'_lt).const_mul C0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
          (fun _ ↦ norm_nonneg _) hnorm_le
      have hlim_eucl : Tendsto (fun k : ℕ ↦ (T ^ k).toEuclideanLin w) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm
      have hlim_pi : Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ (x₀ - (H + S)⁻¹ *ᵥ b)) atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro i
        simp only [Pi.zero_apply]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hle_i : ∀ k : ℕ, ‖((T ^ k) *ᵥ (x₀ - (H + S)⁻¹ *ᵥ b)) i‖ ≤
            ‖(T ^ k).toEuclideanLin w‖ := fun k ↦ by
          change ‖((T ^ k).toEuclideanLin w).ofLp i‖ ≤ ‖(T ^ k).toEuclideanLin w‖
          exact PiLp.norm_apply_le _ i
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_norm
          (fun _ ↦ norm_nonneg _) hle_i
      rw [← tendsto_sub_nhds_zero_iff]
      have herr : ∀ k : ℕ,
          (adiStep H S α b)^[k] x₀ - (H + S)⁻¹ *ᵥ b = (T ^ k) *ᵥ (x₀ - (H + S)⁻¹ *ᵥ b) := fun k ↦ by
        have hs := Matrix.splittingStep_iterate_sub_inv_mulVec hsplit hHS_u b x₀ k
        have hstep_fun : Matrix.splittingStep (adiPrecondMatrix H S α)
            (adiRemainderMatrix H S α) b = adiStep H S α b :=
          funext fun x ↦ splittingStep_adi hH_u hS_u h2α b x
        rw [hstep_fun, splittingIterMatrix_adi hH_u hS_u h2α] at hs
        exact hs
      simpa only [herr] using hlim_pi
  have hrho : spectralRadius ℂ ((adiIterMatrix H S α).map Complex.ofReal) < 1 :=
    (forall_tendsto_adiStep_iterate_iff_spectralRadius_lt_one hH_u hS_u hα.ne' hHS_u).mp hconv
  exact ⟨hH_u, hS_u, hHS_u, hrho, hconv⟩

open scoped Matrix.Norms.Operator in
/-- **Non-commuting `Fin 2` ADI witness at `α = 3 / 2`**: for
`H = diagonal ![1, 2]` and `S = ![![2, 1], ![1, 2]]`, `H.PosDef`, `S.PosDef`,
`H * S ≠ S * H`, `‖adiIterMatrix H S (3 / 2)‖ ≤ 3 / 25 < 1`,
`spectralRadius ℂ ((adiIterMatrix H S (3 / 2)).map Complex.ofReal) < 1`, and `adiStep` converges
globally to `(H + S)⁻¹ *ᵥ b`. -/
theorem exists_adi_noncommuting_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let α : ℝ := 3 / 2
    H.PosDef ∧ S.PosDef ∧ (H + S).PosDef ∧ H * S ≠ S * H ∧
      ‖adiIterMatrix H S α‖ ≤ (3 / 25 : ℝ) ∧ ‖adiIterMatrix H S α‖ < 1 ∧
      spectralRadius ℂ ((adiIterMatrix H S α).map Complex.ofReal) < 1 ∧
      ∀ b x₀ : Fin 2 → ℝ,
        Tendsto (fun k : ℕ ↦ (adiStep H S α b)^[k] x₀) atTop (nhds ((H + S)⁻¹ *ᵥ b)) := by
  intro H S α
  have hH_pd : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_sym : S.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS_dom : S.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [S, Matrix.offDiagRowSum_def, Fin.sum_univ_two]
  have hS_pd : S.PosDef := hS_sym.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by fin_cases i <;> norm_num [S]) hS_dom
  have hHS_pd : (H + S).PosDef := hH_pd.add hS_pd
  have hnoncomm : H * S ≠ S * H := by
    intro h
    have h01 := congrFun₂ h 0 1
    simp [H, S, Matrix.mul_apply, Fin.sum_univ_two] at h01
  obtain ⟨-, -, -, hrho, hconv⟩ := posDef_adi_convergence hH_pd hS_pd (by norm_num : (0 : ℝ) < α)
  have hnorm : ‖adiIterMatrix H S α‖ ≤ (3 / 25 : ℝ) := by
    let HSinv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(14 / 45 : ℝ), -(4 / 45 : ℝ)], ![-(4 / 45 : ℝ), (14 / 45 : ℝ)]]
    have hSinv : (S + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = HSinv := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, α, HSinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hHinv : (H + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal ![(2 / 5 : ℝ), 2 / 7] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, α, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hT : adiIterMatrix H S α =
        Matrix.of ![![-(23 / 525 : ℝ), -(12 / 175 : ℝ)], ![(4 / 75 : ℝ), (1 / 25 : ℝ)]] := by
      have hmid : (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H) *
          Matrix.diagonal ![(2 / 5 : ℝ), 2 / 7] =
          Matrix.diagonal ![(1 / 5 : ℝ), -(1 / 7)] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [H, α, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      rw [adiIterMatrix_def, hSinv, hHinv,
        Matrix.mul_assoc HSinv (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H) _, hmid]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, α, HSinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
          norm_num
    rw [hT, Matrix.linfty_opNorm_def,
      show (3 / 25 : ℝ) = ((3 / 25 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnNorm, Real.norm_eq_abs]
    fin_cases i
    · simp only [Fin.sum_univ_two, Matrix.of_apply]
      change |-(23 / 525 : ℝ)| + |-(12 / 175 : ℝ)| ≤ 3 / 25
      norm_num
    · simp only [Fin.sum_univ_two, Matrix.of_apply]
      change |(4 / 75 : ℝ)| + |(1 / 25 : ℝ)| ≤ 3 / 25
      norm_num
  exact ⟨hH_pd, hS_pd, hHS_pd, hnoncomm, hnorm, lt_of_le_of_lt hnorm (by norm_num), hrho, hconv⟩

end ADIRealConvergence

end ADISplitting

/-! ### 3. Section 4.2.4 Banded Toeplitz Benchmarks and Section 4.2.5 Nonsymmetric Matrix -/

section ToeplitzBenchmarks

private lemma offDiagRowSum_bandedToeplitz_le (n k : ℕ) (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ)
    (i : Fin n) :
    (Matrix.bandedToeplitz n k σ δ τ).offDiagRowSum i ≤
      (∑ r : Fin k, ‖τ r‖) + (∑ r : Fin k, ‖σ r‖) := by
  rw [Matrix.offDiagRowSum_def]
  have hpt : ∀ j ∈ Finset.univ.erase i,
      ‖Matrix.bandedToeplitz n k σ δ τ i j‖ ≤
        (∑ r : Fin k, if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
          (∑ r : Fin k, if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) := fun j hj ↦ by
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
    · rw [Matrix.bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
      let r₀ : Fin k := ⟨j.1 - i.1 - 1, by omega⟩
      have hsum1 : ∑ r : Fin k, (if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) = ‖τ r₀‖ := by
        rw [Finset.sum_eq_single r₀]
        · have heq : j.1 = i.1 + (r₀.1 + 1) := by dsimp [r₀]; omega
          simp [heq]
        · intro r _ hr
          have hne' : j.1 ≠ i.1 + (r.1 + 1) := fun heq ↦ hr (Fin.ext (by dsimp [r₀]; omega))
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsum2 : 0 ≤ ∑ r : Fin k, (if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      linarith
    · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ k
      · rw [Matrix.bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
        let r₀ : Fin k := ⟨i.1 - j.1 - 1, by omega⟩
        have hsum2 : ∑ r : Fin k, (if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) = ‖σ r₀‖ := by
          rw [Finset.sum_eq_single r₀]
          · have heq : i.1 = j.1 + (r₀.1 + 1) := by dsimp [r₀]; omega
            simp [heq]
          · intro r _ hr
            have hne' : i.1 ≠ j.1 + (r.1 + 1) := fun heq ↦ hr (Fin.ext (by dsimp [r₀]; omega))
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsum1 : 0 ≤ ∑ r : Fin k, (if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        linarith
      · have hdist : i.1 + k < j.1 ∨ j.1 + k < i.1 := by
          have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
          omega
        rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ hdist, norm_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  calc
    ∑ j ∈ Finset.univ.erase i, ‖Matrix.bandedToeplitz n k σ δ τ i j‖
        ≤ ∑ j ∈ Finset.univ.erase i,
            ((∑ r : Fin k, if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
              (∑ r : Fin k, if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0)) :=
          Finset.sum_le_sum hpt
    _ ≤ ∑ j : Fin n,
          ((∑ r : Fin k, if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
            (∑ r : Fin k, if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    _ = (∑ r : Fin k, ∑ j : Fin n, if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
          (∑ r : Fin k, ∑ j : Fin n, if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> exact Finset.sum_comm
    _ ≤ (∑ r : Fin k, ‖τ r‖) + (∑ r : Fin k, ‖σ r‖) := by
          refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) (Finset.sum_le_sum fun r _ ↦ ?_)
          · by_cases hlt : i.1 + (r.1 + 1) < n
            · rw [Finset.sum_eq_single ⟨i.1 + (r.1 + 1), hlt⟩]
              · simp
              · intro j _ hj; simp [Fin.val_ne_of_ne hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ ↦ ?_) (norm_nonneg _)
              have hne : j.1 ≠ i.1 + (r.1 + 1) := by omega
              simp [hne]
          · by_cases hlt : r.1 + 1 ≤ i.1
            · rw [Finset.sum_eq_single ⟨i.1 - (r.1 + 1), by omega⟩]
              · have heq : i.1 = (⟨i.1 - (r.1 + 1), by omega⟩ : Fin n).1 + (r.1 + 1) := by
                  dsimp; omega
                exact (ite_eq_left heq).le
              · intro j _ hj
                have hne : i.1 ≠ j.1 + (r.1 + 1) := fun heq ↦ hj (Fin.ext (by dsimp; omega))
                exact ite_eq_right hne
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ ↦ ?_) (norm_nonneg _)
              have hne : i.1 ≠ j.1 + (r.1 + 1) := by omega
              exact ite_eq_right hne

private lemma offDiagRowSum_bandedToeplitz_interior {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) {i : Fin n} (hlo : k ≤ i.1) (hhi : i.1 + k < n) :
    (Matrix.bandedToeplitz n k σ δ τ).offDiagRowSum i =
      (∑ r : Fin k, ‖τ r‖) + (∑ r : Fin k, ‖σ r‖) := by
  rw [Matrix.offDiagRowSum_def]
  have hentry : ∀ j ∈ Finset.univ.erase i,
      ‖Matrix.bandedToeplitz n k σ δ τ i j‖ =
        (∑ r : Fin k, if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
          (∑ r : Fin k, if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) := fun j hj ↦ by
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
    · rw [Matrix.bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
      let r₀ : Fin k := ⟨j.1 - i.1 - 1, by omega⟩
      have hsum1 : ∑ r : Fin k, (if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) = ‖τ r₀‖ := by
        rw [Finset.sum_eq_single r₀]
        · have heq : j.1 = i.1 + (r₀.1 + 1) := by dsimp [r₀]; omega
          simp [heq]
        · intro r _ hr
          have hne' : j.1 ≠ i.1 + (r.1 + 1) := fun heq ↦ hr (Fin.ext (by dsimp [r₀]; omega))
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsum2 : ∑ r : Fin k, (if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hne' : i.1 ≠ j.1 + (r.1 + 1) := by omega
          simp [hne']
      rw [hsum1, hsum2, add_zero]
    · by_cases hlo' : j.1 < i.1 ∧ i.1 - j.1 ≤ k
      · rw [Matrix.bandedToeplitz_apply_lower _ _ _ hlo'.1 hlo'.2]
        let r₀ : Fin k := ⟨i.1 - j.1 - 1, by omega⟩
        have hsum2 : ∑ r : Fin k, (if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) = ‖σ r₀‖ := by
          rw [Finset.sum_eq_single r₀]
          · have heq : i.1 = j.1 + (r₀.1 + 1) := by dsimp [r₀]; omega
            simp [heq]
          · intro r _ hr
            have hne' : i.1 ≠ j.1 + (r.1 + 1) := fun heq ↦ hr (Fin.ext (by dsimp [r₀]; omega))
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsum1 : ∑ r : Fin k, (if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            have hne' : j.1 ≠ i.1 + (r.1 + 1) := by omega
            simp [hne']
        rw [hsum1, hsum2, zero_add]
      · have hdist : i.1 + k < j.1 ∨ j.1 + k < i.1 := by
          have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hne
          omega
        rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ hdist, norm_zero]
        have hsum1 : ∑ r : Fin k, (if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            have hne' : j.1 ≠ i.1 + (r.1 + 1) := by omega
            simp [hne']
        have hsum2 : ∑ r : Fin k, (if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            have hne' : i.1 ≠ j.1 + (r.1 + 1) := by omega
            simp [hne']
        rw [hsum1, hsum2, add_zero]
  have hdiag0 :
      (∑ r : Fin k, if i.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
        (∑ r : Fin k, if i.1 = i.1 + (r.1 + 1) then ‖σ r‖ else 0) = 0 := by
    have ha : ∑ r : Fin k, (if i.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
    have hb : ∑ r : Fin k, (if i.1 = i.1 + (r.1 + 1) then ‖σ r‖ else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
    rw [ha, hb, add_zero]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦
      (∑ r : Fin k, if j.1 = i.1 + (r.1 + 1) then ‖τ r‖ else 0) +
        (∑ r : Fin k, if i.1 = j.1 + (r.1 + 1) then ‖σ r‖ else 0))
    (Finset.mem_univ i)
  rw [hdiag0, zero_add] at hadd
  rw [Finset.sum_congr rfl hentry, hadd, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single ⟨i.1 + (r.1 + 1), by omega⟩]
    · simp
    · intro j _ hj; simp [Fin.val_ne_of_ne hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single ⟨i.1 - (r.1 + 1), by omega⟩]
    · have heq : i.1 = (⟨i.1 - (r.1 + 1), by omega⟩ : Fin n).1 + (r.1 + 1) := by dsimp; omega
      exact ite_eq_left heq
    · intro j _ hj
      have hne : i.1 ≠ j.1 + (r.1 + 1) := fun heq ↦ hj (Fin.ext (by dsimp; omega))
      exact ite_eq_right hne
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Symmetric tridiagonal `(2, 6, 2)` Toeplitz benchmark matrix of order `n`. -/
def sec4Tridiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.bandedToeplitz n 1 (fun _ ↦ 2) 6 (fun _ ↦ 2)

/-- Definitional equation for `sec4Tridiag`. -/
theorem sec4Tridiag_def (n : ℕ) :
    sec4Tridiag n = Matrix.bandedToeplitz n 1 (fun _ ↦ 2) 6 (fun _ ↦ 2) := rfl

open scoped Matrix.Norms.Operator in
/-- Row diagonal dominance (`rowDomMargin ≥ 2`), positive definiteness, invertibility, and Varah
`ℓ_∞` inverse bound `‖(sec4Tridiag n)⁻¹‖ ≤ 1 / 2` for every order `n : ℕ`. -/
theorem sec4Tridiag_posDef (n : ℕ) :
    (∀ i : Fin n, (sec4Tridiag n).offDiagRowSum i ≤ 4) ∧
      (∀ i : Fin n, (2 : ℝ) ≤ (sec4Tridiag n).rowDomMargin i) ∧
      (sec4Tridiag n).IsStrictlyRowDiagDominant ∧
      (sec4Tridiag n).PosDef ∧
      IsUnit (sec4Tridiag n) ∧
      ‖(sec4Tridiag n)⁻¹‖ ≤ (1 / 2 : ℝ) := by
  have hoff : ∀ i : Fin n, (sec4Tridiag n).offDiagRowSum i ≤ 4 := fun i ↦ by
    rw [sec4Tridiag_def]
    calc
      (Matrix.bandedToeplitz n 1 (fun _ ↦ (2 : ℝ)) 6 (fun _ ↦ 2)).offDiagRowSum i
          ≤ (∑ _ : Fin 1, ‖(2 : ℝ)‖) + (∑ _ : Fin 1, ‖(2 : ℝ)‖) :=
            offDiagRowSum_bandedToeplitz_le n 1 _ 6 _ i
      _ = 4 := by simp; norm_num
  have hmargin : ∀ i : Fin n, (2 : ℝ) ≤ (sec4Tridiag n).rowDomMargin i := fun i ↦ by
    rw [Matrix.rowDomMargin_def, sec4Tridiag_def, Matrix.bandedToeplitz_apply_self]
    have h6 : ‖(6 : ℝ)‖ = 6 := by norm_num
    have hi := hoff i
    rw [sec4Tridiag_def] at hi
    linarith
  have hdom : (sec4Tridiag n).IsStrictlyRowDiagDominant :=
    Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin two_pos hmargin
  have hH : (sec4Tridiag n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, sec4Tridiag_def]
    exact (Matrix.isSymm_bandedToeplitz_of_eq (n := n) (k := 1) (fun _ ↦ 2) 6).eq
  have hpd : (sec4Tridiag n).PosDef := hH.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by simp [sec4Tridiag_def]) hdom
  have hinv_norm : ‖(sec4Tridiag n)⁻¹‖ ≤ (1 / 2 : ℝ) := by
    have hvec : ∀ y : Fin n → ℝ, ‖(sec4Tridiag n)⁻¹ *ᵥ y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := fun y ↦ by
      simpa only [one_div] using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin two_pos hmargin y
    rw [Matrix.linfty_opNorm_eq_opNorm]
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hvec
  exact ⟨hoff, hmargin, hdom, hpd, hpd.isUnit, hinv_norm⟩

open scoped Matrix.Norms.Operator in
/-- Specialization of `sec4Tridiag` to the `128 × 128` benchmark matrix. -/
theorem sec4Tridiag_128_posDef :
    (sec4Tridiag 128).PosDef ∧ IsUnit (sec4Tridiag 128) ∧ ‖(sec4Tridiag 128)⁻¹‖ ≤ (1 / 2 : ℝ) :=
  let h := sec4Tridiag_posDef 128
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Symmetric five-diagonal `(1, 2, 6, 2, 1)` Toeplitz benchmark matrix of order `n`. -/
def sec4Pentadiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.bandedToeplitz n 2 ![2, 1] 6 ![2, 1]

/-- Definitional equation for `sec4Pentadiag`. -/
theorem sec4Pentadiag_def (n : ℕ) :
    sec4Pentadiag n = Matrix.bandedToeplitz n 2 ![2, 1] 6 ![2, 1] := rfl

/-- Exact trigonometric symbol formula and uniform lower bound `3 ≤ g(θ)` for `sec4Pentadiag`:
`g(θ) = (2 cos θ + 1)^2 + 3 ≥ 3 > 0` for all `θ : ℝ`. -/
theorem sec4Pentadiag_symbol_ge_three (θ : ℝ) :
    Matrix.bandedToeplitzSymbol ![2, 1] 6 θ = (2 * Real.cos θ + 1) ^ 2 + 3 ∧
      3 ≤ Matrix.bandedToeplitzSymbol ![2, 1] 6 θ := by
  have heq : Matrix.bandedToeplitzSymbol ![2, 1] 6 θ = (2 * Real.cos θ + 1) ^ 2 + 3 := by
    rw [Matrix.bandedToeplitzSymbol_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((0 + 1 : ℕ) : ℝ) * θ = θ by norm_num,
      show ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ by norm_num, Real.cos_two_mul]
    ring
  exact ⟨heq, by rw [heq]; linarith [sq_nonneg (2 * Real.cos θ + 1)]⟩

/-- Positive definiteness and invertibility of `sec4Pentadiag n` for every `n : ℕ`. -/
theorem sec4Pentadiag_posDef (n : ℕ) :
    (sec4Pentadiag n).PosDef ∧ IsUnit (sec4Pentadiag n) := by
  rw [sec4Pentadiag_def]
  have hpd : (Matrix.bandedToeplitz n 2 (![(2 : ℝ), 1] : Fin 2 → ℝ) 6 ![2, 1]).PosDef :=
    Matrix.posDef_bandedToeplitz_of_symbol_nonneg_of_not_vanish_on_Ioo
      (![(2 : ℝ), 1] : Fin 2 → ℝ) (6 : ℝ)
      (fun θ _ ↦ by linarith [(sec4Pentadiag_symbol_ge_three θ).2])
      (fun a b _ hab _ ↦ ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
        linarith [(sec4Pentadiag_symbol_ge_three ((a + b) / 2)).2]⟩)
  exact ⟨hpd, hpd.isUnit⟩

/-- For `5 ≤ n`, `sec4Pentadiag n` is weakly row diagonally dominant yet fails strict row diagonal
dominance (`offDiagRowSum 2 = 6 = ‖(sec4Pentadiag n) 2 2‖`). -/
theorem sec4Pentadiag_not_strictDiagDom {n : ℕ} (hn : 5 ≤ n) :
    (sec4Pentadiag n).IsRowDiagDominant ∧ ¬ (sec4Pentadiag n).IsStrictlyRowDiagDominant := by
  have hweak : (sec4Pentadiag n).IsRowDiagDominant := fun i ↦ by
    rw [sec4Pentadiag_def, Matrix.bandedToeplitz_apply_self]
    have h6 : ‖(6 : ℝ)‖ = 6 := by norm_num
    have hle := offDiagRowSum_bandedToeplitz_le n 2 (![(2 : ℝ), 1] : Fin 2 → ℝ) 6 ![2, 1] i
    simp [Fin.sum_univ_two] at hle
    linarith
  refine ⟨hweak, fun hstrict ↦ ?_⟩
  have hrow2 := hstrict ⟨2, by omega⟩
  rw [sec4Pentadiag_def, Matrix.bandedToeplitz_apply_self] at hrow2
  have heq :
      (Matrix.bandedToeplitz n 2 (![(2 : ℝ), 1] : Fin 2 → ℝ) 6 ![2, 1]).offDiagRowSum
        ⟨2, by omega⟩ = 6 := by
    rw [offDiagRowSum_bandedToeplitz_interior (![(2 : ℝ), 1] : Fin 2 → ℝ) (6 : ℝ) ![2, 1]
      (by dsimp; omega) (by dsimp; omega)]
    simp [Fin.sum_univ_two]
    norm_num
  rw [heq] at hrow2
  norm_num at hrow2

/-- Specialization of `sec4Pentadiag` to the `128 × 128` benchmark matrix. -/
theorem sec4Pentadiag_128_posDef :
    (sec4Pentadiag 128).PosDef ∧ IsUnit (sec4Pentadiag 128) ∧
      ¬ (sec4Pentadiag 128).IsStrictlyRowDiagDominant :=
  ⟨(sec4Pentadiag_posDef 128).1, (sec4Pentadiag_posDef 128).2,
    (sec4Pentadiag_not_strictDiagDom (by decide)).2⟩

/-- Symmetric seven-diagonal `(0.5, 1, 2, 6, 2, 1, 0.5)` Toeplitz benchmark matrix of order `n`. -/
def sec4Heptadiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.bandedToeplitz n 3 ![2, 1, 1 / 2] 6 ![2, 1, 1 / 2]

/-- Definitional equation for `sec4Heptadiag`. -/
theorem sec4Heptadiag_def (n : ℕ) :
    sec4Heptadiag n = Matrix.bandedToeplitz n 3 ![2, 1, 1 / 2] 6 ![2, 1, 1 / 2] := rfl

/-- Exact trigonometric symbol formula and uniform lower bound `3 ≤ g(θ)` for `sec4Heptadiag`:
`g(θ) = (1 + cos θ) (4 cos^2 θ + 1) + 3 ≥ 3 > 0` for all `θ : ℝ`. -/
theorem sec4Heptadiag_symbol_ge_three (θ : ℝ) :
    Matrix.bandedToeplitzSymbol ![2, 1, 1 / 2] 6 θ =
        (1 + Real.cos θ) * (4 * Real.cos θ ^ 2 + 1) + 3 ∧
      3 ≤ Matrix.bandedToeplitzSymbol ![2, 1, 1 / 2] 6 θ := by
  have heq : Matrix.bandedToeplitzSymbol ![2, 1, 1 / 2] 6 θ =
      (1 + Real.cos θ) * (4 * Real.cos θ ^ 2 + 1) + 3 := by
    have h0 : (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) 0 = 2 := rfl
    have h1 : (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) 1 = 1 := rfl
    have h2 : (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) 2 = 1 / 2 := rfl
    rw [Matrix.bandedToeplitzSymbol_def, Fin.sum_univ_three, h0, h1, h2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show ((0 + 1 : ℕ) : ℝ) * θ = θ by norm_num,
      show ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ by norm_num,
      show ((2 + 1 : ℕ) : ℝ) * θ = 3 * θ by norm_num, Real.cos_two_mul, Real.cos_three_mul]
    ring
  have hnonneg : 0 ≤ (1 + Real.cos θ) * (4 * Real.cos θ ^ 2 + 1) :=
    mul_nonneg (by linarith [Real.neg_one_le_cos θ]) (by positivity)
  exact ⟨heq, by linarith⟩

/-- Positive definiteness and invertibility of `sec4Heptadiag n` for every `n : ℕ`. -/
theorem sec4Heptadiag_posDef (n : ℕ) :
    (sec4Heptadiag n).PosDef ∧ IsUnit (sec4Heptadiag n) := by
  rw [sec4Heptadiag_def]
  have hpd :
      (Matrix.bandedToeplitz n 3 (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) 6 ![2, 1, 1 / 2]).PosDef :=
    Matrix.posDef_bandedToeplitz_of_symbol_nonneg_of_not_vanish_on_Ioo
      (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) (6 : ℝ)
      (fun θ _ ↦ by linarith [(sec4Heptadiag_symbol_ge_three θ).2])
      (fun a b _ hab _ ↦ ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
        linarith [(sec4Heptadiag_symbol_ge_three ((a + b) / 2)).2]⟩)
  exact ⟨hpd, hpd.isUnit⟩

/-- For `7 ≤ n`, `sec4Heptadiag n` is not even weakly row diagonally dominant (at interior row `3`,
`offDiagRowSum 3 = 7 > 6`). -/
theorem sec4Heptadiag_not_rowDiagDom {n : ℕ} (hn : 7 ≤ n) :
    ¬ (sec4Heptadiag n).IsRowDiagDominant := by
  intro hdom
  have hrow3 := hdom ⟨3, by omega⟩
  rw [sec4Heptadiag_def, Matrix.bandedToeplitz_apply_self] at hrow3
  have heq :
      (Matrix.bandedToeplitz n 3 (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) 6
        ![2, 1, 1 / 2]).offDiagRowSum ⟨3, by omega⟩ = 7 := by
    rw [offDiagRowSum_bandedToeplitz_interior (![(2 : ℝ), 1, 1 / 2] : Fin 3 → ℝ) (6 : ℝ)
      ![2, 1, 1 / 2] (by dsimp; omega) (by dsimp; omega)]
    simp [Fin.sum_univ_three]
    norm_num
  rw [heq] at hrow3
  norm_num at hrow3

/-- Specialization of `sec4Heptadiag` to the `256 × 256` benchmark matrix. -/
theorem sec4Heptadiag_256_posDef :
    (sec4Heptadiag 256).PosDef ∧ IsUnit (sec4Heptadiag 256) ∧
      ¬ (sec4Heptadiag 256).IsRowDiagDominant :=
  ⟨(sec4Heptadiag_posDef 256).1, (sec4Heptadiag_posDef 256).2,
    sec4Heptadiag_not_rowDiagDom (by decide)⟩

/-- Nonsymmetric `(-1, 2, 0.5)` tridiagonal benchmark matrix of order `n`. -/
def sec4NonsymTridiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.bandedToeplitz n 1 (fun _ ↦ -1) 2 (fun _ ↦ 1 / 2)

/-- Definitional equation for `sec4NonsymTridiag`. -/
theorem sec4NonsymTridiag_def (n : ℕ) :
    sec4NonsymTridiag n = Matrix.bandedToeplitz n 1 (fun _ ↦ -1) 2 (fun _ ↦ 1 / 2) := rfl

/-- Strict row and column diagonal dominance (`margin ≥ 1 / 2`) and invertibility of
`sec4NonsymTridiag n` for every `n : ℕ`. -/
theorem sec4NonsymTridiag_diagDominance (n : ℕ) :
    (∀ i : Fin n, (sec4NonsymTridiag n).offDiagRowSum i ≤ 3 / 2) ∧
      (∀ i : Fin n, (1 / 2 : ℝ) ≤ (sec4NonsymTridiag n).rowDomMargin i) ∧
      (sec4NonsymTridiag n).IsStrictlyRowDiagDominant ∧
      (∀ j : Fin n, (sec4NonsymTridiag n).offDiagColSum j ≤ 3 / 2) ∧
      (sec4NonsymTridiag n).IsStrictlyColDiagDominant ∧
      IsUnit (sec4NonsymTridiag n) := by
  have hoffR : ∀ i : Fin n, (sec4NonsymTridiag n).offDiagRowSum i ≤ 3 / 2 := fun i ↦ by
    rw [sec4NonsymTridiag_def]
    calc
      (Matrix.bandedToeplitz n 1 (fun _ ↦ (-1 : ℝ)) 2 (fun _ ↦ 1 / 2)).offDiagRowSum i
          ≤ (∑ _ : Fin 1, ‖(1 / 2 : ℝ)‖) + (∑ _ : Fin 1, ‖(-1 : ℝ)‖) :=
            offDiagRowSum_bandedToeplitz_le n 1 _ 2 _ i
      _ = 3 / 2 := by simp; norm_num
  have hmargin : ∀ i : Fin n, (1 / 2 : ℝ) ≤ (sec4NonsymTridiag n).rowDomMargin i := fun i ↦ by
    rw [Matrix.rowDomMargin_def, sec4NonsymTridiag_def, Matrix.bandedToeplitz_apply_self]
    have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    have hi := hoffR i
    rw [sec4NonsymTridiag_def] at hi
    linarith
  have hdomR : (sec4NonsymTridiag n).IsStrictlyRowDiagDominant :=
    Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num) hmargin
  have hoffC : ∀ j : Fin n, (sec4NonsymTridiag n).offDiagColSum j ≤ 3 / 2 := fun j ↦ by
    rw [Matrix.offDiagColSum_eq_offDiagRowSum_transpose, sec4NonsymTridiag_def,
      Matrix.bandedToeplitz_transpose]
    calc
      (Matrix.bandedToeplitz n 1 (fun _ ↦ (1 / 2 : ℝ)) 2 (fun _ ↦ -1)).offDiagRowSum j
          ≤ (∑ _ : Fin 1, ‖(-1 : ℝ)‖) + (∑ _ : Fin 1, ‖(1 / 2 : ℝ)‖) :=
            offDiagRowSum_bandedToeplitz_le n 1 _ 2 _ j
      _ = 3 / 2 := by simp; norm_num
  have hdomC : (sec4NonsymTridiag n).IsStrictlyColDiagDominant := fun j ↦ by
    rw [sec4NonsymTridiag_def, Matrix.bandedToeplitz_apply_self]
    have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
    have hj := hoffC j
    rw [sec4NonsymTridiag_def] at hj
    linarith
  exact ⟨hoffR, hmargin, hdomR, hoffC, hdomC, hdomR.isUnit⟩

open scoped Matrix.Norms.Operator in
/-- Varah `ℓ_∞` inverse bound `‖(sec4NonsymTridiag n)⁻¹‖ ≤ 2` for every `n : ℕ`. -/
theorem sec4NonsymTridiag_inv_norm_le (n : ℕ) :
    (∀ y : Fin n → ℝ, ‖(sec4NonsymTridiag n)⁻¹ *ᵥ y‖ ≤ 2 * ‖y‖) ∧
      ‖(sec4NonsymTridiag n)⁻¹‖ ≤ 2 := by
  have hmargin := (sec4NonsymTridiag_diagDominance n).2.1
  have hvec : ∀ y : Fin n → ℝ, ‖(sec4NonsymTridiag n)⁻¹ *ᵥ y‖ ≤ 2 * ‖y‖ := fun y ↦ by
    simpa only [one_div, inv_inv] using
      Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin (by norm_num : (0 : ℝ) < 1 / 2) hmargin y
  refine ⟨hvec, ?_⟩
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hvec

/-- For `2 ≤ n`, `sec4NonsymTridiag n` is nonsymmetric (`(0, 1)` entry `1 / 2 ≠ -1 = (1, 0)`). -/
theorem sec4NonsymTridiag_not_isSymm {n : ℕ} (hn : 2 ≤ n) : ¬ (sec4NonsymTridiag n).IsSymm := by
  intro hsym
  have h01 := congrFun₂ hsym.eq ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [Matrix.transpose_apply, sec4NonsymTridiag_def,
    Matrix.bandedToeplitz_apply_lower _ _ _ (by simp) (by simp),
    Matrix.bandedToeplitz_apply_upper _ _ _ (by simp) (by simp)] at h01
  norm_num at h01

open scoped Matrix.Norms.Operator in
/-- Jacobi preconditioning (`diagPart⁻¹ = (1 / 2) • 1`) and global Jacobi iteration convergence
for `sec4NonsymTridiag n` when `1 ≤ n`:
- `diagPart⁻¹ = (1 / 2 : ℝ) • 1`,
- `‖(sec4NonsymTridiag n).jacobiMatrix‖ ≤ 3 / 4 < 1`,
- `spectralRadius ℂ ((sec4NonsymTridiag n).jacobiMatrix.map Complex.ofReal) < 1`,
- global convergence of `(splittingStep diagPart (diagPart - A) b)^[k] x₀` to `A⁻¹ *ᵥ b`. -/
theorem sec4NonsymTridiag_jacobi_convergence {n : ℕ} (hn : 1 ≤ n) :
    let A := sec4NonsymTridiag n
    A.diagPart = (2 : ℝ) • 1 ∧
      A.diagPart⁻¹ = (1 / 2 : ℝ) • 1 ∧
      A.IsMatrixSplitting A.diagPart (A.diagPart - A) ∧
      ‖A.jacobiMatrix‖ ≤ (3 / 4 : ℝ) ∧
      ‖A.jacobiMatrix‖ < 1 ∧
      spectralRadius ℂ (A.jacobiMatrix.map Complex.ofReal) < 1 ∧
      ∀ b x₀ : Fin n → ℝ,
        Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
          atTop (nhds (A⁻¹ *ᵥ b)) := by
  intro A
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiag_eq : A.diagPart = (2 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, sec4NonsymTridiag_def]
    · simp [hij]
  have hdiag_inv : A.diagPart⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [hdiag_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    norm_num
  have hdiag_nz : ∀ i : Fin n, A i i ≠ 0 := fun i ↦ by
    simp [A, sec4NonsymTridiag_def]
  have hsplit : A.IsMatrixSplitting A.diagPart (A.diagPart - A) :=
    Matrix.isMatrixSplitting_jacobi hdiag_nz
  obtain ⟨hoffR, -, hdomR, -, -, hAu⟩ := sec4NonsymTridiag_diagDominance n
  have hJ_le : ‖A.jacobiMatrix‖ ≤ (3 / 4 : ℝ) := by
    change ‖(sec4NonsymTridiag n).jacobiMatrix‖ ≤ (3 / 4 : ℝ)
    rw [hdomR.linfty_opNorm_jacobiMatrix_eq, Finset.sup'_le_iff]
    intro i _
    have hAi : sec4NonsymTridiag n i i = 2 := by simp [sec4NonsymTridiag_def]
    rw [hAi, show ‖(2 : ℝ)‖⁻¹ = (1 / 2 : ℝ) by norm_num]
    linarith [hoffR i]
  have hJ_lt : ‖A.jacobiMatrix‖ < 1 := lt_of_le_of_lt hJ_le (by norm_num)
  have hJ_map_norm : ‖A.jacobiMatrix.map Complex.ofReal‖ = ‖A.jacobiMatrix‖ := by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hrho : spectralRadius ℂ (A.jacobiMatrix.map Complex.ofReal) < 1 := by
    rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
    have hmat : ∀ k : ℕ, ‖(A.jacobiMatrix.map Complex.ofReal) ^ k‖ ≤
        ‖A.jacobiMatrix.map Complex.ofReal‖ ^ k := fun k ↦ by
      induction k with
      | zero =>
        simp only [pow_zero]
        rw [Matrix.linfty_opNorm_def]
        have hsup : (Finset.univ.sup fun i : Fin n ↦
            ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖₊) ≤ 1 := by
          refine Finset.sup_le fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        exact_mod_cast hsup
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    intro v
    have hpow_le : ∀ k : ℕ, ‖((A.jacobiMatrix.map Complex.ofReal) ^ k) *ᵥ v‖ ≤
        (3 / 4 : ℝ) ^ k * ‖v‖ := fun k ↦ by
      have hvec := Matrix.linfty_opNorm_mulVec ((A.jacobiMatrix.map Complex.ofReal) ^ k) v
      have hmap_le : ‖A.jacobiMatrix.map Complex.ofReal‖ ^ k ≤ (3 / 4 : ℝ) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (hJ_map_norm ▸ hJ_le) k
      exact hvec.trans (mul_le_mul_of_nonneg_right ((hmat k).trans hmap_le) (norm_nonneg v))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k * ‖v‖) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
        (3 / 4 : ℝ) < 1)).mul_const ‖v‖
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hpow_le
  have hconv : ∀ b x₀ : Fin n → ℝ,
      Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
        atTop (nhds (A⁻¹ *ᵥ b)) :=
    (Matrix.forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hAu).mpr
      (by simpa [Matrix.splittingIterMatrix_def, Matrix.jacobiMatrix_def] using hrho)
  exact ⟨hdiag_eq, hdiag_inv, hsplit, hJ_le, hJ_lt, hrho, hconv⟩

open scoped Matrix.Norms.Operator in
/-- Specialization of `sec4NonsymTridiag` to the `128 × 128` benchmark matrix in Tables 20–21. -/
theorem sec4NonsymTridiag_128_benchmark :
    let A := sec4NonsymTridiag 128
    A.IsStrictlyRowDiagDominant ∧ A.IsStrictlyColDiagDominant ∧ IsUnit A ∧ ¬ A.IsSymm ∧
      ‖A⁻¹‖ ≤ 2 ∧ A.diagPart⁻¹ = (1 / 2 : ℝ) • 1 ∧ ‖A.jacobiMatrix‖ ≤ (3 / 4 : ℝ) ∧
      spectralRadius ℂ (A.jacobiMatrix.map Complex.ofReal) < 1 ∧
      ∀ b x₀ : Fin 128 → ℝ,
        Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
          atTop (nhds (A⁻¹ *ᵥ b)) :=
  let hd := sec4NonsymTridiag_diagDominance 128
  let hi := sec4NonsymTridiag_inv_norm_le 128
  let hj := sec4NonsymTridiag_jacobi_convergence (by decide : 1 ≤ 128)
  ⟨hd.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, sec4NonsymTridiag_not_isSymm (by decide), hi.2,
    hj.2.1, hj.2.2.2.1, hj.2.2.2.2.2.1, hj.2.2.2.2.2.2⟩

end ToeplitzBenchmarks

end

end Papers.arxiv_2404_06061
