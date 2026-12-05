module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bosso, Marco Borghesi, Andrea
   Iannelli, Giuseppe Notarstefano, Andrew R. Teel, "Derivative-Free Data-Driven Control of
   Continuous-Time Linear Time-Invariant Systems", arXiv:2410.24167,
   https://arxiv.org/abs/2410.24167. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24167.Preliminaries
public import Papers.arxiv_2410_24167.PolePlacement

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Minimal System Realization for SISO Output-Feedback Data-Driven Control

This module formalizes Section `\ref{sec:output_feedback}`, Subsection "Non-Minimal System
Realization" (`\eqref{eq:filter_output_compact}`, `\eqref{eq:filter_output}`,
`\eqref{eq:Pi}`, and
`\eqref{eq:AB_filter_output}`) of Alessandro Bosso, Marco Borghesi, Andrea Iannelli, Giuseppe
Notarstefano, and Andrew R. Teel, *Derivative-Free Data-Driven Control of Continuous-Time Linear
Time-Invariant Systems* (`arXiv:2410.24167`), proved under standard Lean axioms on top of
`Mathlib`, `TauCeti`, `PaperLib`, `Papers.arxiv_2410_24167.Preliminaries`, and
`Papers.arxiv_2410_24167.PolePlacement`:

1. **Non-minimal SISO observer realization (`\eqref{eq:filter_output_compact}`,
   `\eqref{eq:filter_output}`)**: state-space triple `(outputFilterF Lam ell theta1 theta2,
   outputFilterG ell, outputFilterC theta1 theta2)` on `Fin n ⊕ Fin n` and its algebraic
   equivalence with the coupled $(\eta, u)$-driven filter realization on `ℝ` and `[0, T]`
   (`outputFilter_compact_iff`, `outputFilter_compact_on_iff`).
2. **Sylvester-type realization intertwiner (`\label{lemma:Pi}`, `\eqref{eq:Pi}`)**: the
   intertwining predicate `IsOutputRealizationIntertwiner`, diagonal separability criterion
   `separable_charpoly_diagonal_of_injective`, and constructive existence theorem `lemma_Pi`
   via observer pole placement, cyclic similarity, and SISO Krylov surjectivity (handling
   arbitrary spectral overlap between $A$ and $\Lambda$).
3. **Input-output trajectory equivalence**: projection and
   lifting of global and finite-horizon `[0, T]` input-output trajectories between `(A, b, cᵀ)` and
   the non-minimal observer realization (`lemma_i_o_equivalence_output`,
   `lemma_i_o_equivalence_output_on`).
4. **Controllability of the non-minimal realization (`\label{lemma:ctrb_output}`,
   `\eqref{eq:AB_filter_output}`)**: Popov–Belevitch–Hautus (PBH) spectral proof that
   `(outputFilterF Lam ell theta1 theta2, outputFilterG ell)` is controllable (`lemma_ctrb_output`).

## Main declarations

- `outputFilterF`, `outputFilterG`, `outputFilterC`, `outputFilter_compact_iff`,
  `outputFilter_compact_on_iff`.
- `separable_charpoly_diagonal_of_injective`, `IsOutputRealizationIntertwiner`, `lemma_Pi`.
- `outputFilter_proj_isInputStateTrajectory`, `outputFilter_proj_isInputStateTrajectoryOn`,
  `lemma_i_o_equivalence_output`, `lemma_i_o_equivalence_output_on`.
- `lemma_ctrb_output`.

## Source correspondence

Corresponds to `arxiv_continuous_time_data_driven.tex`,
Section `\ref{sec:output_feedback}`, Subsection "Non-Minimal System Realization"
(`\eqref{eq:filter_output_compact}`, `\eqref{eq:filter_output}`,
`\eqref{eq:Pi}`,
`\eqref{eq:AB_filter_output}`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial

namespace Papers.arxiv_2410_24167

/-! ### 1. Non-Minimal SISO Observer Realization -/

section NonMinimalRealization

/-- State matrix of the compact non-minimal SISO observer realization
(`\eqref{eq:filter_output_compact}`): `[[Λ + ℓ θ₁ᵀ, ℓ θ₂ᵀ], [0, Λ]]`. -/
def outputFilterF {n : ℕ} (Lam : Matrix (Fin n) (Fin n) ℝ) (ell theta1 theta2 : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Lam + Matrix.vecMulVec ell theta1) (Matrix.vecMulVec ell theta2) 0 Lam

/-- Definitional unfolding of `outputFilterF`. -/
theorem outputFilterF_def {n : ℕ} (Lam : Matrix (Fin n) (Fin n) ℝ)
    (ell theta1 theta2 : Fin n → ℝ) :
    outputFilterF Lam ell theta1 theta2 =
      Matrix.fromBlocks (Lam + Matrix.vecMulVec ell theta1) (Matrix.vecMulVec ell theta2) 0 Lam :=
  rfl

/-- Input vector of the compact non-minimal SISO observer realization
(`\eqref{eq:filter_output_compact}`): `[0; ℓ]`. -/
def outputFilterG {n : ℕ} (ell : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin 1) ℝ :=
  Matrix.fromRows 0 (Matrix.replicateCol (Fin 1) ell)

/-- Definitional unfolding of `outputFilterG`. -/
theorem outputFilterG_def {n : ℕ} (ell : Fin n → ℝ) :
    outputFilterG ell = Matrix.fromRows 0 (Matrix.replicateCol (Fin 1) ell) :=
  rfl

/-- Output row vector of the compact non-minimal SISO observer realization
(`\eqref{eq:filter_output_compact}`): `[θ₁ᵀ, θ₂ᵀ]`. -/
def outputFilterC {n : ℕ} (theta1 theta2 : Fin n → ℝ) : Matrix (Fin 1) (Fin n ⊕ Fin n) ℝ :=
  Matrix.replicateRow (Fin 1) (Sum.elim theta1 theta2)

/-- Definitional unfolding of `outputFilterC`. -/
theorem outputFilterC_def {n : ℕ} (theta1 theta2 : Fin n → ℝ) :
    outputFilterC theta1 theta2 = Matrix.replicateRow (Fin 1) (Sum.elim theta1 theta2) :=
  rfl

private lemma outputFilterF_mulVec_add_outputFilterG_mulVec {n : ℕ}
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell theta1 theta2 : Fin n → ℝ)
    (zeta : Fin n ⊕ Fin n → ℝ) (u eta : Fin 1 → ℝ)
    (heta : eta = outputFilterC theta1 theta2 *ᵥ zeta) :
    outputFilterF Lam ell theta1 theta2 *ᵥ zeta + outputFilterG ell *ᵥ u =
      Matrix.fromBlocks Lam 0 0 Lam *ᵥ zeta +
        Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0
          (Matrix.replicateCol (Fin 1) ell) *ᵥ Sum.elim eta u := by
  have heta0 : eta 0 = theta1 ⬝ᵥ (fun j ↦ zeta (Sum.inl j)) +
      theta2 ⬝ᵥ (fun j ↦ zeta (Sum.inr j)) := by
    rw [heta]
    simp [outputFilterC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  ext (i | i)
  · simp only [outputFilterF, outputFilterG, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromRows_apply_inl, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.replicateCol_apply, Sum.elim_inl,
      Sum.elim_inr, Fin.sum_univ_one, heta0]
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]
  · simp only [outputFilterF, outputFilterG, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.replicateCol_apply, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]

/-- Equivalence between the compact non-minimal realization `\eqref{eq:filter_output_compact}` and
the $(\eta, u)$-driven observer filter representation `\eqref{eq:filter_output}` on `ℝ`. -/
theorem outputFilter_compact_iff {n : ℕ} (Lam : Matrix (Fin n) (Fin n) ℝ)
    (ell theta1 theta2 : Fin n → ℝ)
    (u eta : ℝ → Fin 1 → ℝ) (zeta : ℝ → Fin n ⊕ Fin n → ℝ) :
    (IsInputStateTrajectory (outputFilterF Lam ell theta1 theta2) (outputFilterG ell) u zeta ∧
        ∀ t : ℝ, eta t = outputFilterC theta1 theta2 *ᵥ zeta t) ↔
      (IsInputStateTrajectory
          (Matrix.fromBlocks Lam 0 0 Lam)
          (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0
            (Matrix.replicateCol (Fin 1) ell))
          (fun t ↦ Sum.elim (eta t) (u t)) zeta ∧
        ∀ t : ℝ, eta t = outputFilterC theta1 theta2 *ᵥ zeta t) := by
  refine ⟨fun ⟨hzeta, heta⟩ ↦ ⟨fun t ↦ ?_, heta⟩, fun ⟨hzeta, heta⟩ ↦ ⟨fun t ↦ ?_, heta⟩⟩
  · exact (hzeta t).congr_deriv
      (outputFilterF_mulVec_add_outputFilterG_mulVec Lam ell theta1 theta2 (zeta t) (u t) (eta t)
        (heta t))
  · exact (hzeta t).congr_deriv
      (outputFilterF_mulVec_add_outputFilterG_mulVec Lam ell theta1 theta2 (zeta t) (u t) (eta t)
        (heta t)).symm

/-- Equivalence between `\eqref{eq:filter_output_compact}` and `\eqref{eq:filter_output}` on the
finite time interval `[0, T]`. -/
theorem outputFilter_compact_on_iff {n : ℕ} (T : ℝ) (Lam : Matrix (Fin n) (Fin n) ℝ)
    (ell theta1 theta2 : Fin n → ℝ)
    (u eta : ℝ → Fin 1 → ℝ) (zeta : ℝ → Fin n ⊕ Fin n → ℝ) :
    (IsInputStateTrajectoryOn T (outputFilterF Lam ell theta1 theta2) (outputFilterG ell) u zeta ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, eta t = outputFilterC theta1 theta2 *ᵥ zeta t) ↔
      (IsInputStateTrajectoryOn T
          (Matrix.fromBlocks Lam 0 0 Lam)
          (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) ell) 0 0
            (Matrix.replicateCol (Fin 1) ell))
          (fun t ↦ Sum.elim (eta t) (u t)) zeta ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, eta t = outputFilterC theta1 theta2 *ᵥ zeta t) := by
  refine ⟨fun ⟨hzeta, heta⟩ ↦ ⟨fun t ht ↦ ?_, heta⟩,
    fun ⟨hzeta, heta⟩ ↦ ⟨fun t ht ↦ ?_, heta⟩⟩
  · exact (hzeta t ht).congr_deriv
      (outputFilterF_mulVec_add_outputFilterG_mulVec Lam ell theta1 theta2 (zeta t) (u t) (eta t)
        (heta t ht))
  · exact (hzeta t ht).congr_deriv
      (outputFilterF_mulVec_add_outputFilterG_mulVec Lam ell theta1 theta2 (zeta t) (u t) (eta t)
        (heta t ht)).symm

end NonMinimalRealization

/-! ### 2. Realization Intertwiner and Lemma 3 -/

section RealizationIntertwiner

/-- Over any field `K`, a diagonal matrix `Matrix.diagonal d` with pairwise distinct diagonal
entries (`Function.Injective d`) has a separable characteristic polynomial. -/
theorem separable_charpoly_diagonal_of_injective {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {d : ι → K} (hd : Function.Injective d) :
    (Matrix.diagonal d).charpoly.Separable := by
  rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  exact hd

/-- Predicate expressing that `Pi = [Pi1, Pi2] : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ` and
`theta1, theta2 : Fin n → ℝ` satisfy the non-minimal observer realization equations
`\eqref{eq:Pi}` of Lemma `\label{lemma:Pi}`:
- `Pi.mulVec` is surjective (equivalently `Pi.rank = n`);
- `Pi * outputFilterF Lam ell theta1 theta2 = A * Pi`;
- `Pi * outputFilterG ell = Matrix.replicateCol (Fin 1) b`;
- `outputFilterC theta1 theta2 = Matrix.replicateRow (Fin 1) c * Pi`;
- `A - Matrix.vecMulVec (Pi1 *ᵥ ell) c` is similar to `Lam`. -/
def IsOutputRealizationIntertwiner {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell : Fin n → ℝ)
    (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) (theta1 theta2 : Fin n → ℝ) : Prop :=
  let Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols Pi1 Pi2
  Function.Surjective Pi.mulVec ∧
    Pi * outputFilterF Lam ell theta1 theta2 = A * Pi ∧
    Pi * outputFilterG ell = Matrix.replicateCol (Fin 1) b ∧
    outputFilterC theta1 theta2 = Matrix.replicateRow (Fin 1) c * Pi ∧
    ∃ H : Matrix (Fin n) (Fin n) ℝ,
      IsUnit H.det ∧ H * Lam * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c

/-- Definitional unfolding of `IsOutputRealizationIntertwiner`. -/
theorem isOutputRealizationIntertwiner_def {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ)
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell : Fin n → ℝ)
    (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) (theta1 theta2 : Fin n → ℝ) :
    IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2 =
      (let Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols Pi1 Pi2
      Function.Surjective Pi.mulVec ∧
        Pi * outputFilterF Lam ell theta1 theta2 = A * Pi ∧
        Pi * outputFilterG ell = Matrix.replicateCol (Fin 1) b ∧
        outputFilterC theta1 theta2 = Matrix.replicateRow (Fin 1) c * Pi ∧
        ∃ H : Matrix (Fin n) (Fin n) ℝ,
          IsUnit H.det ∧ H * Lam * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c) :=
  rfl

/-- Characterization of `IsOutputRealizationIntertwiner`. -/
@[grind =]
theorem isOutputRealizationIntertwiner_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ} :
    IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2 ↔
      Function.Surjective (Matrix.fromCols Pi1 Pi2).mulVec ∧
        Matrix.fromCols Pi1 Pi2 * outputFilterF Lam ell theta1 theta2 =
          A * Matrix.fromCols Pi1 Pi2 ∧
        Matrix.fromCols Pi1 Pi2 * outputFilterG ell = Matrix.replicateCol (Fin 1) b ∧
        outputFilterC theta1 theta2 =
          Matrix.replicateRow (Fin 1) c * Matrix.fromCols Pi1 Pi2 ∧
        ∃ H : Matrix (Fin n) (Fin n) ℝ,
          IsUnit H.det ∧ H * Lam * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c :=
  Iff.rfl

/-- `Matrix.fromCols Pi1 Pi2` has surjective `mulVec` under `IsOutputRealizationIntertwiner`. -/
theorem IsOutputRealizationIntertwiner.surjective_mulVec {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    Function.Surjective (Matrix.fromCols Pi1 Pi2).mulVec :=
  hPi.1

/-- `Matrix.fromCols Pi1 Pi2` has full row rank `n` under `IsOutputRealizationIntertwiner`. -/
theorem IsOutputRealizationIntertwiner.rank_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    (Matrix.fromCols Pi1 Pi2).rank = n := by
  simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hPi.surjective_mulVec

/-- State intertwining `Pi * F = A * Pi` under `IsOutputRealizationIntertwiner`. -/
theorem IsOutputRealizationIntertwiner.intertwine_F {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    Matrix.fromCols Pi1 Pi2 * outputFilterF Lam ell theta1 theta2 = A * Matrix.fromCols Pi1 Pi2 :=
  hPi.2.1

/-- Input intertwining `Pi * G = replicateCol (Fin 1) b` under `IsOutputRealizationIntertwiner`. -/
theorem IsOutputRealizationIntertwiner.intertwine_G {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    Matrix.fromCols Pi1 Pi2 * outputFilterG ell = Matrix.replicateCol (Fin 1) b :=
  hPi.2.2.1

/-- Output intertwining `C = replicateRow (Fin 1) c * Pi` under `IsOutputRealizationIntertwiner`. -/
theorem IsOutputRealizationIntertwiner.intertwine_C {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    outputFilterC theta1 theta2 = Matrix.replicateRow (Fin 1) c * Matrix.fromCols Pi1 Pi2 :=
  hPi.2.2.2.1

/-- Similarity of `Lam` and `A - vecMulVec (Pi1 *ᵥ ell) c` under
`IsOutputRealizationIntertwiner`. -/
theorem IsOutputRealizationIntertwiner.exists_similar {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    ∃ H : Matrix (Fin n) (Fin n) ℝ,
      IsUnit H.det ∧ H * Lam * H⁻¹ = A - Matrix.vecMulVec (Pi1 *ᵥ ell) c :=
  hPi.2.2.2.2

private lemma mul_vecMulVec_real {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    T * Matrix.vecMulVec u v = Matrix.vecMulVec (T *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma vecMulVec_mul_real {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Matrix.vecMulVec u v * T = Matrix.vecMulVec u (Tᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma fromCols_mul_outputFilterF {n : ℕ}
    (Lam : Matrix (Fin n) (Fin n) ℝ) (ell theta1 theta2 : Fin n → ℝ)
    (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromCols Pi1 Pi2 * outputFilterF Lam ell theta1 theta2 =
      Matrix.fromCols
        (Pi1 * (Lam + Matrix.vecMulVec ell theta1))
        (Pi1 * Matrix.vecMulVec ell theta2 + Pi2 * Lam) := by
  ext i (j | j)
  · simp [outputFilterF, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [outputFilterF, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma fromCols_mul_outputFilterG {n : ℕ} (ell : Fin n → ℝ)
    (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromCols Pi1 Pi2 * outputFilterG ell =
      Matrix.replicateCol (Fin 1) (Pi2 *ᵥ ell) := by
  ext i j
  simp [outputFilterG, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]

private lemma replicateRow_mul_fromCols {n : ℕ} (c : Fin n → ℝ)
    (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.replicateRow (Fin 1) c * Matrix.fromCols Pi1 Pi2 =
      outputFilterC (Pi1ᵀ *ᵥ c) (Pi2ᵀ *ᵥ c) := by
  ext i (j | j)
  · simp [outputFilterC, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · simp [outputFilterC, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma surjective_fromCols_of_intertwine {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {F : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {G : Matrix (Fin n ⊕ Fin n) (Fin 1) ℝ}
    {Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ}
    (hctrlA : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hPiF : Pi * F = A * Pi)
    (hPiG : Pi * G = Matrix.replicateCol (Fin 1) b) :
    Function.Surjective Pi.mulVec := by
  have hpow : ∀ k : ℕ, A ^ k * Matrix.replicateCol (Fin 1) b = Pi * (F ^ k * G) := by
    intro k
    induction k with
    | zero => simp [hPiG]
    | succ k ih =>
      calc
        A ^ (k + 1) * Matrix.replicateCol (Fin 1) b
            = A * (A ^ k * Matrix.replicateCol (Fin 1) b) := by
              rw [pow_succ', Matrix.mul_assoc]
        _ = A * (Pi * (F ^ k * G)) := by rw [ih]
        _ = (A * Pi) * (F ^ k * G) := by rw [← Matrix.mul_assoc]
        _ = (Pi * F) * (F ^ k * G) := by rw [hPiF]
        _ = Pi * (F ^ (k + 1) * G) := by
          rw [pow_succ', Matrix.mul_assoc F (F ^ k) G, ← Matrix.mul_assoc Pi F (F ^ k * G)]
  have hsub : A.reachableSubmodule (Matrix.replicateCol (Fin 1) b) ≤
      LinearMap.range Pi.mulVecLin := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨v, rfl⟩
    change (A ^ k * Matrix.replicateCol (Fin 1) b) *ᵥ v ∈ LinearMap.range Pi.mulVecLin
    rw [hpow k, ← Matrix.mulVec_mulVec]
    exact ⟨(F ^ k * G) *ᵥ v, rfl⟩
  rw [Matrix.isControllable_iff] at hctrlA
  rw [hctrlA] at hsub
  change Function.Surjective Pi.mulVecLin
  rw [← LinearMap.range_eq_top]
  exact top_le_iff.mp hsub

/-- **Lemma 3**: if `(A, b)` is controllable, `(A, cᵀ)` is observable,
`(Λ, ℓ)` is controllable, and `Λ.charpoly` is separable (in particular when `Λ` has distinct real
eigenvalues), there exist `Π₁, Π₂ ∈ ℝ^{n × n}` and `θ₁, θ₂ ∈ ℝ^n` satisfying
`IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2`. -/
theorem lemma_Pi {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    (hctrlA : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hobsA : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hctrlLam : Lam.IsControllable (Matrix.replicateCol (Fin 1) ell))
    (hsep : Lam.charpoly.Separable) :
    ∃ (Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ) (theta1 theta2 : Fin n → ℝ),
      IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2 := by
  have hdeg : Lam.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨L_obs, hchar⟩ :=
    exists_sub_vecMulVec_charpoly_eq_of_isObservable hobsA Lam.charpoly_monic hdeg
  have hsep' : (A - Matrix.vecMulVec L_obs c).charpoly.Separable := by
    rwa [hchar]
  obtain ⟨H, hH_det, hHLam⟩ := exists_conj_eq_of_charpoly_eq_of_separable hchar hsep'
  have hH_inv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  let A_tilde : Matrix (Fin n) (Fin n) ℝ := A - Matrix.vecMulVec L_obs c
  have hHLam_mul : H * Lam = A_tilde * H := by
    calc
      H * Lam = (H * Lam * H⁻¹) * H := by
        rw [Matrix.mul_assoc (H * Lam) H⁻¹ H, hH_inv, Matrix.mul_one]
      _ = A_tilde * H := by rw [hHLam]
  obtain ⟨p, hp⟩ := surjective_aeval_mulVec_of_isControllable hctrlLam (H⁻¹ *ᵥ L_obs)
  obtain ⟨q, hq⟩ := surjective_aeval_mulVec_of_isControllable hctrlLam (H⁻¹ *ᵥ b)
  let Pi1 : Matrix (Fin n) (Fin n) ℝ := H * Polynomial.aeval Lam p
  let Pi2 : Matrix (Fin n) (Fin n) ℝ := H * Polynomial.aeval Lam q
  let theta1 : Fin n → ℝ := Pi1ᵀ *ᵥ c
  let theta2 : Fin n → ℝ := Pi2ᵀ *ᵥ c
  have hPi1_ell : Pi1 *ᵥ ell = L_obs := by
    dsimp [Pi1]
    rw [← Matrix.mulVec_mulVec, hp, Matrix.mulVec_mulVec, hHH_inv, Matrix.one_mulVec]
  have hPi2_ell : Pi2 *ᵥ ell = b := by
    dsimp [Pi2]
    rw [← Matrix.mulVec_mulVec, hq, Matrix.mulVec_mulVec, hHH_inv, Matrix.one_mulVec]
  have haeval_comm (r : Polynomial ℝ) :
      Polynomial.aeval Lam r * Lam = Lam * Polynomial.aeval Lam r := by
    calc
      Polynomial.aeval Lam r * Lam
          = Polynomial.aeval Lam r * Polynomial.aeval Lam (Polynomial.X : Polynomial ℝ) := by
            rw [Polynomial.aeval_X]
      _ = Polynomial.aeval Lam (r * Polynomial.X) := (map_mul _ _ _).symm
      _ = Polynomial.aeval Lam (Polynomial.X * r) := by rw [mul_comm]
      _ = Polynomial.aeval Lam (Polynomial.X : Polynomial ℝ) * Polynomial.aeval Lam r :=
            map_mul _ _ _
      _ = Lam * Polynomial.aeval Lam r := by rw [Polynomial.aeval_X]
  have hPi1_Lam : Pi1 * Lam = A_tilde * Pi1 := by
    dsimp [Pi1]
    rw [Matrix.mul_assoc, haeval_comm p, ← Matrix.mul_assoc, hHLam_mul, Matrix.mul_assoc]
  have hPi2_Lam : Pi2 * Lam = A_tilde * Pi2 := by
    dsimp [Pi2]
    rw [Matrix.mul_assoc, haeval_comm q, ← Matrix.mul_assoc, hHLam_mul, Matrix.mul_assoc]
  have hPiF :
      Matrix.fromCols Pi1 Pi2 * outputFilterF Lam ell theta1 theta2 =
        A * Matrix.fromCols Pi1 Pi2 := by
    rw [fromCols_mul_outputFilterF]
    have hcol1 : Pi1 * (Lam + Matrix.vecMulVec ell theta1) = A * Pi1 := by
      rw [Matrix.mul_add, hPi1_Lam, mul_vecMulVec_real, hPi1_ell]
      dsimp [theta1, A_tilde]
      rw [← vecMulVec_mul_real, ← Matrix.add_mul, sub_add_cancel]
    have hcol2 : Pi1 * Matrix.vecMulVec ell theta2 + Pi2 * Lam = A * Pi2 := by
      rw [mul_vecMulVec_real, hPi1_ell, hPi2_Lam]
      dsimp [theta2, A_tilde]
      rw [← vecMulVec_mul_real, ← Matrix.add_mul, add_comm, sub_add_cancel]
    rw [hcol1, hcol2]
    ext i (j | j) <;> simp [Matrix.mul_apply]
  have hPiG : Matrix.fromCols Pi1 Pi2 * outputFilterG ell = Matrix.replicateCol (Fin 1) b := by
    rw [fromCols_mul_outputFilterG, hPi2_ell]
  have hPiC :
      outputFilterC theta1 theta2 =
        Matrix.replicateRow (Fin 1) c * Matrix.fromCols Pi1 Pi2 := by
    rw [replicateRow_mul_fromCols]
  have hsurj : Function.Surjective (Matrix.fromCols Pi1 Pi2).mulVec :=
    surjective_fromCols_of_intertwine hctrlA hPiF hPiG
  refine ⟨Pi1, Pi2, theta1, theta2, hsurj, hPiF, hPiG, hPiC, H, hH_det, ?_⟩
  rw [hPi1_ell]
  exact hHLam

end RealizationIntertwiner

/-! ### 3. Input-Output Equivalence -/

section InputOutputEquivalence

/-- Projection of a global input-state trajectory `ζ` of the non-minimal observer realization
onto `x(t) = Π ζ(t)`, yielding a global input-state trajectory of `(A, b)`. -/
theorem outputFilter_proj_isInputStateTrajectory {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    {u : ℝ → Fin 1 → ℝ} {zeta : ℝ → Fin n ⊕ Fin n → ℝ}
    (hzeta : IsInputStateTrajectory (outputFilterF Lam ell theta1 theta2)
      (outputFilterG ell) u zeta) :
    IsInputStateTrajectory A (Matrix.replicateCol (Fin 1) b) u
      (fun t ↦ Matrix.fromCols Pi1 Pi2 *ᵥ zeta t) := by
  have hproj := kalmanObservable_isInputStateTrajectory hPi.intertwine_F hzeta
  rwa [hPi.intertwine_G] at hproj

/-- Finite-horizon `[0, T]` projection of an input-state trajectory `ζ` of the non-minimal
observer realization onto `x(t) = Π ζ(t)`. -/
theorem outputFilter_proj_isInputStateTrajectoryOn {n : ℕ} {T : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    {u : ℝ → Fin 1 → ℝ} {zeta : ℝ → Fin n ⊕ Fin n → ℝ}
    (hzeta : IsInputStateTrajectoryOn T (outputFilterF Lam ell theta1 theta2)
      (outputFilterG ell) u zeta) :
    IsInputStateTrajectoryOn T A (Matrix.replicateCol (Fin 1) b) u
      (fun t ↦ Matrix.fromCols Pi1 Pi2 *ᵥ zeta t) := by
  have hproj := kalmanObservable_isInputStateTrajectoryOn hPi.intertwine_F hzeta
  rwa [hPi.intertwine_G] at hproj

/-- **Lemma 4 (`\label{lemma:i_o_equivalence_output}`, global)**: given an output realization
intertwiner `(Π₁, Π₂, θ₁, θ₂)` and a continuous input `u`, `(u, y)` is a global input-output
trajectory of the plant `(A, b, cᵀ)` if and only if `(u, y)` is a global input-output trajectory
of the non-minimal observer realization `(F_of, G_of, C_of)`. -/
theorem lemma_i_o_equivalence_output {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    {u y : ℝ → Fin 1 → ℝ} (hu : Continuous u) :
    IsInputOutputTrajectory A (Matrix.replicateCol (Fin 1) b)
        (Matrix.replicateRow (Fin 1) c) u y ↔
      IsInputOutputTrajectory (outputFilterF Lam ell theta1 theta2)
        (outputFilterG ell) (outputFilterC theta1 theta2) u y := by
  let Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols Pi1 Pi2
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hx' : IsInputStateTrajectory A (Pi * outputFilterG ell) u x := by
      rwa [hPi.intertwine_G]
    obtain ⟨zeta, hzeta, hPizeta⟩ :=
      exists_kalmanObservable_lift hPi.surjective_mulVec hPi.intertwine_F hu hx'
    refine ⟨zeta, hzeta, fun t ↦ ?_⟩
    rw [hxy t, hPi.intertwine_C, ← Matrix.mulVec_mulVec, hPizeta t]
  · rintro ⟨zeta, hzeta, hzetay⟩
    refine ⟨fun t ↦ Pi *ᵥ zeta t, outputFilter_proj_isInputStateTrajectory hPi hzeta, fun t ↦ ?_⟩
    rw [hzetay t, hPi.intertwine_C, ← Matrix.mulVec_mulVec]

/-- **Lemma 4 (`\label{lemma:i_o_equivalence_output}`, on `[0, T]`)**: given an output realization
intertwiner `(Π₁, Π₂, θ₁, θ₂)`, `0 ≤ T`, and an input `u` continuous on `[0, T]`, `(u, y)` is an
input-output trajectory on `[0, T]` of the plant `(A, b, cᵀ)` if and only if `(u, y)` is an
input-output trajectory on `[0, T]` of the non-minimal observer realization `(F_of, G_of, C_of)`. -/
theorem lemma_i_o_equivalence_output_on {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2)
    {u y : ℝ → Fin 1 → ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    IsInputOutputTrajectoryOn T A (Matrix.replicateCol (Fin 1) b)
        (Matrix.replicateRow (Fin 1) c) u y ↔
      IsInputOutputTrajectoryOn T (outputFilterF Lam ell theta1 theta2)
        (outputFilterG ell) (outputFilterC theta1 theta2) u y := by
  let Pi : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromCols Pi1 Pi2
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hx' : IsInputStateTrajectoryOn T A (Pi * outputFilterG ell) u x := by
      rwa [hPi.intertwine_G]
    obtain ⟨zeta, hzeta, hPizeta⟩ :=
      exists_kalmanObservable_lift_on hT hPi.surjective_mulVec hPi.intertwine_F hu hx'
    refine ⟨zeta, hzeta, fun t ht ↦ ?_⟩
    rw [hxy t ht, hPi.intertwine_C, ← Matrix.mulVec_mulVec, hPizeta t ht]
  · rintro ⟨zeta, hzeta, hzetay⟩
    refine ⟨fun t ↦ Pi *ᵥ zeta t, outputFilter_proj_isInputStateTrajectoryOn hPi hzeta,
      fun t ht ↦ ?_⟩
    rw [hzetay t ht, hPi.intertwine_C, ← Matrix.mulVec_mulVec]

end InputOutputEquivalence

/-! ### 4. Controllability of the Non-Minimal Realization -/

section RealizationControllability

private lemma not_isUnit_det_of_mulVec_eq_zero {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} {v : Fin n → K} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    ¬ IsUnit M.det := by
  intro hunit
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hunit)
  exact hv (hinj (hMv.trans (Matrix.mulVec_zero M).symm))

private lemma exists_ne_zero_mulVec_eq_zero_of_not_isUnit_det {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hnot : ¬ IsUnit M.det) :
    ∃ v : Fin n → K, v ≠ 0 ∧ M *ᵥ v = 0 := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    exact hall v hv0 hv
  exact hnot ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))

private lemma exists_poly_eq_of_commute_of_isControllable {n : ℕ}
    {Lam P : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    (hctrlLam : Lam.IsControllable (Matrix.replicateCol (Fin 1) ell))
    (hcomm : P * Lam = Lam * P) :
    ∃ p : Polynomial ℝ, P = Polynomial.aeval Lam p := by
  obtain ⟨p, hp⟩ := surjective_aeval_mulVec_of_isControllable hctrlLam (P *ᵥ ell)
  refine ⟨p, ?_⟩
  let D : Matrix (Fin n) (Fin n) ℝ := P - Polynomial.aeval Lam p
  have haeval_comm : Polynomial.aeval Lam p * Lam = Lam * Polynomial.aeval Lam p := by
    calc
      Polynomial.aeval Lam p * Lam
          = Polynomial.aeval Lam p * Polynomial.aeval Lam (Polynomial.X : Polynomial ℝ) := by
            rw [Polynomial.aeval_X]
      _ = Polynomial.aeval Lam (p * Polynomial.X) := (map_mul _ _ _).symm
      _ = Polynomial.aeval Lam (Polynomial.X * p) := by rw [mul_comm]
      _ = Polynomial.aeval Lam (Polynomial.X : Polynomial ℝ) * Polynomial.aeval Lam p :=
            map_mul _ _ _
      _ = Lam * Polynomial.aeval Lam p := by rw [Polynomial.aeval_X]
  have hD_comm : D * Lam = Lam * D := by
    dsimp [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, hcomm, haeval_comm]
  have hD_ell : D *ᵥ ell = 0 := by
    dsimp [D]
    rw [Matrix.sub_mulVec, hp, sub_self]
  have hD_pow : ∀ k : ℕ, (D * (Lam ^ k * Matrix.replicateCol (Fin 1) ell)) = 0 := by
    intro k
    induction k with
    | zero =>
      ext i j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hD_ell i
    | succ k ih =>
      calc
        D * (Lam ^ (k + 1) * Matrix.replicateCol (Fin 1) ell)
            = (D * Lam) * (Lam ^ k * Matrix.replicateCol (Fin 1) ell) := by
              rw [pow_succ', Matrix.mul_assoc Lam (Lam ^ k) _, Matrix.mul_assoc]
        _ = Lam * (D * (Lam ^ k * Matrix.replicateCol (Fin 1) ell)) := by
              rw [hD_comm, Matrix.mul_assoc]
        _ = 0 := by rw [ih, Matrix.mul_zero]
  have hsub : Lam.reachableSubmodule (Matrix.replicateCol (Fin 1) ell) ≤
      LinearMap.ker D.mulVecLin := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨v, rfl⟩
    change D *ᵥ ((Lam ^ k * Matrix.replicateCol (Fin 1) ell) *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hD_pow k, Matrix.zero_mulVec]
  rw [Matrix.isControllable_iff] at hctrlLam
  rw [hctrlLam] at hsub
  ext i j
  have hcol : D *ᵥ (Pi.single j (1 : ℝ)) = 0 :=
    hsub (Submodule.mem_top : Pi.single j (1 : ℝ) ∈ (⊤ : Submodule ℝ (Fin n → ℝ)))
  have hij := congrFun hcol i
  simp only [D, Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
  exact sub_eq_zero.mp hij

private lemma dotProduct_transpose_mulVec_complex {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (q v : Fin n → ℂ) :
    (Mᵀ *ᵥ q) ⬝ᵥ v = q ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Lemma 5 (`\label{lemma:ctrb_output}`, `\eqref{eq:AB_filter_output}`)**: under Assumption
`\ref{hyp:ctrb_obs}` and the hypotheses and intertwining matrices of Lemma `\ref{lemma:Pi}`, the
non-minimal observer realization pair `(outputFilterF Lam ell theta1 theta2, outputFilterG ell)` is
controllable. -/
theorem lemma_ctrb_output {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b c : Fin n → ℝ}
    {Lam : Matrix (Fin n) (Fin n) ℝ} {ell : Fin n → ℝ}
    {Pi1 Pi2 : Matrix (Fin n) (Fin n) ℝ} {theta1 theta2 : Fin n → ℝ}
    (hctrlA : A.IsControllable (Matrix.replicateCol (Fin 1) b))
    (hobsA : A.IsObservable (Matrix.replicateRow (Fin 1) c))
    (hctrlLam : Lam.IsControllable (Matrix.replicateCol (Fin 1) ell))
    (hPi : IsOutputRealizationIntertwiner A b c Lam ell Pi1 Pi2 theta1 theta2) :
    (outputFilterF Lam ell theta1 theta2).IsControllable (outputFilterG ell) := by
  obtain ⟨H, hH_det, hHLam⟩ := hPi.exists_similar
  have hH_inv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  let L_obs : Fin n → ℝ := Pi1 *ᵥ ell
  let A_tilde : Matrix (Fin n) (Fin n) ℝ := A - Matrix.vecMulVec L_obs c
  have hHLam_mul : H * Lam = A_tilde * H := by
    calc
      H * Lam = (H * Lam * H⁻¹) * H := by
        rw [Matrix.mul_assoc (H * Lam) H⁻¹ H, hH_inv, Matrix.mul_one]
      _ = A_tilde * H := by rw [hHLam]
  have hPi2_ell : Pi2 *ᵥ ell = b := by
    have hG := hPi.intertwine_G
    rw [fromCols_mul_outputFilterG] at hG
    ext i
    simpa using congrFun (congrFun hG i) 0
  have htheta1 : theta1 = Pi1ᵀ *ᵥ c := by
    have hC := hPi.intertwine_C
    rw [replicateRow_mul_fromCols] at hC
    ext j
    simpa [outputFilterC] using congrFun (congrFun hC 0) (Sum.inl j)
  have htheta2 : theta2 = Pi2ᵀ *ᵥ c := by
    have hC := hPi.intertwine_C
    rw [replicateRow_mul_fromCols] at hC
    ext j
    simpa [outputFilterC] using congrFun (congrFun hC 0) (Sum.inr j)
  have hPi1_Lam : Pi1 * Lam = A_tilde * Pi1 := by
    have hF := hPi.intertwine_F
    rw [fromCols_mul_outputFilterF] at hF
    have h1 : Pi1 * (Lam + Matrix.vecMulVec ell theta1) = A * Pi1 := by
      ext i j
      simpa using congrFun (congrFun hF i) (Sum.inl j)
    rw [Matrix.mul_add, mul_vecMulVec_real] at h1
    change Pi1 * Lam + Matrix.vecMulVec L_obs theta1 = A * Pi1 at h1
    rw [htheta1, ← vecMulVec_mul_real] at h1
    dsimp [A_tilde]
    rw [Matrix.sub_mul]
    exact eq_sub_of_add_eq h1
  have hPi2_Lam : Pi2 * Lam = A_tilde * Pi2 := by
    have hF := hPi.intertwine_F
    rw [fromCols_mul_outputFilterF] at hF
    have h2 : Pi1 * Matrix.vecMulVec ell theta2 + Pi2 * Lam = A * Pi2 := by
      ext i j
      simpa using congrFun (congrFun hF i) (Sum.inr j)
    rw [mul_vecMulVec_real] at h2
    change Matrix.vecMulVec L_obs theta2 + Pi2 * Lam = A * Pi2 at h2
    rw [htheta2, ← vecMulVec_mul_real, add_comm] at h2
    dsimp [A_tilde]
    rw [Matrix.sub_mul]
    exact eq_sub_of_add_eq h2
  rw [Matrix.isControllable_real_iff_pbh]
  intro μ w hw_ne hwF hwG
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map φ
  let Atℂ : Matrix (Fin n) (Fin n) ℂ := A_tilde.map φ
  let Lamℂ : Matrix (Fin n) (Fin n) ℂ := Lam.map φ
  let Pi1ℂ : Matrix (Fin n) (Fin n) ℂ := Pi1.map φ
  let Pi2ℂ : Matrix (Fin n) (Fin n) ℂ := Pi2.map φ
  let Hℂ : Matrix (Fin n) (Fin n) ℂ := H.map φ
  let Hinvℂ : Matrix (Fin n) (Fin n) ℂ := H⁻¹.map φ
  let bℂ : Fin n → ℂ := fun i ↦ φ (b i)
  let cℂ : Fin n → ℂ := fun i ↦ φ (c i)
  let ellℂ : Fin n → ℂ := fun i ↦ φ (ell i)
  let Lℂ : Fin n → ℂ := fun i ↦ φ (L_obs i)
  let w1 : Fin n → ℂ := fun i ↦ w (Sum.inl i)
  let w2 : Fin n → ℂ := fun i ↦ w (Sum.inr i)
  have hw2_ell : ellℂ ⬝ᵥ w2 = 0 := by
    have h0 := congrFun hwG 0
    simp only [outputFilterG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.transpose_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.replicateCol_apply, Pi.zero_apply] at h0
    simpa [ellℂ, w2, φ, Matrix.mulVec, dotProduct] using h0
  have hw1_eq : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ) *ᵥ w1 =
      (ellℂ ⬝ᵥ w1) • (Pi1ℂᵀ *ᵥ cℂ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    ext i
    have hi := congrFun hwF (Sum.inl i)
    simp only [outputFilterF, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.zero_apply, map_add, map_mul, map_sum, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul, htheta1] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.map_apply, Lamℂ, Pi1ℂ, cℂ, ellℂ, w1, φ]
    have hsum :
        ∑ j : Fin n, ((algebraMap ℝ ℂ) (Lam j i) +
            (algebraMap ℝ ℂ) (ell j) * ∑ r : Fin n, (algebraMap ℝ ℂ) (Pi1 r i) *
              (algebraMap ℝ ℂ) (c r)) * w (Sum.inl j) =
          (∑ j : Fin n, (algebraMap ℝ ℂ) (Lam j i) * w (Sum.inl j)) +
            (∑ j : Fin n, (algebraMap ℝ ℂ) (ell j) * w (Sum.inl j)) *
              (∑ r : Fin n, (algebraMap ℝ ℂ) (Pi1 r i) * (algebraMap ℝ ℂ) (c r)) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum] at hi
    linear_combination -hi
  have hw2_eq : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ) *ᵥ w2 =
      (ellℂ ⬝ᵥ w1) • (Pi2ℂᵀ *ᵥ cℂ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    ext i
    have hi := congrFun hwF (Sum.inr i)
    simp only [outputFilterF, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.vecMulVec_apply, map_mul, map_sum,
      Pi.smul_apply, smul_eq_mul, htheta2] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.map_apply, Lamℂ, Pi2ℂ, cℂ, ellℂ, w1, w2, φ]
    have hsum :
        ∑ j : Fin n, ((algebraMap ℝ ℂ) (ell j) *
            ∑ r : Fin n, (algebraMap ℝ ℂ) (Pi2 r i) * (algebraMap ℝ ℂ) (c r)) *
              w (Sum.inl j) =
          (∑ j : Fin n, (algebraMap ℝ ℂ) (ell j) * w (Sum.inl j)) *
            (∑ r : Fin n, (algebraMap ℝ ℂ) (Pi2 r i) * (algebraMap ℝ ℂ) (c r)) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum] at hi
    linear_combination -hi
  by_cases halpha : ellℂ ⬝ᵥ w1 = 0
  · have hw1_eig : (Lamᵀ.map φ) *ᵥ w1 = μ • w1 := by
      have h0 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ) *ᵥ w1 = 0 := by
        rw [hw1_eq, halpha, zero_smul]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
      have ht : Lamᵀ.map φ = Lamℂᵀ := by
        ext i j
        simp [Lamℂ]
      rw [ht]
      exact h0.symm
    have hw2_eig : (Lamᵀ.map φ) *ᵥ w2 = μ • w2 := by
      have h0 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ) *ᵥ w2 = 0 := by
        rw [hw2_eq, halpha, zero_smul]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
      have ht : Lamᵀ.map φ = Lamℂᵀ := by
        ext i j
        simp [Lamℂ]
      rw [ht]
      exact h0.symm
    have hw1_zero : w1 = 0 := by
      by_contra hw1_ne
      have hB := Matrix.isControllable_real_iff_pbh.mp hctrlLam μ w1 hw1_ne hw1_eig
      apply hB
      ext i
      fin_cases i
      simpa [ellℂ, w1, φ, Matrix.mulVec, dotProduct] using halpha
    have hw2_zero : w2 = 0 := by
      by_contra hw2_ne
      have hB := Matrix.isControllable_real_iff_pbh.mp hctrlLam μ w2 hw2_ne hw2_eig
      apply hB
      ext i
      fin_cases i
      simpa [ellℂ, w2, φ, Matrix.mulVec, dotProduct] using hw2_ell
    apply hw_ne
    ext (i | i)
    · exact congrFun hw1_zero i
    · exact congrFun hw2_zero i
  · set α : ℂ := ellℂ ⬝ᵥ w1
    let w1' : Fin n → ℂ := α⁻¹ • w1
    let w2' : Fin n → ℂ := α⁻¹ • w2
    have hw1'_ell : ellℂ ⬝ᵥ w1' = 1 := by
      simp only [w1', dotProduct_smul, smul_eq_mul, α, inv_mul_cancel₀ halpha]
    have hw2'_ell : ellℂ ⬝ᵥ w2' = 0 := by
      simp only [w2', dotProduct_smul, smul_eq_mul, hw2_ell, mul_zero]
    have hw1'_eq : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ) *ᵥ w1' = Pi1ℂᵀ *ᵥ cℂ := by
      dsimp [w1']
      rw [Matrix.mulVec_smul, hw1_eq, smul_smul, inv_mul_cancel₀ halpha, one_smul]
    have hw2'_eq : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ) *ᵥ w2' = Pi2ℂᵀ *ᵥ cℂ := by
      dsimp [w2']
      rw [Matrix.mulVec_smul, hw2_eq, smul_smul, inv_mul_cancel₀ halpha, one_smul]
    have hPi1ℂ_Lam : Pi1ℂ * Lamℂ = Atℂ * Pi1ℂ := by
      have hm := congrArg (fun M ↦ M.map φ) hPi1_Lam
      simpa [Pi1ℂ, Lamℂ, Atℂ, Matrix.map_mul] using hm
    have hPi2ℂ_Lam : Pi2ℂ * Lamℂ = Atℂ * Pi2ℂ := by
      have hm := congrArg (fun M ↦ M.map φ) hPi2_Lam
      simpa [Pi2ℂ, Lamℂ, Atℂ, Matrix.map_mul] using hm
    have hPi1ℂ_ell : Pi1ℂ *ᵥ ellℂ = Lℂ := by
      ext i
      simp [Pi1ℂ, ellℂ, Lℂ, L_obs, Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hPi2ℂ_ell : Pi2ℂ *ᵥ ellℂ = bℂ := by
      ext i
      have hi := congrArg φ (congrFun hPi2_ell i)
      simpa [Pi2ℂ, ellℂ, bℂ, Matrix.mulVec, dotProduct, map_sum, map_mul] using hi
    have hA_sub : ∀ v : Fin n → ℂ,
        (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ) *ᵥ v =
          (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Atℂ) *ᵥ v - (cℂ ⬝ᵥ v) • Lℂ := by
      intro v
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Aℂ, Atℂ, A_tilde, Matrix.map_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
        map_sub, map_mul, cℂ, Lℂ, φ]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
      rw [← Finset.mul_sum]
      ring
    let M_Lam : Matrix (Fin n) (Fin n) ℂ := μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂ
    by_cases hM_unit : IsUnit M_Lam.det
    · let x : Fin n → ℂ := M_Lam⁻¹ *ᵥ ellℂ
      have hx : M_Lam *ᵥ x = ellℂ := by
        dsimp [x]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_Lam hM_unit, Matrix.one_mulVec]
      let r : Fin n → ℂ := Pi2ℂ *ᵥ x
      let s : Fin n → ℂ := Pi1ℂ *ᵥ x
      have hr_c : cℂ ⬝ᵥ r = 0 := by
        calc
          cℂ ⬝ᵥ (Pi2ℂ *ᵥ x) = (Pi2ℂᵀ *ᵥ cℂ) ⬝ᵥ x :=
            (dotProduct_transpose_mulVec_complex Pi2ℂ cℂ x).symm
          _ = (M_Lamᵀ *ᵥ w2') ⬝ᵥ x := by
            have hMT : M_Lamᵀ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ := by
              simp [M_Lam, Matrix.transpose_sub, Matrix.transpose_smul]
            rw [hMT, hw2'_eq]
          _ = w2' ⬝ᵥ (M_Lam *ᵥ x) := dotProduct_transpose_mulVec_complex M_Lam w2' x
          _ = ellℂ ⬝ᵥ w2' := by rw [hx, dotProduct_comm]
          _ = 0 := hw2'_ell
      have hs_c : cℂ ⬝ᵥ s = 1 := by
        calc
          cℂ ⬝ᵥ (Pi1ℂ *ᵥ x) = (Pi1ℂᵀ *ᵥ cℂ) ⬝ᵥ x :=
            (dotProduct_transpose_mulVec_complex Pi1ℂ cℂ x).symm
          _ = (M_Lamᵀ *ᵥ w1') ⬝ᵥ x := by
            have hMT : M_Lamᵀ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ := by
              simp [M_Lam, Matrix.transpose_sub, Matrix.transpose_smul]
            rw [hMT, hw1'_eq]
          _ = w1' ⬝ᵥ (M_Lam *ᵥ x) := dotProduct_transpose_mulVec_complex M_Lam w1' x
          _ = ellℂ ⬝ᵥ w1' := by rw [hx, dotProduct_comm]
          _ = 1 := hw1'_ell
      have hPi1_M : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Atℂ) * Pi1ℂ = Pi1ℂ * M_Lam := by
        dsimp [M_Lam]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hPi1ℂ_Lam]
      have hPi2_M : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Atℂ) * Pi2ℂ = Pi2ℂ * M_Lam := by
        dsimp [M_Lam]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hPi2ℂ_Lam]
      have hr_eq : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ) *ᵥ r = bℂ := by
        rw [hA_sub r, hr_c, zero_smul, sub_zero]
        dsimp [r]
        rw [Matrix.mulVec_mulVec, hPi2_M, ← Matrix.mulVec_mulVec, hx, hPi2ℂ_ell]
      have hs_eq : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ) *ᵥ s = 0 := by
        rw [hA_sub s, hs_c, one_smul]
        dsimp [s]
        rw [Matrix.mulVec_mulVec, hPi1_M, ← Matrix.mulVec_mulVec, hx, hPi1ℂ_ell, sub_self]
      have hs_ne : s ≠ 0 := by
        intro hs0
        rw [hs0, dotProduct_zero] at hs_c
        exact zero_ne_one hs_c
      have hMA_not_unit : ¬ IsUnit (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ).det :=
        not_isUnit_det_of_mulVec_eq_zero hs_ne hs_eq
      have hMAT_not_unit : ¬ IsUnit (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂᵀ).det := by
        have htr : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ)ᵀ =
            μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂᵀ := by
          simp [Matrix.transpose_sub, Matrix.transpose_smul]
        rwa [← Matrix.det_transpose, htr] at hMA_not_unit
      obtain ⟨z, hz_ne, hz_eq⟩ := exists_ne_zero_mulVec_eq_zero_of_not_isUnit_det hMAT_not_unit
      have hz_eig : (Aᵀ.map φ) *ᵥ z = μ • z := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hz_eq
        have ht : Aᵀ.map φ = Aℂᵀ := by
          ext i j
          simp [Aℂ]
        rw [ht]
        exact hz_eq.symm
      have hzb : bℂ ⬝ᵥ z = 0 := by
        calc
          bℂ ⬝ᵥ z = ((μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ) *ᵥ r) ⬝ᵥ z := by rw [hr_eq]
          _ = z ⬝ᵥ ((μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ) *ᵥ r) := dotProduct_comm _ _
          _ = ((μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ)ᵀ *ᵥ z) ⬝ᵥ r :=
            (dotProduct_transpose_mulVec_complex _ z r).symm
          _ = ((μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂᵀ) *ᵥ z) ⬝ᵥ r := by
            simp [Matrix.transpose_sub, Matrix.transpose_smul]
          _ = 0 := by rw [hz_eq, zero_dotProduct]
      have hB := Matrix.isControllable_real_iff_pbh.mp hctrlA μ z hz_ne hz_eig
      apply hB
      ext i
      fin_cases i
      simpa [bℂ, φ, Matrix.mulVec, dotProduct] using hzb
    · obtain ⟨y, hy_ne, hy_eq⟩ := exists_ne_zero_mulVec_eq_zero_of_not_isUnit_det hM_unit
      have hy_eig : Lamℂ *ᵥ y = μ • y := by
        dsimp [M_Lam] at hy_eq
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hy_eq
        exact hy_eq.symm
      have hPi1y_c : cℂ ⬝ᵥ (Pi1ℂ *ᵥ y) = 0 := by
        calc
          cℂ ⬝ᵥ (Pi1ℂ *ᵥ y) = (Pi1ℂᵀ *ᵥ cℂ) ⬝ᵥ y :=
            (dotProduct_transpose_mulVec_complex Pi1ℂ cℂ y).symm
          _ = (M_Lamᵀ *ᵥ w1') ⬝ᵥ y := by
            have hMT : M_Lamᵀ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ := by
              simp [M_Lam, Matrix.transpose_sub, Matrix.transpose_smul]
            rw [hMT, hw1'_eq]
          _ = w1' ⬝ᵥ (M_Lam *ᵥ y) := dotProduct_transpose_mulVec_complex M_Lam w1' y
          _ = 0 := by rw [hy_eq, dotProduct_zero]
      have hPi2y_c : cℂ ⬝ᵥ (Pi2ℂ *ᵥ y) = 0 := by
        calc
          cℂ ⬝ᵥ (Pi2ℂ *ᵥ y) = (Pi2ℂᵀ *ᵥ cℂ) ⬝ᵥ y :=
            (dotProduct_transpose_mulVec_complex Pi2ℂ cℂ y).symm
          _ = (M_Lamᵀ *ᵥ w2') ⬝ᵥ y := by
            have hMT : M_Lamᵀ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ := by
              simp [M_Lam, Matrix.transpose_sub, Matrix.transpose_smul]
            rw [hMT, hw2'_eq]
          _ = w2' ⬝ᵥ (M_Lam *ᵥ y) := dotProduct_transpose_mulVec_complex M_Lam w2' y
          _ = 0 := by rw [hy_eq, dotProduct_zero]
      have hobsAt : A_tilde.IsObservable (Matrix.replicateRow (Fin 1) c) := by
        have hAt_eq : A_tilde = A + Matrix.replicateCol (Fin 1) (-L_obs) *
            Matrix.replicateRow (Fin 1) c := by
          ext i j
          simp [A_tilde, Matrix.mul_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
        rw [hAt_eq]
        exact (Matrix.isObservable_add_mul_iff (Matrix.replicateCol (Fin 1) (-L_obs))).mpr hobsA
      have hPi1y_zero : Pi1ℂ *ᵥ y = 0 := by
        by_contra hne
        have heig : Atℂ *ᵥ (Pi1ℂ *ᵥ y) = μ • (Pi1ℂ *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, ← hPi1ℂ_Lam, ← Matrix.mulVec_mulVec, hy_eig, Matrix.mulVec_smul]
        have hC := Matrix.isObservable_real_iff_pbh.mp hobsAt μ (Pi1ℂ *ᵥ y) hne heig
        apply hC
        ext i
        fin_cases i
        simpa [cℂ, φ, Matrix.mulVec, dotProduct] using hPi1y_c
      have hPi2y_zero : Pi2ℂ *ᵥ y = 0 := by
        by_contra hne
        have heig : Atℂ *ᵥ (Pi2ℂ *ᵥ y) = μ • (Pi2ℂ *ᵥ y) := by
          rw [Matrix.mulVec_mulVec, ← hPi2ℂ_Lam, ← Matrix.mulVec_mulVec, hy_eig, Matrix.mulVec_smul]
        have hC := Matrix.isObservable_real_iff_pbh.mp hobsAt μ (Pi2ℂ *ᵥ y) hne heig
        apply hC
        ext i
        fin_cases i
        simpa [cℂ, φ, Matrix.mulVec, dotProduct] using hPi2y_c
      let P1 : Matrix (Fin n) (Fin n) ℝ := H⁻¹ * Pi1
      let P2 : Matrix (Fin n) (Fin n) ℝ := H⁻¹ * Pi2
      have hHinvAt : H⁻¹ * A_tilde = Lam * H⁻¹ := by
        calc
          H⁻¹ * A_tilde = H⁻¹ * (A_tilde * (H * H⁻¹)) := by rw [hHH_inv, Matrix.mul_one]
          _ = H⁻¹ * ((A_tilde * H) * H⁻¹) := by rw [Matrix.mul_assoc A_tilde H H⁻¹]
          _ = H⁻¹ * ((H * Lam) * H⁻¹) := by rw [← hHLam_mul]
          _ = (H⁻¹ * H) * (Lam * H⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Lam * H⁻¹ := by rw [hH_inv, Matrix.one_mul]
      have hP1_comm : P1 * Lam = Lam * P1 := by
        dsimp [P1]
        rw [Matrix.mul_assoc, hPi1_Lam, ← Matrix.mul_assoc, hHinvAt, Matrix.mul_assoc]
      have hP2_comm : P2 * Lam = Lam * P2 := by
        dsimp [P2]
        rw [Matrix.mul_assoc, hPi2_Lam, ← Matrix.mul_assoc, hHinvAt, Matrix.mul_assoc]
      obtain ⟨p, hp⟩ := exists_poly_eq_of_commute_of_isControllable hctrlLam hP1_comm
      obtain ⟨q, hq⟩ := exists_poly_eq_of_commute_of_isControllable hctrlLam hP2_comm
      have haeval_map (r : Polynomial ℝ) :
          (Polynomial.aeval Lam r).map φ = Polynomial.aeval Lamℂ (r.map φ) := by
        let ψ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := φ.mapMatrix
        change ψ (Polynomial.aeval Lam r) = Polynomial.aeval (ψ Lam) (r.map φ)
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.map_add, map_add, map_add, ih₁, ih₂]
        | monomial k a =>
          rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ψ.map_mul, ψ.map_pow]
          congr 1
          ext i j
          simp [ψ, Matrix.smul_apply, Matrix.one_apply, apply_ite φ]
      have haeval_eig (r : Polynomial ℝ) :
          ((Polynomial.aeval Lam r).map φ) *ᵥ y =
            (Polynomial.eval μ (r.map φ)) • y := by
        rw [haeval_map r]
        induction r.map φ using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.eval_add, Matrix.add_mulVec, ih₁, ih₂, add_smul]
        | monomial k a =>
          have hpow : (Lamℂ ^ k) *ᵥ y = (μ ^ k) • y := by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, hy_eig,
                smul_smul, mul_comm, pow_succ']
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.one_mul, Matrix.smul_mulVec, hpow, smul_smul, Polynomial.eval_monomial]
      have hp_root : Polynomial.eval μ (p.map φ) = 0 := by
        have hP1y : (P1.map φ) *ᵥ y = 0 := by
          have hm : P1.map φ = Hinvℂ * Pi1ℂ := by simp [P1, Hinvℂ, Pi1ℂ]
          rw [hm, ← Matrix.mulVec_mulVec, hPi1y_zero, Matrix.mulVec_zero]
        rw [hp, haeval_eig p] at hP1y
        exact (smul_eq_zero.mp hP1y).resolve_right hy_ne
      have hq_root : Polynomial.eval μ (q.map φ) = 0 := by
        have hP2y : (P2.map φ) *ᵥ y = 0 := by
          have hm : P2.map φ = Hinvℂ * Pi2ℂ := by simp [P2, Hinvℂ, Pi2ℂ]
          rw [hm, ← Matrix.mulVec_mulVec, hPi2y_zero, Matrix.mulVec_zero]
        rw [hq, haeval_eig q] at hP2y
        exact (smul_eq_zero.mp hP2y).resolve_right hy_ne
      have hMT_not_unit : ¬ IsUnit M_Lamᵀ.det := by
        rwa [Matrix.det_transpose]
      obtain ⟨u, hu_ne, hu_eq⟩ := exists_ne_zero_mulVec_eq_zero_of_not_isUnit_det hMT_not_unit
      have hu_eig : Lamℂᵀ *ᵥ u = μ • u := by
        have hMT : M_Lamᵀ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Lamℂᵀ := by
          simp [M_Lam, Matrix.transpose_sub, Matrix.transpose_smul]
        rw [hMT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu_eq
        exact hu_eq.symm
      have haeval_eigT (r : Polynomial ℝ) :
          ((Polynomial.aeval Lam r).map φ)ᵀ *ᵥ u =
            (Polynomial.eval μ (r.map φ)) • u := by
        rw [haeval_map r]
        induction r.map φ using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, Polynomial.eval_add, Matrix.transpose_add, Matrix.add_mulVec, ih₁, ih₂,
            add_smul]
        | monomial k a =>
          have hpow : (Lamℂᵀ ^ k) *ᵥ u = (μ ^ k) • u := by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, hu_eig,
                smul_smul, mul_comm, pow_succ']
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
            Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_pow, Matrix.smul_mulVec,
            hpow, smul_smul, Polynomial.eval_monomial]
      have hP1u : (P1.map φ)ᵀ *ᵥ u = 0 := by
        rw [hp, haeval_eigT p, hp_root, zero_smul]
      have hP2u : (P2.map φ)ᵀ *ᵥ u = 0 := by
        rw [hq, haeval_eigT q, hq_root, zero_smul]
      let z : Fin n → ℂ := Hinvℂᵀ *ᵥ u
      have hz_ne : z ≠ 0 := by
        intro hz0
        have hHinvℂ_Hℂ : Hinvℂ * Hℂ = 1 := by
          have hm := congrArg (fun M ↦ M.map φ) hH_inv
          simpa [Hinvℂ, Hℂ, Matrix.map_mul, Matrix.map_one] using hm
        have hu0 : u = 0 := by
          calc
            u = ((Hinvℂ * Hℂ)ᵀ) *ᵥ u := by rw [hHinvℂ_Hℂ, Matrix.transpose_one, Matrix.one_mulVec]
            _ = Hℂᵀ *ᵥ z := by
              dsimp [z]
              rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hz0, Matrix.mulVec_zero]
        exact hu_ne hu0
      have hL_z : Lℂ ⬝ᵥ z = 0 := by
        calc
          Lℂ ⬝ᵥ (Hinvℂᵀ *ᵥ u) = (Pi1ℂ *ᵥ ellℂ) ⬝ᵥ (Hinvℂᵀ *ᵥ u) := by rw [hPi1ℂ_ell]
          _ = (Hinvℂᵀ *ᵥ u) ⬝ᵥ (Pi1ℂ *ᵥ ellℂ) := dotProduct_comm _ _
          _ = u ⬝ᵥ (Hinvℂ *ᵥ (Pi1ℂ *ᵥ ellℂ)) :=
            dotProduct_transpose_mulVec_complex Hinvℂ u (Pi1ℂ *ᵥ ellℂ)
          _ = u ⬝ᵥ ((P1.map φ) *ᵥ ellℂ) := by
            have hm : P1.map φ = Hinvℂ * Pi1ℂ := by simp [P1, Hinvℂ, Pi1ℂ]
            rw [Matrix.mulVec_mulVec, ← hm]
          _ = ((P1.map φ)ᵀ *ᵥ u) ⬝ᵥ ellℂ :=
            (dotProduct_transpose_mulVec_complex (P1.map φ) u ellℂ).symm
          _ = 0 := by rw [hP1u, zero_dotProduct]
      have hb_z : bℂ ⬝ᵥ z = 0 := by
        calc
          bℂ ⬝ᵥ (Hinvℂᵀ *ᵥ u) = (Pi2ℂ *ᵥ ellℂ) ⬝ᵥ (Hinvℂᵀ *ᵥ u) := by rw [hPi2ℂ_ell]
          _ = (Hinvℂᵀ *ᵥ u) ⬝ᵥ (Pi2ℂ *ᵥ ellℂ) := dotProduct_comm _ _
          _ = u ⬝ᵥ (Hinvℂ *ᵥ (Pi2ℂ *ᵥ ellℂ)) :=
            dotProduct_transpose_mulVec_complex Hinvℂ u (Pi2ℂ *ᵥ ellℂ)
          _ = u ⬝ᵥ ((P2.map φ) *ᵥ ellℂ) := by
            have hm : P2.map φ = Hinvℂ * Pi2ℂ := by simp [P2, Hinvℂ, Pi2ℂ]
            rw [Matrix.mulVec_mulVec, ← hm]
          _ = ((P2.map φ)ᵀ *ᵥ u) ⬝ᵥ ellℂ :=
            (dotProduct_transpose_mulVec_complex (P2.map φ) u ellℂ).symm
          _ = 0 := by rw [hP2u, zero_dotProduct]
      have hAt_z : Atℂᵀ *ᵥ z = μ • z := by
        have hcommT : Atℂᵀ * Hinvℂᵀ = Hinvℂᵀ * Lamℂᵀ := by
          have hm := congrArg (fun M ↦ M.map φ) hHinvAt
          have hm' : Hinvℂ * Atℂ = Lamℂ * Hinvℂ := by
            simpa [Hinvℂ, Atℂ, Lamℂ, Matrix.map_mul] using hm
          rw [← Matrix.transpose_mul, hm', Matrix.transpose_mul]
        dsimp [z]
        rw [Matrix.mulVec_mulVec, hcommT, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul]
      have hA_z : (Aᵀ.map φ) *ᵥ z = μ • z := by
        have hdecomp : (Aᵀ.map φ) *ᵥ z = Atℂᵀ *ᵥ z + (Lℂ ⬝ᵥ z) • cℂ := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
            Atℂ, A_tilde, Matrix.sub_apply, Matrix.vecMulVec_apply, map_sub, map_mul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Lℂ, cℂ, φ]
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_right_comm,
            sub_add_cancel]
        rw [hdecomp, hAt_z, hL_z, zero_smul, add_zero]
      have hB := Matrix.isControllable_real_iff_pbh.mp hctrlA μ z hz_ne hA_z
      apply hB
      ext i
      fin_cases i
      simpa [bℂ, φ, Matrix.mulVec, dotProduct] using hb_z

end RealizationControllability

end Papers.arxiv_2410_24167
