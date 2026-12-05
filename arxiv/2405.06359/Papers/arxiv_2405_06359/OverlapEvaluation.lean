module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Bin Xu, Zhu-Jun Zheng, Zheng Zheng,
   "Quantum Krylov-Subspace Method Based Linear Solver", arXiv:2405.06359,
   https://arxiv.org/abs/2405.06359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2405_06359.KrylovMethod

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hadamard-Test Overlap Circuit and Finite-Difference Evaluation for `arXiv:2405.06359`

This module formalizes Section 2.2 (`\label{2.2}`, `main.tex:134-182`) of Rui-Bin Xu, Zhu-Jun
Zheng, and Zheng Zheng, *Quantum Krylov-Subspace Method Based Linear Solver* (`arXiv:2405.06359`):
the Hadamard-test quantum circuit (Figure 2, `main.tex:177-182`) and the finite-difference
approximation of the matrix elements $\bra{\phi_{n'}} \mathcal{H} \ket{\phi_n}$
(`main.tex:139-175`).

## Main definitions

* `Papers.arxiv_2405_06359.ctrlMatrix`: single-ancilla controlled operator
  $\ket{0}\bra{0} \otimes I + \ket{1}\bra{1} \otimes U$.
* `Papers.arxiv_2405_06359.phaseSdgMatrix`: $S^\dagger = \mathrm{diag}(1, -i)$ phase gate
  activated inside the dashed box of Figure 2 (`main.tex:180`).
* `Papers.arxiv_2405_06359.hadamardTestRealState` and
  `Papers.arxiv_2405_06359.hadamardTestImagState`: output states of the real- and
  imaginary-part Hadamard-test circuits.
* `Papers.arxiv_2405_06359.paperLiteralOverlapApprox` and
  `Papers.arxiv_2405_06359.repairedOverlapApprox`: literal (`main.tex:158`) and sign-repaired
  finite-difference estimators for $\bra{\phi_{n'}}\mathcal{H}\ket{\phi_n}$.

## Main results

* `Papers.arxiv_2405_06359.hadamardTestReal_prob_diff` and
  `Papers.arxiv_2405_06359.hadamardTestImag_prob_diff`: ancilla outcome probability
  differences equal $\mathrm{Re}\bra{\bm{b}} U \ket{\bm{b}}$ and
  $\mathrm{Im}\bra{\bm{b}} U \ket{\bm{b}}$ (`main.tex:130,161,177-182`).
* `Papers.arxiv_2405_06359.paper_literal_overlap_sign_counterexample`: concrete $2 \times 2$
  QLSP-admissible Hermitian counterexample showing that the literal $\frac{1}{it}$ formula in
  Eq. (10) (`main.tex:158`) and `main.tex:163-164` converges to
  $-\bra{\phi_{n'}}\mathcal{H}\ket{\phi_n}$ rather than $+\bra{\phi_{n'}}\mathcal{H}\ket{\phi_n}$
  (Formalization Note 1).
* `Papers.arxiv_2405_06359.overlap_finiteDiff_neg_bound`,
  `Papers.arxiv_2405_06359.overlap_finiteDiff_neg_isBigO`,
  `Papers.arxiv_2405_06359.overlap_re_finiteDiff_neg_bound`,
  `Papers.arxiv_2405_06359.overlap_im_finiteDiff_neg_bound`, and
  `Papers.arxiv_2405_06359.overlap_diag_re_finiteDiff_neg_bound`: sharp repaired
  $O(t)$ finite-difference bounds for $e^{-i\mathcal{H}t}$ using $\frac{i}{t} = -\frac{1}{it}$.
* `Papers.arxiv_2405_06359.overlap_finiteDiff_pos_bound`: the paper's literal $\frac{1}{it}$
  formula holds verbatim when $e^{-i\mathcal{H}t}$ is replaced by $e^{+i\mathcal{H}t}$.
-/

public section

namespace Papers.arxiv_2405_06359

open scoped Matrix Kronecker
open Cslib.Quantum

section HadamardTestCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-qubit controlled operator `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `Bool × ι`, where `false`
represents `|0⟩` and `true` represents `|1⟩` (`main.tex:177-182`). -/
def ctrlMatrix (U : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 =
    q.1 then (if q.1 then U p.2 q.2 else (1 : Matrix ι ι ℂ) p.2 q.2) else 0

/-- Phase gate `S† = diag(1, -i)` used in the imaginary-part Hadamard test (`main.tex:180`). -/
def phaseSdgMatrix : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then -Complex.I else 1

/-- The phase gate `S†` is unitary. -/
theorem phaseSdgMatrix_mem_unitaryGroup : phaseSdgMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  cases a <;> cases b <;> simp [phaseSdgMatrix, Matrix.mul_apply, Matrix.diagonal]

/-- The controlled matrix `ctrlMatrix U` is unitary whenever `U` is unitary. -/
theorem ctrlMatrix_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ctrlMatrix U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b
  · simp only [ctrlMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
      Matrix.one_apply, Bool.false_eq_true, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · simp [ctrlMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · simp [ctrlMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  · have hij := congr_fun (congr_fun hU i) j
    simpa [ctrlMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hij

/-- Action of `ctrlMatrix U` on a product state `|0⟩ ⊗ |v⟩ + |1⟩ ⊗ |w⟩` via `condState`. -/
theorem condState_ctrlMatrix (U : Matrix ι ι ℂ) (Ψ : EuclideanSpace ℂ (Bool × ι)) :
    condState false (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (ctrlMatrix U) Ψ) =
      condState false Ψ ∧
    condState true (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (ctrlMatrix U) Ψ) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U (condState true Ψ) := by
  constructor
  · ext i
    simp [condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, ctrlMatrix, Matrix.one_apply]
  · ext i
    simp [condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, ctrlMatrix]

/-- Unitary matrix for the real-part Hadamard test `(H ⊗ I) · ctrl(U) · (H ⊗ I)`
(Figure 2, `main.tex:177-182`). -/
noncomputable def hadamardTestRealMatrix (U : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) * ctrlMatrix U *
    (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))

/-- Unitary matrix for the imaginary-part Hadamard test
`(H ⊗ I) · (S† ⊗ I) · ctrl(U) · (H ⊗ I)` (Figure 2, `main.tex:177-182`). -/
noncomputable def hadamardTestImagMatrix (U : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) * (phaseSdgMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) *
    ctrlMatrix U * (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))

/-- Output state of the real-part Hadamard test on input `|0⟩ ⊗ |b⟩`. -/
noncomputable def hadamardTestRealState (U : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (hadamardTestRealMatrix U)
    (prodState (ket false) b)

/-- Output state of the imaginary-part Hadamard test on input `|0⟩ ⊗ |b⟩`. -/
noncomputable def hadamardTestImagState (U : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (hadamardTestImagMatrix U)
    (prodState (ket false) b)

private lemma hadamard_sq_inv :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Conditional post-circuit states for the real-part Hadamard test. -/
theorem condState_hadamardTestRealState (U : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    condState false (hadamardTestRealState U b) =
      ((2 : ℂ)⁻¹) • (b + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b) ∧
    condState true (hadamardTestRealState U b) =
      ((2 : ℂ)⁻¹) • (b - Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b) := by
  have hstep1 :
      Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
        (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) (prodState (ket false) b) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (prodState (ket false) b + prodState (ket true) b) := by
    ext ⟨a, i⟩
    cases a <;>
      simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, Gate.hadamardMatrix, Matrix.mulVec, dotProduct]
  have hstep2 :
      Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (ctrlMatrix U)
        (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
          (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) (prodState (ket false) b)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (prodState (ket false) b +
            prodState (ket true) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)) := by
    rw [hstep1, map_smul, map_add]
    congr 1
    ext ⟨a, i⟩
    cases a
    · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        ctrlMatrix, prodState_apply, ket_apply, Matrix.one_apply]
    · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        ctrlMatrix, prodState_apply, ket_apply]
  have hfull :
      hadamardTestRealState U b =
        ((2 : ℂ)⁻¹) •
          (prodState (ket false) (b + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b) +
            prodState (ket true) (b - Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)) := by
    unfold hadamardTestRealState hadamardTestRealMatrix
    rw [Matrix.mul_assoc, toEuclideanCLM_mul_apply, toEuclideanCLM_mul_apply, hstep2, map_smul,
      map_add]
    ext ⟨a, i⟩
    cases a
    · simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, Gate.hadamardMatrix, Matrix.mulVec, dotProduct]
      ring_nf
      rw [hadamard_sq_inv]
      ring
    · simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, Gate.hadamardMatrix, Matrix.mulVec, dotProduct]
      ring_nf
      rw [hadamard_sq_inv]
      ring
  rw [hfull]
  constructor
  · simp [map_smul, map_add, condState_prodState, ket_apply]
  · simp [map_smul, map_add, condState_prodState, ket_apply]

/-- Conditional post-circuit states for the imaginary-part Hadamard test. -/
theorem condState_hadamardTestImagState (U : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    condState false (hadamardTestImagState U b) =
      ((2 : ℂ)⁻¹) • (b + (-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b) ∧
    condState true (hadamardTestImagState U b) =
      ((2 : ℂ)⁻¹) • (b - (-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b) := by
  have hstep1 :
      Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
        (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) (prodState (ket false) b) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (prodState (ket false) b + prodState (ket true) b) := by
    ext ⟨a, i⟩
    cases a <;>
      simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, Gate.hadamardMatrix, Matrix.mulVec, dotProduct]
  have hstep2 :
      Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (ctrlMatrix U)
        (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
          (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) (prodState (ket false) b)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (prodState (ket false) b +
            prodState (ket true) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)) := by
    rw [hstep1, map_smul, map_add]
    congr 1
    ext ⟨a, i⟩
    cases a
    · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        ctrlMatrix, prodState_apply, ket_apply, Matrix.one_apply]
    · simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        ctrlMatrix, prodState_apply, ket_apply]
  have hstep3 :
      Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
        (phaseSdgMatrix ⊗ₖ (1 : Matrix ι ι ℂ))
        (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) (ctrlMatrix U)
          (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ)
            (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) (prodState (ket false) b))) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (prodState (ket false) b +
            prodState (ket true) ((-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)) := by
    rw [hstep2, map_smul, map_add]
    congr 1
    ext ⟨a, i⟩
    cases a <;>
      simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, phaseSdgMatrix, Matrix.mulVec, dotProduct]
  have hfull :
      hadamardTestImagState U b =
        ((2 : ℂ)⁻¹) •
          (prodState (ket false) (b + (-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b) +
            prodState (ket true) (b - (-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 :=
              ℂ) U b)) := by
    unfold hadamardTestImagState hadamardTestImagMatrix
    rw [Matrix.mul_assoc, Matrix.mul_assoc, toEuclideanCLM_mul_apply, toEuclideanCLM_mul_apply,
      toEuclideanCLM_mul_apply, hstep3, map_smul, map_add]
    ext ⟨a, i⟩
    cases a
    · simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, Gate.hadamardMatrix, Matrix.mulVec, dotProduct]
      ring_nf
      rw [hadamard_sq_inv]
      ring
    · simp [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, Matrix.one_apply, prodState_apply,
        ket_apply, Gate.hadamardMatrix, Matrix.mulVec, dotProduct]
      ring_nf
      rw [hadamard_sq_inv]
      ring
  rw [hfull]
  constructor
  · simp [map_smul, map_add, condState_prodState, ket_apply]
  · simp [map_smul, map_add, condState_prodState, ket_apply]

/-- Exact Hadamard-test measurement formula for the real part (`main.tex:130,161,177-182`):
`P(ancilla = 0) - P(ancilla = 1) = Re ⟨b | U | b⟩`. -/
theorem hadamardTestReal_prob_diff (U : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    measureProb (hadamardTestRealState U b) (Finset.univ.filter fun p ↦ p.1 = false) -
      measureProb (hadamardTestRealState U b) (Finset.univ.filter fun p ↦ p.1 = true) =
      (inner ℂ b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)).re := by
  rw [← norm_condState_sq false, ← norm_condState_sq true]
  have ⟨h0, h1⟩ := condState_hadamardTestRealState U b
  rw [h0, h1, norm_smul, norm_smul, norm_inv, Complex.norm_ofNat, mul_pow, mul_pow]
  have hadd := norm_add_sq (𝕜 := ℂ) b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)
  have hsub := norm_sub_sq (𝕜 := ℂ) b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)
  have hinner : RCLike.re (inner ℂ b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)) =
      (inner ℂ b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)).re := rfl
  rw [hinner] at hadd hsub
  nlinarith

/-- Exact Hadamard-test measurement formula for the imaginary part (`main.tex:177-182`):
`P(ancilla = 0) - P(ancilla = 1) = Im ⟨b | U | b⟩`. -/
theorem hadamardTestImag_prob_diff (U : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    measureProb (hadamardTestImagState U b) (Finset.univ.filter fun p ↦ p.1 = false) -
      measureProb (hadamardTestImagState U b) (Finset.univ.filter fun p ↦ p.1 = true) =
      (inner ℂ b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)).im := by
  rw [← norm_condState_sq false, ← norm_condState_sq true]
  have ⟨h0, h1⟩ := condState_hadamardTestImagState U b
  rw [h0, h1, norm_smul, norm_smul, norm_inv, Complex.norm_ofNat, mul_pow, mul_pow]
  have hadd := norm_add_sq (𝕜 := ℂ) b ((-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)
  have hsub := norm_sub_sq (𝕜 := ℂ) b ((-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)
  have hre : RCLike.re (inner ℂ b ((-Complex.I) • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)) =
      (inner ℂ b (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U b)).im := by
    rw [inner_smul_right]
    simp
  rw [hre] at hadd hsub
  nlinarith

/-- Combining the real- and imaginary-part Hadamard tests on `U = e^{-i H ((n - n') τ + t)}`
recovers the time-evolution overlap `⟨φ_{n'} | e^{-i H t} | φ_n⟩` (`main.tex:161,180`). -/
theorem hadamardTest_overlap_timeEvol {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ t : ℝ) (n' n : ℕ) :
    let U := timeEvol H (((n : ℝ) - (n' : ℝ)) * τ + t)
    ((measureProb (hadamardTestRealState U b) (Finset.univ.filter fun p ↦ p.1 = false) -
        measureProb (hadamardTestRealState U b) (Finset.univ.filter fun p ↦ p.1 = true) : ℝ) : ℂ) +
      Complex.I *
        ((measureProb (hadamardTestImagState U b) (Finset.univ.filter fun p ↦ p.1 = false) -
          measureProb (hadamardTestImagState U b) (Finset.univ.filter fun p ↦ p.1 =
            true) : ℝ) : ℂ) =
      inner ℂ (quantumKrylovBasis H b τ n')
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n)) := by
  intro U
  rw [hadamardTestReal_prob_diff, hadamardTestImag_prob_diff, overlap_timeEvol_toeplitz hH,
    mul_comm Complex.I]
  exact Complex.re_add_im _

end HadamardTestCircuit

section FiniteDifferenceApproximation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Literal finite-difference quotient from Eq. (10) (`main.tex:158`):
`(1 / (i t)) * (⟨φ_{n'} | e^{-i H t} | φ_n⟩ - ⟨φ_{n'} | φ_n⟩)`. -/
noncomputable def paperLiteralOverlapApprox (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (τ t : ℝ) (n' n : ℕ) : ℂ :=
  (Complex.I * (t : ℂ))⁻¹ *
    (inner ℂ (quantumKrylovBasis H b τ n')
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n)) -
      inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n))

/-- Sign-repaired finite-difference estimator for `e^{-i H t}`:
`(i / t) * (⟨φ_{n'} | e^{-i H t} | φ_n⟩ - ⟨φ_{n'} | φ_n⟩)` (Formalization Note 1). -/
noncomputable def repairedOverlapApprox (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (τ t : ℝ) (n' n : ℕ) : ℂ :=
  (Complex.I / (t : ℂ)) *
    (inner ℂ (quantumKrylovBasis H b τ n')
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n)) -
      inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n))

/-- The literal quotient of `main.tex:158` is the exact negative of `repairedOverlapApprox`. -/
theorem paperLiteralOverlapApprox_eq_neg_repaired (H : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (τ t : ℝ) (n' n : ℕ) :
    paperLiteralOverlapApprox H b τ t n' n = -repairedOverlapApprox H b τ t n' n := by
  unfold paperLiteralOverlapApprox repairedOverlapApprox
  have hfac : (Complex.I * (t : ℂ))⁻¹ = -(Complex.I / (t : ℂ)) := by
    rw [mul_inv, Complex.inv_I, div_eq_mul_inv]
    ring
  rw [hfac, neg_mul]

/-- Quantitative `O(t)` error bound for the sign-repaired finite-difference formula with
`e^{-i H t}` (`main.tex:158`, Formalization Note 1). -/
theorem overlap_finiteDiff_neg_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) {t : ℝ} (ht : t ≠ 0) (n' n : ℕ) :
    ‖repairedOverlapApprox H b τ t n' n -
        inner ℂ (quantumKrylovBasis H b τ n')
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n))‖ ≤
      (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
        Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := by
  set u := quantumKrylovBasis H b τ n'
  set v := quantumKrylovBasis H b τ n
  set A : Matrix ι ι ℂ := (-Complex.I * (t : ℂ)) • H
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hdiff_eq :
      repairedOverlapApprox H b τ t n' n - inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v) =
        (Complex.I / (t : ℂ)) *
          inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A - (1 + A)) v) := by
    unfold repairedOverlapApprox
    rw [timeEvol_eq]
    have hcoeff : (Complex.I / (t : ℂ)) * (-Complex.I * (t : ℂ)) = 1 := by
      field_simp [ht_ne]
      rw [Complex.I_sq]
      ring
    rw [map_sub, map_add, map_one, map_smul, sub_apply, add_apply,
      one_apply_eq_self, smul_apply, inner_sub_right, inner_add_right, inner_smul_right]
    change (Complex.I / (t : ℂ)) *
        (inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) v) - inner ℂ u v) -
        inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v) =
      (Complex.I / (t : ℂ)) *
        (inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) v) -
          (inner ℂ u v + (-Complex.I * (t : ℂ)) *
            inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v)))
    linear_combination inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H v) * hcoeff
  have htaylor2 : ∑ k ∈ Finset.range 2, ((k.factorial : ℂ)⁻¹ • A ^ k) = 1 + A := by
    simp [Finset.sum_range_succ]
  have hnorm_rem := norm_exp_sub_taylor_le A 2
  rw [htaylor2] at hnorm_rem
  have hAnorm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ = |t| * ‖Matrix.toEuclideanCLM (n :=
    ι) (𝕜 := ℂ) H‖ := by
    simp [A, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [hAnorm] at hnorm_rem
  have hnorm_u : ‖u‖ = ‖b‖ := norm_quantumKrylovBasis hH b τ n'
  have hnorm_v : ‖v‖ = ‖b‖ := norm_quantumKrylovBasis hH b τ n
  rw [hdiff_eq, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hcs : ‖inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A - (1 + A)) v)‖ ≤
      ‖u‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A - (1 + A))‖ * ‖v‖) := by
    exact (norm_inner_le_norm u _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg u))
  have hcomb :
      (1 / |t|) * ‖inner ℂ u (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
        ℂ) (NormedSpace.exp A - (1 + A)) v)‖ ≤
        (1 / |t|) * (‖b‖ * (((|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 :=
          ℂ) H‖) ^ 2 / ((2 : ℕ).factorial : ℝ) *
          Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖)) * ‖b‖)) := by
    have hpos : 0 ≤ 1 / |t| := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hpos
    rw [hnorm_u, hnorm_v] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hnorm_rem (norm_nonneg b)) (norm_nonneg b))
  have ht_abs_pos : (0 : ℝ) < |t| := abs_pos.mpr ht
  have hrhs_eq :
      (1 / |t|) * (‖b‖ * (((|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 :=
        ℂ) H‖) ^ 2 / ((2 : ℕ).factorial : ℝ) *
          Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖)) * ‖b‖)) =
        (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
          Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := by
    simp only [Nat.factorial]
    field_simp [ht_abs_pos.ne']
    ring
  linarith

/-- Asymptotic `O(t)` convergence of the sign-repaired finite-difference estimator as `t → 0, t ≠ 0`
(`main.tex:158`, Formalization Note 1). -/
theorem overlap_finiteDiff_neg_isBigO {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) (n' n : ℕ) :
    (fun t : ℝ ↦
        repairedOverlapApprox H b τ t n' n -
          inner ℂ (quantumKrylovBasis H b τ n')
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n)))
      =O[nhdsWithin (0 : ℝ) {0}ᶜ] (fun t : ℝ ↦ t) := by
  set C : ℝ := (1 / 2) * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
    Real.exp ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ * ‖b‖ ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  have hmem : Metric.closedBall (0 : ℝ) 1 ∩ ({0}ᶜ : Set ℝ) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one))
      self_mem_nhdsWithin
  filter_upwards [hmem] with t ⟨hball, hne⟩
  have ht_le : |t| ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hball
  have hbound := overlap_finiteDiff_neg_bound hH b τ hne n' n
  have hexp : Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 :=
    ℂ) H‖) ≤ Real.exp ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right ht_le (norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
      ℂ) H))
    linarith
  have hnonneg : 0 ≤ (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 := by
    positivity
  have hnorm_t : ‖t‖ = |t| := Real.norm_eq_abs t
  rw [hnorm_t]
  calc
    ‖repairedOverlapApprox H b τ t n' n -
        inner ℂ (quantumKrylovBasis H b τ n')
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n))‖
      ≤ (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
          Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := hbound
    _ ≤ (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
          Real.exp ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ * ‖b‖ ^ 2 := by gcongr
    _ = C * |t| := by simp only [C]; ring

/-- Sign-repaired real-part finite-difference formula (`main.tex:163-164`, Formalization Note 1):
`Re ⟨φ_{n'} | H | φ_n⟩ = (1/t) (Im ⟨φ_{n'} | φ_n⟩ - Im ⟨φ_{n'} | e^{-i H t} | φ_n⟩) + O(t)`. -/
theorem overlap_re_finiteDiff_neg_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) {t : ℝ} (ht : t ≠ 0) (n' n : ℕ) :
    |(1 / t) *
        ((inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n)).im -
          (inner ℂ (quantumKrylovBasis H b τ n')
            (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
              ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n))).im) -
        (inner ℂ (quantumKrylovBasis H b τ n')
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n))).re| ≤
      (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
        Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := by
  have hre : (repairedOverlapApprox H b τ t n' n).re =
      (1 / t) *
        ((inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n)).im -
          (inner ℂ (quantumKrylovBasis H b τ n')
            (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
              ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n))).im) := by
    unfold repairedOverlapApprox
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, one_div]
    ring
  rw [← hre, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (overlap_finiteDiff_neg_bound hH b τ ht n' n)

/-- Sign-repaired imaginary-part finite-difference formula (`main.tex:170-171`,
Formalization Note 1):
`Im ⟨φ_{n'} | H | φ_n⟩ = (1/t) (Re ⟨φ_{n'} | e^{-i H t} | φ_n⟩ - Re ⟨φ_{n'} | φ_n⟩) + O(t)`. -/
theorem overlap_im_finiteDiff_neg_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) {t : ℝ} (ht : t ≠ 0) (n' n : ℕ) :
    |(1 / t) *
        ((inner ℂ (quantumKrylovBasis H b τ n')
            (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
              ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n))).re -
          (inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n)).re) -
        (inner ℂ (quantumKrylovBasis H b τ n')
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n))).im| ≤
      (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
        Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := by
  have him : (repairedOverlapApprox H b τ t n' n).im =
      (1 / t) *
        ((inner ℂ (quantumKrylovBasis H b τ n')
            (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
              ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n))).re -
          (inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n)).re) := by
    unfold repairedOverlapApprox
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, one_div]
    ring
  rw [← him, ← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (overlap_finiteDiff_neg_bound hH b τ ht n' n)

/-- Diagonal special case (`n' = n`, `main.tex:136`): since `⟨φ_n | φ_n⟩ = ‖b‖² ∈ ℝ`, its
imaginary part vanishes and `Re ⟨φ_n | H | φ_n⟩ = -(1/t) Im ⟨φ_n | e^{-i H t} | φ_n⟩ + O(t)`. -/
theorem overlap_diag_re_finiteDiff_neg_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    |-(1 / t) *
        (inner ℂ (quantumKrylovBasis H b τ n)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
            ℂ) (timeEvol H t) (quantumKrylovBasis H b τ n))).im -
        (inner ℂ (quantumKrylovBasis H b τ n)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n))).re| ≤
      (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
        Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := by
  have him0 : (inner ℂ (quantumKrylovBasis H b τ n) (quantumKrylovBasis H b τ n)).im = 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h := overlap_re_finiteDiff_neg_bound hH b τ ht n n
  rw [him0, zero_sub, mul_neg, ← neg_mul] at h
  exact h

/-- With positive-sign evolution `e^{+i H t} = timeEvol H (-t)`, the paper's literal `1 / (i t)`
finite-difference formula (`main.tex:158,163-171`) holds verbatim with the same `O(t)` bound. -/
theorem overlap_finiteDiff_pos_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (b : EuclideanSpace ℂ ι) (τ : ℝ) {t : ℝ} (ht : t ≠ 0) (n' n : ℕ) :
    ‖(Complex.I * (t : ℂ))⁻¹ *
        (inner ℂ (quantumKrylovBasis H b τ n')
            (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
              ℂ) (timeEvol H (-t)) (quantumKrylovBasis H b τ n)) -
          inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n)) -
        inner ℂ (quantumKrylovBasis H b τ n')
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (quantumKrylovBasis H b τ n))‖ ≤
      (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ^ 2 *
        Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖) * ‖b‖ ^ 2 := by
  have hneg : -t ≠ 0 := neg_ne_zero.mpr ht
  have h := overlap_finiteDiff_neg_bound hH b τ hneg n' n
  rw [abs_neg] at h
  have heq :
      repairedOverlapApprox H b τ (-t) n' n =
        (Complex.I * (t : ℂ))⁻¹ *
          (inner ℂ (quantumKrylovBasis H b τ n')
              (Matrix.toEuclideanCLM (n := ι) (𝕜 :=
                ℂ) (timeEvol H (-t)) (quantumKrylovBasis H b τ n)) -
            inner ℂ (quantumKrylovBasis H b τ n') (quantumKrylovBasis H b τ n)) := by
    unfold repairedOverlapApprox
    congr 1
    rw [Complex.ofReal_neg, mul_inv, Complex.inv_I, div_eq_mul_inv, inv_neg]
    ring
  rwa [← heq]

/-- Counterexample refuting the literal `+i` sign in Eqs. (8)–(10) and `main.tex:163-164`
(Formalization Note 1): on the concrete QLSP-admissible $2 \times 2$ Hermitian matrix
`H = diag(1, 1/2)` (`κ = 2`) and unit state `|b⟩ = |0⟩`, `⟨φ_0 | H | φ_0⟩ = 1`, whereas the
paper's literal formula `(1 / (i t)) (⟨φ_0 | e^{-i H t} | φ_0⟩ - ⟨φ_0 | φ_0⟩)` converges to
`-1` as `t → 0` (and stays at distance `≥ 1` from `+1` for all `0 < |t| ≤ 1/2`). -/
theorem paper_literal_overlap_sign_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (b : EuclideanSpace ℂ (Fin 2)),
      HasQLSPEigenvalues hH 2 ∧ ‖b‖ = 1 ∧
      inner ℂ (quantumKrylovBasis H b 1 0)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H (quantumKrylovBasis H b 1 0)) = 1 ∧
      ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 / 2 →
        1 ≤ ‖paperLiteralOverlapApprox H b 1 t 0 0 -
          inner ℂ (quantumKrylovBasis H b 1 0)
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H (quantumKrylovBasis H b 1 0))‖ := by
  let d : Fin 2 → ℝ := ![1, (2 : ℝ)⁻¹]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  let b : EuclideanSpace ℂ (Fin 2) := ket (0 : Fin 2)
  have hH : H.IsHermitian := isHermitian_diagonal_ofReal d
  have hspec : HasQLSPEigenvalues hH 2 := by
    refine hasQLSPEigenvalues_diagonal_ofReal (by norm_num) fun i ↦ ?_
    fin_cases i <;> simp [d] <;> norm_num
  have hb : ‖b‖ = 1 := norm_ket (0 : Fin 2)
  have hval :
      inner ℂ (quantumKrylovBasis H b 1 0)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H (quantumKrylovBasis H b 1 0)) = 1 := by
    simp [quantumKrylovBasis_zero, b, H, d, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, ket_apply, dotProduct]
  refine ⟨H, hH, b, hspec, hb, hval, fun t ht ht_le ↦ ?_⟩
  have hrep := overlap_finiteDiff_neg_bound hH b 1 ht 0 0
  rw [hval, hb, one_pow, mul_one] at hrep
  have hHnorm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖ ≤ 1 :=
    l2OpNorm_le_one_of_hasQLSPEigenvalues hspec
  have hexp_le : Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 :=
    ℂ) H‖) ≤ Real.exp (1 / 2) := by
    apply Real.exp_le_exp.mpr
    have : |t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖ ≤ |t| * 1 :=
      mul_le_mul_of_nonneg_left hHnorm (abs_nonneg t)
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h2 : Real.exp 1 < 4 := by
      have hexp3 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hle : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
        rw [Real.exp_neg] at hle
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hle
        rw [inv_inv] at hinv
        linarith
      have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hcube]
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp3 3
      linarith [show (3 / 2 : ℝ) ^ 3 < 4 by norm_num]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hsmall : ‖repairedOverlapApprox H b 1 t 0 0 - 1‖ ≤ 1 / 2 := by
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H)]
    calc
      ‖repairedOverlapApprox H b 1 t 0 0 - 1‖
        ≤ (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖ ^ 2 *
            Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖) := hrep
      _ ≤ (1 / 2) * (1 / 2) * 1 * 2 := by
          have h1 : (1 / 2) * |t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 :=
            ℂ) H‖ ^ 2 ≤ (1 / 2) * (1 / 2) * 1 := by
            gcongr
          have h2 : Real.exp (|t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖) ≤ 2 :=
            hexp_le.trans hexp_half
          nlinarith [Real.exp_pos (|t| * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H‖)]
      _ = 1 / 2 := by norm_num
  rw [hval, paperLiteralOverlapApprox_eq_neg_repaired]
  have hsplit : -repairedOverlapApprox H b 1 t 0 0 - 1 =
      -(2 : ℂ) - (repairedOverlapApprox H b 1 t 0 0 - 1) := by ring
  rw [hsplit]
  have htri := norm_sub_norm_le (-(2 : ℂ)) (repairedOverlapApprox H b 1 t 0 0 - 1)
  have hnorm2 : ‖-(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm2] at htri
  linarith

end FiniteDifferenceApproximation

end Papers.arxiv_2405_06359
