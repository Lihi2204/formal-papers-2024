module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Motta, Kevin J. Sung, James Shee,
   "Quantum algorithms for the variational optimization of correlated electronic states with
   stochastic reconfiguration and the linear method", arXiv:2408.01833,
   https://arxiv.org/abs/2408.01833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Algebra.Involution
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Left- and Right-Multiplication Channel Decompositions (Appendix A)

This module formalizes Appendix A (`main.tex`, lines 766–800,
Eq. `eq:multiply`) of Motta, Sung, and Shee (`arXiv:2408.01833`), expressing left- and
right-multiplication of an operator `ρ` by a Hermitian involution `σ` (such as a multi-qubit Pauli
operator) as a four-term linear combination of projective and unitary quantum operations
`𝒢_{σ,0}, 𝒢_{σ,1}, 𝒢_{σ,2}, 𝒢_{σ,3}`.

## Main definitions

* `Papers.arxiv_2408_01833.pauliChannel`: the four channel maps `𝒢_{σ,d}[ρ]` (`d : Fin 4`),
  combining the eigenprojectors `Cslib.Quantum.signProj σ` (`d = 0, 2`) and the `±π/4` Pauli
  rotations `exp (∓ i (π/4) σ)` (`d = 1, 3`).
* `Papers.arxiv_2408_01833.leftMulCoeff`, `Papers.arxiv_2408_01833.rightMulCoeff`: the
  quasi-probability coefficients `L_d` and `R_d` (with `‖L‖₁ = ‖R‖₁ = 3`).

## Main results

* `Papers.arxiv_2408_01833.exp_I_smul_involution`: closed form
  `exp ((I * θ) • σ) = cos θ • 1 + (I * sin θ) • σ` for any `σ` with `σ * σ = 1`.
* `Papers.arxiv_2408_01833.pauliChannel_one_isDensityMatrix`,
  `Papers.arxiv_2408_01833.pauliChannel_three_isDensityMatrix`: `𝒢_{σ,1}` and `𝒢_{σ,3}` are
  unitary quantum channels preserving `Cslib.Quantum.IsDensityMatrix`.
* `Papers.arxiv_2408_01833.pauliChannel_zero_add_two_trace`: `𝒢_{σ,0} + 𝒢_{σ,2}` is trace-
  preserving, with each branch completely positive and trace-non-increasing.
* `Papers.arxiv_2408_01833.left_mul_eq_sum_pauliChannel`,
  `Papers.arxiv_2408_01833.right_mul_eq_sum_pauliChannel`: repaired Eq. `eq:multiply`,
  `σ * ρ = ∑ d, L_d • 𝒢_{σ,d}[ρ]` and `ρ * σ = ∑ d, R_d • 𝒢_{σ,d}[ρ]`.
* `Papers.arxiv_2408_01833.sum_norm_leftMulCoeff`,
  `Papers.arxiv_2408_01833.sum_norm_rightMulCoeff`: `∑ d, ‖L_d‖ = 3` and `∑ d, ‖R_d‖ = 3`.
* `Papers.arxiv_2408_01833.source_eq_multiply_counterexample`: concrete single-qubit witness
  (`σ = pauliZ`, `ρ = |+⟩⟨+|`) showing that the literal sign of `(𝒢_{σ,1} - 𝒢_{σ,3}) / (2i)` in
  `main.tex:789–796` swaps `σ ρ` and `ρ σ`.
-/

public section

namespace Papers.arxiv_2408_01833

open Complex Matrix Finset
open Cslib.Quantum (IsDensityMatrix pureState densityConj signProj pauliZ)
open scoped Matrix.Norms.L2Operator ComplexOrder

section MatrixExpHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sqrt_two_div_two_eq_inv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  calc Real.sqrt 2 / 2 = Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) := by
        rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    _ = (Real.sqrt 2)⁻¹ := by field_simp [hne]

/-- Closed-form matrix exponential `exp ((I * θ) • σ) = cos θ • 1 + (I * sin θ) • σ` for any
complex matrix `σ` satisfying `σ * σ = 1`. -/
theorem exp_I_smul_involution {σ : Matrix ι ι ℂ} (hσ : σ * σ = 1) (θ : ℝ) :
    NormedSpace.exp ((I * (θ : ℂ)) • σ) =
      (Complex.cos θ) • (1 : Matrix ι ι ℂ) + (I * Complex.sin θ) • σ := by
  let A : Matrix ι ι ℂ := I • σ
  let f : ℝ → Matrix ι ι ℂ := fun t ↦
    NormedSpace.exp ((-t) • A) * ((Complex.cos t) • (1 : Matrix ι ι ℂ) + (Complex.sin t) • A)
  have hA2 : A * A = -(1 : Matrix ι ι ℂ) := by
    simp only [A, smul_mul_smul_comm, Complex.I_mul_I, hσ, neg_smul, one_smul]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp (t • (-A)) * (-A)) t :=
      hasDerivAt_exp_smul_const (-A) t
    have h1' : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
        (NormedSpace.exp ((-t) • A) * (-A)) t := by
      have heq : (fun u : ℝ ↦ NormedSpace.exp (u • (-A))) =
          (fun u : ℝ ↦ NormedSpace.exp ((-u) • A)) := by
        ext u i j
        simp [smul_neg, neg_smul]
      rw [heq] at h1
      simpa [smul_neg, neg_smul] using h1
    have hcos : HasDerivAt (fun u : ℝ ↦ (Complex.cos (u : ℂ)) • (1 : Matrix ι ι ℂ))
        ((-Complex.sin (t : ℂ)) • (1 : Matrix ι ι ℂ)) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ Complex.cos (u : ℂ)) (-Complex.sin (t : ℂ)) t := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
          (Real.hasDerivAt_cos t).ofReal_comp
      simpa using hc.smul_const (1 : Matrix ι ι ℂ)
    have hsin : HasDerivAt (fun u : ℝ ↦ (Complex.sin (u : ℂ)) • A)
        ((Complex.cos (t : ℂ)) • A) t := by
      have hs : HasDerivAt (fun u : ℝ ↦ Complex.sin (u : ℂ)) (Complex.cos (t : ℂ)) t := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
          (Real.hasDerivAt_sin t).ofReal_comp
      simpa using hs.smul_const A
    have hprod := h1'.mul (hcos.add hsin)
    have hzero :
        NormedSpace.exp ((-t) • A) * (-A) *
            ((Complex.cos (t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.sin (t : ℂ)) • A) +
          NormedSpace.exp ((-t) • A) *
            ((-Complex.sin (t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.cos (t : ℂ)) • A) = 0 := by
      rw [mul_assoc, ← mul_add]
      have hinner :
          (-A) * ((Complex.cos (t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.sin (t : ℂ)) • A) +
            ((-Complex.sin (t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.cos (t : ℂ)) • A) = 0 := by
        simp only [neg_mul, mul_add, mul_smul_comm, mul_one, hA2, smul_neg, neg_neg]
        ext i j
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        ring
      rw [hinner, mul_zero]
    convert hprod using 1
    exact hzero.symm
  have hf_const : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ (hf_deriv t).deriv) θ 0
  have hf0 : f 0 = 1 := by
    simp [f]
  have hcomm : Commute (θ • A) ((-θ) • A) := by
    simp [Commute, SemiconjBy]
  have hcancel : NormedSpace.exp (θ • A) * NormedSpace.exp ((-θ) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute (θ • A) ((-θ) • A) hcomm]
    simp
  have hstep := congrArg (NormedSpace.exp (θ • A) * ·) (hf_const.trans hf0)
  dsimp only [f] at hstep
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hstep
  have hAeq : θ • A = (I * (θ : ℂ)) • σ := by
    rw [show A = I • σ from rfl, ← Complex.coe_smul, smul_smul, mul_comm]
  rw [← hAeq, ← hstep]
  simp [A, smul_smul, mul_comm]

/-- Any skew-Hermitian matrix `A` (`Aᴴ = -A`) has a unitary matrix exponential `exp A`. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {A : Matrix ι ι ℂ} (hA : Aᴴ = -A) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hA]
  have hcomm : Commute (-A) A := by simp [Commute, SemiconjBy]
  rw [← Matrix.exp_add_of_commute (-A) A hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- For a Hermitian matrix `B` and real angle `θ`, `exp ((I * θ) • B)` is unitary. -/
theorem exp_I_smul_mem_unitaryGroup {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (θ : ℝ) :
    NormedSpace.exp ((I * (θ : ℂ)) • B) ∈ Matrix.unitaryGroup ι ℂ := by
  refine exp_mem_unitaryGroup_of_skewHermitian ?_
  rw [Matrix.conjTranspose_smul, hB.eq, star_mul', star_def, Complex.conj_I, Complex.conj_ofReal]
  simp [neg_smul, mul_comm]

/-- Specialization of `exp_I_smul_involution` at `θ = π / 4`. -/
theorem exp_I_pi_div_four_smul {σ : Matrix ι ι ℂ} (hσ : σ * σ = 1) :
    NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • σ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) + I • σ) := by
  rw [exp_I_smul_involution hσ (Real.pi / 4)]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four, sqrt_two_div_two_eq_inv]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
  rw [hcos, hsin, smul_add, smul_smul, mul_comm I]

/-- Specialization of `exp_I_smul_involution` at `θ = -(π / 4)`. -/
theorem exp_neg_I_pi_div_four_smul {σ : Matrix ι ι ℂ} (hσ : σ * σ = 1) :
    NormedSpace.exp ((I * ((-(Real.pi / 4) : ℝ) : ℂ)) • σ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) - I • σ) := by
  rw [exp_I_smul_involution hσ (-(Real.pi / 4))]
  have hcos : Complex.cos (((-(Real.pi / 4) : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four, sqrt_two_div_two_eq_inv]
  have hsin : Complex.sin (((-(Real.pi / 4) : ℝ) : ℂ)) = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv,
      Complex.ofReal_neg]
  rw [hcos, hsin, smul_sub, mul_neg, neg_smul, smul_smul, sub_eq_add_neg, mul_comm I]

end MatrixExpHelpers

section PauliChannels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The four elementary quantum operations `𝒢_{σ,d}[ρ]` (`d ∈ {0, 1, 2, 3}`) from Appendix A
(`main.tex:777–784`):
- `d = 0`: `((1 + σ) / 2) ρ ((1 + σ) / 2)` (eigenvalue `+1` projective branch),
- `d = 1`: `exp (-i (π/4) σ) ρ exp (i (π/4) σ)` (unitary `-π/4` Pauli rotation),
- `d = 2`: `((1 - σ) / 2) ρ ((1 - σ) / 2)` (eigenvalue `-1` projective branch),
- `d = 3`: `exp (i (π/4) σ) ρ exp (-i (π/4) σ)` (unitary `+π/4` Pauli rotation). -/
noncomputable def pauliChannel (σ : Matrix ι ι ℂ) (d : Fin 4) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  match d with
  | ⟨0, _⟩ => signProj σ false * ρ * signProj σ false
  | ⟨1, _⟩ =>
      NormedSpace.exp ((I * ((-(Real.pi / 4) : ℝ) : ℂ)) • σ) * ρ *
        NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • σ)
  | ⟨2, _⟩ => signProj σ true * ρ * signProj σ true
  | ⟨3, _⟩ =>
      NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • σ) * ρ *
        NormedSpace.exp ((I * ((-(Real.pi / 4) : ℝ) : ℂ)) • σ)

/-- The `d = 0` branch of `pauliChannel` is conjugation by `(1 + σ) / 2`. -/
@[simp] theorem pauliChannel_zero (σ ρ : Matrix ι ι ℂ) :
    pauliChannel σ 0 ρ = signProj σ false * ρ * signProj σ false := by
  rfl

/-- The `d = 1` branch of `pauliChannel` is conjugation by `exp (-i (π/4) σ)`. -/
@[simp] theorem pauliChannel_one (σ ρ : Matrix ι ι ℂ) :
    pauliChannel σ 1 ρ =
      NormedSpace.exp ((I * ((-(Real.pi / 4) : ℝ) : ℂ)) • σ) * ρ *
        NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • σ) := by
  rfl

/-- The `d = 2` branch of `pauliChannel` is conjugation by `(1 - σ) / 2`. -/
@[simp] theorem pauliChannel_two (σ ρ : Matrix ι ι ℂ) :
    pauliChannel σ 2 ρ = signProj σ true * ρ * signProj σ true := by
  rfl

/-- The `d = 3` branch of `pauliChannel` is conjugation by `exp (i (π/4) σ)`. -/
@[simp] theorem pauliChannel_three (σ ρ : Matrix ι ι ℂ) :
    pauliChannel σ 3 ρ =
      NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • σ) * ρ *
        NormedSpace.exp ((I * ((-(Real.pi / 4) : ℝ) : ℂ)) • σ) := by
  rfl

/-- `pauliChannel σ d` is additive in `ρ`. -/
theorem pauliChannel_add (σ : Matrix ι ι ℂ) (d : Fin 4) (ρ₁ ρ₂ : Matrix ι ι ℂ) :
    pauliChannel σ d (ρ₁ + ρ₂) = pauliChannel σ d ρ₁ + pauliChannel σ d ρ₂ := by
  fin_cases d <;> simp [pauliChannel, mul_add, add_mul]

/-- `pauliChannel σ d` is `ℂ`-homogeneous in `ρ`. -/
theorem pauliChannel_smul (σ : Matrix ι ι ℂ) (d : Fin 4) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    pauliChannel σ d (c • ρ) = c • pauliChannel σ d ρ := by
  fin_cases d <;> simp [pauliChannel]

/-- `pauliChannel σ d` distributes over finite sums. -/
theorem pauliChannel_sum {κ : Type*} (s : Finset κ) (σ : Matrix ι ι ℂ) (d : Fin 4)
    (f : κ → Matrix ι ι ℂ) :
    pauliChannel σ d (∑ k ∈ s, f k) = ∑ k ∈ s, pauliChannel σ d (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => fin_cases d <;> simp [pauliChannel]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, pauliChannel_add, ih, Finset.sum_insert ha]

private lemma signProj_conjTranspose {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (b : Bool) :
    (signProj σ b)ᴴ = signProj σ b := by
  simp only [signProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, hσ.eq]
  have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
  have hs : star (Cslib.BitString.signVal b : ℂ) = (Cslib.BitString.signVal b : ℂ) := by simp
  rw [h2, hs]

/-- For a Hermitian matrix `σ`, `pauliChannel σ 1` is unitary conjugation `densityConj U₁`. -/
theorem pauliChannel_one_eq_densityConj {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (ρ : Matrix ι ι ℂ) :
    pauliChannel σ 1 ρ =
      densityConj (NormedSpace.exp ((I * ((-(Real.pi / 4) : ℝ) : ℂ)) • σ)) ρ := by
  rw [pauliChannel_one, Cslib.Quantum.densityConj_apply, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hσ.eq, star_mul', star_def, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring_nf

/-- For a Hermitian matrix `σ`, `pauliChannel σ 3` is unitary conjugation `densityConj U₃`. -/
theorem pauliChannel_three_eq_densityConj {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (ρ : Matrix ι ι ℂ) :
    pauliChannel σ 3 ρ =
      densityConj (NormedSpace.exp ((I * ((Real.pi / 4 : ℝ) : ℂ)) • σ)) ρ := by
  rw [pauliChannel_three, Cslib.Quantum.densityConj_apply, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hσ.eq, star_mul', star_def, Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring_nf

/-- `𝒢_{σ,1}` is a unitary quantum channel, so it maps density matrices to density matrices
(Appendix A, `main.tex:799`). -/
theorem pauliChannel_one_isDensityMatrix {σ ρ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (pauliChannel σ 1 ρ) := by
  rw [pauliChannel_one_eq_densityConj hσ, Cslib.Quantum.densityConj_apply]
  exact hρ.conj_unitary (exp_I_smul_mem_unitaryGroup hσ (-(Real.pi / 4)))

/-- `𝒢_{σ,3}` is a unitary quantum channel, so it maps density matrices to density matrices
(Appendix A, `main.tex:799`). -/
theorem pauliChannel_three_isDensityMatrix {σ ρ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (pauliChannel σ 3 ρ) := by
  rw [pauliChannel_three_eq_densityConj hσ, Cslib.Quantum.densityConj_apply]
  exact hρ.conj_unitary (exp_I_smul_mem_unitaryGroup hσ (Real.pi / 4))

/-- `𝒢_{σ,0}` preserves positive semidefiniteness (selective projective measurement branch). -/
theorem pauliChannel_zero_posSemidef {σ ρ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (hρ : ρ.PosSemidef) : (pauliChannel σ 0 ρ).PosSemidef := by
  rw [pauliChannel_zero]
  simpa [signProj_conjTranspose hσ false] using hρ.mul_mul_conjTranspose_same (signProj σ false)

/-- `𝒢_{σ,2}` preserves positive semidefiniteness (selective projective measurement branch). -/
theorem pauliChannel_two_posSemidef {σ ρ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (hρ : ρ.PosSemidef) : (pauliChannel σ 2 ρ).PosSemidef := by
  rw [pauliChannel_two]
  simpa [signProj_conjTranspose hσ true] using hρ.mul_mul_conjTranspose_same (signProj σ true)

/-- The non-selective projective measurement `𝒢_{σ,0} + 𝒢_{σ,2}` is trace-preserving for any
involution `σ` (`σ * σ = 1`), and therefore maps density matrices to density matrices. -/
theorem pauliChannel_zero_add_two_trace {σ : Matrix ι ι ℂ} (hσ2 : σ * σ = 1)
    (ρ : Matrix ι ι ℂ) :
    (pauliChannel σ 0 ρ + pauliChannel σ 2 ρ).trace = ρ.trace := by
  have h0 : (signProj σ false * ρ * signProj σ false).trace = (signProj σ false * ρ).trace := by
    rw [Matrix.trace_mul_comm (signProj σ false * ρ), ← mul_assoc,
      Cslib.Quantum.signProj_mul_self hσ2 false]
  have h2 : (signProj σ true * ρ * signProj σ true).trace = (signProj σ true * ρ).trace := by
    rw [Matrix.trace_mul_comm (signProj σ true * ρ), ← mul_assoc,
      Cslib.Quantum.signProj_mul_self hσ2 true]
  rw [Matrix.trace_add, pauliChannel_zero, pauliChannel_two, h0, h2,
    ← Matrix.trace_add, ← add_mul,
    show signProj σ false + signProj σ true = 1 from
      Cslib.Quantum.signProj_add_signProj_not σ false,
    one_mul]

/-- The non-selective projective measurement `𝒢_{σ,0} + 𝒢_{σ,2}` maps density matrices to density
matrices. -/
theorem pauliChannel_zero_add_two_isDensityMatrix {σ ρ : Matrix ι ι ℂ} (hσ : σ.IsHermitian)
    (hσ2 : σ * σ = 1) (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (pauliChannel σ 0 ρ + pauliChannel σ 2 ρ) :=
  ⟨(pauliChannel_zero_posSemidef hσ hρ.posSemidef).add
      (pauliChannel_two_posSemidef hσ hρ.posSemidef),
    (pauliChannel_zero_add_two_trace hσ2 ρ).trans hρ.trace_eq_one⟩

/-- Anticommutator identity: `𝒢_{σ,0}[ρ] - 𝒢_{σ,2}[ρ] = (1/2) (σ ρ + ρ σ)`. -/
theorem pauliChannel_zero_sub_two (σ ρ : Matrix ι ι ℂ) :
    pauliChannel σ 0 ρ - pauliChannel σ 2 ρ = (2⁻¹ : ℂ) • (σ * ρ + ρ * σ) := by
  simp only [pauliChannel_zero, pauliChannel_two, signProj, Cslib.BitString.signVal_false,
    Cslib.BitString.signVal_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Commutator identity: `𝒢_{σ,1}[ρ] - 𝒢_{σ,3}[ρ] = -i (σ ρ - ρ σ)` for any involution `σ`. -/
theorem pauliChannel_one_sub_three {σ : Matrix ι ι ℂ} (hσ2 : σ * σ = 1) (ρ : Matrix ι ι ℂ) :
    pauliChannel σ 1 ρ - pauliChannel σ 3 ρ = (-I) • (σ * ρ - ρ * σ) := by
  rw [pauliChannel_one, pauliChannel_three, exp_neg_I_pi_div_four_smul hσ2,
    exp_I_pi_div_four_smul hσ2]
  have hsq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, add_mul, mul_add,
    one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hsq' : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = (2⁻¹ : ℂ) := by rw [sq, hsq]
  linear_combination (I * (ρ * σ) i j - I * (σ * ρ) i j) * (2 * hsq')

/-- Quasi-probability coefficients `L = (1, i/2, -1, -i/2)` for left-multiplication
`σ ρ = ∑ d, L_d • 𝒢_{σ,d}[ρ]` (repaired sign of Eq. `eq:multiply`, `main.tex:789–792`). -/
noncomputable def leftMulCoeff : Fin 4 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => I / 2
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -(I / 2)

/-- Quasi-probability coefficients `R = (1, -i/2, -1, i/2)` for right-multiplication
`ρ σ = ∑ d, R_d • 𝒢_{σ,d}[ρ]` (repaired sign of Eq. `eq:multiply`, `main.tex:793–796`). -/
noncomputable def rightMulCoeff : Fin 4 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -(I / 2)
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => I / 2

@[simp] theorem leftMulCoeff_zero : leftMulCoeff 0 = 1 := by rfl
@[simp] theorem leftMulCoeff_one : leftMulCoeff 1 = I / 2 := by rfl
@[simp] theorem leftMulCoeff_two : leftMulCoeff 2 = -1 := by rfl
@[simp] theorem leftMulCoeff_three : leftMulCoeff 3 = -(I / 2) := by rfl

@[simp] theorem rightMulCoeff_zero : rightMulCoeff 0 = 1 := by rfl
@[simp] theorem rightMulCoeff_one : rightMulCoeff 1 = -(I / 2) := by rfl
@[simp] theorem rightMulCoeff_two : rightMulCoeff 2 = -1 := by rfl
@[simp] theorem rightMulCoeff_three : rightMulCoeff 3 = I / 2 := by rfl

/-- Repaired Appendix A Eq. `eq:multiply` (`main.tex:789–792`): left-multiplication by a Pauli
involution `σ` equals `∑ d : Fin 4, L_d • 𝒢_{σ,d}[ρ]`. -/
theorem left_mul_eq_sum_pauliChannel {σ : Matrix ι ι ℂ} (hσ2 : σ * σ = 1) (ρ : Matrix ι ι ℂ) :
    σ * ρ = ∑ d : Fin 4, leftMulCoeff d • pauliChannel σ d ρ := by
  rw [Fin.sum_univ_four]
  simp only [leftMulCoeff_zero, leftMulCoeff_one, leftMulCoeff_two, leftMulCoeff_three,
    one_smul, neg_smul]
  have h02 := pauliChannel_zero_sub_two σ ρ
  have h13 := pauliChannel_one_sub_three hσ2 ρ
  have hcomb :
      pauliChannel σ 0 ρ + (I / 2) • pauliChannel σ 1 ρ + -(pauliChannel σ 2 ρ) +
          -((I / 2) • pauliChannel σ 3 ρ) =
        (pauliChannel σ 0 ρ - pauliChannel σ 2 ρ) +
          (I / 2) • (pauliChannel σ 1 ρ - pauliChannel σ 3 ρ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hcomb, h02, h13, smul_smul]
  have hI : (I / 2 : ℂ) * (-I) = (2⁻¹ : ℂ) := by
    calc (I / 2 : ℂ) * (-I) = -(I * I) / 2 := by ring
      _ = -(-1) / 2 := by rw [Complex.I_mul_I]
      _ = 2⁻¹ := by norm_num
  rw [hI]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Repaired Appendix A Eq. `eq:multiply` (`main.tex:793–796`): right-multiplication by a Pauli
involution `σ` equals `∑ d : Fin 4, R_d • 𝒢_{σ,d}[ρ]`. -/
theorem right_mul_eq_sum_pauliChannel {σ : Matrix ι ι ℂ} (hσ2 : σ * σ = 1) (ρ : Matrix ι ι ℂ) :
    ρ * σ = ∑ d : Fin 4, rightMulCoeff d • pauliChannel σ d ρ := by
  rw [Fin.sum_univ_four]
  simp only [rightMulCoeff_zero, rightMulCoeff_one, rightMulCoeff_two, rightMulCoeff_three,
    one_smul, neg_smul]
  have h02 := pauliChannel_zero_sub_two σ ρ
  have h13 := pauliChannel_one_sub_three hσ2 ρ
  have hcomb :
      pauliChannel σ 0 ρ + -((I / 2) • pauliChannel σ 1 ρ) + -(pauliChannel σ 2 ρ) +
          (I / 2) • pauliChannel σ 3 ρ =
        (pauliChannel σ 0 ρ - pauliChannel σ 2 ρ) -
          (I / 2) • (pauliChannel σ 1 ρ - pauliChannel σ 3 ρ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hcomb, h02, h13, smul_smul]
  have hI : (I / 2 : ℂ) * (-I) = (2⁻¹ : ℂ) := by
    calc (I / 2 : ℂ) * (-I) = -(I * I) / 2 := by ring
      _ = -(-1) / 2 := by rw [Complex.I_mul_I]
      _ = 2⁻¹ := by norm_num
  rw [hI]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The `ℓ₁` norm of `leftMulCoeff` is `‖L‖₁ = 3` (yielding `‖L‖₁² = 9` in `main.tex:471`). -/
theorem sum_norm_leftMulCoeff : ∑ d : Fin 4, ‖leftMulCoeff d‖ = 3 := by
  rw [Fin.sum_univ_four]
  simp only [leftMulCoeff_zero, leftMulCoeff_one, leftMulCoeff_two, leftMulCoeff_three,
    norm_one, norm_neg, norm_div, Complex.norm_I, norm_ofNat]
  norm_num

/-- The `ℓ₁` norm of `rightMulCoeff` is `‖R‖₁ = 3` (yielding `‖L‖₁² ‖R‖₁² = 81` in
`main.tex:531`). -/
theorem sum_norm_rightMulCoeff : ∑ d : Fin 4, ‖rightMulCoeff d‖ = 3 := by
  rw [Fin.sum_univ_four]
  simp only [rightMulCoeff_zero, rightMulCoeff_one, rightMulCoeff_two, rightMulCoeff_three,
    norm_one, norm_neg, norm_div, Complex.norm_I, norm_ofNat]
  norm_num

/-- Counterexample to the literal sign in Appendix A Eq. `eq:multiply` (`main.tex:789–796`):
taking `σ = pauliZ` and the pure density matrix `ρ = |+⟩⟨+|`, the printed formula
`𝒢_{σ,0}[ρ] - 𝒢_{σ,2}[ρ] + (2i)⁻¹ (𝒢_{σ,1}[ρ] - 𝒢_{σ,3}[ρ])` equals `ρ * σ` rather than `σ * ρ`,
and `ρ * σ ≠ σ * ρ`. -/
theorem source_eq_multiply_counterexample :
    ∃ (σ ρ : Matrix Bool Bool ℂ),
      σ.IsHermitian ∧ σ * σ = 1 ∧ IsDensityMatrix ρ ∧
      pauliChannel σ 0 ρ - pauliChannel σ 2 ρ +
        ((2 * I)⁻¹ : ℂ) • (pauliChannel σ 1 ρ - pauliChannel σ 3 ρ) ≠ σ * ρ ∧
      pauliChannel σ 0 ρ - pauliChannel σ 2 ρ -
        ((2 * I)⁻¹ : ℂ) • (pauliChannel σ 1 ρ - pauliChannel σ 3 ρ) ≠ ρ * σ := by
  let plus : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 (fun _ : Bool ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
  have hplus_norm : ‖plus‖ = 1 := by
    have hsq : ‖plus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [plus, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg plus]
  have hcoeff : ((2 * I)⁻¹ : ℂ) * (-I) = -(2⁻¹ : ℂ) := by
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
  have hZρ_ne : pauliZ * pureState plus ≠ pureState plus * pauliZ := by
    intro heq
    have h01 := congrFun (congrFun heq false) true
    simp only [Matrix.mul_apply, Fintype.sum_bool, Cslib.Quantum.pauliZ_apply,
      Cslib.Quantum.pureState_apply, plus, Bool.false_eq_true, ↓reduceIte,
      zero_mul, add_zero, zero_add, one_mul, mul_neg, mul_one, mul_zero,
      star_def, Complex.conj_ofReal] at h01
    have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (by positivity : Real.sqrt 2 ≠ 0)
    have hpos : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero hne hne
    apply hpos
    linear_combination h01 / 2
  refine ⟨pauliZ, pureState plus, Cslib.Quantum.pauliZ_isHermitian,
    Cslib.Quantum.pauliZ_mul_self,
    Cslib.Quantum.isDensityMatrix_pureState hplus_norm, ?_, ?_⟩
  · rw [pauliChannel_zero_sub_two, pauliChannel_one_sub_three Cslib.Quantum.pauliZ_mul_self,
      smul_smul, hcoeff]
    have hlhs :
        (2⁻¹ : ℂ) • (pauliZ * pureState plus + pureState plus * pauliZ) +
          (-(2⁻¹ : ℂ)) • (pauliZ * pureState plus - pureState plus * pauliZ) =
        pureState plus * pauliZ := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs]
    exact hZρ_ne.symm
  · rw [pauliChannel_zero_sub_two, pauliChannel_one_sub_three Cslib.Quantum.pauliZ_mul_self,
      smul_smul, hcoeff]
    have hlhs :
        (2⁻¹ : ℂ) • (pauliZ * pureState plus + pureState plus * pauliZ) -
          (-(2⁻¹ : ℂ)) • (pauliZ * pureState plus - pureState plus * pauliZ) =
        pauliZ * pureState plus := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlhs]
    exact hZρ_ne

end PauliChannels

end Papers.arxiv_2408_01833
