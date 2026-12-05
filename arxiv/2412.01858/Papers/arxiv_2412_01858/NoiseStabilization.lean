module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhant Dutta, Nouhaila Innan, Sadok Ben
   Yahia, Muhammad Shafique, David Esteban Bernal Neira, "MQFL-FHE: Multimodal Quantum Federated
   Learning Framework with Fully Homomorphic Encryption", arXiv:2412.01858,
   https://arxiv.org/abs/2412.01858, DOI: https://doi.org/10.1109/IJCNN64981.2025.11228914.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2412_01858.QuantumCircuits
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Error Propagation and Noise Stabilization on `SO(3)`

Formalizes the mathematical analysis of error propagation and periodic noise stabilization from
Appendix A of `arXiv:2412.01858` (`main.tex:450–490`, Eqs. (12)–(17)) under standard Lean axioms,
reusing `TauCeti.crossProductMatrix`, `TauCeti.pauli`, `TauCeti.pauliCoord`, and `TauCeti.SU2`.

## Main definitions

* `generatorJ`: the `3 × 3` infinitesimal generator matrix `J` of Eq. (15) (`main.tex:466–470`).
* `generatorAxis`, `angularFreq`, `oscillationPeriod`: the rotation axis `(0, θ, φ + ψ)`,
  angular frequency `Ω = √(θ² + (φ + ψ)²)`, and oscillation period `T = 2π / Ω` of Eq. (16)
  (`main.tex:475`).
* `rodriguesMat`, `rotationSP`: Rodrigues rotation matrix and the finite rotation matrix
  `SP(t) = exp(t • J)` of Eq. (17) (`main.tex:464, 486`).
* `rowAct`, `colAct`, `azimuth`, `elevation`, `deltaAz`, `deltaEl`: Euclidean vector actions and
  azimuthal / elevation angular error trajectories `Δ_az(t)` and `Δ_el(t)` of Eqs. (13)–(14)
  (`main.tex:458, 462`).
* `blochRot`: Bloch-sphere adjoint rotation `SU(2) → Matrix (Fin 3) (Fin 3) ℝ` through
  `TauCeti.pauli`.

## Main results

* `generatorJ_eq_crossProductMatrix`, `trace_generatorJ`, `transpose_generatorJ`,
  `generatorJ_cube`: `J` is the skew-symmetric traceless hat matrix of `(0, θ, φ + ψ)` satisfying
  `J³ = -Ω² J`.
* `det_sub_generatorJ_complex`, `isEigenvalue_generatorJ_iff`: characteristic polynomial
  `λ(λ² + Ω²)` and exact complex spectrum `{0, iΩ, -iΩ}` (`main.tex:473`).
* `rotationSP_eq_rodrigues`, `rotationSP_closed_form`, `rotationSP_mem_specialOrthogonalGroup`,
  `det_rotationSP`, `trace_rotationSP`: Rodrigues closed form of `SP(t) = exp(t • J)` in `SO(3)`.
* `rotationSP_add_period`, `rotationSP_eq_one_iff`, `oscillationPeriod_isMinimalPositivePeriod`:
  exact periodicity and minimal positive period `T = 2π / √(θ² + (φ + ψ)²)` for `Ω > 0`
  (clarifying the "fundamental frequency" wording of `main.tex:473` vs. "periodicity" in
  `main.tex:489`, and proving degeneracy at `θ = φ + ψ = 0`).
* `norm_rotationSP_rowAct`, `error_norm_invariant_rotationSP`, `deltaAz_periodic`,
  `deltaEl_periodic`, `deltaAz_bounded`, `deltaEl_bounded`: exact Euclidean error-norm confinement
  and periodic bounded oscillation of `Δ_az(t)` and `Δ_el(t)`.
* `discrete_perp_drift_sum_eq_zero`: exact periodic cancellation of constant additive drift
  orthogonal to the rotation axis over one period `m ≥ 2` steps.
* `blochRot_eulerSU2_eq_rotZYZ`, `hasDerivAt_blochRot_eulerSU2`: exact Bloch-sphere `SU(2) → SO(3)`
  formula for `eulerSU2 φ θ ψ` and proof that its infinitesimal generator at `t = 0` is `J`.
-/

public section

namespace Papers.arxiv_2412_01858

open Matrix Complex
open scoped Real

/-! ### 1. Generator matrix `J` (Eq. (15)) and its Lie-algebraic / spectral properties -/

/-- Infinitesimal generator matrix `J` of Appendix A Eq. (15) (`main.tex:466–470`):
`[[0, -(φ + ψ), θ], [φ + ψ, 0, 0], [-θ, 0, 0]]`. -/
def generatorJ (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -(φ + ψ), θ], ![φ + ψ, 0, 0], ![-θ, 0, 0]]

/-- The axis vector `(0, θ, φ + ψ) ∈ ℝ³` whose cross-product hat matrix is `generatorJ φ θ ψ`. -/
def generatorAxis (φ θ ψ : ℝ) : Fin 3 → ℝ :=
  ![0, θ, φ + ψ]

/-- Angular frequency `Ω = √(θ² + (φ + ψ)²)` determined by the nonzero eigenvalues `±iΩ` of `J`. -/
noncomputable def angularFreq (φ θ ψ : ℝ) : ℝ :=
  Real.sqrt (θ ^ 2 + (φ + ψ) ^ 2)

/-- Fundamental oscillation period `T = 2π / √(θ² + (φ + ψ)²)` (denoted `ω` in Appendix A Eq. (16),
`main.tex:475`, and described as periodicity in `main.tex:489`). -/
noncomputable def oscillationPeriod (φ θ ψ : ℝ) : ℝ :=
  2 * Real.pi / angularFreq φ θ ψ

/-- Unit rotation axis `Ω⁻¹ • (0, θ, φ + ψ)` for `Ω > 0`. -/
noncomputable def unitGeneratorAxis (φ θ ψ : ℝ) : Fin 3 → ℝ :=
  (angularFreq φ θ ψ)⁻¹ • generatorAxis φ θ ψ

/-- Rodrigues rotation matrix `I₃ + sin α • n̂ + (1 - cos α) • n̂²` about axis `n : Fin 3 → ℝ`. -/
noncomputable def rodriguesMat (n : Fin 3 → ℝ) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin α • TauCeti.crossProductMatrix ℝ n +
    (1 - Real.cos α) • (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n)

/-- Exact identification of Eq. (15) with `TauCeti.crossProductMatrix ℝ ![0, θ, φ + ψ]`. -/
theorem generatorJ_eq_crossProductMatrix (φ θ ψ : ℝ) :
    generatorJ φ θ ψ = TauCeti.crossProductMatrix ℝ (generatorAxis φ θ ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generatorJ, generatorAxis, TauCeti.crossProductMatrix_apply]

/-- `J` is traceless (`main.tex:486`): `tr(J) = 0`. -/
@[simp]
theorem trace_generatorJ (φ θ ψ : ℝ) : (generatorJ φ θ ψ).trace = 0 := by
  simp [generatorJ, Matrix.trace_fin_three]

/-- `J` is skew-symmetric: `Jᵀ = -J`. -/
@[simp]
theorem transpose_generatorJ (φ θ ψ : ℝ) : (generatorJ φ θ ψ)ᵀ = -generatorJ φ θ ψ := by
  rw [generatorJ_eq_crossProductMatrix, TauCeti.transpose_crossProductMatrix]

/-- Squared Euclidean norm of the rotation axis: `‖(0, θ, φ + ψ)‖² = θ² + (φ + ψ)²`. -/
theorem generatorAxis_dotProduct_self (φ θ ψ : ℝ) :
    generatorAxis φ θ ψ ⬝ᵥ generatorAxis φ θ ψ = θ ^ 2 + (φ + ψ) ^ 2 := by
  simp [generatorAxis, dotProduct, Fin.sum_univ_three]
  ring

/-- `angularFreq φ θ ψ ^ 2 = θ² + (φ + ψ)²`. -/
theorem angularFreq_sq (φ θ ψ : ℝ) :
    angularFreq φ θ ψ ^ 2 = θ ^ 2 + (φ + ψ) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `angularFreq φ θ ψ > 0` whenever `θ² + (φ + ψ)² > 0`. -/
theorem angularFreq_pos {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) :
    0 < angularFreq φ θ ψ :=
  Real.sqrt_pos.mpr hΩ

/-- `unitGeneratorAxis` has unit Euclidean norm whenever `θ² + (φ + ψ)² > 0`. -/
theorem unitGeneratorAxis_dotProduct_self {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) :
    unitGeneratorAxis φ θ ψ ⬝ᵥ unitGeneratorAxis φ θ ψ = 1 := by
  have hpos : 0 < angularFreq φ θ ψ := angularFreq_pos hΩ
  have hsq : angularFreq φ θ ψ ^ 2 = θ ^ 2 + (φ + ψ) ^ 2 := angularFreq_sq φ θ ψ
  simp only [unitGeneratorAxis, dotProduct_smul, smul_dotProduct, generatorAxis_dotProduct_self,
    smul_eq_mul]
  rw [← hsq]
  field_simp [hpos.ne']

/-- Cubic minimal-polynomial identity `J³ = -(θ² + (φ + ψ)²) • J`. -/
theorem generatorJ_cube (φ θ ψ : ℝ) :
    generatorJ φ θ ψ ^ 3 = -(θ ^ 2 + (φ + ψ) ^ 2) • generatorJ φ θ ψ := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [generatorJ_eq_crossProductMatrix, pow_succ, pow_two, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul, zero_sub,
    generatorAxis_dotProduct_self, Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec,
    neg_smul]

/-- Complex characteristic polynomial of `J`:
`det(λ I - J_ℂ) = λ (λ - i Ω) (λ + i Ω)` where `Ω = √(θ² + (φ + ψ)²)` (`main.tex:473`). -/
theorem det_sub_generatorJ_complex (φ θ ψ : ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (generatorJ φ θ ψ).map Complex.ofReal).det =
      μ * (μ - Complex.I * (angularFreq φ θ ψ : ℂ)) *
        (μ + Complex.I * (angularFreq φ θ ψ : ℂ)) := by
  have hsq : (angularFreq φ θ ψ : ℂ) ^ 2 = (θ : ℂ) ^ 2 + ((φ : ℂ) + (ψ : ℂ)) ^ 2 := by
    exact_mod_cast angularFreq_sq φ θ ψ
  simp [Matrix.det_fin_three, generatorJ]
  linear_combination -μ * hsq + μ * (angularFreq φ θ ψ : ℂ) ^ 2 * Complex.I_sq

/-- Exact complex spectrum of `J` (`main.tex:473`): `μ ∈ ℂ` is an eigenvalue of `J` if and only if
`μ ∈ {0, iΩ, -iΩ}` where `Ω = √(θ² + (φ + ψ)²)`. -/
theorem isEigenvalue_generatorJ_iff (φ θ ψ : ℝ) (μ : ℂ) :
    (∃ v : Fin 3 → ℂ, v ≠ 0 ∧ (generatorJ φ θ ψ).map Complex.ofReal *ᵥ v = μ • v) ↔
      μ = 0 ∨ μ = Complex.I * (angularFreq φ θ ψ : ℂ) ∨
        μ = -(Complex.I * (angularFreq φ θ ψ : ℂ)) := by
  let JC : Matrix (Fin 3) (Fin 3) ℂ := (generatorJ φ θ ψ).map Complex.ofReal
  constructor
  · rintro ⟨v, hv, hmv⟩
    have hker : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - JC) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmv, sub_self]
    have hdet : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - JC).det = 0 := by
      by_contra hne
      exact hv (Matrix.eq_zero_of_mulVec_eq_zero hne hker)
    rw [det_sub_generatorJ_complex] at hdet
    rcases mul_eq_zero.mp hdet with h1 | h3
    · rcases mul_eq_zero.mp h1 with hμ | h2
      · exact Or.inl hμ
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))
  · intro hμ
    have hsq : (angularFreq φ θ ψ : ℂ) ^ 2 = (θ : ℂ) ^ 2 + ((φ : ℂ) + (ψ : ℂ)) ^ 2 := by
      exact_mod_cast angularFreq_sq φ θ ψ
    rcases hμ with rfl | rfl | rfl
    · by_cases hzero : θ = 0 ∧ φ + ψ = 0
      · refine ⟨![1, 0, 0], ?_, ?_⟩
        · intro h
          have h0 := congrFun h 0
          simp at h0
        · ext i
          fin_cases i <;>
            simp [generatorJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hzero.1, hzero.2]
      · refine ⟨![0, (θ : ℂ), (φ : ℂ) + (ψ : ℂ)], ?_, ?_⟩
        · intro h
          apply hzero
          have h1 := congrFun h 1
          have h2 := congrFun h 2
          simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
            Pi.zero_apply] at h1 h2
          exact ⟨Complex.ofReal_eq_zero.mp h1,
            Complex.ofReal_eq_zero.mp (by push_cast; exact h2)⟩
        · ext i
          fin_cases i <;>
            simp [generatorJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
    · by_cases hΩ0 : angularFreq φ θ ψ = 0
      · have hzero : θ = 0 ∧ φ + ψ = 0 := by
          have hsum : θ ^ 2 + (φ + ψ) ^ 2 = 0 := by
            rw [← angularFreq_sq, hΩ0]; norm_num
          exact ⟨by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)],
            by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)]⟩
        refine ⟨![1, 0, 0], ?_, ?_⟩
        · intro h; have h0 := congrFun h 0; simp at h0
        · rw [hΩ0]
          ext i
          fin_cases i <;>
            simp [generatorJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hzero.1, hzero.2]
      · refine ⟨![Complex.I * (angularFreq φ θ ψ : ℂ), (φ : ℂ) + (ψ : ℂ), -(θ : ℂ)], ?_, ?_⟩
        · intro h
          have h0 := congrFun h 0
          simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero, Complex.I_ne_zero,
            false_or, Complex.ofReal_eq_zero] at h0
          exact hΩ0 h0
        · ext i
          fin_cases i <;>
            simp [generatorJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · linear_combination hsq - (angularFreq φ θ ψ : ℂ) ^ 2 * Complex.I_sq
          · ring
          · ring
    · by_cases hΩ0 : angularFreq φ θ ψ = 0
      · have hzero : θ = 0 ∧ φ + ψ = 0 := by
          have hsum : θ ^ 2 + (φ + ψ) ^ 2 = 0 := by
            rw [← angularFreq_sq, hΩ0]; norm_num
          exact ⟨by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)],
            by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)]⟩
        refine ⟨![1, 0, 0], ?_, ?_⟩
        · intro h; have h0 := congrFun h 0; simp at h0
        · rw [hΩ0]
          ext i
          fin_cases i <;>
            simp [generatorJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hzero.1, hzero.2]
      · refine ⟨![-(Complex.I * (angularFreq φ θ ψ : ℂ)), (φ : ℂ) + (ψ : ℂ), -(θ : ℂ)], ?_, ?_⟩
        · intro h
          have h0 := congrFun h 0
          simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero, mul_eq_zero,
            Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero] at h0
          exact hΩ0 h0
        · ext i
          fin_cases i <;>
            simp [generatorJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          · linear_combination hsq - (angularFreq φ θ ψ : ℂ) ^ 2 * Complex.I_sq
          · ring
          · ring

/-! ### 2. Rodrigues exponential formula for `SP(t) = exp(t • J)` (Eq. (17)) -/

private theorem crossProductMatrix_sq_mulVec (n v : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n) *ᵥ v =
      (n ⬝ᵥ v) • n - (n ⬝ᵥ n) • v := by
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul', dotProduct_comm]

private theorem rodriguesMat_mulVec_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α : ℝ)
    (v : Fin 3 → ℝ) :
    rodriguesMat n α *ᵥ v =
      Real.cos α • v + Real.sin α • (n ⨯₃ v) + ((1 - Real.cos α) * (n ⬝ᵥ v)) • n := by
  simp only [rodriguesMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    TauCeti.crossProductMatrix_mulVec, crossProductMatrix_sq_mulVec, hn, one_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem trace_rodriguesMat {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α : ℝ) :
    (rodriguesMat n α).trace = 1 + 2 * Real.cos α := by
  have htrN : (TauCeti.crossProductMatrix ℝ n).trace = 0 := by
    simp [Matrix.trace_fin_three, TauCeti.crossProductMatrix_apply]
  have htrN2 : (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n).trace = -2 := by
    have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn
    simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]
    linear_combination -2 * hn'
  rw [rodriguesMat, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_smul, Matrix.trace_smul, htrN, htrN2]
  simp only [smul_eq_mul, mul_zero, add_zero]
  norm_num
  ring

private theorem rodriguesMat_eq_one_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α : ℝ) :
    rodriguesMat n α = 1 ↔ Real.cos α = 1 := by
  constructor
  · intro h
    have ht := congrArg Matrix.trace h
    rw [trace_rodriguesMat hn] at ht
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
      simp
    linarith
  · intro hcos
    have hsin : Real.sin α = 0 := by
      have hsc := Real.sin_sq_add_cos_sq α
      rw [hcos] at hsc
      nlinarith
    simp [rodriguesMat, hcos, hsin]

private theorem rodriguesMat_mulVec_eq_self_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {α : ℝ} (hα : Real.cos α ≠ 1) (v : Fin 3 → ℝ) :
    rodriguesMat n α *ᵥ v = v ↔ ∃ c : ℝ, v = c • n := by
  have hfix_n : rodriguesMat n α *ᵥ n = n := by
    rw [rodriguesMat_mulVec_of_unit hn, hn, cross_self]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_one]
    ring
  constructor
  · intro hv
    refine ⟨n ⬝ᵥ v, ?_⟩
    set w : Fin 3 → ℝ := v - (n ⬝ᵥ v) • n
    have hnw : n ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
    have hRw : rodriguesMat n α *ᵥ w = w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv, hfix_n]
    have hw_eq : Real.cos α • w + Real.sin α • (n ⨯₃ w) = w := by
      have h1 := rodriguesMat_mulVec_of_unit hn α w
      rw [hRw, hnw, mul_zero, zero_smul, add_zero] at h1
      exact h1.symm
    have hw_norm : w ⬝ᵥ w = 0 := by
      have hdot := congrArg (fun u => w ⬝ᵥ u) hw_eq
      simp only [dotProduct_add, dotProduct_smul, dot_cross_self, smul_eq_mul, mul_zero,
        add_zero] at hdot
      have h1c : 1 - Real.cos α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
      have hmul : (1 - Real.cos α) * (w ⬝ᵥ w) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left h1c
    have hw0 : w = 0 := by
      have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hw_norm
      ext i
      fin_cases i <;> simp <;> nlinarith
    exact sub_eq_zero.mp hw0
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hfix_n]

private theorem crossProductMatrix_pow_odd {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (m : ℕ) :
    TauCeti.crossProductMatrix ℝ n ^ (2 * m + 1) =
      (-1 : ℝ) ^ m • TauCeti.crossProductMatrix ℝ n := by
  have hcube : TauCeti.crossProductMatrix ℝ n ^ 3 = -TauCeti.crossProductMatrix ℝ n := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [pow_succ, pow_two, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
      TauCeti.crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul', dot_self_cross,
      zero_smul, zero_sub, hn, one_smul, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec]
  induction m with
  | zero => simp
  | succ m ih =>
      have hpow : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hpow, pow_add, ih, smul_mul_assoc, ← pow_succ', show (1 : ℕ) + 2 = 3 by rfl, hcube,
        smul_neg, pow_succ, mul_neg_one, neg_smul]

private theorem crossProductMatrix_pow_even_succ {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (m : ℕ) :
    TauCeti.crossProductMatrix ℝ n ^ (2 * (m + 1)) =
      (-1 : ℝ) ^ m • (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n) := by
  have hpow : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [hpow, pow_succ, crossProductMatrix_pow_odd hn m, smul_mul_assoc]

private theorem hasSum_cos_series (θ : ℝ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m * θ ^ (2 * m) / (2 * m).factorial) (Real.cos θ) := by
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((θ : ℂ) * Complex.I)
  have hre := hexp.map Complex.reCLM Complex.reCLM.continuous
  have hval : Complex.reCLM (NormedSpace.exp ((θ : ℂ) * Complex.I)) = Real.cos θ := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hval] at hre
  have hterm : ∀ k : ℕ,
      Complex.reCLM ((k.factorial : ℂ)⁻¹ • ((θ : ℂ) * Complex.I) ^ k) =
        if Even k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0 := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m + m = 2 * m := by omega
      rw [hm, Nat.mul_div_right m (by omega)]
      simp only [even_two_mul, ↓reduceIte]
      have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
        rw [pow_mul, Complex.I_sq]
      simp only [Complex.reCLM_apply, smul_eq_mul, mul_pow, hI, ← Complex.ofReal_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      have hcast : (((-1 : ℂ) ^ m) : ℂ) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · have hnot : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      simp only [hnot, ↓reduceIte]
      have hI : Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]
        push_cast
        rfl
      simp only [Complex.reCLM_apply, smul_eq_mul, mul_pow, hI, ← Complex.ofReal_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hre' : HasSum (fun k : ℕ =>
      if Even k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) (Real.cos θ) := by
    have hfun : (fun k : ℕ => if Even k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) =
        Complex.reCLM ∘ fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((θ : ℂ) * Complex.I) ^ k :=
      funext fun k => (hterm k).symm
    rw [hfun]
    exact hre
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp only at h; omega
  have hcomp : HasSum
      ((fun k : ℕ => if Even k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) ∘
        fun m : ℕ => 2 * m) (Real.cos θ) := by
    refine (hinj.hasSum_iff ?_).mpr hre'
    intro k hk
    have hnot : ¬Even k := by
      rintro ⟨m, rfl⟩
      exact hk ⟨m, by dsimp only; omega⟩
    simp [hnot]
  have hfun2 : (fun m : ℕ => (-1 : ℝ) ^ m * θ ^ (2 * m) / (2 * m).factorial) =
      (fun k : ℕ => if Even k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) ∘
        fun m : ℕ => 2 * m := by
    funext m
    simp
  rw [hfun2]
  exact hcomp

private theorem hasSum_sin_series (θ : ℝ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m * θ ^ (2 * m + 1) / (2 * m + 1).factorial) (Real.sin θ) := by
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((θ : ℂ) * Complex.I)
  have him := hexp.map Complex.imCLM Complex.imCLM.continuous
  have hval : Complex.imCLM (NormedSpace.exp ((θ : ℂ) * Complex.I)) = Real.sin θ := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hval] at him
  have hterm : ∀ k : ℕ,
      Complex.imCLM ((k.factorial : ℂ)⁻¹ • ((θ : ℂ) * Complex.I) ^ k) =
        if Odd k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0 := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m + m = 2 * m := by omega
      have hnot : ¬Odd (2 * m) := Nat.not_odd_iff_even.mpr (even_two_mul m)
      rw [hm]
      simp only [hnot, ↓reduceIte]
      have hI : Complex.I ^ (2 * m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
        rw [pow_mul, Complex.I_sq]; push_cast; rfl
      simp only [Complex.imCLM_apply, smul_eq_mul, mul_pow, hI, ← Complex.ofReal_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
    · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [hodd, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]
      have hI : Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
      simp only [Complex.imCLM_apply, smul_eq_mul, mul_pow, hI, ← Complex.ofReal_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.mul_I_im, Complex.ofReal_re]
      ring
  have him' : HasSum (fun k : ℕ =>
      if Odd k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) (Real.sin θ) := by
    have hfun : (fun k : ℕ => if Odd k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) =
        Complex.imCLM ∘ fun k : ℕ => (k.factorial : ℂ)⁻¹ • ((θ : ℂ) * Complex.I) ^ k :=
      funext fun k => (hterm k).symm
    rw [hfun]
    exact him
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by dsimp only at h; omega
  have hcomp : HasSum
      ((fun k : ℕ => if Odd k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) ∘
        fun m : ℕ => 2 * m + 1) (Real.sin θ) := by
    refine (hinj.hasSum_iff ?_).mpr him'
    intro k hk
    have hnot : ¬Odd k := by
      rintro ⟨m, rfl⟩
      exact hk ⟨m, rfl⟩
    simp [hnot]
  have hfun2 : (fun m : ℕ => (-1 : ℝ) ^ m * θ ^ (2 * m + 1) / (2 * m + 1).factorial) =
      (fun k : ℕ => if Odd k then (-1 : ℝ) ^ (k / 2) * θ ^ k / k.factorial else 0) ∘
        fun m : ℕ => 2 * m + 1 := by
    funext m
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [hodd, hdiv]
  rw [hfun2]
  exact hcomp

/-- Exact Rodrigues exponential identity:
`NormedSpace.exp (α • TauCeti.crossProductMatrix ℝ n) = rodriguesMat n α`
for any unit axis `n` (`n ⬝ᵥ n = 1`). -/
theorem exp_smul_crossProductMatrix_eq_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α : ℝ) :
    NormedSpace.exp (α • TauCeti.crossProductMatrix ℝ n) = rodriguesMat n α := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ n
  have hhas : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℚ) • (α • N) ^ k) (rodriguesMat n α) := by
    have heven : HasSum (fun m : ℕ => (((2 * m).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * m)))
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - Real.cos α) • (N * N)) := by
      have hcos := (hasSum_cos_series α).neg.smul_const (N * N)
      rw [← hasSum_nat_add_iff' 1] at hcos
      have hval : (-Real.cos α) • (N * N) -
          ∑ i ∈ Finset.range 1,
            (-((-1 : ℝ) ^ i * α ^ (2 * i) / (2 * i).factorial)) • (N * N) =
          (1 - Real.cos α) • (N * N) := by
        simp only [Finset.sum_range_one, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
          mul_one, div_one, neg_smul, one_smul, sub_neg_eq_add, sub_smul]
        abel
      rw [hval] at hcos
      have h0 : HasSum (fun m : ℕ =>
          if m = 0 then (1 : Matrix (Fin 3) (Fin 3) ℝ)
          else (((2 * m).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * m)))
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - Real.cos α) • (N * N)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, ↓reduceIte, add_sub_cancel_left]
        have hfun : (fun m : ℕ =>
            if m + 1 = 0 then (1 : Matrix (Fin 3) (Fin 3) ℝ)
            else (((2 * (m + 1)).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * (m + 1)))) =
            fun m : ℕ =>
              (-((-1 : ℝ) ^ (m + 1) * α ^ (2 * (m + 1)) / (2 * (m + 1)).factorial)) • (N * N) := by
          funext m
          have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
          simp only [hne, ↓reduceIte, N]
          rw [smul_pow, crossProductMatrix_pow_even_succ hn m, smul_smul, smul_smul]
          congr 1
          rw [pow_succ]
          ring
        rw [hfun]
        exact hcos
      have hfun0 : (fun m : ℕ => (((2 * m).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * m))) =
          fun m : ℕ => if m = 0 then (1 : Matrix (Fin 3) (Fin 3) ℝ)
            else (((2 * m).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * m)) := by
        funext m
        cases m <;> simp
      rw [hfun0]
      exact h0
    have hodd : HasSum (fun m : ℕ => (((2 * m + 1).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * m + 1)))
        (Real.sin α • N) := by
      have hfun : (fun m : ℕ => (((2 * m + 1).factorial : ℝ)⁻¹) • ((α • N) ^ (2 * m + 1))) =
          fun m : ℕ => ((-1 : ℝ) ^ m * α ^ (2 * m + 1) / (2 * m + 1).factorial) • N := by
        funext m
        simp only [N]
        rw [smul_pow, crossProductMatrix_pow_odd hn m, smul_smul, smul_smul]
        congr 1
        ring
      rw [hfun]
      exact (hasSum_sin_series α).smul_const N
    have hsum : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (α • N) ^ k)
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - Real.cos α) • (N * N) + Real.sin α • N) :=
      heven.even_add_odd hodd
    have hrhs : (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 - Real.cos α) • (N * N) +
        Real.sin α • N = rodriguesMat n α := by
      unfold rodriguesMat
      abel
    rw [hrhs] at hsum
    have hfun_rat : (fun k : ℕ => (k.factorial⁻¹ : ℚ) • (α • N) ^ k) =
        fun k : ℕ => (k.factorial : ℝ)⁻¹ • (α • N) ^ k := by
      funext k
      ext i j
      simp [Rat.smul_def]
    rw [hfun_rat]
    exact hsum
  rw [NormedSpace.exp_eq_tsum_rat]
  exact hhas.tsum_eq

/-- Finite rotation matrix `SP(t) = exp(t • J)` of Appendix A Eq. (17) (`main.tex:464, 486`). -/
noncomputable def rotationSP (φ θ ψ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (t • generatorJ φ θ ψ)

/-- At `t = 0`, `SP(0) = I₃`. -/
@[simp]
theorem rotationSP_zero (φ θ ψ : ℝ) : rotationSP φ θ ψ 0 = 1 := by
  simp [rotationSP]

/-- One-parameter group law `SP(s + t) = SP(s) * SP(t)`. -/
theorem rotationSP_add (φ θ ψ s t : ℝ) :
    rotationSP φ θ ψ (s + t) = rotationSP φ θ ψ s * rotationSP φ θ ψ t := by
  simp only [rotationSP, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (generatorJ φ θ ψ)).smul_left s).smul_right t)

/-- Exact Rodrigues identification of `SP(t)` when `Ω = √(θ² + (φ + ψ)²) > 0`:
`SP(t) = rodriguesMat (unitGeneratorAxis φ θ ψ) (t * Ω)`. -/
theorem rotationSP_eq_rodrigues {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) (t : ℝ) :
    rotationSP φ θ ψ t =
      rodriguesMat (unitGeneratorAxis φ θ ψ) (t * angularFreq φ θ ψ) := by
  have hpos : 0 < angularFreq φ θ ψ := angularFreq_pos hΩ
  have hsmul : t • generatorJ φ θ ψ =
      (t * angularFreq φ θ ψ) • TauCeti.crossProductMatrix ℝ (unitGeneratorAxis φ θ ψ) := by
    rw [generatorJ_eq_crossProductMatrix, unitGeneratorAxis, map_smul, smul_smul]
    congr 1
    field_simp [hpos.ne']
  rw [rotationSP, hsmul]
  exact exp_smul_crossProductMatrix_eq_rodrigues (unitGeneratorAxis_dotProduct_self hΩ) _

/-- Closed-form Rodrigues expansion of `SP(t)` directly in terms of `J` and `J²`:
`SP(t) = I₃ + (sin(tΩ) / Ω) • J + ((1 - cos(tΩ)) / Ω²) • J²` when `Ω > 0`. -/
theorem rotationSP_closed_form {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) (t : ℝ) :
    rotationSP φ θ ψ t =
      1 + (Real.sin (t * angularFreq φ θ ψ) / angularFreq φ θ ψ) • generatorJ φ θ ψ +
        ((1 - Real.cos (t * angularFreq φ θ ψ)) / angularFreq φ θ ψ ^ 2) •
          (generatorJ φ θ ψ * generatorJ φ θ ψ) := by
  rw [rotationSP_eq_rodrigues hΩ t, rodriguesMat, unitGeneratorAxis, map_smul,
    ← generatorJ_eq_crossProductMatrix, smul_smul, smul_mul_smul_comm, smul_smul,
    div_eq_mul_inv, div_eq_mul_inv, ← sq, ← inv_pow]

/-- At the degenerate point `θ = 0` and `φ + ψ = 0`, `J = 0` and `SP(t) = I₃` for all `t`. -/
theorem rotationSP_eq_one_of_degenerate {φ θ ψ : ℝ} (hθ : θ = 0) (hφψ : φ + ψ = 0) (t : ℝ) :
    rotationSP φ θ ψ t = 1 := by
  have hJ : generatorJ φ θ ψ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generatorJ, hθ, hφψ]
  simp [rotationSP, hJ]

/-- Transpose identity `SP(t)ᵀ = SP(-t)`. -/
@[simp]
theorem transpose_rotationSP (φ θ ψ t : ℝ) : (rotationSP φ θ ψ t)ᵀ = rotationSP φ θ ψ (-t) := by
  rw [rotationSP, ← Matrix.exp_transpose, Matrix.transpose_smul, transpose_generatorJ, smul_neg,
    ← neg_smul, rotationSP]

/-- `SP(t)` is orthogonal (`SP(t) ∈ O(3)`) for all `φ, θ, ψ, t ∈ ℝ`. -/
theorem rotationSP_mem_orthogonalGroup (φ θ ψ t : ℝ) :
    rotationSP φ θ ψ t ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_rotationSP, ← rotationSP_add,
    add_neg_cancel, rotationSP_zero]

/-- `SP(t)` is continuous in `t`. -/
theorem continuous_rotationSP (φ θ ψ : ℝ) : Continuous (rotationSP φ θ ψ) := by
  by_cases hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2
  · have heq : rotationSP φ θ ψ = fun t =>
        rodriguesMat (unitGeneratorAxis φ θ ψ) (t * angularFreq φ θ ψ) :=
      funext (rotationSP_eq_rodrigues hΩ)
    rw [heq]
    unfold rodriguesMat
    fun_prop
  · have hzero : θ = 0 ∧ φ + ψ = 0 := by
      have hle : θ ^ 2 + (φ + ψ) ^ 2 ≤ 0 := le_of_not_gt hΩ
      exact ⟨by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)],
        by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)]⟩
    have heq : rotationSP φ θ ψ = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      funext (rotationSP_eq_one_of_degenerate hzero.1 hzero.2)
    rw [heq]
    exact continuous_const

/-- `det (SP(t)) = 1` for all `φ, θ, ψ, t ∈ ℝ`. -/
@[simp]
theorem det_rotationSP (φ θ ψ t : ℝ) : (rotationSP φ θ ψ t).det = 1 := by
  have hsq : Set.EqOn ((fun s : ℝ => (rotationSP φ θ ψ s).det) ^ 2)
      ((fun _ : ℝ => (1 : ℝ)) ^ 2) Set.univ := by
    intro s _
    simp only [Pi.pow_apply, sq]
    have hmul : rotationSP φ θ ψ s * (rotationSP φ θ ψ s)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (rotationSP_mem_orthogonalGroup φ θ ψ s)
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    simpa using hdet
  have hcont : Continuous fun s : ℝ => (rotationSP φ θ ψ s).det :=
    (continuous_rotationSP φ θ ψ).matrix_det
  have hone := (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ)).eq_of_sq_eq
    hcont.continuousOn continuous_const.continuousOn hsq (by intro _ _; norm_num)
    (y := 0) (by simp) (by simp)
  simpa using hone (Set.mem_univ t)

/-- `SP(t) ∈ SO(3)` for all `φ, θ, ψ, t ∈ ℝ`. -/
theorem rotationSP_mem_specialOrthogonalGroup (φ θ ψ t : ℝ) :
    rotationSP φ θ ψ t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨rotationSP_mem_orthogonalGroup φ θ ψ t, det_rotationSP φ θ ψ t⟩

/-- Exact trace of `SP(t)`: `tr(SP(t)) = 1 + 2 cos(t Ω)` for all `φ, θ, ψ, t ∈ ℝ`. -/
theorem trace_rotationSP (φ θ ψ t : ℝ) :
    (rotationSP φ θ ψ t).trace = 1 + 2 * Real.cos (t * angularFreq φ θ ψ) := by
  by_cases hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2
  · rw [rotationSP_eq_rodrigues hΩ t,
      trace_rodriguesMat (unitGeneratorAxis_dotProduct_self hΩ)]
  · have hzero : θ = 0 ∧ φ + ψ = 0 := by
      have hle : θ ^ 2 + (φ + ψ) ^ 2 ≤ 0 := le_of_not_gt hΩ
      exact ⟨by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)],
        by nlinarith [sq_nonneg θ, sq_nonneg (φ + ψ)]⟩
    have hΩ0 : angularFreq φ θ ψ = 0 := by simp [angularFreq, hzero.1, hzero.2]
    rw [rotationSP_eq_one_of_degenerate hzero.1 hzero.2 t, hΩ0, mul_zero, Real.cos_zero]
    simp
    norm_num

/-! ### 3. Fundamental period `T = 2π / √(θ² + (φ + ψ)²)` (Eq. (16), `main.tex:475, 489`) -/

/-- `oscillationPeriod φ θ ψ > 0` whenever `θ² + (φ + ψ)² > 0`. -/
theorem oscillationPeriod_pos {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) :
    0 < oscillationPeriod φ θ ψ :=
  div_pos (by positivity) (angularFreq_pos hΩ)

/-- Product of the fundamental period and angular frequency equals `2π` (`Ω > 0`). -/
theorem oscillationPeriod_mul_angularFreq {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) :
    oscillationPeriod φ θ ψ * angularFreq φ θ ψ = 2 * Real.pi :=
  div_mul_cancel₀ _ (angularFreq_pos hΩ).ne'

/-- Exact full-period reset `SP(T) = I₃` for `T = 2π / √(θ² + (φ + ψ)²)` (`Ω > 0`). -/
theorem rotationSP_period {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) :
    rotationSP φ θ ψ (oscillationPeriod φ θ ψ) = 1 := by
  rw [rotationSP_eq_rodrigues hΩ, oscillationPeriod_mul_angularFreq hΩ,
    rodriguesMat, Real.sin_two_pi, Real.cos_two_pi]
  simp

/-- Exact periodicity of `SP(t)` with period `T = 2π / √(θ² + (φ + ψ)²)` (`main.tex:475, 489`). -/
theorem rotationSP_add_period {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) (t : ℝ) :
    rotationSP φ θ ψ (t + oscillationPeriod φ θ ψ) = rotationSP φ θ ψ t := by
  rw [rotationSP_add, rotationSP_period hΩ, Matrix.mul_one]

/-- Exact characterization of all periods of `SP(t)` when `Ω > 0`:
`SP(p) = I₃` if and only if `p` is an integer multiple of `T = 2π / √(θ² + (φ + ψ)²)`. -/
theorem rotationSP_eq_one_iff {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) (p : ℝ) :
    rotationSP φ θ ψ p = 1 ↔ ∃ k : ℤ, p = (k : ℝ) * oscillationPeriod φ θ ψ := by
  have hpos : 0 < angularFreq φ θ ψ := angularFreq_pos hΩ
  rw [rotationSP_eq_rodrigues hΩ p,
    rodriguesMat_eq_one_iff (unitGeneratorAxis_dotProduct_self hΩ), Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [oscillationPeriod]
    field_simp [hpos.ne']
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [oscillationPeriod]
    field_simp [hpos.ne']

/-- **Minimal positive period theorem** for Eq. (16) (`main.tex:475, 489`):
whenever `θ² + (φ + ψ)² > 0`, `T = 2π / √(θ² + (φ + ψ)²)` is the strictly minimal positive period
of `t ↦ SP(t)` — every positive period `p` is a positive integer multiple `k * T` with `T ≤ p`. -/
theorem oscillationPeriod_isMinimalPositivePeriod {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2)
    {p : ℝ} (hp : 0 < p) (hper : ∀ t : ℝ, rotationSP φ θ ψ (t + p) = rotationSP φ θ ψ t) :
    oscillationPeriod φ θ ψ ≤ p ∧ ∃ k : ℕ, 0 < k ∧ p = (k : ℝ) * oscillationPeriod φ θ ψ := by
  have hT : 0 < oscillationPeriod φ θ ψ := oscillationPeriod_pos hΩ
  have hp1 : rotationSP φ θ ψ p = 1 := by
    simpa [zero_add, rotationSP_zero] using hper 0
  obtain ⟨k, hk⟩ := (rotationSP_eq_one_iff hΩ p).mp hp1
  have hkpos : 0 < k := by
    by_contra hle
    push Not at hle
    have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    have hmul : (k : ℝ) * oscillationPeriod φ θ ψ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hkr hT.le
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have : (1 : ℤ) ≤ k := hkpos
    exact_mod_cast this
  refine ⟨by nlinarith, k.toNat, by omega, ?_⟩
  have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hkpos)
  rw [hcast, hk]

/-- **Formalization note on Eq. (16) (`main.tex:473–476, 489`)**:
for nonzero `(θ, φ + ψ)`, the quantity `2π / √(θ² + (φ + ψ)²)` equals the fundamental *period* `T`,
which is the reciprocal of the ordinary frequency `Ω / (2π)` (`T * (Ω / (2π)) = 1`). -/
theorem oscillationPeriod_mul_ordinaryFreq {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2) :
    oscillationPeriod φ θ ψ * (angularFreq φ θ ψ / (2 * Real.pi)) = 1 := by
  have hpos : 0 < angularFreq φ θ ψ := angularFreq_pos hΩ
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [oscillationPeriod]
  field_simp [hpos.ne', hpi]

/-- Concrete witness for the Eq. (16) terminology note: at `(φ, θ, ψ) = (1, 3, 3)`,
`angularFreq 1 3 3 = 5`, `oscillationPeriod 1 3 3 = 2π / 5`, and
`oscillationPeriod 1 3 3 ≠ angularFreq 1 3 3`. -/
theorem oscillationPeriod_witness_133 :
    angularFreq 1 3 3 = 5 ∧ oscillationPeriod 1 3 3 = 2 * Real.pi / 5 ∧
      oscillationPeriod 1 3 3 ≠ angularFreq 1 3 3 := by
  have hfreq : angularFreq 1 3 3 = 5 := by
    rw [angularFreq, show (3 : ℝ) ^ 2 + (1 + 3) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hfreq, by rw [oscillationPeriod, hfreq], ?_⟩
  rw [oscillationPeriod, hfreq]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  linarith

/-! ### 4. Euclidean norm confinement and angular deviations `Δ_az(t), Δ_el(t)` (Eqs. (12)–(14)) -/

/-- Row-vector action `v ↦ v · M` on `ℝ³` matching the notation `v · SP(t)` in Eqs. (13)–(14)
(`main.tex:458, 462`). -/
def rowAct (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (v.ofLp ᵥ* M)

/-- Column-vector action `v ↦ M · v` on `ℝ³` matching Eq. (12) (`main.tex:454`). -/
def colAct (M : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

/-- Orthogonal matrices preserve the Euclidean norm under column action. -/
theorem norm_colAct_of_mem_orthogonal {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖colAct M v‖ = ‖v‖ := by
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM
  have hdot : (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose M, Matrix.vecMul_transpose,
      Matrix.transpose_transpose, Matrix.mulVec_mulVec, hMTM, Matrix.one_mulVec]
  have hsq : ‖colAct M v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum (w : EuclideanSpace ℝ (Fin 3)) :
        ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hsum, hsum]
    exact hdot
  have h1 : 0 ≤ ‖colAct M v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

/-- Orthogonal matrices preserve the Euclidean norm under row action `v · M`. -/
theorem norm_rowAct_of_mem_orthogonal {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rowAct M v‖ = ‖v‖ := by
  have hMT : Mᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM
  have hrow : rowAct M v = colAct Mᵀ v := by
    ext i
    simp [rowAct, colAct, Matrix.mulVec_transpose]
  rw [hrow]
  exact norm_colAct_of_mem_orthogonal hMT v

/-- Exact Euclidean norm preservation for `SP(t)` under row action (`main.tex:454, 458, 462`). -/
theorem norm_rotationSP_rowAct (φ θ ψ t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rowAct (rotationSP φ θ ψ t) v‖ = ‖v‖ :=
  norm_rowAct_of_mem_orthogonal (rotationSP_mem_orthogonalGroup φ θ ψ t) v

/-- Exact Euclidean norm preservation for `SP(t)` under column action (`main.tex:454`). -/
theorem norm_rotationSP_colAct (φ θ ψ t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖colAct (rotationSP φ θ ψ t) v‖ = ‖v‖ :=
  norm_colAct_of_mem_orthogonal (rotationSP_mem_orthogonalGroup φ θ ψ t) v

/-- Exact Euclidean error-distance confinement under `SP(t)` (`main.tex:454, 480, 489`):
`‖v_err · SP(t) - v · SP(t)‖ = ‖v_err - v‖`. -/
theorem error_norm_invariant_rotationSP (φ θ ψ t : ℝ) (v v_err : EuclideanSpace ℝ (Fin 3)) :
    ‖rowAct (rotationSP φ θ ψ t) v_err - rowAct (rotationSP φ θ ψ t) v‖ = ‖v_err - v‖ := by
  have hsub : rowAct (rotationSP φ θ ψ t) v_err - rowAct (rotationSP φ θ ψ t) v =
      rowAct (rotationSP φ θ ψ t) (v_err - v) := by
    ext i
    simp [rowAct, Matrix.sub_vecMul]
  rw [hsub, norm_rotationSP_rowAct]

/-- Azimuthal angle of a vector `v ∈ ℝ³` in `(-π, π]` via `Complex.arg (v₀ + i v₁)`. -/
noncomputable def azimuth (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ⟨v.ofLp 0, v.ofLp 1⟩

/-- Elevation angle of a vector `v ∈ ℝ³` in `[-π/2, π/2]` via `arcsin (v₂ / ‖v‖)`. -/
noncomputable def elevation (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin (v.ofLp 2 / ‖v‖)

/-- Azimuthal angular deviation `Δ_az(t)` of Appendix A Eq. (13) (`main.tex:458`). -/
noncomputable def deltaAz (φ θ ψ : ℝ) (v v_err : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  azimuth (rowAct (rotationSP φ θ ψ t) v_err) - azimuth (rowAct (rotationSP φ θ ψ t) v)

/-- Elevation angular deviation `Δ_el(t)` of Appendix A Eq. (14) (`main.tex:462`). -/
noncomputable def deltaEl (φ θ ψ : ℝ) (v v_err : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  elevation (rowAct (rotationSP φ θ ψ t) v_err) - elevation (rowAct (rotationSP φ θ ψ t) v)

/-- `Δ_az(t)` is strictly periodic with period `T = 2π / √(θ² + (φ + ψ)²)` (`main.tex:458, 489`). -/
theorem deltaAz_periodic {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2)
    (v v_err : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deltaAz φ θ ψ v v_err (t + oscillationPeriod φ θ ψ) = deltaAz φ θ ψ v v_err t := by
  simp only [deltaAz, rotationSP_add_period hΩ]

/-- `Δ_el(t)` is strictly periodic with period `T = 2π / √(θ² + (φ + ψ)²)` (`main.tex:462, 489`). -/
theorem deltaEl_periodic {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2)
    (v v_err : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deltaEl φ θ ψ v v_err (t + oscillationPeriod φ θ ψ) = deltaEl φ θ ψ v v_err t := by
  simp only [deltaEl, rotationSP_add_period hΩ]

/-- Uniform boundedness of azimuthal angular error (`main.tex:480, 489`): `|Δ_az(t)| ≤ 2π`. -/
theorem deltaAz_bounded (φ θ ψ : ℝ) (v v_err : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    |deltaAz φ θ ψ v v_err t| ≤ 2 * Real.pi := by
  have h1 := Complex.abs_arg_le_pi ⟨(rowAct (rotationSP φ θ ψ t) v_err).ofLp 0,
    (rowAct (rotationSP φ θ ψ t) v_err).ofLp 1⟩
  have h2 := Complex.abs_arg_le_pi ⟨(rowAct (rotationSP φ θ ψ t) v).ofLp 0,
    (rowAct (rotationSP φ θ ψ t) v).ofLp 1⟩
  have htri : |deltaAz φ θ ψ v v_err t| ≤
      |azimuth (rowAct (rotationSP φ θ ψ t) v_err)| +
        |azimuth (rowAct (rotationSP φ θ ψ t) v)| := abs_sub _ _
  unfold azimuth at htri
  linarith

/-- Uniform boundedness of elevation angular error (`main.tex:480, 489`): `|Δ_el(t)| ≤ π`. -/
theorem deltaEl_bounded (φ θ ψ : ℝ) (v v_err : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    |deltaEl φ θ ψ v v_err t| ≤ Real.pi := by
  have hb (w : EuclideanSpace ℝ (Fin 3)) : |elevation w| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have htri : |deltaEl φ θ ψ v v_err t| ≤
      |elevation (rowAct (rotationSP φ θ ψ t) v_err)| +
        |elevation (rowAct (rotationSP φ θ ψ t) v)| := abs_sub _ _
  linarith [hb (rowAct (rotationSP φ θ ψ t) v_err), hb (rowAct (rotationSP φ θ ψ t) v)]

/-- Exact periodic reset at integer multiples of the period `T`: `Δ_az(k • T) = Δ_az(0)` and
`Δ_el(k • T) = Δ_el(0)`. -/
theorem deltaAz_deltaEl_reset_nat {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2)
    (v v_err : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    deltaAz φ θ ψ v v_err (k * oscillationPeriod φ θ ψ) = deltaAz φ θ ψ v v_err 0 ∧
      deltaEl φ θ ψ v v_err (k * oscillationPeriod φ θ ψ) = deltaEl φ θ ψ v v_err 0 := by
  have hSP : rotationSP φ θ ψ (k * oscillationPeriod φ θ ψ) = rotationSP φ θ ψ 0 := by
    rw [rotationSP_zero, rotationSP_eq_one_iff hΩ]
    exact ⟨k, by push_cast; rfl⟩
  simp [deltaAz, deltaEl, hSP]

/-! ### 5. Exact periodic cancellation of orthogonal additive drift (`main.tex:478–489`) -/

/-- Exact discrete periodic error cancellation: iterating the `1 / m`-period rotation
`R = SP(T / m)` (`m ≥ 2`, `Ω > 0`) cancels any constant additive noise vector `δ ∈ ℝ³` orthogonal
to the rotation axis `generatorAxis φ θ ψ` over one full period: `∑_{j=0}^{m-1} R^j δ = 0`. -/
theorem discrete_perp_drift_sum_eq_zero {φ θ ψ : ℝ} (hΩ : 0 < θ ^ 2 + (φ + ψ) ^ 2)
    {m : ℕ} (hm : 2 ≤ m) {δ : Fin 3 → ℝ} (hperp : generatorAxis φ θ ψ ⬝ᵥ δ = 0) :
    ∑ j : Fin m, (rotationSP φ θ ψ (oscillationPeriod φ θ ψ / m) ^ (j : ℕ)) *ᵥ δ = 0 := by
  have hpos : 0 < angularFreq φ θ ψ := angularFreq_pos hΩ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set R := rotationSP φ θ ψ (oscillationPeriod φ θ ψ / m)
  set S : Fin 3 → ℝ := ∑ j : Fin m, (R ^ (j : ℕ)) *ᵥ δ
  have hRpow (k : ℕ) : R ^ k = rotationSP φ θ ψ ((k : ℝ) * (oscillationPeriod φ θ ψ / m)) := by
    induction k with
    | zero => simp [rotationSP_zero]
    | succ k ih =>
        rw [pow_succ, ih, ← rotationSP_add]
        congr 1
        push_cast
        ring
  have hRm : R ^ m = 1 := by
    rw [hRpow m, mul_div_cancel₀ _ hm_pos.ne', rotationSP_period hΩ]
  have hfix : R *ᵥ S = S := by
    have htele : R *ᵥ S - S = (R ^ m) *ᵥ δ - (R ^ 0) *ᵥ δ := by
      simp only [S, Matrix.mulVec_sum, Matrix.mulVec_mulVec, ← pow_succ']
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range
        (fun j => (R ^ (j + 1)) *ᵥ δ - (R ^ j) *ᵥ δ) m,
        Finset.sum_range_sub (fun j => (R ^ j) *ᵥ δ)]
    rw [hRm, pow_zero, sub_self] at htele
    exact sub_eq_zero.mp htele
  have hR_rod : R = rodriguesMat (unitGeneratorAxis φ θ ψ) (2 * Real.pi / m) := by
    rw [show R = rotationSP φ θ ψ (oscillationPeriod φ θ ψ / m) from rfl,
      rotationSP_eq_rodrigues hΩ, oscillationPeriod]
    congr 1
    field_simp [hpos.ne', hm_pos.ne']
  have hcos_ne : Real.cos (2 * Real.pi / m) ≠ 1 := by
    intro hcos
    have hpos' : 0 < 2 * Real.pi / m := by positivity
    have hgt : -(2 * Real.pi) < 2 * Real.pi / m := by linarith [Real.pi_pos]
    have hlt : 2 * Real.pi / m < 2 * Real.pi := by
      have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      exact (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])
    have h0 := (Real.cos_eq_one_iff_of_lt_of_lt hgt hlt).mp hcos
    linarith
  rw [hR_rod] at hfix
  obtain ⟨c, hc⟩ :=
    (rodriguesMat_mulVec_eq_self_iff (unitGeneratorAxis_dotProduct_self hΩ) hcos_ne S).mp hfix
  have hu_orth_δ : unitGeneratorAxis φ θ ψ ⬝ᵥ δ = 0 := by
    simp [unitGeneratorAxis, smul_dotProduct, hperp]
  have hR_orth (j : ℕ) : unitGeneratorAxis φ θ ψ ⬝ᵥ ((R ^ j) *ᵥ δ) = 0 := by
    have hRj : R ^ j =
        rodriguesMat (unitGeneratorAxis φ θ ψ) ((j : ℝ) * (2 * Real.pi / m)) := by
      rw [hRpow j, rotationSP_eq_rodrigues hΩ, oscillationPeriod]
      congr 1
      field_simp [hpos.ne', hm_pos.ne']
    rw [hRj, rodriguesMat_mulVec_of_unit (unitGeneratorAxis_dotProduct_self hΩ),
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hu_orth_δ, dot_self_cross]
    simp
  have huS : unitGeneratorAxis φ θ ψ ⬝ᵥ S = 0 := by
    simp only [S, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => hR_orth j
  rw [hc, dotProduct_smul, unitGeneratorAxis_dotProduct_self hΩ, smul_eq_mul, mul_one] at huS
  rw [hc, huS, zero_smul]

/-! ### 6. Connection to the Bloch-sphere double cover `SU(2) → SO(3)` (`main.tex:452, 466`) -/

/-- Bloch-sphere rotation matrix attached to `U ∈ SU(2)` via Pauli conjugation
`TauCeti.pauli (blochRot U *ᵥ x) = U * TauCeti.pauli x * Uᴴ`. -/
noncomputable def blochRot (U : TauCeti.SU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix'
    (TauCeti.pauliCoord ∘ₗ LinearMap.mulLeft ℝ (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
      LinearMap.mulRight ℝ (star (U : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ TauCeti.pauli)

/-- Coordinate rotation `rotZMat φ` about the `z`-axis. -/
noncomputable def rotZMat (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos φ, -Real.sin φ, 0], ![Real.sin φ, Real.cos φ, 0], ![0, 0, 1]]

/-- Coordinate rotation `rotYMat θ` about the `y`-axis. -/
noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]]

/-- Intertwining property of `blochRot`: `pauli (blochRot U *ᵥ x) = U * pauli x * Uᴴ`. -/
theorem pauli_blochRot_mulVec (U : TauCeti.SU2) (x : Fin 3 → ℝ) :
    TauCeti.pauli (blochRot U *ᵥ x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup U.2
  have hHerm : ((U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli x *
      star (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ (TauCeti.isHermitian_pauli x)
  have hTr : ((U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli x *
      star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
    rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul,
      TauCeti.trace_pauli]
  have hmul : blochRot U *ᵥ x = TauCeti.pauliCoord
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli x *
        star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [blochRot, LinearMap.toMatrix'_mulVec]
    simp [Matrix.mul_assoc]
  rw [hmul]
  exact TauCeti.pauli_pauliCoord hHerm hTr

/-- Uniqueness characterization of `blochRot U`. -/
theorem blochRot_eq_iff (U : TauCeti.SU2) {R : Matrix (Fin 3) (Fin 3) ℝ} :
    blochRot U = R ↔ ∀ x : Fin 3 → ℝ,
      TauCeti.pauli (R *ᵥ x) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli x *
          star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun h x => h ▸ pauli_blochRot_mulVec U x, fun h => ?_⟩
  refine Matrix.ext_iff_mulVec.mpr fun x => TauCeti.pauli_injective ?_
  rw [pauli_blochRot_mulVec, h]

/-- Multiplicativity of `blochRot`: `blochRot (U * V) = blochRot U * blochRot V`. -/
theorem blochRot_mul (U V : TauCeti.SU2) :
    blochRot (U * V) = blochRot U * blochRot V := by
  refine (blochRot_eq_iff _).mpr fun x => ?_
  rw [← Matrix.mulVec_mulVec, pauli_blochRot_mulVec, pauli_blochRot_mulVec]
  simp [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- `blochRot (rzSU2 φ) = rotZMat φ`. -/
theorem blochRot_rzSU2 (φ : ℝ) : blochRot (rzSU2 φ) = rotZMat φ := by
  refine (blochRot_eq_iff _).mpr fun x => ?_
  have hexp_pos : Complex.exp ((φ : ℂ) / 2 * Complex.I) =
      (Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-((φ : ℂ) / 2 * Complex.I)) =
      (Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_neg,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcos_r : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (φ / 2)
    have h2 := Real.cos_sq_add_sin_sq (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h1
    linarith
  have hcos : (Real.cos φ : ℂ) = (Real.cos (φ / 2) : ℂ) ^ 2 - (Real.sin (φ / 2) : ℂ) ^ 2 := by
    exact_mod_cast hcos_r
  have hsin : (Real.sin φ : ℂ) = 2 * (Real.sin (φ / 2) : ℂ) * (Real.cos (φ / 2) : ℂ) := by
    exact_mod_cast (by simpa [show 2 * (φ / 2) = φ by ring] using Real.sin_two_mul (φ / 2))
  have hsc : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, TauCeti.pauli_apply, rotZMat, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, coe_rzSU2, hexp_pos, hexp_neg,
      hcos, hsin]
  · linear_combination -(x 2 : ℂ) * hsc + (x 2 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 * Complex.I_sq
  · linear_combination
      (-(Real.sin (φ / 2) : ℂ) ^ 2 * (x 0 : ℂ) -
        2 * (Real.cos (φ / 2) : ℂ) * (Real.sin (φ / 2) : ℂ) * (x 1 : ℂ) +
        (Real.sin (φ / 2) : ℂ) ^ 2 * (x 1 : ℂ) * Complex.I) * Complex.I_sq
  · linear_combination
      (-(Real.sin (φ / 2) : ℂ) ^ 2 * (x 0 : ℂ) -
        2 * (Real.cos (φ / 2) : ℂ) * (Real.sin (φ / 2) : ℂ) * (x 1 : ℂ) -
        (Real.sin (φ / 2) : ℂ) ^ 2 * (x 1 : ℂ) * Complex.I) * Complex.I_sq
  · linear_combination -(x 2 : ℂ) * hsc + (x 2 : ℂ) * (Real.sin (φ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- `blochRot (rySU2 θ) = rotYMat θ`. -/
theorem blochRot_rySU2 (θ : ℝ) : blochRot (rySU2 θ) = rotYMat θ := by
  refine (blochRot_eq_iff _).mpr fun x => ?_
  have hcos_r : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hcos : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast hcos_r
  have hsin : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
    exact_mod_cast (by simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2))
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, TauCeti.pauli_apply, rotYMat, dotProduct,
      Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, coe_rySU2, hcos, hsin]
  · ring
  · linear_combination (x 1 : ℂ) * Complex.I * hsc
  · linear_combination -(x 1 : ℂ) * Complex.I * hsc
  · ring

/-- The `Z`–`Y`–`Z` Euler-angle unitary `eulerSU2 φ θ ψ ∈ SU(2)` induces the `SO(3)` Bloch
rotation `rotZMat φ * rotYMat θ * rotZMat ψ`. -/
theorem blochRot_eulerSU2_eq_rotZYZ (φ θ ψ : ℝ) :
    blochRot (eulerSU2 φ θ ψ) = rotZMat φ * rotYMat θ * rotZMat ψ := by
  simp only [eulerSU2_eq, blochRot_mul, blochRot_rzSU2, blochRot_rySU2]

/-- **Infinitesimal generator link (`main.tex:452, 466`)**: differentiating the Bloch-sphere `SO(3)`
curve `t ↦ blochRot (eulerSU2 (t * φ) (t * θ) (t * ψ))` at `t = 0` recovers the exact Eq. (15)
generator matrix `generatorJ φ θ ψ`. -/
theorem hasDerivAt_blochRot_eulerSU2 (φ θ ψ : ℝ) (i j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => blochRot (eulerSU2 (t * φ) (t * θ) (t * ψ)) i j)
      (generatorJ φ θ ψ i j) 0 := by
  simp_rw [blochRot_eulerSU2_eq_rotZYZ]
  have hc (a : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (t * a)) 0 0 := by
    have h := (Real.hasDerivAt_cos (0 * a)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const a)
    simp only [zero_mul, Real.sin_zero, neg_zero] at h
    exact h
  have hs (a : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (t * a)) a 0 := by
    have h := (Real.hasDerivAt_sin (0 * a)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const a)
    simp only [zero_mul, Real.cos_zero, one_mul] at h
    exact h
  have hderiv {f g : ℝ → ℝ} {f' g' : ℝ} (h : HasDerivAt f f' 0) (hf : ∀ t, g t = f t)
      (hf' : g' = f') : HasDerivAt g g' 0 := by
    rw [show g = f from funext hf, hf']
    exact h
  fin_cases i <;> fin_cases j
  · exact hderiv ((((hc φ).mul (hc θ)).mul (hc ψ)).add (((hs φ).neg).mul (hs ψ)))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((((hc φ).mul (hc θ)).mul (hs ψ).neg).add (((hs φ).neg).mul (hc ψ)))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((hc φ).mul (hs θ))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((((hs φ).mul (hc θ)).mul (hc ψ)).add ((hc φ).mul (hs ψ)))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((((hs φ).mul (hc θ)).mul (hs ψ).neg).add ((hc φ).mul (hc ψ)))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((hs φ).mul (hs θ))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((hs θ).neg.mul (hc ψ))
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv ((hs θ).neg.mul (hs ψ).neg)
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])
  · exact hderiv (hc θ)
      (fun t => by simp [Matrix.mul_apply, rotZMat, rotYMat, Fin.sum_univ_three])
      (by simp [generatorJ])

end Papers.arxiv_2412_01858
