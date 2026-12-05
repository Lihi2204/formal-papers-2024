module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_16933.Spherical
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `(χ, ξ)` Coordinate System and Variation of Constants Formula

Formalization of Sections 4.3–4.4 ( through )
and their source discrepancy witnesses for Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `chiXiPhi`, `chiXiTheta`, `chiXiRHS₁`, `chiXiRHS₂`, `IsChiXiILLGPointwise`,
  `isSphericalILLGPointwise_iff_isChiXiILLGPointwise`: coordinates  and repaired
  `(χ, ξ)` ODEs (–).
* `integrableMatrixA`, `integrableForcingVec`, `expIntegrableMatrix`, `expIntegrableMatrix_zero`,
  `hasDerivAt_expIntegrableMatrix`, `expIntegrableMatrix_eq_exp`,
  `expIntegrableMatrix_mul_expIntegrableMatrix`, `expIntegrableMatrix_mulVec_norm_le`,
  `IsIntegrableLinearSol`, `isIntegrableLinearSol_iff_secondOrder`,
  `isIntegrableLinearSol_iff_variationOfConstants`, `eqOn_variationOfConstants_Icc`:
  integrable linear ODE , repaired variation of constants
  –, and global uniform `O(1)` bound on
  `expIntegrableMatrix`.
* `erratum_illg_chixi_typo_witness`, `erratum_illg_approx_fo_mu_witness`,
  `erratum_variationconstants_exp_witness`: Section 4 source discrepancy witnesses.

## Source correspondence

* `main.tex`, Section 4 (, lines 533–606):
   (`chiXiPhi`, `chiXiTheta`),  /
   (`chiXiRHS₁`, `chiXiRHS₂`, `IsChiXiILLGPointwise`,
  `isSphericalILLGPointwise_iff_isChiXiILLGPointwise`), –
   (`integrableMatrixA`, `integrableForcingVec`,
  `expIntegrableMatrix`, `expIntegrableMatrix_eq_exp`, `IsIntegrableLinearSol`,
  `isIntegrableLinearSol_iff_secondOrder`, `isIntegrableLinearSol_iff_variationOfConstants`).

## Formalization Notes

* Line 542: prints `(ω̂ + χ')^2` instead of `(ω̂ + ξ')^2`. Repaired in
  `IsChiXiILLGPointwise`; witness `erratum_illg_chixi_typo_witness`.
* Lines 550–556: prints `-e_{1,3} cos(μχ)` instead of
  `-e_{1,3} sin(μχ)`, omits `-μ ω̂` in `\tilde{\mathcal{F}}_1`, and places spurious `μ`
  multipliers on `e_{i,j}` terms in `\tilde{\mathcal{F}}_2`. Repaired in `chiXiRHS₁`,
  `chiXiRHS₂`; witness `erratum_illg_chixi_typo_witness`.
* Line 576: prints `q' = A q + μ f` with an extraneous `μ` relative
  to  and . Repaired in
  `IsIntegrableLinearSol`; witness `erratum_illg_approx_fo_mu_witness`.
* Lines 598–605: prints kernel `e^{A(s - τ)}` instead of
  `e^{A(τ - s)}`, and prints `0` instead of `1` at diagonal entries `(1,1)` and `(3,3)` of
  `e^{Aτ}`. Repaired in `expIntegrableMatrix` and `isIntegrableLinearSol_iff_variationOfConstants`;
  witness `erratum_variationconstants_exp_witness`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix

namespace Dynamics.InertialLLG

/-! ### 1. `(χ, ξ)` Coordinate System (–) -/

section ChiXiCoordinates

private lemma sin_pi_div_two_add (x : ℝ) : Real.sin (Real.pi / 2 + x) = Real.cos x := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private lemma cos_pi_div_two_add (x : ℝ) : Real.cos (Real.pi / 2 + x) = -Real.sin x := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Fast-azimuthal transformation `φ(τ, ξ) = μ ω̂ τ + μ ξ` (, `main.tex:535`). -/
def chiXiPhi (ωHat μ τ ξ : ℝ) : ℝ := μ * ωHat * τ + μ * ξ

/-- Equatorial perturbation transformation `θ(χ) = π/2 + μ χ` (,
`main.tex:535`). -/
noncomputable def chiXiTheta (μ χ : ℝ) : ℝ := Real.pi / 2 + μ * χ

lemma chiXiPhi_def (ωHat μ τ ξ : ℝ) : chiXiPhi ωHat μ τ ξ = μ * ωHat * τ + μ * ξ := rfl

lemma chiXiTheta_def (μ χ : ℝ) : chiXiTheta μ χ = Real.pi / 2 + μ * χ := rfl

/-- Repaired first `(χ, ξ)` RHS `\tilde{\mathcal{F}}_1`, fixing
the `sin(μχ)` factor on `e02` and including `-μ ω̂`. -/
noncomputable def chiXiRHS₁ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ τ χ ξ ξ' : ℝ) : ℝ :=
  let ψ := chiXiPhi ωHat μ τ ξ
  ((EHat 0 0 - EHat 1 1) * Real.cos (μ * χ) * Real.cos ψ -
      EHat 0 2 * Real.sin (μ * χ)) * Real.sin ψ +
    EHat 1 2 * Real.sin (μ * χ) * Real.cos ψ -
    2 * EHat 0 1 * Real.cos (μ * χ) * Real.cos ψ ^ 2 +
    (EHat 0 1 - μ * (ωHat + ξ')) * Real.cos (μ * χ)

/-- Repaired second `(χ, ξ)` RHS `\tilde{\mathcal{F}}_2`, removing
the spurious `μ` factors printed on the quadratic anisotropy entries in `main.tex:554–556`. -/
noncomputable def chiXiRHS₂ (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ τ χ χ' ξ : ℝ) : ℝ :=
  let ψ := chiXiPhi ωHat μ τ ξ
  (2 * EHat 0 1 * Real.cos (μ * χ) * Real.sin (μ * χ) * Real.cos ψ +
      (2 * Real.cos (μ * χ) ^ 2 - 1) * EHat 1 2) * Real.sin ψ +
    EHat 0 2 * (2 * Real.cos (μ * χ) ^ 2 - 1) * Real.cos ψ +
    (EHat 0 0 - EHat 1 1) * Real.cos (μ * χ) * Real.sin (μ * χ) * Real.cos ψ ^ 2 +
    (EHat 1 1 - EHat 2 2) * Real.cos (μ * χ) * Real.sin (μ * χ) - μ * χ'

lemma sphericalRHS₁_chiXi (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ τ χ ξ ξ' : ℝ) :
    sphericalRHS₁ EHat (chiXiPhi ωHat μ τ ξ) (μ * (ωHat + ξ')) (chiXiTheta μ χ) =
      chiXiRHS₁ ωHat EHat μ τ χ ξ ξ' := by
  simp only [sphericalRHS₁_def, chiXiRHS₁, chiXiTheta_def, sin_pi_div_two_add,
    cos_pi_div_two_add]
  ring

lemma sphericalRHS₂_chiXi (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ τ χ χ' ξ : ℝ) :
    sphericalRHS₂ EHat (chiXiPhi ωHat μ τ ξ) (chiXiTheta μ χ) (μ * χ') =
      chiXiRHS₂ ωHat EHat μ τ χ χ' ξ := by
  simp only [sphericalRHS₂_def, chiXiRHS₂, chiXiTheta_def, sin_pi_div_two_add,
    cos_pi_div_two_add]
  ring

/-- Repaired pointwise `(χ, ξ)` ODE system, using `(ω̂ + ξ')^2`
instead of `(ω̂ + χ')^2`. -/
def IsChiXiILLGPointwise (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (μ τ ξ ξ' ξ'' χ χ' χ'' : ℝ) : Prop :=
  Real.cos (μ * χ) * ξ'' - 2 * μ * Real.sin (μ * χ) * (ωHat + ξ') * χ' + χ' =
    μ * chiXiRHS₁ ωHat EHat μ τ χ ξ ξ' ∧
  χ'' + (1 / 2 : ℝ) * μ * Real.sin (2 * (μ * χ)) * (ωHat + ξ') ^ 2 - Real.cos (μ * χ) * ξ' =
    μ * chiXiRHS₂ ωHat EHat μ τ χ χ' ξ

lemma isChiXiILLGPointwise_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (μ τ ξ ξ' ξ'' χ χ' χ'' : ℝ) :
    IsChiXiILLGPointwise ωHat EHat μ τ ξ ξ' ξ'' χ χ' χ'' =
      (Real.cos (μ * χ) * ξ'' - 2 * μ * Real.sin (μ * χ) * (ωHat + ξ') * χ' + χ' =
        μ * chiXiRHS₁ ωHat EHat μ τ χ ξ ξ' ∧
       χ'' + (1 / 2 : ℝ) * μ * Real.sin (2 * (μ * χ)) * (ωHat + ξ') ^ 2 -
        Real.cos (μ * χ) * ξ' = μ * chiXiRHS₂ ωHat EHat μ τ χ χ' ξ) := rfl

@[simp, grind =]
theorem isChiXiILLGPointwise_iff (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ)
    (μ τ ξ ξ' ξ'' χ χ' χ'' : ℝ) :
    IsChiXiILLGPointwise ωHat EHat μ τ ξ ξ' ξ'' χ χ' χ'' ↔
      Real.cos (μ * χ) * ξ'' - 2 * μ * Real.sin (μ * χ) * (ωHat + ξ') * χ' + χ' =
        μ * chiXiRHS₁ ωHat EHat μ τ χ ξ ξ' ∧
      χ'' + (1 / 2 : ℝ) * μ * Real.sin (2 * (μ * χ)) * (ωHat + ξ') ^ 2 -
        Real.cos (μ * χ) * ξ' = μ * chiXiRHS₂ ωHat EHat μ τ χ χ' ξ := Iff.rfl

/-- Equivalence between `IsSphericalILLGPointwise` and the repaired `(χ, ξ)` ODE
`IsChiXiILLGPointwise` for nonzero `μ`. -/
theorem isSphericalILLGPointwise_iff_isChiXiILLGPointwise (ωHat : ℝ)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) {μ : ℝ} (hμ : μ ≠ 0) (τ ξ ξ' ξ'' χ χ' χ'' : ℝ) :
    IsSphericalILLGPointwise ωHat EHat μ
        (chiXiPhi ωHat μ τ ξ) (μ * (ωHat + ξ')) (μ * ξ'')
        (chiXiTheta μ χ) (μ * χ') (μ * χ'') ↔
      IsChiXiILLGPointwise ωHat EHat μ τ ξ ξ' ξ'' χ χ' χ'' := by
  rw [isSphericalILLGPointwise_iff, isChiXiILLGPointwise_iff, sphericalRHS₁_chiXi,
    sphericalRHS₂_chiXi, chiXiTheta_def, sin_pi_div_two_add, cos_pi_div_two_add, Real.sin_two_mul]
  refine and_congr ?_ ?_
  · have hlhs :
        Real.cos (μ * χ) * (μ * ξ'') + 2 * (-Real.sin (μ * χ)) * (μ * (ωHat + ξ')) * (μ * χ') +
            μ * χ' =
          μ * (Real.cos (μ * χ) * ξ'' - 2 * μ * Real.sin (μ * χ) * (ωHat + ξ') * χ' + χ') := by
      ring
    have hrhs : μ ^ 2 * chiXiRHS₁ ωHat EHat μ τ χ ξ ξ' =
        μ * (μ * chiXiRHS₁ ωHat EHat μ τ χ ξ ξ') := by ring
    rw [hlhs, hrhs]
    exact ⟨fun h ↦ mul_left_cancel₀ hμ h, fun h ↦ congrArg (μ * ·) h⟩
  · have hlhs :
        μ * χ'' - (-Real.sin (μ * χ)) * Real.cos (μ * χ) * (μ * (ωHat + ξ')) ^ 2 -
            Real.cos (μ * χ) * (μ * (ωHat + ξ')) + μ * ωHat * Real.cos (μ * χ) =
          μ * (χ'' + (1 / 2 : ℝ) * μ * (2 * Real.sin (μ * χ) * Real.cos (μ * χ)) *
              (ωHat + ξ') ^ 2 - Real.cos (μ * χ) * ξ') := by
      ring
    have hrhs : μ ^ 2 * chiXiRHS₂ ωHat EHat μ τ χ χ' ξ =
        μ * (μ * chiXiRHS₂ ωHat EHat μ τ χ χ' ξ) := by ring
    rw [hlhs, hrhs]
    exact ⟨fun h ↦ mul_left_cancel₀ hμ h, fun h ↦ congrArg (μ * ·) h⟩

end ChiXiCoordinates

/-! ### 2. Integrable Linear ODE and Variation of Constants -/

section VariationOfConstants

/-- Constant `4 × 4` companion matrix `A` of the integrable linear system
 (`main.tex:580–586`). -/
def integrableMatrixA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 1, 0, 0],
      ![0, 0, 0, -1],
      ![0, 0, 0, 1],
      ![0, 1, 0, 0]]

lemma integrableMatrixA_def :
    integrableMatrixA =
      Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 1], ![0, 1, 0, 0]] := rfl

/-- Forcing vector `![0, f₁, 0, f₂]` for  (`main.tex:587–594`). -/
def integrableForcingVec (f₁ f₂ : ℝ) : Fin 4 → ℝ := ![0, f₁, 0, f₂]

lemma integrableForcingVec_def (f₁ f₂ : ℝ) : integrableForcingVec f₁ f₂ = ![0, f₁, 0, f₂] := rfl

/-- Repaired explicit matrix exponential `exp(t A)`, with `1`
rather than `0` at diagonal entries `(0, 0)` and `(2, 2)`. -/
noncomputable def expIntegrableMatrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1, Real.sin t, 0, Real.cos t - 1],
      ![0, Real.cos t, 0, -Real.sin t],
      ![0, 1 - Real.cos t, 1, Real.sin t],
      ![0, Real.sin t, 0, Real.cos t]]

lemma expIntegrableMatrix_def (t : ℝ) :
    expIntegrableMatrix t =
      Matrix.of
        ![![1, Real.sin t, 0, Real.cos t - 1],
          ![0, Real.cos t, 0, -Real.sin t],
          ![0, 1 - Real.cos t, 1, Real.sin t],
          ![0, Real.sin t, 0, Real.cos t]] := rfl

/-- At `t = 0`, `expIntegrableMatrix 0 = 1`. -/
@[simp, grind =]
theorem expIntegrableMatrix_zero : expIntegrableMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expIntegrableMatrix_def]

private lemma integrableMatrixA_mul_expIntegrableMatrix_eq (t : ℝ) :
    integrableMatrixA * expIntegrableMatrix t =
      Matrix.of
        ![![0, Real.cos t, 0, -Real.sin t],
          ![0, -Real.sin t, 0, -Real.cos t],
          ![0, Real.sin t, 0, Real.cos t],
          ![0, Real.cos t, 0, -Real.sin t]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expIntegrableMatrix_def, integrableMatrixA_def, Matrix.mul_apply, Fin.sum_univ_four]

private lemma hasDerivAt_expIntegrableMatrix_elem (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ expIntegrableMatrix s i j)
      ((integrableMatrixA * expIntegrableMatrix t) i j) t := by
  rw [integrableMatrixA_mul_expIntegrableMatrix_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [expIntegrableMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact hasDerivAt_const t 1
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t 0
  · exact (Real.hasDerivAt_cos t).sub_const 1
  · exact hasDerivAt_const t 0
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_const t 0
  · exact (Real.hasDerivAt_sin t).neg
  · exact hasDerivAt_const t 0
  · simpa only [zero_sub, neg_neg] using (hasDerivAt_const t 1).fun_sub (Real.hasDerivAt_cos t)
  · exact hasDerivAt_const t 1
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t 0
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t 0
  · exact Real.hasDerivAt_cos t

/-- Entrywise derivative
`d/dt expIntegrableMatrix t = integrableMatrixA * expIntegrableMatrix t`. -/
theorem hasDerivAt_expIntegrableMatrix (t : ℝ) :
    HasDerivAt expIntegrableMatrix (integrableMatrixA * expIntegrableMatrix t) t :=
  hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hasDerivAt_expIntegrableMatrix_elem t i j

private lemma integrableMatrixA_sq :
    integrableMatrixA ^ 2 =
      Matrix.of
        ![![0, 0, 0, -1],
          ![0, -1, 0, 0],
          ![0, 1, 0, 0],
          ![0, 0, 0, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, integrableMatrixA_def, Matrix.mul_apply, Fin.sum_univ_four]

private lemma integrableMatrixA_cube :
    integrableMatrixA ^ 3 = -integrableMatrixA := by
  rw [pow_succ, integrableMatrixA_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integrableMatrixA_def, Matrix.mul_apply, Fin.sum_univ_four]

private lemma integrableMatrixA_pow_odd :
    ∀ n : ℕ, integrableMatrixA ^ (2 * n + 1) = (-1 : ℝ) ^ n • integrableMatrixA
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add,
      integrableMatrixA_pow_odd n, smul_mul_assoc, ← pow_succ' integrableMatrixA 2,
      integrableMatrixA_cube, smul_neg, ← neg_one_smul ℝ, smul_smul, ← pow_succ']

private lemma integrableMatrixA_pow_even_succ :
    ∀ n : ℕ, integrableMatrixA ^ (2 * (n + 1)) = (-1 : ℝ) ^ n • (integrableMatrixA ^ 2)
  | 0 => by simp
  | n + 1 => by
    have h4 : integrableMatrixA ^ 2 * integrableMatrixA ^ 2 = -(integrableMatrixA ^ 2) := by
      calc
        integrableMatrixA ^ 2 * integrableMatrixA ^ 2
          = integrableMatrixA ^ 3 * integrableMatrixA := by
              rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ]
        _ = -(integrableMatrixA ^ 2) := by rw [integrableMatrixA_cube, neg_mul, sq]
    rw [show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by omega, pow_add,
      integrableMatrixA_pow_even_succ n, smul_mul_assoc, h4, smul_neg, ← neg_one_smul ℝ,
      smul_smul, ← pow_succ']

/-- Exact matrix exponential identity `expIntegrableMatrix t = NormedSpace.exp (t • A)`. -/
theorem expIntegrableMatrix_eq_exp (t : ℝ) :
    expIntegrableMatrix t = NormedSpace.exp (t • integrableMatrixA) := by
  ext i j
  have hsum_exp := Matrix.exp_series_hasSum_exp_apply (t • integrableMatrixA) i j
  have hcos_shift :
      HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) /
          ((2 * (n + 1)).factorial : ℝ)) (Real.cos t - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos t)
    simpa [Finset.sum_range_one] using h
  have hcos_sub :
      HasSum (fun n : ℕ ↦
          (((2 * (n + 1)).factorial⁻¹ : ℚ) • ((t • integrableMatrixA) ^ (2 * (n + 1))) i j))
        ((1 - Real.cos t) * (integrableMatrixA ^ 2) i j) := by
    have hmul := hcos_shift.mul_right (-((integrableMatrixA ^ 2) i j))
    rw [show (Real.cos t - 1) * -((integrableMatrixA ^ 2) i j) =
        (1 - Real.cos t) * (integrableMatrixA ^ 2) i j by ring] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [smul_pow, integrableMatrixA_pow_even_succ, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, pow_succ]
    ring
  have heven :
      HasSum (fun m : ℕ ↦
          (((2 * m).factorial⁻¹ : ℚ) • ((t • integrableMatrixA) ^ (2 * m)) i j))
        ((1 - Real.cos t) * (integrableMatrixA ^ 2) i j +
          (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) := by
    have h := (hasSum_nat_add_iff (f := fun m : ℕ ↦
      ((2 * m).factorial⁻¹ : ℚ) • ((t • integrableMatrixA) ^ (2 * m)) i j) 1).mp hcos_sub
    simpa [Finset.sum_range_one] using h
  have hodd :
      HasSum (fun n : ℕ ↦
          (((2 * n + 1).factorial⁻¹ : ℚ) • ((t • integrableMatrixA) ^ (2 * n + 1)) i j))
        (Real.sin t * integrableMatrixA i j) := by
    have hmul := (Real.hasSum_sin t).mul_right (integrableMatrixA i j)
    refine hmul.congr_fun fun n ↦ ?_
    rw [smul_pow, integrableMatrixA_pow_odd, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    ring
  have htotal :
      HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • ((t • integrableMatrixA) ^ k) i j))
        (((1 - Real.cos t) * (integrableMatrixA ^ 2) i j +
          (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) + Real.sin t * integrableMatrixA i j) :=
    heven.even_add_odd hodd
  rw [hsum_exp.unique htotal, integrableMatrixA_sq]
  fin_cases i <;> fin_cases j <;>
    simp only [expIntegrableMatrix_def, integrableMatrixA_def, Matrix.of_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- Semigroup property
`expIntegrableMatrix s * expIntegrableMatrix t = expIntegrableMatrix (s + t)`. -/
theorem expIntegrableMatrix_mul_expIntegrableMatrix (s t : ℝ) :
    expIntegrableMatrix s * expIntegrableMatrix t = expIntegrableMatrix (s + t) := by
  rw [expIntegrableMatrix_eq_exp, expIntegrableMatrix_eq_exp, expIntegrableMatrix_eq_exp,
    add_smul]
  exact (Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)).symm

/-- Global uniform operator bound `‖expIntegrableMatrix t *ᵥ v‖ ≤ 4 * ‖v‖` in `Fin 4 → ℝ` for all
`t : ℝ`, independent of `t`. -/
theorem expIntegrableMatrix_mulVec_norm_le (t : ℝ) (v : Fin 4 → ℝ) :
    ‖expIntegrableMatrix t *ᵥ v‖ ≤ 4 * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg v))]
  have hv (j : Fin 4) : |v j| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
  have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hc : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hcm1 : |Real.cos t - 1| ≤ 2 := by
    have h := abs_sub_le (Real.cos t) 0 1
    rw [sub_zero, zero_sub, abs_neg, abs_one] at h
    linarith
  have h1mc : |1 - Real.cos t| ≤ 2 := by
    rw [abs_sub_comm]
    exact hcm1
  have habs3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;>
    simp only [expIntegrableMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply]
  · change |1 * v 0 + Real.sin t * v 1 + 0 * v 2 + (Real.cos t - 1) * v 3| ≤ 4 * ‖v‖
    rw [one_mul, zero_mul, add_zero]
    calc
      |v 0 + Real.sin t * v 1 + (Real.cos t - 1) * v 3|
        ≤ |v 0| + |Real.sin t * v 1| + |(Real.cos t - 1) * v 3| := habs3 _ _ _
      _ = |v 0| + |Real.sin t| * |v 1| + |Real.cos t - 1| * |v 3| := by rw [abs_mul, abs_mul]
      _ ≤ ‖v‖ + 1 * ‖v‖ + 2 * ‖v‖ := by
          gcongr
          · exact hv 0
          · exact hv 1
          · exact hv 3
      _ = 4 * ‖v‖ := by ring
  · change |0 * v 0 + Real.cos t * v 1 + 0 * v 2 + -Real.sin t * v 3| ≤ 4 * ‖v‖
    simp only [zero_mul, zero_add, add_zero]
    calc
      |Real.cos t * v 1 + -Real.sin t * v 3|
        ≤ |Real.cos t * v 1| + |-Real.sin t * v 3| := abs_add_le _ _
      _ = |Real.cos t| * |v 1| + |Real.sin t| * |v 3| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by
          gcongr
          · exact hv 1
          · exact hv 3
      _ ≤ 4 * ‖v‖ := by linarith [norm_nonneg v]
  · change |0 * v 0 + (1 - Real.cos t) * v 1 + 1 * v 2 + Real.sin t * v 3| ≤ 4 * ‖v‖
    rw [zero_mul, zero_add, one_mul]
    calc
      |(1 - Real.cos t) * v 1 + v 2 + Real.sin t * v 3|
        ≤ |(1 - Real.cos t) * v 1| + |v 2| + |Real.sin t * v 3| := habs3 _ _ _
      _ = |1 - Real.cos t| * |v 1| + |v 2| + |Real.sin t| * |v 3| := by rw [abs_mul, abs_mul]
      _ ≤ 2 * ‖v‖ + ‖v‖ + 1 * ‖v‖ := by
          gcongr
          · exact hv 1
          · exact hv 2
          · exact hv 3
      _ = 4 * ‖v‖ := by ring
  · change |0 * v 0 + Real.sin t * v 1 + 0 * v 2 + Real.cos t * v 3| ≤ 4 * ‖v‖
    simp only [zero_mul, zero_add, add_zero]
    calc
      |Real.sin t * v 1 + Real.cos t * v 3|
        ≤ |Real.sin t * v 1| + |Real.cos t * v 3| := abs_add_le _ _
      _ = |Real.sin t| * |v 1| + |Real.cos t| * |v 3| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by
          gcongr
          · exact hv 1
          · exact hv 3
      _ ≤ 4 * ‖v‖ := by linarith [norm_nonneg v]

/-- Repaired first-order integrable linear ODE `q' = A q + f(τ)` (
without the spurious `μ` factor). -/
def IsIntegrableLinearSol (f₁ f₂ : ℝ → ℝ) (q : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ τ : ℝ, HasDerivAt q (integrableMatrixA *ᵥ q τ + integrableForcingVec (f₁ τ) (f₂ τ)) τ

lemma isIntegrableLinearSol_def (f₁ f₂ : ℝ → ℝ) (q : ℝ → Fin 4 → ℝ) :
    IsIntegrableLinearSol f₁ f₂ q =
      (∀ τ : ℝ, HasDerivAt q (integrableMatrixA *ᵥ q τ + integrableForcingVec (f₁ τ) (f₂ τ)) τ) :=
  rfl

/-- Componentwise equivalence between `IsIntegrableLinearSol` and the second-order system
 (`ξ'' + χ' = f₁`, `χ'' - ξ' = f₂`) when
`q τ = ![ξ τ, ξ' τ, χ τ, χ' τ]`. -/
theorem isIntegrableLinearSol_iff_secondOrder {f₁ f₂ ξ ξ' χ χ' : ℝ → ℝ} :
    IsIntegrableLinearSol f₁ f₂ (fun τ ↦ ![ξ τ, ξ' τ, χ τ, χ' τ]) ↔
      ∀ τ : ℝ,
        HasDerivAt ξ (ξ' τ) τ ∧ HasDerivAt χ (χ' τ) τ ∧
        ∃ ξ'' χ'', HasDerivAt ξ' ξ'' τ ∧ HasDerivAt χ' χ'' τ ∧
          ξ'' + χ' τ = f₁ τ ∧ χ'' - ξ' τ = f₂ τ := by
  constructor
  · intro hq τ
    have hd := hasDerivAt_pi.mp (hq τ)
    have hd0 : HasDerivAt ξ (ξ' τ) τ := by
      simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hd 0
    have hd1 : HasDerivAt ξ' (-χ' τ + f₁ τ) τ := by
      simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hd 1
    have hd2 : HasDerivAt χ (χ' τ) τ := by
      simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hd 2
    have hd3 : HasDerivAt χ' (ξ' τ + f₂ τ) τ := by
      simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hd 3
    exact ⟨hd0, hd2, -χ' τ + f₁ τ, ξ' τ + f₂ τ, hd1, hd3, by ring, by ring⟩
  · intro h τ
    rw [hasDerivAt_pi]
    rcases h τ with ⟨hd0, hd2, ξ'', χ'', hd1, hd3, he1, he2⟩
    intro i
    fin_cases i
    · simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hd0
    · simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, show -χ' τ + f₁ τ = ξ'' by linarith] using hd1
    · simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] using hd2
    · simpa [integrableMatrixA_def, integrableForcingVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, show ξ' τ + f₂ τ = χ'' by linarith] using hd3

private lemma continuous_expIntegrableMatrix_elem (i j : Fin 4) :
    Continuous (fun t : ℝ ↦ expIntegrableMatrix t i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [expIntegrableMatrix_def, Matrix.of_apply] <;>
    continuity

private lemma continuous_mulVec_expIntegrableMatrix {g : ℝ → Fin 4 → ℝ} (hg : Continuous g) :
    Continuous (fun s ↦ expIntegrableMatrix (-s) *ᵥ g s) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hM (j : Fin 4) : Continuous (fun s ↦ expIntegrableMatrix (-s) i j * g s j) :=
    ((continuous_expIntegrableMatrix_elem i j).comp continuous_neg).fun_mul
      ((continuous_apply j).comp hg)
  exact (((hM 0).fun_add (hM 1)).fun_add (hM 2)).fun_add (hM 3)

private lemma continuousOn_mulVec_expIntegrableMatrix {g : ℝ → Fin 4 → ℝ} {s : Set ℝ}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun r ↦ expIntegrableMatrix (-r) *ᵥ g r) s := by
  refine continuousOn_pi.2 fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hM (j : Fin 4) : ContinuousOn (fun r ↦ expIntegrableMatrix (-r) i j * g r j) s :=
    ((continuous_expIntegrableMatrix_elem i j).comp continuous_neg).continuousOn.fun_mul
      ((continuous_apply j).comp_continuousOn hg)
  exact (((hM 0).fun_add (hM 1)).fun_add (hM 2)).fun_add (hM 3)

private lemma integrableMatrixA_mul_expIntegrableMatrix (t : ℝ) :
    integrableMatrixA * expIntegrableMatrix t = expIntegrableMatrix t * integrableMatrixA := by
  rw [expIntegrableMatrix_eq_exp]
  have hcomm : Commute integrableMatrixA (t • integrableMatrixA) := (Commute.refl _).smul_right t
  exact hcomm.exp_right

private lemma hasDerivAt_expIntegrableMatrix_neg_elem (t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ expIntegrableMatrix (-s) i j)
      ((-(expIntegrableMatrix (-t) * integrableMatrixA)) i j) t := by
  have h1 := (hasDerivAt_expIntegrableMatrix_elem (-t) i j).comp t (hasDerivAt_neg t)
  refine h1.congr_deriv ?_
  rw [integrableMatrixA_mul_expIntegrableMatrix, Matrix.neg_apply, mul_neg_one]

private lemma hasDerivWithinAt_matrix_mulVec_prod {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} {u : ℝ → Fin 4 → ℝ} {u' : Fin 4 → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivWithinAt (fun r ↦ M r i j) (M' i j) s t)
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r ↦ M r *ᵥ u r) (M' *ᵥ u t + M t *ᵥ u') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have hui : ∀ j, HasDerivWithinAt (fun r ↦ u r j) (u' j) s t := hasDerivWithinAt_pi.mp hu
  have hterm : ∀ j, HasDerivWithinAt (fun r ↦ M r i j * u r j)
      (M' i j * u t j + M t i j * u' j) s t :=
    fun j ↦ (hM i j).mul (hui j)
  have hsum := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun j _ ↦ hterm j
  refine hsum.congr_deriv ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma hasDerivAt_matrix_mulVec_prod {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} {u : ℝ → Fin 4 → ℝ} {u' : Fin 4 → ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun r ↦ M r i j) (M' i j) t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M s *ᵥ u s) (M' *ᵥ u t + M t *ᵥ u') t :=
  (hasDerivWithinAt_matrix_mulVec_prod (s := univ)
    (fun i j ↦ (hM i j).hasDerivWithinAt) hu.hasDerivWithinAt).hasDerivAt Filter.univ_mem

/-- **Variation-of-constants characterization (, repaired)**:
for continuous forcing `f₁, f₂ : ℝ → ℝ`, a curve `q : ℝ → Fin 4 → ℝ` solves
`IsIntegrableLinearSol f₁ f₂ q` if and only if for every `τ : ℝ`,
`q τ = expIntegrableMatrix τ *ᵥ q 0 + ∫ s in (0 : ℝ)..τ, expIntegrableMatrix (τ - s) *ᵥ f(s)`. -/
theorem isIntegrableLinearSol_iff_variationOfConstants {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (q : ℝ → Fin 4 → ℝ) :
    IsIntegrableLinearSol f₁ f₂ q ↔
      ∀ τ : ℝ,
        q τ = expIntegrableMatrix τ *ᵥ q 0 +
          ∫ s in (0 : ℝ)..τ, expIntegrableMatrix (τ - s) *ᵥ integrableForcingVec (f₁ s) (f₂ s) := by
  let f : ℝ → Fin 4 → ℝ := fun s ↦ integrableForcingVec (f₁ s) (f₂ s)
  have hf : Continuous f := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact continuous_const
    · exact hf₁
    · exact continuous_const
    · exact hf₂
  have hcont_g : Continuous (fun s ↦ expIntegrableMatrix (-s) *ᵥ f s) :=
    continuous_mulVec_expIntegrableMatrix hf
  let uRHS : ℝ → Fin 4 → ℝ := fun τ ↦ q 0 + ∫ s in (0 : ℝ)..τ, expIntegrableMatrix (-s) *ᵥ f s
  let qRHS : ℝ → Fin 4 → ℝ := fun τ ↦ expIntegrableMatrix τ *ᵥ uRHS τ
  have hqRHS_eq (τ : ℝ) :
      qRHS τ = expIntegrableMatrix τ *ᵥ q 0 +
        ∫ s in (0 : ℝ)..τ, expIntegrableMatrix (τ - s) *ᵥ f s := by
    dsimp only [qRHS, uRHS]
    rw [Matrix.mulVec_add]
    congr 1
    let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      (Matrix.mulVecLin (expIntegrableMatrix τ)).toContinuousLinearMap
    have hint : IntervalIntegrable (fun s ↦ expIntegrableMatrix (-s) *ᵥ f s) volume 0 τ :=
      hcont_g.intervalIntegrable 0 τ
    have hcomm := (L.intervalIntegral_comp_comm hint).symm
    refine hcomm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    change expIntegrableMatrix τ *ᵥ (expIntegrableMatrix (-s) *ᵥ f s) =
      expIntegrableMatrix (τ - s) *ᵥ f s
    rw [Matrix.mulVec_mulVec, expIntegrableMatrix_mul_expIntegrableMatrix, sub_eq_add_neg]
  have hqRHS_sol : IsIntegrableLinearSol f₁ f₂ qRHS := fun τ ↦ by
    have hu_d : HasDerivAt uRHS (expIntegrableMatrix (-τ) *ᵥ f τ) τ :=
      (intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 τ)
        (hcont_g.stronglyMeasurableAtFilter volume (𝓝 τ)) hcont_g.continuousAt).const_add (q 0)
    have hprod := hasDerivAt_matrix_mulVec_prod (hasDerivAt_expIntegrableMatrix_elem τ) hu_d
    refine hprod.congr_deriv ?_
    rw [← Matrix.mulVec_mulVec (M := integrableMatrixA),
      Matrix.mulVec_mulVec (M := expIntegrableMatrix τ),
      expIntegrableMatrix_mul_expIntegrableMatrix, add_neg_cancel, expIntegrableMatrix_zero,
      Matrix.one_mulVec]
  constructor
  · intro hq τ
    rw [← hqRHS_eq τ]
    let d : ℝ → Fin 4 → ℝ := fun s ↦ expIntegrableMatrix (-s) *ᵥ (q s - qRHS s)
    have hd_sol : ∀ s, HasDerivAt (fun r ↦ q r - qRHS r)
        (integrableMatrixA *ᵥ (q s - qRHS s)) s := fun s ↦ by
      have h := (hq s).sub (hqRHS_sol s)
      refine h.congr_deriv ?_
      rw [Matrix.mulVec_sub]
      module
    have hd_zero : ∀ s, HasDerivAt d 0 s := fun s ↦ by
      have h := hasDerivAt_matrix_mulVec_prod (hasDerivAt_expIntegrableMatrix_neg_elem s) (hd_sol s)
      refine h.congr_deriv ?_
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec (M := expIntegrableMatrix (-s))]
      module
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd_zero s).differentiableAt)
      (fun s ↦ (hd_zero s).deriv) τ 0
    have hd0 : d 0 = 0 := by simp [d, qRHS, uRHS]
    rw [hd0] at hconst
    have hback := congrArg (expIntegrableMatrix τ *ᵥ ·) hconst
    dsimp only [d] at hback
    rw [Matrix.mulVec_mulVec, expIntegrableMatrix_mul_expIntegrableMatrix, add_neg_cancel,
      expIntegrableMatrix_zero, Matrix.one_mulVec, Matrix.mulVec_zero] at hback
    exact sub_eq_zero.mp hback
  · intro h
    have hfun : q = qRHS := funext fun τ ↦ (h τ).trans (hqRHS_eq τ).symm
    rw [hfun]
    exact hqRHS_sol

/-- **Variation-of-constants identity on compact forward intervals `[0, T]`**: any continuous curve
`q` on `[0, T]` whose right-derivative on `[0, T)` satisfies `q' = A q + f(τ)` with continuous
forcing `(f₁, f₂)` on `[0, T]` obeys the exact variation-of-constants formula at every
`τ ∈ [0, T]`. -/
theorem eqOn_variationOfConstants_Icc {f₁ f₂ : ℝ → ℝ} {T : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContinuousOn f₂ (Icc 0 T))
    {q : ℝ → Fin 4 → ℝ} (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_d : ∀ τ ∈ Ico 0 T,
      HasDerivWithinAt q (integrableMatrixA *ᵥ q τ + integrableForcingVec (f₁ τ) (f₂ τ))
        (Ici τ) τ) :
    ∀ τ ∈ Icc 0 T,
      q τ = expIntegrableMatrix τ *ᵥ q 0 +
        ∫ s in (0 : ℝ)..τ,
          expIntegrableMatrix (τ - s) *ᵥ integrableForcingVec (f₁ s) (f₂ s) := by
  intro τ hτ
  let f : ℝ → Fin 4 → ℝ := fun s ↦ integrableForcingVec (f₁ s) (f₂ s)
  have hf_cont : ContinuousOn f (Icc 0 T) := by
    rw [continuousOn_pi]
    intro i; fin_cases i
    · exact continuousOn_const
    · exact hf₁
    · exact continuousOn_const
    · exact hf₂
  let g : ℝ → Fin 4 → ℝ := fun s ↦ expIntegrableMatrix (-s) *ᵥ f s
  have hg_cont : ContinuousOn g (Icc 0 T) := continuousOn_mulVec_expIntegrableMatrix hf_cont
  let u : ℝ → Fin 4 → ℝ := fun s ↦ q 0 + ∫ r in (0 : ℝ)..s, g r
  have hint_g : ∀ s ∈ Icc 0 T, IntervalIntegrable g volume 0 s := fun s hs ↦
    (hg_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have hu_cont : ContinuousOn u (Icc 0 τ) := by
    have hu_prim : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (uIcc 0 τ) :=
      intervalIntegral.continuousOn_primitive_interval' (hint_g τ hτ) left_mem_uIcc
    rw [uIcc_of_le hτ.1] at hu_prim
    exact continuousOn_const.add hu_prim
  have hu_d : ∀ s ∈ Ico 0 τ, HasDerivWithinAt u (g s) (Ici s) s := fun s hs ↦ by
    have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hτ.2⟩
    have hsub : Ioo s τ ⊆ Icc 0 T := fun r hr ↦ ⟨hs.1.trans hr.1.le, hr.2.le.trans hτ.2⟩
    have hmem : Icc 0 T ∈ 𝓝[>] s := mem_of_superset (Ioo_mem_nhdsGT hs.2) hsub
    have hmeas : StronglyMeasurableAtFilter g (𝓝[>] s) volume :=
      ⟨Ioo s τ, Ioo_mem_nhdsGT hs.2, (hg_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo⟩
    have hc : ContinuousWithinAt g (Ioi s) s :=
      (hg_cont s hs_T).mono_left (nhdsWithin_le_of_mem hmem)
    exact (intervalIntegral.integral_hasDerivWithinAt_right (hint_g s hs_T) hmeas hc).const_add
      (q 0)
  let d : ℝ → Fin 4 → ℝ := fun s ↦ expIntegrableMatrix (-s) *ᵥ q s - u s
  have hd_cont : ContinuousOn d (Icc 0 τ) :=
    (continuousOn_mulVec_expIntegrableMatrix
      (hq_cont.mono (Icc_subset_Icc le_rfl hτ.2))).sub hu_cont
  have hd_d : ∀ s ∈ Ico 0 τ, HasDerivWithinAt d 0 (Ici s) s := fun s hs ↦ by
    have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le hτ.2⟩
    have hq_exp := hasDerivWithinAt_matrix_mulVec_prod
      (fun i j ↦ (hasDerivAt_expIntegrableMatrix_neg_elem s i j).hasDerivWithinAt) (hq_d s hs_T)
    have hzero := (hq_exp.sub (hu_d s hs))
    refine hzero.congr_deriv ?_
    dsimp only [g]
    rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec (M := expIntegrableMatrix (-s))]
    module
  have hd0 : d 0 = 0 := by
    simp [d, u]
  have hd_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hd_cont hd_d hd0
    (fun s hs ↦ by simp) τ ⟨hτ.1, le_rfl⟩
  have hsub : expIntegrableMatrix (-τ) *ᵥ q τ = u τ := sub_eq_zero.mp hd_zero
  have hmul := congrArg (expIntegrableMatrix τ *ᵥ ·) hsub
  rw [Matrix.mulVec_mulVec, expIntegrableMatrix_mul_expIntegrableMatrix, add_neg_cancel,
    expIntegrableMatrix_zero, Matrix.one_mulVec] at hmul
  rw [hmul]
  dsimp only [u]
  rw [Matrix.mulVec_add]
  congr 1
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (Matrix.mulVecLin (expIntegrableMatrix τ)).toContinuousLinearMap
  have hcomm := (L.intervalIntegral_comp_comm (hint_g τ hτ)).symm
  refine hcomm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  change expIntegrableMatrix τ *ᵥ (expIntegrableMatrix (-s) *ᵥ f s) =
    expIntegrableMatrix (τ - s) *ᵥ f s
  rw [Matrix.mulVec_mulVec, expIntegrableMatrix_mul_expIntegrableMatrix, sub_eq_add_neg]

end VariationOfConstants

/-! ### 3. Section 4 Errata Witnesses -/

section Witnesses

/-- **Erratum witness for  and **
(`main.tex:542, 550–556`): at `ωHat = 1`, `μ = 2`, `τ = 0`, `χ = π / 8`, `χ' = 0`, `ξ = 0`,
`ξ' = 1`, the repaired `(χ, ξ)` equations match `IsSphericalILLGPointwise`, whereas:
1. the printed LHS₂ with `(ω̂ + χ')^2` differs from true LHS₂ with `(ω̂ + ξ')^2`,
2. the printed RHS₁ with `-e_{1,3} cos(μχ)` and missing `-μ ω̂` differs from repaired `chiXiRHS₁`
   when `EHat 0 2 = 1`,
3. the printed RHS₂ with spurious `μ` multipliers differs from repaired `chiXiRHS₂` when
   `EHat 0 0 = 2, EHat 1 1 = 0`. -/
theorem erratum_illg_chixi_typo_witness :
    let EHat := Matrix.diagonal ![2, 0, (0 : ℝ)] +
      Matrix.of ![![0, 0, (1 : ℝ)], ![0, 0, 0], ![1, 0, 0]]
    let ωHat : ℝ := 1
    let μ : ℝ := 2
    let τ : ℝ := 0
    let χ : ℝ := Real.pi / 8
    let χ' : ℝ := 0
    let χ'' : ℝ := -((1 / 2 : ℝ) * 2 * 1 * (1 + 1) ^ 2 - (Real.sqrt 2 / 2) * 1) +
      μ * chiXiRHS₂ ωHat EHat μ τ χ χ' 0
    let ξ : ℝ := 0
    let ξ' : ℝ := 1
    let ξ'' : ℝ := (μ * chiXiRHS₁ ωHat EHat μ τ χ ξ ξ') / Real.cos (μ * χ)
    let ψ := chiXiPhi ωHat μ τ ξ
    let printedLHS₂ := χ'' + (1 / 2 : ℝ) * μ * Real.sin (2 * (μ * χ)) * (ωHat + χ') ^ 2 -
      Real.cos (μ * χ) * ξ'
    let trueLHS₂ := χ'' + (1 / 2 : ℝ) * μ * Real.sin (2 * (μ * χ)) * (ωHat + ξ') ^ 2 -
      Real.cos (μ * χ) * ξ'
    let printedRHS₁ :=
      ((EHat 0 0 - EHat 1 1) * Real.cos (μ * χ) * Real.cos ψ -
          EHat 0 2 * Real.cos (μ * χ)) * Real.sin ψ +
        EHat 1 2 * Real.sin (μ * χ) * Real.cos ψ -
        2 * EHat 0 1 * Real.cos (μ * χ) * Real.cos ψ ^ 2 +
        (EHat 0 1 - μ * ξ') * Real.cos (μ * χ)
    let printedRHS₂ :=
      (2 * μ * EHat 0 1 * Real.cos (μ * χ) * Real.sin (μ * χ) * Real.cos ψ +
          2 * EHat 1 2 * Real.cos (μ * χ) ^ 2 - EHat 1 2) * Real.sin ψ +
        EHat 0 2 * (2 * Real.cos (μ * χ) ^ 2 - 1) * Real.cos ψ +
        μ * (EHat 0 0 - EHat 1 1) * Real.cos (μ * χ) * Real.sin (μ * χ) * Real.cos ψ ^ 2 +
        μ * (EHat 1 1 - EHat 2 2) * Real.cos (μ * χ) * Real.sin (μ * χ) - μ * χ'
    (IsChiXiILLGPointwise ωHat EHat μ τ ξ ξ' ξ'' χ χ' χ'' ∧
      IsSphericalILLGPointwise ωHat EHat μ
        (chiXiPhi ωHat μ τ ξ) (μ * (ωHat + ξ')) (μ * ξ'')
        (chiXiTheta μ χ) (μ * χ') (μ * χ'')) ∧
      printedLHS₂ ≠ trueLHS₂ ∧
      printedRHS₁ ≠ chiXiRHS₁ ωHat EHat μ τ χ ξ ξ' ∧
      printedRHS₂ ≠ chiXiRHS₂ ωHat EHat μ τ χ χ' ξ := by
  dsimp only
  have hμχ : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have h2μχ : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by norm_num [Real.cos_pi_div_four]
  have his : IsChiXiILLGPointwise 1
      (Matrix.diagonal ![2, 0, (0 : ℝ)] + Matrix.of ![![0, 0, (1 : ℝ)], ![0, 0, 0], ![1, 0, 0]])
      2 0 0 1
      ((2 * chiXiRHS₁ 1
          (Matrix.diagonal ![2, 0, (0 : ℝ)] + Matrix.of ![![0, 0, (1 : ℝ)], ![0, 0, 0], ![1, 0, 0]])
          2 0 (Real.pi / 8) 0 1) / Real.cos (2 * (Real.pi / 8)))
      (Real.pi / 8) 0
      (-((1 / 2 : ℝ) * 2 * 1 * (1 + 1) ^ 2 - (Real.sqrt 2 / 2) * 1) +
        2 * chiXiRHS₂ 1
          (Matrix.diagonal ![2, 0, (0 : ℝ)] + Matrix.of ![![0, 0, (1 : ℝ)], ![0, 0, 0], ![1, 0, 0]])
          2 0 (Real.pi / 8) 0 0) := by
    rw [isChiXiILLGPointwise_iff]
    constructor
    · rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
      field_simp [hcos]
      ring
    · have hsin2 : Real.sin (2 * (2 * (Real.pi / 8))) = 1 := by
        rw [hμχ, h2μχ, Real.sin_pi_div_two]
      have hcos1 : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
        rw [hμχ, Real.cos_pi_div_four]
      rw [hsin2, hcos1]
      ring
  refine ⟨⟨his, (isSphericalILLGPointwise_iff_isChiXiILLGPointwise _ _ (μ := 2) (by norm_num)
    _ _ _ _ _ _ _).mpr his⟩, ?_, ?_, ?_⟩
  · have hsin2 : Real.sin (2 * (2 * (Real.pi / 8))) = 1 := by
      rw [hμχ, h2μχ, Real.sin_pi_div_two]
    rw [hsin2]
    norm_num
  · simp only [chiXiRHS₁, chiXiPhi_def, hμχ]
    norm_num [Real.cos_pi_div_four]
  · simp only [chiXiRHS₂, chiXiPhi_def, hμχ]
    norm_num [Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- **Erratum witness for  (`main.tex:576`)**: on constant forcing
`f₁ = 1, f₂ = 0`, `q(τ) = ![1 - cos τ, sin τ, τ - sin τ, 1 - cos τ]` solves both
 and repaired `IsIntegrableLinearSol` (`q' = A q + f`), whereas
the printed equation `q' = A q + μ f` fails for `μ ≠ 1`. -/
theorem erratum_illg_approx_fo_mu_witness :
    let q : ℝ → Fin 4 → ℝ :=
      fun τ ↦ ![1 - Real.cos τ, Real.sin τ, τ - Real.sin τ, 1 - Real.cos τ]
    IsIntegrableLinearSol (fun _ ↦ 1) (fun _ ↦ 0) q ∧
      ∀ μ : ℝ, μ ≠ 1 →
        ¬ HasDerivAt q
          (integrableMatrixA *ᵥ q 0 + μ • integrableForcingVec (1 : ℝ) (0 : ℝ)) 0 := by
  let q : ℝ → Fin 4 → ℝ :=
    fun τ ↦ ![1 - Real.cos τ, Real.sin τ, τ - Real.sin τ, 1 - Real.cos τ]
  have hsol : IsIntegrableLinearSol (fun _ ↦ 1) (fun _ ↦ 0) q := by
    rw [isIntegrableLinearSol_iff_secondOrder]
    intro τ
    refine ⟨?_, ?_, Real.cos τ, Real.sin τ, Real.hasDerivAt_sin τ,
      by simpa using (hasDerivAt_const τ 1).fun_sub (Real.hasDerivAt_cos τ), by ring, by ring⟩
    · simpa using (hasDerivAt_const τ 1).fun_sub (Real.hasDerivAt_cos τ)
    · simpa using (hasDerivAt_id τ).fun_sub (Real.hasDerivAt_sin τ)
  refine ⟨hsol, fun μ hμ hd ↦ ?_⟩
  have h1 := ((hsol 0).unique hd)
  have hcoord := congrFun h1 1
  simp [q, integrableMatrixA_def, integrableForcingVec_def] at hcoord
  exact hμ hcoord.symm

/-- **Erratum witness for  (`main.tex:598–605`)**:
1. The true matrix exponential `(NormedSpace.exp (t • integrableMatrixA))` has diagonal entries
   `1` at `(0, 0)` and `(2, 2)`, contradicting the printed `0`s;
2. Using the reversed kernel `e^{A(s - τ)}` in `∫₀^τ ...` gives `-1` instead of `+1` in the first
   component at `τ = π / 2` for `f₁ = 1, f₂ = 0, q(0) = 0`. -/
theorem erratum_variationconstants_exp_witness :
    NormedSpace.exp ((0 : ℝ) • integrableMatrixA) 0 0 ≠ 0 ∧
      NormedSpace.exp ((1 : ℝ) • integrableMatrixA) 2 2 ≠ 0 ∧
      (∫ s in (0 : ℝ)..(Real.pi / 2),
          expIntegrableMatrix (Real.pi / 2 - s) *ᵥ integrableForcingVec 1 0) 0 = 1 ∧
      (∫ s in (0 : ℝ)..(Real.pi / 2),
          expIntegrableMatrix (s - Real.pi / 2) *ᵥ integrableForcingVec 1 0) 0 = -1 := by
  have h00 : NormedSpace.exp ((0 : ℝ) • integrableMatrixA) 0 0 = 1 := by simp
  have h22 : NormedSpace.exp ((1 : ℝ) • integrableMatrixA) 2 2 = 1 := by
    rw [← expIntegrableMatrix_eq_exp]
    simp [expIntegrableMatrix_def]
  have hint_pos :
      (∫ s in (0 : ℝ)..(Real.pi / 2),
          expIntegrableMatrix (Real.pi / 2 - s) *ᵥ integrableForcingVec 1 0) 0 = 1 := by
    have hcont : Continuous (fun s : ℝ ↦
        expIntegrableMatrix (Real.pi / 2 - s) *ᵥ integrableForcingVec 1 0) :=
      ((continuous_mulVec_expIntegrableMatrix (g := fun _ : ℝ ↦ integrableForcingVec 1 0)
        continuous_const).comp (continuous_id.fun_sub (continuous_const (y := Real.pi / 2)))).congr
        fun s ↦ by simp [neg_sub]
    let e0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    have heval := (e0.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))).symm
    change e0 (∫ s in (0 : ℝ)..(Real.pi / 2),
        expIntegrableMatrix (Real.pi / 2 - s) *ᵥ integrableForcingVec 1 0) = 1
    rw [heval]
    have hfun : (fun s : ℝ ↦ e0 (expIntegrableMatrix (Real.pi / 2 - s) *ᵥ
        integrableForcingVec 1 0)) = fun s ↦ Real.cos s := by
      ext s
      simp [e0, expIntegrableMatrix_def, integrableForcingVec_def, Real.sin_pi_div_two_sub]
    rw [hfun, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hint_neg :
      (∫ s in (0 : ℝ)..(Real.pi / 2),
          expIntegrableMatrix (s - Real.pi / 2) *ᵥ integrableForcingVec 1 0) 0 = -1 := by
    have hcont : Continuous (fun s : ℝ ↦
        expIntegrableMatrix (s - Real.pi / 2) *ᵥ integrableForcingVec 1 0) :=
      ((continuous_mulVec_expIntegrableMatrix (g := fun _ : ℝ ↦ integrableForcingVec 1 0)
        continuous_const).comp ((continuous_const (y := Real.pi / 2)).fun_sub continuous_id)).congr
        fun s ↦ by simp [neg_sub]
    let e0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    have heval := (e0.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))).symm
    change e0 (∫ s in (0 : ℝ)..(Real.pi / 2),
        expIntegrableMatrix (s - Real.pi / 2) *ᵥ integrableForcingVec 1 0) = -1
    rw [heval]
    have hfun : (fun s : ℝ ↦ e0 (expIntegrableMatrix (s - Real.pi / 2) *ᵥ
        integrableForcingVec 1 0)) = fun s ↦ -Real.cos s := by
      ext s
      simp [e0, expIntegrableMatrix_def, integrableForcingVec_def, Real.sin_sub_pi_div_two]
    rw [hfun, intervalIntegral.integral_neg, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  exact ⟨by rw [h00]; norm_num, by rw [h22]; norm_num, hint_pos, hint_neg⟩

end Witnesses

end Dynamics.InertialLLG
