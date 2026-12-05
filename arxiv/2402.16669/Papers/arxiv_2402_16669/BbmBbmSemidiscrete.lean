module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Lampert, Hendrik Ranocha,
   "Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive Wave
   Equations", arXiv:2402.16669, https://arxiv.org/abs/2402.16669, DOI:
   https://doi.org/10.1007/s44207-025-00006-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16669.Models
public import Papers.arxiv_2402_16669.SbpOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structure-Preserving Semidiscretizations of the BBM-BBM Equations

Formalization of Subsection 3.2 (`\label{sect:num-BBM-BBM}`, lines 559–735) of Joshua Lampert and
Hendrik Ranocha, *Structure-Preserving Numerical Methods for Two Nonlinear Systems of Dispersive
Wave Equations* (`arXiv:2402.16669v2`, DOI `10.1007/s44207-025-00006-3`), under standard Lean
axioms.

## Main declarations

- **Discrete invariants**:
  `discreteTotalMass`, `discreteTotalVelocity`, `discreteSweEnergyDensity`,
  `discreteTotalEnergy`, `discreteTotalMass_time_deriv`, `discreteTotalVelocity_time_deriv`,
  `discreteTotalEnergy_time_deriv`.
- **Elliptic operator invertibility**:
  `bathymetrySqDiag`, `isSpdMatrix_mass_mul_elliptic_bbmBbm_eta`,
  `isUnit_elliptic_bbmBbm_eta`, `isUnit_elliptic_bbmBbm_v`,
  `isSpdMatrix_mass_mul_elliptic_bbmBbm_upwind_eta`, `isUnit_elliptic_bbmBbm_upwind_eta`,
  `isUnit_elliptic_bbmBbm_upwind_v`.
- **Central periodic BBM-BBM semidiscretization**:
  `bbmBbmPeriodicRhsEta`, `bbmBbmPeriodicRhsV`, `bbmBbmFlux1Discrete`, `bbmBbmFlux2Discrete`,
  `IsBbmBbmPeriodicConsForm`, `bbmBbmPeriodic_const_bathymetry`,
  `bbmBbmPeriodic_consForm_iff`, `semi_props_bbm_bbm_periodic`.
- **Upwind periodic BBM-BBM semidiscretization**:
  `bbmBbmUpwindRhsEta`, `bbmBbmUpwindRhsV`, `semi_props_bbm_bbm_upwind`,
  `semi_props_bbm_bbm_upwind_swapped`.
- **Reflecting boundary BBM-BBM semidiscretization**:
  `bbmBbmReflectingRhsEta`, `bbmBbmReflectingRhsV`, `bbmBbmReflecting_firstOrder_iff`,
  `semi_props_bbm_bbm_reflecting`, `upwindDirichletSecondDerivOp`,
  `IsUpwindDirichletSecondDerivOp`, `upwindNeumannSecondDerivOp`,
  `bbmBbmReflectingUpwindRhsEta`, `bbmBbmReflectingUpwindRhsV`,
  `bbmBbmReflectingUpwind_firstOrder_iff`, `semi_props_bbm_bbm_reflecting_upwind`.

## Source correspondence

- `dispersive_SWE.tex`: Subsection 3.2, equations
  `\eqref{eq:semi-BBM-BBM-const1}`–`\eqref{eq:semi-BBM-BBM-reflecting-upwind2}` and Theorems
  `\ref{th:semi-props-BBMBBM}` and `\ref{th:semi-props-BBMBBM-reflecting}` (lines 559–735).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_16669

noncomputable section

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Matrix Nonsingular Inverse and Quadratic-Form Helpers -/

section MatrixHelpers

private theorem matrix_mul_nonsing_inv_of_isUnit {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det (A := A)).mp hA)

private theorem matrix_nonsing_inv_mul_of_isUnit {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det (A := A)).mp hA)

private theorem matrix_mulVec_eq_iff_eq_nonsing_inv_mulVec {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUnit A) (x y : Fin N → ℝ) :
    A *ᵥ x = y ↔ x = A⁻¹ *ᵥ y := by
  constructor
  · rintro rfl; rw [Matrix.mulVec_mulVec, matrix_nonsing_inv_mul_of_isUnit hA, Matrix.one_mulVec]
  · rintro rfl; rw [Matrix.mulVec_mulVec, matrix_mul_nonsing_inv_of_isUnit hA, Matrix.one_mulVec]

private theorem isUnit_right_of_isUnit_mul {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hAB : IsUnit (A * B)) : IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det] at hAB ⊢
  rw [Matrix.det_mul] at hAB
  exact isUnit_of_mul_isUnit_right hAB

private theorem isUnit_one_sub_mul_comm {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℝ) (h : IsUnit (1 - B * A)) : IsUnit (1 - A * B) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [Matrix.det_one_sub_mul_comm]
  exact h

private theorem vec_sub_eq_neg_iff_add_sub_eq_zero {N : ℕ} (a b c : Fin N → ℝ) :
    a - b = -c ↔ a + (c - b) = 0 := by
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢ <;> linarith

private theorem diagonal_mul_comm {N : ℕ} (a b : Fin N → ℝ) :
    Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal b * Matrix.diagonal a := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

private theorem diagonal_nonneg_quadForm {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i)
    (w : Fin N → ℝ) : 0 ≤ w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hrew : w i * (d i * w i) = d i * (w i * w i) := by ring
  rw [hrew]; exact mul_nonneg (hd i) (mul_self_nonneg (w i))

private theorem isSpdMatrix_mass_mul_one_sub_adjoint_pair {N : ℕ} {m k : Fin N → ℝ}
    (hm : IsDiagPosWeights m) (hk : ∀ i, 0 ≤ k i)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hAB : Matrix.diagonal m * A + Bᵀ * Matrix.diagonal m = 0) :
    IsSpdMatrix (Matrix.diagonal m * (1 - (1 / 6 : ℝ) • (B * Matrix.diagonal k * A))) := by
  set M := Matrix.diagonal m
  set K := Matrix.diagonal k
  have hT : (M * A + Bᵀ * M)ᵀ = (0 : Matrix (Fin N) (Fin N) ℝ)ᵀ := congrArg Matrix.transpose hAB
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Matrix.isSymm_diagonal m).eq, Matrix.transpose_zero] at hT
  have hAT : Aᵀ * M = -(M * B) := eq_neg_of_add_eq_zero_left hT
  have hBT : Bᵀ * M = -(M * A) := eq_neg_of_add_eq_zero_right hAB
  have hKM : K * M = M * K := diagonal_mul_comm k m
  have hKT : Kᵀ = K := Matrix.diagonal_transpose _
  have hMT : Mᵀ = M := Matrix.diagonal_transpose _
  have hsym_term : (M * B * K * A)ᵀ = M * B * K * A := by
    calc (M * B * K * A)ᵀ = Aᵀ * Kᵀ * (Bᵀ * Mᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * K * (-(M * A)) := by rw [hKT, hMT, hBT]
      _ = -(Aᵀ * (K * M) * A) := by rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -((Aᵀ * M) * K * A) := by rw [hKM]; simp only [Matrix.mul_assoc]
      _ = M * B * K * A := by rw [hAT, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.transpose_sub, Matrix.transpose_smul, hMT, hsym_term]
  · intro u hu
    have hMpos : 0 < massInner M u u := (hm.isSpdMatrix_diagonal).2 u hu
    have hquad : 0 ≤ (A *ᵥ u) ⬝ᵥ (M *ᵥ (K *ᵥ (A *ᵥ u))) := by
      rw [Matrix.mulVec_mulVec (A *ᵥ u) M K]
      change 0 ≤ (A *ᵥ u) ⬝ᵥ ((Matrix.diagonal m * Matrix.diagonal k) *ᵥ (A *ᵥ u))
      rw [Matrix.diagonal_mul_diagonal]
      exact diagonal_nonneg_quadForm (fun i ↦ mul_nonneg (hm i).le (hk i)) (A *ᵥ u)
    have hMB : M * B = -(Aᵀ * M) := by rw [hAT, neg_neg]
    have hassoc : M * (B * K * A) = (M * B) * (K * A) := by simp only [Matrix.mul_assoc]
    have hterm : u ⬝ᵥ ((M * (B * K * A)) *ᵥ u) = -((A *ᵥ u) ⬝ᵥ (M *ᵥ (K *ᵥ (A *ᵥ u)))) := by
      calc u ⬝ᵥ ((M * (B * K * A)) *ᵥ u)
          = u ⬝ᵥ (((M * B) * (K * A)) *ᵥ u) := by rw [hassoc]
        _ = u ⬝ᵥ ((M * B) *ᵥ (K *ᵥ (A *ᵥ u))) := by
              rw [← Matrix.mulVec_mulVec u (M * B) (K * A), ← Matrix.mulVec_mulVec u K A]
        _ = -(u ⬝ᵥ ((Aᵀ * M) *ᵥ (K *ᵥ (A *ᵥ u)))) := by rw [hMB, Matrix.neg_mulVec, dotProduct_neg]
        _ = -((A *ᵥ u) ⬝ᵥ (M *ᵥ (K *ᵥ (A *ᵥ u)))) := by rw [← massInner_mulVec_left, massInner_def]
    rw [massInner_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hterm, ← massInner_def]
    linarith

private theorem isUnit_one_sub_adjoint_pair_left {N : ℕ} {m k : Fin N → ℝ}
    (hm : IsDiagPosWeights m) (hk : ∀ i, 0 ≤ k i)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hAB : Matrix.diagonal m * A + Bᵀ * Matrix.diagonal m = 0) :
    IsUnit (1 - (1 / 6 : ℝ) • (B * Matrix.diagonal k * A)) :=
  isUnit_right_of_isUnit_mul (isSpdMatrix_mass_mul_one_sub_adjoint_pair hm hk hAB).isUnit

private theorem isUnit_one_sub_adjoint_pair_right {N : ℕ} {m k : Fin N → ℝ}
    (hm : IsDiagPosWeights m) (hk : ∀ i, 0 ≤ k i) {A B : Matrix (Fin N) (Fin N) ℝ}
    (hAB : Matrix.diagonal m * A + Bᵀ * Matrix.diagonal m = 0) :
    IsUnit (1 - (1 / 6 : ℝ) • (A * B * Matrix.diagonal k)) := by
  have h1 : IsUnit (1 - (B * Matrix.diagonal k) * ((1 / 6 : ℝ) • A)) := by
    rw [Matrix.mul_smul]; exact isUnit_one_sub_adjoint_pair_left hm hk hAB
  have h2 := isUnit_one_sub_mul_comm ((1 / 6 : ℝ) • A) (B * Matrix.diagonal k) h1
  rw [Matrix.smul_mul] at h2; simp only [Matrix.mul_assoc] at h2 ⊢; exact h2

private theorem elliptic_rhs_eq_iff_cons {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hU : IsUnit (1 - (1 / 6 : ℝ) • (B * A))) (f x : Fin N → ℝ) :
    x = -((1 - (1 / 6 : ℝ) • (B * A))⁻¹ *ᵥ (B *ᵥ f)) ↔
      x + B *ᵥ (f - (1 / 6 : ℝ) • (A *ᵥ x)) = 0 := by
  rw [← Matrix.mulVec_neg, ← matrix_mulVec_eq_iff_eq_nonsing_inv_mulVec hU, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, vec_sub_eq_neg_iff_add_sub_eq_zero]

private theorem elliptic_rhs_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hU : IsUnit (1 - (1 / 6 : ℝ) • A)) (f : Fin N → ℝ) :
    -((1 - (1 / 6 : ℝ) • A)⁻¹ *ᵥ f) =
      (1 / 6 : ℝ) • (A *ᵥ (-((1 - (1 / 6 : ℝ) • A)⁻¹ *ᵥ f))) - f := by
  set x := -((1 - (1 / 6 : ℝ) • A)⁻¹ *ᵥ f)
  have hx : (1 - (1 / 6 : ℝ) • A) *ᵥ x = -f := by
    dsimp only [x]
    rw [← Matrix.mulVec_neg, Matrix.mulVec_mulVec, matrix_mul_nonsing_inv_of_isUnit hU,
      Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hx
  exact (sub_eq_iff_eq_add'.mp hx).trans (by rw [sub_eq_add_neg, add_comm])

end MatrixHelpers

/-! ### Discrete Invariants and Time-Derivative Chain Rules -/

section DiscreteInvariants

/-- Discrete total mass $\mathcal{M}(t; \bm{\eta}) = \mathbf{1}^T M \bm{\eta}$. -/
@[expose] def discreteTotalMass {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) : ℝ :=
  massInner M (onesVec N) η
theorem discreteTotalMass_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) :
    discreteTotalMass M η = massInner M (onesVec N) η := rfl
@[simp, grind =] theorem discreteTotalMass_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (η : Fin N → ℝ) : discreteTotalMass M η = massInner M (onesVec N) η := rfl

/-- Discrete total velocity $\mathcal{V}(t; \bm{v}) = \mathbf{1}^T M \bm{v}$. -/
@[expose] def discreteTotalVelocity {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  massInner M (onesVec N) v
theorem discreteTotalVelocity_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    discreteTotalVelocity M v = massInner M (onesVec N) v := rfl
@[simp, grind =] theorem discreteTotalVelocity_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) : discreteTotalVelocity M v = massInner M (onesVec N) v := rfl

/-- Discrete primitive energy vector $\bm{U}(\bm{\eta}, \bm{v}) =
\frac{1}{2} g \bm{\eta}^2 + \frac{1}{2}(\bm{\eta} + \bm{D})\bm{v}^2$. -/
@[expose] def discreteSweEnergyDensity {N : ℕ} (g : ℝ) (D η v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * g * (η i) ^ 2 + (1 / 2 : ℝ) * (η i + D i) * (v i) ^ 2
theorem discreteSweEnergyDensity_def {N : ℕ} (g : ℝ) (D η v : Fin N → ℝ) :
    discreteSweEnergyDensity g D η v =
      fun i ↦ (1 / 2 : ℝ) * g * (η i) ^ 2 + (1 / 2 : ℝ) * (η i + D i) * (v i) ^ 2 := rfl
@[simp, grind =] theorem discreteSweEnergyDensity_apply {N : ℕ} (g : ℝ) (D η v : Fin N → ℝ)
    (i : Fin N) : discreteSweEnergyDensity g D η v i =
      (1 / 2 : ℝ) * g * (η i) ^ 2 + (1 / 2 : ℝ) * (η i + D i) * (v i) ^ 2 := rfl

/-- Discrete total energy $\mathcal{E}(t; \bm{\eta}, \bm{v}) = \mathbf{1}^T M \bm{U}$. -/
@[expose] def discreteTotalEnergy {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : ℝ := massInner M (onesVec N) (discreteSweEnergyDensity g D η v)
theorem discreteTotalEnergy_def {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : discreteTotalEnergy g M D η v =
      massInner M (onesVec N) (discreteSweEnergyDensity g D η v) := rfl
@[simp, grind =] theorem discreteTotalEnergy_apply {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : discreteTotalEnergy g M D η v =
      massInner M (onesVec N) (discreteSweEnergyDensity g D η v) := rfl

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {df : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (df i) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ s, f i τ) (∑ i ∈ s, df i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).fun_add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Time-derivative identity for discrete total mass along differentiable curves $\bm{\eta}(t)$. -/
theorem discreteTotalMass_time_deriv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {η : ℝ → Fin N → ℝ} {t : ℝ} (hη : ∀ i, DifferentiableAt ℝ (fun τ ↦ η τ i) t) :
    deriv (fun τ ↦ discreteTotalMass M (η τ)) t =
      discreteTotalMass M (fun i ↦ deriv (fun τ ↦ η τ i) t) := by
  refine HasDerivAt.deriv ?_
  simp only [discreteTotalMass_apply, massInner_apply, dotProduct, Matrix.mulVec, onesVec_apply,
    one_mul]
  exact hasDerivAt_finset_sum Finset.univ fun i _ ↦
    hasDerivAt_finset_sum Finset.univ fun j _ ↦ (hη j).hasDerivAt.const_mul (M i j)

/-- Time-derivative identity for discrete total velocity along differentiable curves $\bm{v}(t)$. -/
theorem discreteTotalVelocity_time_deriv {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {v : ℝ → Fin N → ℝ} {t : ℝ} (hv : ∀ i, DifferentiableAt ℝ (fun τ ↦ v τ i) t) :
    deriv (fun τ ↦ discreteTotalVelocity M (v τ)) t =
      discreteTotalVelocity M (fun i ↦ deriv (fun τ ↦ v τ i) t) :=
  discreteTotalMass_time_deriv M hv

/-- Semidiscrete time-derivative chain rule for discrete total energy along any differentiable
curves $\bm{\eta}(t), \bm{v}(t)$ on a diagonal-norm grid $M = \mathrm{diag}(m)$
(`dispersive_SWE.tex`, lines 621–624). -/
theorem discreteTotalEnergy_time_deriv {N : ℕ} (g : ℝ) (m D : Fin N → ℝ)
    {η v : ℝ → Fin N → ℝ} {t : ℝ} (hη : ∀ i, DifferentiableAt ℝ (fun τ ↦ η τ i) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun τ ↦ v τ i) t) :
    let M := Matrix.diagonal m
    let ηt : Fin N → ℝ := fun i ↦ deriv (fun τ ↦ η τ i) t
    let vt : Fin N → ℝ := fun i ↦ deriv (fun τ ↦ v τ i) t
    deriv (fun τ ↦ discreteTotalEnergy g M D (η τ) (v τ)) t =
      massInner M ηt (fun i ↦ g * η t i + (1 / 2 : ℝ) * (v t i) ^ 2) +
        massInner M vt (hadamardMul (η t + D) (v t)) := by
  intro M ηt vt; refine HasDerivAt.deriv ?_
  have hrew_rhs : massInner M ηt (fun i ↦ g * η t i + (1 / 2 : ℝ) * (v t i) ^ 2) +
      massInner M vt (hadamardMul (η t + D) (v t)) = ∑ i : Fin N, m i *
        (((1 / 2 : ℝ) * g * (2 * η t i ^ 1 * ηt i)) +
          (1 / 2 : ℝ) * (ηt i * v t i ^ 2 + (η t i + D i) * (2 * v t i ^ 1 * vt i))) := by
    simp only [M, massInner_apply, dotProduct, Matrix.mulVec_diagonal, hadamardMul_apply,
      Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [ηt, vt]; ring
  rw [hrew_rhs]
  simp only [M, discreteTotalEnergy_apply, massInner_apply, dotProduct, Matrix.mulVec_diagonal,
    discreteSweEnergyDensity_apply, onesVec_apply, one_mul]
  refine hasDerivAt_finset_sum Finset.univ fun i _ ↦ ?_
  have hi : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * g * (η τ i) ^ 2 +
      (1 / 2 : ℝ) * ((η τ i + D i) * (v τ i) ^ 2))
      (((1 / 2 : ℝ) * g * (2 * η t i ^ 1 * ηt i)) +
        (1 / 2 : ℝ) * (ηt i * v t i ^ 2 + (η t i + D i) * (2 * v t i ^ 1 * vt i))) t := by
    convert (((hη i).hasDerivAt.fun_pow 2).const_mul ((1 / 2 : ℝ) * g)).fun_add
      ((((hη i).hasDerivAt.add_const (D i)).fun_mul ((hv i).hasDerivAt.fun_pow 2)).const_mul
        (1 / 2 : ℝ)) using 2
  simpa only [mul_assoc] using hi.const_mul (m i)

end DiscreteInvariants

/-! ### Invertibility of the Variable-Bathymetry Elliptic Operators (`dispersive_SWE.tex`,
lines 573–575) -/

section EllipticInvertibility

/-- Diagonal squared-bathymetry matrix $K = \mathrm{diag}(\bm{D}^2)$
(`dispersive_SWE.tex`, line 570). -/
@[expose] def bathymetrySqDiag {N : ℕ} (D : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (hadamardSq D)
theorem bathymetrySqDiag_def {N : ℕ} (D : Fin N → ℝ) :
    bathymetrySqDiag D = Matrix.diagonal (hadamardSq D) := rfl
@[simp, grind =] theorem bathymetrySqDiag_apply {N : ℕ} (D : Fin N → ℝ) (i j : Fin N) :
    bathymetrySqDiag D i j = if i = j then (D i) ^ 2 else 0 := by
  rw [bathymetrySqDiag_def, Matrix.diagonal_apply, hadamardSq_apply]

private theorem hadamardSq_nonneg {N : ℕ} (D : Fin N → ℝ) (i : Fin N) : 0 ≤ hadamardSq D i := by
  rw [hadamardSq_apply]; positivity

/-- Symmetry and positive definiteness of $M (I - \frac{1}{6} D_1 K D_1)$ when
$M = \mathrm{diag}(m)$ has positive weights and $D_1$ is a periodic first-derivative SBP
operator. -/
theorem isSpdMatrix_mass_mul_elliptic_bbmBbm_eta {N : ℕ} {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m)) (D : Fin N → ℝ) :
    IsSpdMatrix (Matrix.diagonal m * (1 - (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag D * D₁))) :=
  isSpdMatrix_mass_mul_one_sub_adjoint_pair hm (hadamardSq_nonneg D) h₁.2.2

/-- Invertibility of $I - \frac{1}{6} D_1 K D_1$. -/
theorem isUnit_elliptic_bbmBbm_eta {N : ℕ} {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁ : Matrix (Fin N) (Fin N) ℝ} (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (D : Fin N → ℝ) : IsUnit (1 - (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag D * D₁)) :=
  isUnit_one_sub_adjoint_pair_left hm (hadamardSq_nonneg D) h₁.2.2

/-- Invertibility of $I - \frac{1}{6} D_1^2 K$ (`\label{eq:semi-BBM-BBM2}` for $D_2 = D_1^2$). -/
theorem isUnit_elliptic_bbmBbm_v {N : ℕ} {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁ : Matrix (Fin N) (Fin N) ℝ} (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (D : Fin N → ℝ) : IsUnit (1 - (1 / 6 : ℝ) • (D₁ * D₁ * bathymetrySqDiag D)) :=
  isUnit_one_sub_adjoint_pair_right hm (hadamardSq_nonneg D) h₁.2.2

/-- Symmetry and positive definiteness of $M (I - \frac{1}{6} D_{1,-} K D_{1,+})$ for a
periodic upwind SBP pair $(D_{1,+}, D_{1,-})$. -/
theorem isSpdMatrix_mass_mul_elliptic_bbmBbm_upwind_eta {N : ℕ} {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m)) (D : Fin N → ℝ) :
    IsSpdMatrix (Matrix.diagonal m * (1 - (1 / 6 : ℝ) • (D₁m * bathymetrySqDiag D * D₁p))) :=
  isSpdMatrix_mass_mul_one_sub_adjoint_pair hm (hadamardSq_nonneg D) hu.2.2.2.1

/-- Invertibility of $I - \frac{1}{6} D_{1,-} K D_{1,+}$. -/
theorem isUnit_elliptic_bbmBbm_upwind_eta {N : ℕ} {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m)) (D : Fin N → ℝ) :
    IsUnit (1 - (1 / 6 : ℝ) • (D₁m * bathymetrySqDiag D * D₁p)) :=
  isUnit_one_sub_adjoint_pair_left hm (hadamardSq_nonneg D) hu.2.2.2.1

/-- Invertibility of $I - \frac{1}{6} D_{1,+} D_{1,-} K$. -/
theorem isUnit_elliptic_bbmBbm_upwind_v {N : ℕ} {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m)) (D : Fin N → ℝ) :
    IsUnit (1 - (1 / 6 : ℝ) • (D₁p * D₁m * bathymetrySqDiag D)) :=
  isUnit_one_sub_adjoint_pair_right hm (hadamardSq_nonneg D) hu.2.2.2.1

end EllipticInvertibility

/-! ### Central and Upwind Periodic BBM-BBM Semidiscretizations
(`\label{th:semi-props-BBMBBM}`, lines 560–649) -/

section PeriodicSchemes

/-- Semidiscrete right-hand side for $\bm{\eta}_t$ in the periodic central BBM-BBM scheme. -/
@[expose] def bbmBbmPeriodicRhsEta {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag D * D₁))⁻¹ *ᵥ
    (D₁ *ᵥ (hadamardMul D v + hadamardMul η v)))
theorem bbmBbmPeriodicRhsEta_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) :
    bbmBbmPeriodicRhsEta D₁ D η v = -((1 - (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag D * D₁))⁻¹ *ᵥ
      (D₁ *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl
@[simp, grind =] theorem bbmBbmPeriodicRhsEta_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmPeriodicRhsEta D₁ D η v =
      -((1 - (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag D * D₁))⁻¹ *ᵥ
        (D₁ *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl

/-- Semidiscrete right-hand side for $\bm{v}_t$ in the periodic central BBM-BBM scheme. -/
@[expose] def bbmBbmPeriodicRhsV {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D))⁻¹ *ᵥ
    (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))
theorem bbmBbmPeriodicRhsV_def {N : ℕ} (g : ℝ) (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmPeriodicRhsV g D₁ D₂ D η v =
      -((1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))) := rfl
@[simp, grind =] theorem bbmBbmPeriodicRhsV_apply {N : ℕ} (g : ℝ)
    (D₁ D₂ : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) : bbmBbmPeriodicRhsV g D₁ D₂ D η v =
      -((1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))) := rfl

/-- Discrete first conservative flux $\bm{F}_1 = \bm{D}\bm{v} + \bm{\eta}\bm{v} -
\frac{1}{6} K D_1 \bm{\eta}_t$. -/
@[expose] def bbmBbmFlux1Discrete {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v ηt : Fin N → ℝ) : Fin N → ℝ :=
  hadamardMul D v + hadamardMul η v - (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁) *ᵥ ηt)
theorem bbmBbmFlux1Discrete_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (D η v ηt : Fin N → ℝ) :
    bbmBbmFlux1Discrete D₁ D η v ηt =
      hadamardMul D v + hadamardMul η v - (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁) *ᵥ ηt) := rfl
@[simp, grind =] theorem bbmBbmFlux1Discrete_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v ηt : Fin N → ℝ) : bbmBbmFlux1Discrete D₁ D η v ηt =
      hadamardMul D v + hadamardMul η v - (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁) *ᵥ ηt) := rfl

/-- Discrete second conservative flux $\bm{F}_2 = g\bm{\eta} + \frac{1}{2}\bm{v}^2 -
\frac{1}{6} D_1 K \bm{v}_t$. -/
@[expose] def bbmBbmFlux2Discrete {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v vt : Fin N → ℝ) : Fin N → ℝ :=
  g • η + (1 / 2 : ℝ) • hadamardSq v - (1 / 6 : ℝ) • ((D₁ * bathymetrySqDiag D) *ᵥ vt)
theorem bbmBbmFlux2Discrete_def {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v vt : Fin N → ℝ) : bbmBbmFlux2Discrete g D₁ D η v vt =
      g • η + (1 / 2 : ℝ) • hadamardSq v - (1 / 6 : ℝ) • ((D₁ * bathymetrySqDiag D) *ᵥ vt) := rfl
@[simp, grind =] theorem bbmBbmFlux2Discrete_apply {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v vt : Fin N → ℝ) : bbmBbmFlux2Discrete g D₁ D η v vt =
      g • η + (1 / 2 : ℝ) • hadamardSq v - (1 / 6 : ℝ) • ((D₁ * bathymetrySqDiag D) *ᵥ vt) := rfl

/-- Conservation-form predicate `\eqref{eq:semi-BBM-BBM-cons1}`--`\eqref{eq:semi-BBM-BBM-cons2}`
for the periodic BBM-BBM semidiscretization. -/
@[expose] def IsBbmBbmPeriodicConsForm {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v ηt vt : Fin N → ℝ) : Prop :=
  ηt + D₁ *ᵥ bbmBbmFlux1Discrete D₁ D η v ηt = 0 ∧
    vt + D₁ *ᵥ bbmBbmFlux2Discrete g D₁ D η v vt = 0
theorem isBbmBbmPeriodicConsForm_def {N : ℕ} (g : ℝ) (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v ηt vt : Fin N → ℝ) : IsBbmBbmPeriodicConsForm g D₁ D η v ηt vt =
      (ηt + D₁ *ᵥ bbmBbmFlux1Discrete D₁ D η v ηt = 0 ∧
        vt + D₁ *ᵥ bbmBbmFlux2Discrete g D₁ D η v vt = 0) := rfl
@[simp, grind =] theorem isBbmBbmPeriodicConsForm_iff {N : ℕ} (g : ℝ)
    (D₁ : Matrix (Fin N) (Fin N) ℝ) (D η v ηt vt : Fin N → ℝ) :
    IsBbmBbmPeriodicConsForm g D₁ D η v ηt vt ↔
      ηt + D₁ *ᵥ bbmBbmFlux1Discrete D₁ D η v ηt = 0 ∧
        vt + D₁ *ᵥ bbmBbmFlux2Discrete g D₁ D η v vt = 0 := Iff.rfl

/-- Constant-bathymetry specialization (`\eqref{eq:semi-BBM-BBM-const1}`--
`\eqref{eq:semi-BBM-BBM-const2}`, lines 578–580). -/
theorem bbmBbmPeriodic_const_bathymetry {N : ℕ} (g d₀ : ℝ)
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ} (hD₂ : D₂ = D₁ * D₁) (η v : Fin N → ℝ) :
    bbmBbmPeriodicRhsEta D₁ (fun _ ↦ d₀) η v =
      -((1 - ((1 / 6 : ℝ) * d₀ ^ 2) • D₂)⁻¹ *ᵥ (D₁ *ᵥ (d₀ • v + hadamardMul η v))) ∧
    bbmBbmPeriodicRhsV g D₁ D₂ (fun _ ↦ d₀) η v =
      -((1 - ((1 / 6 : ℝ) * d₀ ^ 2) • D₂)⁻¹ *ᵥ
        (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))) := by
  have hK : bathymetrySqDiag (fun _ ↦ d₀) = d₀ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; simp only [bathymetrySqDiag_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have h1 : (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag (fun _ ↦ d₀) * D₁) =
      ((1 / 6 : ℝ) * d₀ ^ 2) • D₂ := by
    rw [hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, hD₂]
  have h2 : (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag (fun _ ↦ d₀)) =
      ((1 / 6 : ℝ) * d₀ ^ 2) • D₂ := by
    rw [hK, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hDv : hadamardMul (fun _ ↦ d₀) v = d₀ • v := by ext i; simp [hadamardMul_apply]
  exact ⟨by rw [bbmBbmPeriodicRhsEta_apply, h1, hDv], by rw [bbmBbmPeriodicRhsV_apply, h2]⟩

/-- Equivalence between the periodic BBM-BBM semidiscretization
`\eqref{eq:semi-BBM-BBM1}`--`\eqref{eq:semi-BBM-BBM2}` and its conservative flux formulation
`\eqref{eq:semi-BBM-BBM-cons1}`--`\eqref{eq:semi-BBM-BBM-cons2}` when $D_2 = D_1^2$. -/
theorem bbmBbmPeriodic_consForm_iff {N : ℕ} (g : ℝ) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (hD₂ : D₂ = D₁ * D₁) {D : Fin N → ℝ}
    (hUη : IsUnit (1 - (1 / 6 : ℝ) • (D₁ * bathymetrySqDiag D * D₁)))
    (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D))) (η v ηt vt : Fin N → ℝ) :
    (ηt = bbmBbmPeriodicRhsEta D₁ D η v ∧ vt = bbmBbmPeriodicRhsV g D₁ D₂ D η v) ↔
      IsBbmBbmPeriodicConsForm g D₁ D η v ηt vt := by
  have h_eta : ηt = bbmBbmPeriodicRhsEta D₁ D η v ↔
      ηt + D₁ *ᵥ bbmBbmFlux1Discrete D₁ D η v ηt = 0 := by
    have h := elliptic_rhs_eq_iff_cons (A := bathymetrySqDiag D * D₁) (B := D₁)
      (by simpa only [Matrix.mul_assoc] using hUη) (hadamardMul D v + hadamardMul η v) ηt
    simpa only [bbmBbmPeriodicRhsEta_apply, bbmBbmFlux1Discrete_apply, Matrix.mul_assoc] using h
  have h_v : vt = bbmBbmPeriodicRhsV g D₁ D₂ D η v ↔
      vt + D₁ *ᵥ bbmBbmFlux2Discrete g D₁ D η v vt = 0 := by
    subst hD₂
    have h := elliptic_rhs_eq_iff_cons (A := D₁ * bathymetrySqDiag D) (B := D₁)
      (by simpa only [Matrix.mul_assoc] using hUv) (g • η + (1 / 2 : ℝ) • hadamardSq v) vt
    simpa only [bbmBbmPeriodicRhsV_apply, bbmBbmFlux2Discrete_apply, Matrix.mul_assoc] using h
  rw [isBbmBbmPeriodicConsForm_iff]; exact and_congr h_eta h_v

private theorem bbmBbm_flux_energy_identity {N : ℕ} (g : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ} (D η v ηt vt : Fin N → ℝ)
    (hskew : massInner M ηt (bbmBbmFlux2Discrete g D₁m D η v vt +
        (1 / 6 : ℝ) • ((D₁m * bathymetrySqDiag D) *ᵥ vt)) +
      massInner M vt (bbmBbmFlux1Discrete D₁p D η v ηt +
        (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁p) *ᵥ ηt)) = 0) :
    massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner M vt (hadamardMul (η + D) v) = 0 := by
  have hF₂ : (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) =
      bbmBbmFlux2Discrete g D₁m D η v vt + (1 / 6 : ℝ) • ((D₁m * bathymetrySqDiag D) *ᵥ vt) := by
    ext i; simp only [bbmBbmFlux2Discrete_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      hadamardSq_apply, smul_eq_mul]; ring
  have hF₁ : hadamardMul (η + D) v =
      bbmBbmFlux1Discrete D₁p D η v ηt + (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁p) *ᵥ ηt) := by
    ext i; simp only [bbmBbmFlux1Discrete_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      hadamardMul_apply, smul_eq_mul]; ring
  rw [hF₂, hF₁]; exact hskew

private theorem periodic_pair_flux_skew {N : ℕ} {m : Fin N → ℝ}
    {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hadj : ∀ u w : Fin N → ℝ,
      massInner (Matrix.diagonal m) (D₁p *ᵥ u) w = -massInner (Matrix.diagonal m) u (D₁m *ᵥ w))
    (D : Fin N → ℝ) (F₁ F₂ ηt vt : Fin N → ℝ)
    (hηt : ηt = -(D₁m *ᵥ F₁)) (hvt : vt = -(D₁p *ᵥ F₂)) :
    massInner (Matrix.diagonal m) ηt (F₂ + (1 / 6 : ℝ) • ((D₁m * bathymetrySqDiag D) *ᵥ vt)) +
      massInner (Matrix.diagonal m) vt
        (F₁ + (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁p) *ᵥ ηt)) = 0 := by
  set M := Matrix.diagonal m; set K := bathymetrySqDiag D
  have hMsym : M.IsSymm := Matrix.isSymm_diagonal m
  have hKM : K * M = M * K := diagonal_mul_comm (hadamardSq D) m
  have hKT : Kᵀ = K := Matrix.diagonal_transpose (hadamardSq D)
  have h1 : massInner M ηt F₂ + massInner M vt F₁ = 0 := by
    rw [hηt, hvt, massInner_def, massInner_def, neg_dotProduct, neg_dotProduct,
      ← massInner_def, ← massInner_def, massInner_symm hMsym (D₁m *ᵥ F₁) F₂, hadj F₂ F₁]; ring
  have h2 : massInner M ηt ((D₁m * K) *ᵥ vt) + massInner M vt ((K * D₁p) *ᵥ ηt) = 0 := by
    have hswap : massInner M vt ((K * D₁p) *ᵥ ηt) = massInner M (K *ᵥ vt) (D₁p *ᵥ ηt) := by
      calc massInner M vt ((K * D₁p) *ᵥ ηt)
          = vt ⬝ᵥ ((M * (K * D₁p)) *ᵥ ηt) := by rw [massInner_def, Matrix.mulVec_mulVec]
        _ = vt ⬝ᵥ ((K * (M * D₁p)) *ᵥ ηt) := by rw [← Matrix.mul_assoc, ← hKM, Matrix.mul_assoc]
        _ = vt ⬝ᵥ (K *ᵥ ((M * D₁p) *ᵥ ηt)) := by rw [Matrix.mulVec_mulVec]
        _ = (K *ᵥ vt) ⬝ᵥ ((M * D₁p) *ᵥ ηt) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKT]
        _ = massInner M (K *ᵥ vt) (D₁p *ᵥ ηt) := by rw [← Matrix.mulVec_mulVec, massInner_def]
    rw [hswap, ← Matrix.mulVec_mulVec, massInner_symm hMsym (K *ᵥ vt) (D₁p *ᵥ ηt),
      hadj ηt (K *ᵥ vt), Matrix.mulVec_mulVec]; ring
  rw [massInner_add_right, massInner_add_right, massInner_smul_right, massInner_smul_right]
  linarith

/-- **Theorem `\label{th:semi-props-BBMBBM}`** (`dispersive_SWE.tex`, lines 605–630). -/
theorem semi_props_bbm_bbm_periodic {N : ℕ} (g c : ℝ) {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁ D₂ : Matrix (Fin N) (Fin N) ℝ}
    (h₁ : IsPeriodicFirstDerivSBP D₁ (Matrix.diagonal m))
    (h₂ : IsPeriodicSecondDerivSBP D₂ (Matrix.diagonal m)) (D η v : Fin N → ℝ)
    (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂ * bathymetrySqDiag D))) :
    let M := Matrix.diagonal m; let ηt := bbmBbmPeriodicRhsEta D₁ D η v
    let vt := bbmBbmPeriodicRhsV g D₁ D₂ D η v
    (discreteTotalMass M ηt = 0 ∧ discreteTotalVelocity M vt = 0) ∧
    (D₂ = D₁ * D₁ →
      massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
        massInner M vt (hadamardMul (η + D) v) = 0) ∧
    (bbmBbmPeriodicRhsEta D₁ D (c • onesVec N) 0 = 0 ∧
      bbmBbmPeriodicRhsV g D₁ D₂ D (c • onesVec N) 0 = 0) := by
  intro M ηt vt
  have hUη := isUnit_elliptic_bbmBbm_eta hm h₁ D
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · have hstep : ηt = -(D₁ *ᵥ bbmBbmFlux1Discrete D₁ D η v ηt) :=
      eq_neg_of_add_eq_zero_left <| by
        have h := (elliptic_rhs_eq_iff_cons (A := bathymetrySqDiag D * D₁) (B := D₁)
          (by simpa only [Matrix.mul_assoc] using hUη) (hadamardMul D v + hadamardMul η v) ηt).mp
          (by dsimp only [ηt, bbmBbmPeriodicRhsEta]; simp only [Matrix.mul_assoc])
        simpa only [bbmBbmFlux1Discrete_apply, Matrix.mul_assoc] using h
    rw [discreteTotalMass_apply, massInner_apply, hstep, Matrix.mulVec_neg, dotProduct_neg,
      h₁.onesVec_dotProduct_mulVec, neg_zero]
  · have hstep : vt = (1 / 6 : ℝ) • (D₂ *ᵥ (bathymetrySqDiag D *ᵥ vt)) -
        D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v) := by
      simpa only [vt, bbmBbmPeriodicRhsV_apply, Matrix.mulVec_mulVec] using
        elliptic_rhs_mulVec hUv (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))
    rw [discreteTotalVelocity_apply, massInner_apply, hstep, Matrix.mulVec_sub,
      Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      h₂.onesVec_dotProduct_mulVec, h₁.onesVec_dotProduct_mulVec]; ring
  · intro hD₂
    have hcons := (bbmBbmPeriodic_consForm_iff g hD₂ hUη hUv η v ηt vt).mp ⟨rfl, rfl⟩
    exact bbmBbm_flux_energy_identity g M D η v ηt vt
      (periodic_pair_flux_skew h₁.massInner_skew D _ _ ηt vt
        (eq_neg_of_add_eq_zero_left hcons.1) (eq_neg_of_add_eq_zero_left hcons.2))
  · simp [bbmBbmPeriodicRhsEta_apply]
  · have hsq0 : hadamardSq (0 : Fin N → ℝ) = 0 := by ext i; simp
    have h0 : D₁ *ᵥ onesVec N = 0 := h₁.1
    simp only [bbmBbmPeriodicRhsV_apply, hsq0, smul_zero, add_zero, Matrix.mulVec_smul,
      h0, Matrix.mulVec_zero, neg_zero]

/-- Semidiscrete right-hand side for $\bm{\eta}_t$ in the periodic upwind BBM-BBM scheme. -/
@[expose] def bbmBbmUpwindRhsEta {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • (D₁m * bathymetrySqDiag D * D₁p))⁻¹ *ᵥ
    (D₁m *ᵥ (hadamardMul D v + hadamardMul η v)))
theorem bbmBbmUpwindRhsEta_def {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) :
    bbmBbmUpwindRhsEta D₁p D₁m D η v = -((1 - (1 / 6 : ℝ) • (D₁m * bathymetrySqDiag D * D₁p))⁻¹ *ᵥ
      (D₁m *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl
@[simp, grind =] theorem bbmBbmUpwindRhsEta_apply {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmUpwindRhsEta D₁p D₁m D η v =
      -((1 - (1 / 6 : ℝ) • (D₁m * bathymetrySqDiag D * D₁p))⁻¹ *ᵥ
        (D₁m *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl

/-- Semidiscrete right-hand side for $\bm{v}_t$ in the periodic upwind BBM-BBM scheme. -/
@[expose] def bbmBbmUpwindRhsV {N : ℕ} (g : ℝ) (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • (D₁p * D₁m * bathymetrySqDiag D))⁻¹ *ᵥ
    (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))
theorem bbmBbmUpwindRhsV_def {N : ℕ} (g : ℝ) (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmUpwindRhsV g D₁p D₁m D η v =
      -((1 - (1 / 6 : ℝ) • (D₁p * D₁m * bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))) := rfl
@[simp, grind =] theorem bbmBbmUpwindRhsV_apply {N : ℕ} (g : ℝ)
    (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) : bbmBbmUpwindRhsV g D₁p D₁m D η v =
      -((1 - (1 / 6 : ℝ) • (D₁p * D₁m * bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))) := rfl

private theorem semi_props_bbm_bbm_upwind_core {N : ℕ} (g c : ℝ) {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hcp : IsConsistentDerivMatrix D₁p)
    (hsbp : Matrix.diagonal m * D₁p + D₁mᵀ * Matrix.diagonal m = 0)
    (hadj : ∀ u w : Fin N → ℝ,
      massInner (Matrix.diagonal m) (D₁p *ᵥ u) w = -massInner (Matrix.diagonal m) u (D₁m *ᵥ w))
    (h1p : ∀ w : Fin N → ℝ, onesVec N ⬝ᵥ (Matrix.diagonal m *ᵥ (D₁p *ᵥ w)) = 0)
    (h1m : ∀ w : Fin N → ℝ, onesVec N ⬝ᵥ (Matrix.diagonal m *ᵥ (D₁m *ᵥ w)) = 0)
    (D η v : Fin N → ℝ) :
    let M := Matrix.diagonal m; let ηt := bbmBbmUpwindRhsEta D₁p D₁m D η v
    let vt := bbmBbmUpwindRhsV g D₁p D₁m D η v
    (discreteTotalMass M ηt = 0 ∧ discreteTotalVelocity M vt = 0) ∧
    (massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner M vt (hadamardMul (η + D) v) = 0) ∧
    (bbmBbmUpwindRhsEta D₁p D₁m D (c • onesVec N) 0 = 0 ∧
      bbmBbmUpwindRhsV g D₁p D₁m D (c • onesVec N) 0 = 0) := by
  intro M ηt vt
  have hUη := isUnit_one_sub_adjoint_pair_left hm (hadamardSq_nonneg D) hsbp
  have hUv := isUnit_one_sub_adjoint_pair_right hm (hadamardSq_nonneg D) hsbp
  rw [← bathymetrySqDiag_def] at hUη hUv
  have hηt_cons : ηt = -(D₁m *ᵥ bbmBbmFlux1Discrete D₁p D η v ηt) :=
    eq_neg_of_add_eq_zero_left <| by
      have h := (elliptic_rhs_eq_iff_cons (A := bathymetrySqDiag D * D₁p) (B := D₁m)
        (by simpa only [Matrix.mul_assoc] using hUη) (hadamardMul D v + hadamardMul η v) ηt).mp
        (by dsimp only [ηt, bbmBbmUpwindRhsEta]; simp only [Matrix.mul_assoc])
      simpa only [bbmBbmFlux1Discrete_apply, Matrix.mul_assoc] using h
  have hvt_cons : vt = -(D₁p *ᵥ bbmBbmFlux2Discrete g D₁m D η v vt) :=
    eq_neg_of_add_eq_zero_left <| by
      have h := (elliptic_rhs_eq_iff_cons (A := D₁m * bathymetrySqDiag D) (B := D₁p)
        (by simpa only [Matrix.mul_assoc] using hUv) (g • η + (1 / 2 : ℝ) • hadamardSq v) vt).mp
        (by dsimp only [vt, bbmBbmUpwindRhsV]; simp only [Matrix.mul_assoc])
      simpa only [bbmBbmFlux2Discrete_apply, Matrix.mul_assoc] using h
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [discreteTotalMass_apply, massInner_apply, hηt_cons, Matrix.mulVec_neg, dotProduct_neg,
      h1m _, neg_zero]
  · rw [discreteTotalVelocity_apply, massInner_apply, hvt_cons, Matrix.mulVec_neg, dotProduct_neg,
      h1p _, neg_zero]
  · exact bbmBbm_flux_energy_identity g M D η v ηt vt
      (periodic_pair_flux_skew hadj D _ _ ηt vt hηt_cons hvt_cons)
  · simp
  · have hsq0 : hadamardSq (0 : Fin N → ℝ) = 0 := by ext i; simp
    have h0 : D₁p *ᵥ onesVec N = 0 := hcp
    simp only [bbmBbmUpwindRhsV_apply, hsq0, smul_zero, add_zero, Matrix.mulVec_smul,
      h0, Matrix.mulVec_zero, neg_zero]

/-- **Upwind periodic BBM-BBM theorem** (`dispersive_SWE.tex`, lines 638–643). -/
theorem semi_props_bbm_bbm_upwind {N : ℕ} (g c : ℝ) {m : Fin N → ℝ} (hm : IsDiagPosWeights m)
    {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m)) (D η v : Fin N → ℝ) :
    let M := Matrix.diagonal m; let ηt := bbmBbmUpwindRhsEta D₁p D₁m D η v
    let vt := bbmBbmUpwindRhsV g D₁p D₁m D η v
    (discreteTotalMass M ηt = 0 ∧ discreteTotalVelocity M vt = 0) ∧
    (massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner M vt (hadamardMul (η + D) v) = 0) ∧
    (bbmBbmUpwindRhsEta D₁p D₁m D (c • onesVec N) 0 = 0 ∧
      bbmBbmUpwindRhsV g D₁p D₁m D (c • onesVec N) 0 = 0) :=
  semi_props_bbm_bbm_upwind_core g c hm hu.1 hu.2.2.2.1 hu.massInner_adjoint
    hu.onesVec_dotProduct_mulVec_left hu.onesVec_dotProduct_mulVec_right D η v

/-- Swapped upwind periodic BBM-BBM variant (`dispersive_SWE.tex`, line 645). -/
theorem semi_props_bbm_bbm_upwind_swapped {N : ℕ} (g c : ℝ) {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsPeriodicUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m)) (D η v : Fin N → ℝ) :
    let M := Matrix.diagonal m; let ηt := bbmBbmUpwindRhsEta D₁m D₁p D η v
    let vt := bbmBbmUpwindRhsV g D₁m D₁p D η v
    (discreteTotalMass M ηt = 0 ∧ discreteTotalVelocity M vt = 0) ∧
    (massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner M vt (hadamardMul (η + D) v) = 0) ∧
    (bbmBbmUpwindRhsEta D₁m D₁p D (c • onesVec N) 0 = 0 ∧
      bbmBbmUpwindRhsV g D₁m D₁p D (c • onesVec N) 0 = 0) := by
  have hsbp_swap : Matrix.diagonal m * D₁m + D₁pᵀ * Matrix.diagonal m = 0 := by
    have hT := congrArg Matrix.transpose hu.2.2.2.1
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (Matrix.isSymm_diagonal m).eq, Matrix.transpose_zero,
      add_comm] at hT; exact hT
  have hadj_swap : ∀ u w : Fin N → ℝ,
      massInner (Matrix.diagonal m) (D₁m *ᵥ u) w = -massInner (Matrix.diagonal m) u (D₁p *ᵥ w) := by
    intro u w; have hMsym := Matrix.isSymm_diagonal m
    rw [massInner_symm hMsym (D₁m *ᵥ u) w, massInner_symm hMsym u (D₁p *ᵥ w),
      hu.massInner_adjoint w u, neg_neg]
  exact semi_props_bbm_bbm_upwind_core g c hm hu.2.1 hsbp_swap hadj_swap
    hu.onesVec_dotProduct_mulVec_right hu.onesVec_dotProduct_mulVec_left D η v

end PeriodicSchemes

/-! ### Reflecting Boundary BBM-BBM Semidiscretizations
(`\label{th:semi-props-BBMBBM-reflecting}`, lines 651–735) -/

section ReflectingBoundary

/-- Induced upwind second-derivative Dirichlet operator $D_{2,D,\pm} = P_D D_{1,+} D_{1,-}$
(`dispersive_SWE.tex`, line 722). -/
@[expose] def upwindDirichletSecondDerivOp {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := interiorProjMat N * (D₁p * D₁m)
theorem upwindDirichletSecondDerivOp_def {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) :
    upwindDirichletSecondDerivOp D₁p D₁m = interiorProjMat N * (D₁p * D₁m) := rfl

/-- Predicate asserting that $D_{2,D,\pm}$ imposes homogeneous Dirichlet boundary conditions
$(I - P_D) D_{2,D,\pm} = 0$ and agrees with $D_{1,+} D_{1,-}$ on interior nodes
(`dispersive_SWE.tex`, line 722). -/
@[expose] def IsUpwindDirichletSecondDerivOp {N : ℕ}
    (D₁p D₁m D₂Dpm : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  interiorProjMat N * D₂Dpm = interiorProjMat N * (D₁p * D₁m) ∧
    (1 - interiorProjMat N) * D₂Dpm = 0
theorem isUpwindDirichletSecondDerivOp_def {N : ℕ} (D₁p D₁m D₂Dpm : Matrix (Fin N) (Fin N) ℝ) :
    IsUpwindDirichletSecondDerivOp D₁p D₁m D₂Dpm =
      (interiorProjMat N * D₂Dpm = interiorProjMat N * (D₁p * D₁m) ∧
        (1 - interiorProjMat N) * D₂Dpm = 0) := rfl
@[simp, grind =] theorem isUpwindDirichletSecondDerivOp_iff {N : ℕ}
    (D₁p D₁m D₂Dpm : Matrix (Fin N) (Fin N) ℝ) : IsUpwindDirichletSecondDerivOp D₁p D₁m D₂Dpm ↔
      interiorProjMat N * D₂Dpm = interiorProjMat N * (D₁p * D₁m) ∧
        (1 - interiorProjMat N) * D₂Dpm = 0 := Iff.rfl

/-- Weak-strong upwind Neumann second-derivative operator
$D_{2,N,\mp}^K = D_{1,-} P_D K D_{1,+}$ (`dispersive_SWE.tex`, line 722). -/
@[expose] def upwindNeumannSecondDerivOp {N : ℕ} (D₁p D₁m K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ := D₁m * interiorProjMat N * K * D₁p
theorem upwindNeumannSecondDerivOp_def {N : ℕ} (D₁p D₁m K : Matrix (Fin N) (Fin N) ℝ) :
    upwindNeumannSecondDerivOp D₁p D₁m K = D₁m * interiorProjMat N * K * D₁p := rfl

/-- Semidiscrete right-hand side for $\bm{\eta}_t$ in the reflecting central BBM-BBM scheme. -/
@[expose] def bbmBbmReflectingRhsEta {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • neumannSecondDerivOp D₁ (bathymetrySqDiag D))⁻¹ *ᵥ
    (D₁ *ᵥ (hadamardMul D v + hadamardMul η v)))
theorem bbmBbmReflectingRhsEta_def {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) :
    bbmBbmReflectingRhsEta D₁ D η v =
      -((1 - (1 / 6 : ℝ) • neumannSecondDerivOp D₁ (bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁ *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl
@[simp, grind =] theorem bbmBbmReflectingRhsEta_apply {N : ℕ} (D₁ : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmReflectingRhsEta D₁ D η v =
      -((1 - (1 / 6 : ℝ) • neumannSecondDerivOp D₁ (bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁ *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl

/-- Semidiscrete right-hand side for $\bm{v}_t$ in the reflecting central BBM-BBM scheme
(`\label{eq:semi-BBM-BBM-reflecting2}` with homogeneous Dirichlet boundary operator, line 665). -/
@[expose] def bbmBbmReflectingRhsV {N : ℕ} (g : ℝ) (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • (D₂D * bathymetrySqDiag D))⁻¹ *ᵥ
    (interiorProjMat N *ᵥ (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))))
theorem bbmBbmReflectingRhsV_def {N : ℕ} (g : ℝ) (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmReflectingRhsV g D₁ D₂D D η v =
      -((1 - (1 / 6 : ℝ) • (D₂D * bathymetrySqDiag D))⁻¹ *ᵥ
        (interiorProjMat N *ᵥ (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))) := rfl
@[simp, grind =] theorem bbmBbmReflectingRhsV_apply {N : ℕ} (g : ℝ)
    (D₁ D₂D : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) : bbmBbmReflectingRhsV g D₁ D₂D D η v =
      -((1 - (1 / 6 : ℝ) • (D₂D * bathymetrySqDiag D))⁻¹ *ᵥ
        (interiorProjMat N *ᵥ (D₁ *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))) := rfl

/-- Semidiscrete right-hand side for $\bm{\eta}_t$ in the reflecting upwind BBM-BBM scheme. -/
@[expose] def bbmBbmReflectingUpwindRhsEta {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D))⁻¹ *ᵥ
    (D₁m *ᵥ (hadamardMul D v + hadamardMul η v)))
theorem bbmBbmReflectingUpwindRhsEta_def {N : ℕ} (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : bbmBbmReflectingUpwindRhsEta D₁p D₁m D η v =
      -((1 - (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁m *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl
@[simp, grind =] theorem bbmBbmReflectingUpwindRhsEta_apply {N : ℕ}
    (D₁p D₁m : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) :
    bbmBbmReflectingUpwindRhsEta D₁p D₁m D η v =
      -((1 - (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D))⁻¹ *ᵥ
        (D₁m *ᵥ (hadamardMul D v + hadamardMul η v))) := rfl

/-- Semidiscrete right-hand side for $\bm{v}_t$ in the reflecting upwind BBM-BBM scheme. -/
@[expose] def bbmBbmReflectingUpwindRhsV {N : ℕ} (g : ℝ) (D₁p D₂Dpm : Matrix (Fin N) (Fin N) ℝ)
    (D η v : Fin N → ℝ) : Fin N → ℝ :=
  -((1 - (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D))⁻¹ *ᵥ
    (interiorProjMat N *ᵥ (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))))
theorem bbmBbmReflectingUpwindRhsV_def {N : ℕ} (g : ℝ)
    (D₁p D₂Dpm : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) :
    bbmBbmReflectingUpwindRhsV g D₁p D₂Dpm D η v =
      -((1 - (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D))⁻¹ *ᵥ
        (interiorProjMat N *ᵥ (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))) := rfl
@[simp, grind =] theorem bbmBbmReflectingUpwindRhsV_apply {N : ℕ} (g : ℝ)
    (D₁p D₂Dpm : Matrix (Fin N) (Fin N) ℝ) (D η v : Fin N → ℝ) :
    bbmBbmReflectingUpwindRhsV g D₁p D₂Dpm D η v =
      -((1 - (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D))⁻¹ *ᵥ
        (interiorProjMat N *ᵥ (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))) := rfl

private theorem interiorProjMat_mulVec_of_eq {N : ℕ} {v : Fin N → ℝ}
    (hv : interiorProjMat N *ᵥ v = v) (u : Fin N → ℝ) :
    interiorProjMat N *ᵥ hadamardMul u v = hadamardMul u v := by
  ext i; have hvi : (interiorProjMat N *ᵥ v) i = v i := congrFun hv i
  rw [interiorProjMat_def, Matrix.mulVec_diagonal] at hvi ⊢; simp only [hadamardMul_apply]
  calc (if i.1 = 0 ∨ i.1 = N - 1 then (0 : ℝ) else 1) * (u i * v i)
      = u i * ((if i.1 = 0 ∨ i.1 = N - 1 then (0 : ℝ) else 1) * v i) := by ring
    _ = u i * v i := by rw [hvi]

private theorem isUnit_reflecting_upwind_neumann_core {N : ℕ} (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : Matrix.diagonal m * D₁p + D₁mᵀ * Matrix.diagonal m = sbpBoundaryOp N) (D : Fin N → ℝ) :
    IsUnit (1 - (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D)) := by
  have hAB : Matrix.diagonal m * (interiorProjMat N * D₁p) +
      (D₁m * interiorProjMat N)ᵀ * Matrix.diagonal m = 0 := by
    have hcomm : Matrix.diagonal m * interiorProjMat N = interiorProjMat N * Matrix.diagonal m := by
      rw [interiorProjMat_def]; exact diagonal_mul_comm m _
    rw [Matrix.transpose_mul, (interiorProjMat_isSymm N).eq, ← Matrix.mul_assoc, hcomm,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hsbp,
      interiorProjMat_mul_sbpBoundaryOp_eq_zero hN]
  have hU := isUnit_one_sub_adjoint_pair_left hm (hadamardSq_nonneg D) hAB
  rw [← bathymetrySqDiag_def] at hU
  have heq : (D₁m * interiorProjMat N) * bathymetrySqDiag D * (interiorProjMat N * D₁p) =
      upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D) := by
    have hcomm_K : bathymetrySqDiag D * interiorProjMat N =
        interiorProjMat N * bathymetrySqDiag D := by
      rw [bathymetrySqDiag_def, interiorProjMat_def]; exact diagonal_mul_comm _ _
    calc (D₁m * interiorProjMat N) * bathymetrySqDiag D * (interiorProjMat N * D₁p)
        = D₁m * (interiorProjMat N * (bathymetrySqDiag D * interiorProjMat N)) * D₁p := by
            simp only [Matrix.mul_assoc]
      _ = D₁m * (interiorProjMat N * (interiorProjMat N * bathymetrySqDiag D)) * D₁p := by
            rw [hcomm_K]
      _ = upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D) := by
            simp only [← Matrix.mul_assoc, interiorProjMat_mul_self,
              upwindNeumannSecondDerivOp_def]
  rwa [heq] at hU

private theorem isUnit_reflecting_upwind_dirichlet_core {N : ℕ}
    {D₁p D₁m D₂Dpm : Matrix (Fin N) (Fin N) ℝ}
    (hDir : IsUpwindDirichletSecondDerivOp D₁p D₁m D₂Dpm) (D : Fin N → ℝ)
    (hUη : IsUnit (1 - (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D))) :
    IsUnit (1 - (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D)) := by
  have hD₂D : D₂Dpm = interiorProjMat N * (D₁p * D₁m) := by
    have h0 := hDir.2; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; rw [h0, hDir.1]
  have hcomm_K : bathymetrySqDiag D * interiorProjMat N =
      interiorProjMat N * bathymetrySqDiag D := by
    rw [bathymetrySqDiag_def, interiorProjMat_def]; exact diagonal_mul_comm _ _
  have h1 : IsUnit (1 - (D₁m * bathymetrySqDiag D) *
      ((1 / 6 : ℝ) • (interiorProjMat N * D₁p))) := by
    have heq : (D₁m * bathymetrySqDiag D) * ((1 / 6 : ℝ) • (interiorProjMat N * D₁p)) =
        (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D) := by
      rw [Matrix.mul_smul]; congr 1
      calc D₁m * bathymetrySqDiag D * (interiorProjMat N * D₁p)
          = D₁m * (bathymetrySqDiag D * interiorProjMat N) * D₁p := by simp only [Matrix.mul_assoc]
        _ = upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D) := by
              rw [hcomm_K, upwindNeumannSecondDerivOp_def]; simp only [Matrix.mul_assoc]
    rwa [heq]
  have h2 := isUnit_one_sub_mul_comm ((1 / 6 : ℝ) • (interiorProjMat N * D₁p))
    (D₁m * bathymetrySqDiag D) h1
  have heq2 : ((1 / 6 : ℝ) • (interiorProjMat N * D₁p)) * (D₁m * bathymetrySqDiag D) =
      (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D) := by
    rw [Matrix.smul_mul, hD₂D]; simp only [Matrix.mul_assoc]
  rwa [heq2] at h2

/-- First-order equivalence (`dispersive_SWE.tex`, lines 729–734) for the reflecting upwind
BBM-BBM semidiscretization `\eqref{eq:semi-BBM-BBM-reflecting-upwind1}`--
`\eqref{eq:semi-BBM-BBM-reflecting-upwind2}`. -/
theorem bbmBbmReflectingUpwind_firstOrder_iff {N : ℕ} (g : ℝ)
    {D₁p D₁m D₂Dpm : Matrix (Fin N) (Fin N) ℝ}
    (hDir : IsUpwindDirichletSecondDerivOp D₁p D₁m D₂Dpm)
    {D η v : Fin N → ℝ} (hv_bnd : interiorProjMat N *ᵥ v = v)
    (hUη : IsUnit (1 - (1 / 6 : ℝ) • upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D)))
    (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D))) (ηt vt : Fin N → ℝ) :
    (ηt = bbmBbmReflectingUpwindRhsEta D₁p D₁m D η v ∧
      vt = bbmBbmReflectingUpwindRhsV g D₁p D₂Dpm D η v) ↔
      (ηt + (D₁m * interiorProjMat N) *ᵥ bbmBbmFlux1Discrete D₁p D η v ηt = 0 ∧
        vt + (interiorProjMat N * D₁p) *ᵥ bbmBbmFlux2Discrete g D₁m D η v vt = 0 ∧
        (1 - interiorProjMat N) *ᵥ vt = 0) := by
  have hPD_flux : interiorProjMat N *ᵥ (hadamardMul D v + hadamardMul η v) =
      hadamardMul D v + hadamardMul η v := by
    rw [Matrix.mulVec_add, interiorProjMat_mulVec_of_eq hv_bnd D,
      interiorProjMat_mulVec_of_eq hv_bnd η]
  have h_eta : ηt = bbmBbmReflectingUpwindRhsEta D₁p D₁m D η v ↔
      ηt + (D₁m * interiorProjMat N) *ᵥ bbmBbmFlux1Discrete D₁p D η v ηt = 0 := by
    rw [bbmBbmReflectingUpwindRhsEta_apply, ← Matrix.mulVec_neg,
      ← matrix_mulVec_eq_iff_eq_nonsing_inv_mulVec hUη, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    have hrhs : (D₁m * interiorProjMat N) *ᵥ bbmBbmFlux1Discrete D₁p D η v ηt =
        D₁m *ᵥ (hadamardMul D v + hadamardMul η v) -
          (1 / 6 : ℝ) • (upwindNeumannSecondDerivOp D₁p D₁m (bathymetrySqDiag D) *ᵥ ηt) := by
      rw [bbmBbmFlux1Discrete_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec (hadamardMul D v + hadamardMul η v), hPD_flux,
        Matrix.mulVec_mulVec ηt, upwindNeumannSecondDerivOp_def]; simp only [Matrix.mul_assoc]
    rw [hrhs]; exact vec_sub_eq_neg_iff_add_sub_eq_zero _ _ _
  set w := -(interiorProjMat N *ᵥ (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)))
  have hw_bnd : (1 - interiorProjMat N) *ᵥ w = 0 := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      interiorProjMat_mul_self, sub_self, Matrix.zero_mulVec, neg_zero]
  have h_v : vt = bbmBbmReflectingUpwindRhsV g D₁p D₂Dpm D η v ↔
      vt + (interiorProjMat N * D₁p) *ᵥ bbmBbmFlux2Discrete g D₁m D η v vt = 0 ∧
        (1 - interiorProjMat N) *ᵥ vt = 0 := by
    rw [bbmBbmReflectingUpwindRhsV_apply, ← Matrix.mulVec_neg,
      ← matrix_mulVec_eq_iff_eq_nonsing_inv_mulVec hUv,
      dirichlet_operator_apply_iff hDir.2 (1 / 6 : ℝ) hw_bnd]
    refine and_congr_left fun h0 ↦ ?_
    have hPD_vt : interiorProjMat N *ᵥ vt = vt := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0; exact h0.symm
    have hlhs : interiorProjMat N *ᵥ ((1 - (1 / 6 : ℝ) • (D₂Dpm * bathymetrySqDiag D)) *ᵥ vt) =
        vt - (1 / 6 : ℝ) • ((interiorProjMat N * (D₁p * D₁m) * bathymetrySqDiag D) *ᵥ vt) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
        hPD_vt, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDir.1]
    have hrhs_w : interiorProjMat N *ᵥ w =
        -(interiorProjMat N *ᵥ (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v))) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, interiorProjMat_mul_self]
    have hrhs_F : (interiorProjMat N * D₁p) *ᵥ bbmBbmFlux2Discrete g D₁m D η v vt =
        interiorProjMat N *ᵥ (D₁p *ᵥ (g • η + (1 / 2 : ℝ) • hadamardSq v)) -
          (1 / 6 : ℝ) • ((interiorProjMat N * (D₁p * D₁m) * bathymetrySqDiag D) *ᵥ vt) := by
      rw [bbmBbmFlux2Discrete_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec (g • η + (1 / 2 : ℝ) • hadamardSq v), Matrix.mulVec_mulVec vt]
      simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs_w, hrhs_F]; exact vec_sub_eq_neg_iff_add_sub_eq_zero _ _ _
  exact and_congr h_eta h_v

/-- First-order equivalence (`\eqref{eq:semi-BBM-BBM-reflecting-first-order1}`--
`\eqref{eq:semi-BBM-BBM-reflecting-first-order2}`, lines 682–694) for the reflecting central
BBM-BBM semidiscretization. -/
theorem bbmBbmReflecting_firstOrder_iff {N : ℕ} (g : ℝ)
    {D₁ D₂D : Matrix (Fin N) (Fin N) ℝ} (hDir : IsDirichletSecondDerivOp D₁ D₂D)
    {D η v : Fin N → ℝ} (hv_bnd : interiorProjMat N *ᵥ v = v)
    (hUη : IsUnit (1 - (1 / 6 : ℝ) • neumannSecondDerivOp D₁ (bathymetrySqDiag D)))
    (hUv : IsUnit (1 - (1 / 6 : ℝ) • (D₂D * bathymetrySqDiag D))) (ηt vt : Fin N → ℝ) :
    (ηt = bbmBbmReflectingRhsEta D₁ D η v ∧ vt = bbmBbmReflectingRhsV g D₁ D₂D D η v) ↔
      (ηt + (D₁ * interiorProjMat N) *ᵥ bbmBbmFlux1Discrete D₁ D η v ηt = 0 ∧
        vt + (interiorProjMat N * D₁) *ᵥ bbmBbmFlux2Discrete g D₁ D η v vt = 0 ∧
        (1 - interiorProjMat N) *ᵥ vt = 0) :=
  bbmBbmReflectingUpwind_firstOrder_iff g hDir hv_bnd hUη hUv ηt vt

private theorem reflecting_pair_flux_skew {N : ℕ} (hN : 2 ≤ N) {m : Fin N → ℝ}
    {D₁p D₁m : Matrix (Fin N) (Fin N) ℝ}
    (hsbp : Matrix.diagonal m * D₁p + D₁mᵀ * Matrix.diagonal m = sbpBoundaryOp N)
    (D : Fin N → ℝ) (F₁ F₂ ηt vt : Fin N → ℝ)
    (hηt : ηt = -((D₁m * interiorProjMat N) *ᵥ F₁))
    (hvt : vt = -((interiorProjMat N * D₁p) *ᵥ F₂)) :
    massInner (Matrix.diagonal m) ηt (F₂ + (1 / 6 : ℝ) • ((D₁m * bathymetrySqDiag D) *ᵥ vt)) +
      massInner (Matrix.diagonal m) vt
        (F₁ + (1 / 6 : ℝ) • ((bathymetrySqDiag D * D₁p) *ᵥ ηt)) = 0 := by
  set M := Matrix.diagonal m; set P := interiorProjMat N; set K := bathymetrySqDiag D
  have hMsym : M.IsSymm := Matrix.isSymm_diagonal m
  have hPsym : P.IsSymm := interiorProjMat_isSymm N
  have hPM : P * M = M * P := by
    change interiorProjMat N * Matrix.diagonal m = Matrix.diagonal m * interiorProjMat N
    rw [interiorProjMat_def]; exact diagonal_mul_comm _ m
  have hKM : K * M = M * K := diagonal_mul_comm (hadamardSq D) m
  have hKT : Kᵀ = K := Matrix.diagonal_transpose (hadamardSq D)
  have hPDmTM : P * (D₁mᵀ * M) = -(M * (P * D₁p)) := by
    have hDT : D₁mᵀ * M = sbpBoundaryOp N - M * D₁p := eq_sub_of_add_eq' hsbp
    have hPbnd : P * sbpBoundaryOp N = 0 := interiorProjMat_mul_sbpBoundaryOp_eq_zero hN
    rw [hDT, Matrix.mul_sub, hPbnd, zero_sub, ← Matrix.mul_assoc, hPM, Matrix.mul_assoc]
  have hskew_P : ∀ u w : Fin N → ℝ,
      massInner M ((D₁m * P) *ᵥ u) w = -massInner M (P *ᵥ u) (D₁p *ᵥ w) := by
    intro u w
    calc massInner M ((D₁m * P) *ᵥ u) w
        = (P *ᵥ u) ⬝ᵥ ((D₁mᵀ * M) *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec u D₁m P, massInner_mulVec_left]
      _ = u ⬝ᵥ ((P * (D₁mᵀ * M)) *ᵥ w) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.mulVec_mulVec u (D₁mᵀ * M)ᵀ P, ← Matrix.vecMul_transpose,
              Matrix.transpose_mul, Matrix.transpose_transpose, hPsym.eq,
              ← Matrix.dotProduct_mulVec]
      _ = -(u ⬝ᵥ ((M * (P * D₁p)) *ᵥ w)) := by rw [hPDmTM, Matrix.neg_mulVec, dotProduct_neg]
      _ = -massInner M (P *ᵥ u) (D₁p *ᵥ w) := by
            rw [← Matrix.mulVec_mulVec w M (P * D₁p), ← Matrix.mulVec_mulVec w P D₁p,
              ← massInner_def, massInner_symm hMsym u (P *ᵥ (D₁p *ᵥ w)),
              massInner_mulVec_left, hPsym.eq, hPM, ← massInner_def, massInner_symm hMsym,
              massInner_def, massInner_def, ← Matrix.mulVec_mulVec u M P]
  have hsym_P : ∀ u w : Fin N → ℝ,
      massInner M ((P * D₁p) *ᵥ u) w = massInner M (P *ᵥ w) (D₁p *ᵥ u) := by
    intro u w
    rw [← Matrix.mulVec_mulVec u, massInner_mulVec_left, hPsym.eq, hPM,
      ← Matrix.mulVec_mulVec w, ← massInner_def, massInner_symm hMsym]
  have h1 : massInner M ηt F₂ + massInner M vt F₁ = 0 := by
    rw [hηt, hvt, massInner_def, massInner_def, neg_dotProduct, neg_dotProduct,
      ← massInner_def, ← massInner_def, hskew_P F₁ F₂, hsym_P F₂ F₁]; ring
  have h2 : massInner M ηt ((D₁m * K) *ᵥ vt) + massInner M vt ((K * D₁p) *ᵥ ηt) = 0 := by
    have hPD_vt : P *ᵥ vt = vt := by
      rw [hvt, Matrix.mulVec_neg, Matrix.mulVec_mulVec F₂, ← Matrix.mul_assoc,
        interiorProjMat_mul_self]
    have hKvt_P : P *ᵥ (K *ᵥ vt) = K *ᵥ vt := by
      have hPK : P * K = K * P := by
        change interiorProjMat N * bathymetrySqDiag D = bathymetrySqDiag D * interiorProjMat N
        rw [interiorProjMat_def, bathymetrySqDiag_def]; exact diagonal_mul_comm _ _
      rw [Matrix.mulVec_mulVec vt, hPK, ← Matrix.mulVec_mulVec vt, hPD_vt]
    have hswap : massInner M vt ((K * D₁p) *ᵥ ηt) = massInner M (K *ᵥ vt) (D₁p *ᵥ ηt) := by
      calc massInner M vt ((K * D₁p) *ᵥ ηt)
          = vt ⬝ᵥ ((M * (K * D₁p)) *ᵥ ηt) := by rw [massInner_def, Matrix.mulVec_mulVec]
        _ = vt ⬝ᵥ ((K * (M * D₁p)) *ᵥ ηt) := by rw [← Matrix.mul_assoc, ← hKM, Matrix.mul_assoc]
        _ = vt ⬝ᵥ (K *ᵥ ((M * D₁p) *ᵥ ηt)) := by rw [Matrix.mulVec_mulVec]
        _ = (K *ᵥ vt) ⬝ᵥ ((M * D₁p) *ᵥ ηt) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKT]
        _ = massInner M (K *ᵥ vt) (D₁p *ᵥ ηt) := by rw [← Matrix.mulVec_mulVec, massInner_def]
    have hleft : massInner M ηt ((D₁m * K) *ᵥ vt) = -massInner M (K *ᵥ vt) (D₁p *ᵥ ηt) := by
      rw [massInner_symm hMsym ηt ((D₁m * K) *ᵥ vt), ← Matrix.mulVec_mulVec vt,
        massInner_mulVec_left]
      have hDT : D₁mᵀ * M = sbpBoundaryOp N - M * D₁p := eq_sub_of_add_eq' hsbp
      rw [hDT, Matrix.sub_mulVec, dotProduct_sub]
      have hbnd0 : (K *ᵥ vt) ⬝ᵥ (sbpBoundaryOp N *ᵥ ηt) = 0 := by
        rw [← hKvt_P, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hPsym.eq,
          Matrix.vecMul_vecMul]
        have hPbnd : P * sbpBoundaryOp N = 0 := interiorProjMat_mul_sbpBoundaryOp_eq_zero hN
        rw [hPbnd, Matrix.vecMul_zero, zero_dotProduct]
      rw [hbnd0, zero_sub, ← Matrix.mulVec_mulVec ηt, ← massInner_def, massInner_symm hMsym]
    rw [hleft, hswap]; ring
  rw [massInner_add_right, massInner_add_right, massInner_smul_right, massInner_smul_right]
  linarith

/-- **Reflecting upwind BBM-BBM theorem** (`dispersive_SWE.tex`, lines 722–735). -/
theorem semi_props_bbm_bbm_reflecting_upwind {N : ℕ} (hN : 2 ≤ N) (g c : ℝ) {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁p D₁m D₂Dpm : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsUpwindFirstDerivSBP D₁p D₁m (Matrix.diagonal m))
    (hDir : IsUpwindDirichletSecondDerivOp D₁p D₁m D₂Dpm)
    {D η v : Fin N → ℝ} (hv_bnd : interiorProjMat N *ᵥ v = v) :
    let M := Matrix.diagonal m; let ηt := bbmBbmReflectingUpwindRhsEta D₁p D₁m D η v
    let vt := bbmBbmReflectingUpwindRhsV g D₁p D₂Dpm D η v
    (1 - interiorProjMat N) *ᵥ vt = 0 ∧ discreteTotalMass M ηt = 0 ∧
    (massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner M vt (hadamardMul (η + D) v) = 0) ∧
    (bbmBbmReflectingUpwindRhsEta D₁p D₁m D (c • onesVec N) 0 = 0 ∧
      bbmBbmReflectingUpwindRhsV g D₁p D₂Dpm D (c • onesVec N) 0 = 0) := by
  intro M ηt vt
  have hUη := isUnit_reflecting_upwind_neumann_core hN hm hu.2.2.2.1 D
  have hUv := isUnit_reflecting_upwind_dirichlet_core hDir D hUη
  have hfo := (bbmBbmReflectingUpwind_firstOrder_iff g hDir hv_bnd hUη hUv ηt vt).mp ⟨rfl, rfl⟩
  have hηt_eq : ηt = -((D₁m * interiorProjMat N) *ᵥ bbmBbmFlux1Discrete D₁p D η v ηt) :=
    eq_neg_of_add_eq_zero_left hfo.1
  have hvt_eq : vt = -((interiorProjMat N * D₁p) *ᵥ bbmBbmFlux2Discrete g D₁m D η v vt) :=
    eq_neg_of_add_eq_zero_left hfo.2.1
  refine ⟨hfo.2.2, ?_, ?_, ⟨?_, ?_⟩⟩
  · have hDT : D₁mᵀ * M = sbpBoundaryOp N - M * D₁p := eq_sub_of_add_eq' hu.2.2.2.1
    have h0 : D₁p *ᵥ onesVec N = 0 := hu.1
    have hB1 : (D₁mᵀ * M) *ᵥ onesVec N = sbpBoundaryOp N *ᵥ onesVec N := by
      rw [hDT, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec (onesVec N) M D₁p, h0,
        Matrix.mulVec_zero, sub_zero]
    calc discreteTotalMass M ηt
        = -(onesVec N ⬝ᵥ (M *ᵥ ((D₁m * interiorProjMat N) *ᵥ
            bbmBbmFlux1Discrete D₁p D η v ηt))) := by
            rw [discreteTotalMass_apply, massInner_apply]; nth_rw 1 [hηt_eq]
            rw [Matrix.mulVec_neg, dotProduct_neg]
      _ = -(((D₁mᵀ * M) *ᵥ onesVec N) ⬝ᵥ
            (interiorProjMat N *ᵥ bbmBbmFlux1Discrete D₁p D η v ηt)) := by
            rw [← Matrix.mulVec_mulVec _ D₁m (interiorProjMat N),
              Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
              ← Matrix.mulVec_transpose D₁m, ← Matrix.mulVec_transpose M,
              (Matrix.isSymm_diagonal m).eq, Matrix.mulVec_mulVec]
      _ = -(((interiorProjMat N * sbpBoundaryOp N) *ᵥ onesVec N) ⬝ᵥ
            bbmBbmFlux1Discrete D₁p D η v ηt) := by
            rw [hB1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose (interiorProjMat N),
              (interiorProjMat_isSymm N).eq, Matrix.mulVec_mulVec]
      _ = 0 := by
            rw [interiorProjMat_mul_sbpBoundaryOp_eq_zero hN, Matrix.zero_mulVec,
              zero_dotProduct, neg_zero]
  · exact bbmBbm_flux_energy_identity g M D η v ηt vt
      (reflecting_pair_flux_skew hN hu.2.2.2.1 D _ _ ηt vt hηt_eq hvt_eq)
  · simp [bbmBbmReflectingUpwindRhsEta_apply]
  · have hsq0 : hadamardSq (0 : Fin N → ℝ) = 0 := by ext i; simp
    have h0 : D₁p *ᵥ onesVec N = 0 := hu.1
    simp only [bbmBbmReflectingUpwindRhsV_apply, hsq0, smul_zero, add_zero, Matrix.mulVec_smul,
      h0, Matrix.mulVec_zero, neg_zero]

/-- **Theorem `\label{th:semi-props-BBMBBM-reflecting}`** (`dispersive_SWE.tex`, lines 695–721):
for a diagonal-norm first-derivative SBP operator $(D_1, M)$ with $M = \mathrm{diag}(m)$,
homogeneous Dirichlet operator $D_{2,D}$ satisfying `IsDirichletSecondDerivOp D₁ D₂D`, and
initial velocity satisfying $P_D \bm{v} = \bm{v}$ ($v_1 = v_N = 0$), the reflecting central
BBM-BBM semidiscretization preserves homogeneous Dirichlet boundary conditions on $\bm{v}_t$,
conserves total mass $\mathcal{M}$ and total energy $\mathcal{E}$, and is well-balanced. -/
theorem semi_props_bbm_bbm_reflecting {N : ℕ} (hN : 2 ≤ N) (g c : ℝ) {m : Fin N → ℝ}
    (hm : IsDiagPosWeights m) {D₁ D₂D : Matrix (Fin N) (Fin N) ℝ}
    (hSBP : IsFirstDerivSBP D₁ (Matrix.diagonal m))
    (hDir : IsDirichletSecondDerivOp D₁ D₂D)
    {D η v : Fin N → ℝ} (hv_bnd : interiorProjMat N *ᵥ v = v) :
    let M := Matrix.diagonal m; let ηt := bbmBbmReflectingRhsEta D₁ D η v
    let vt := bbmBbmReflectingRhsV g D₁ D₂D D η v
    (1 - interiorProjMat N) *ᵥ vt = 0 ∧ discreteTotalMass M ηt = 0 ∧
    (massInner M ηt (fun i ↦ g * η i + (1 / 2 : ℝ) * (v i) ^ 2) +
      massInner M vt (hadamardMul (η + D) v) = 0) ∧
    (bbmBbmReflectingRhsEta D₁ D (c • onesVec N) 0 = 0 ∧
      bbmBbmReflectingRhsV g D₁ D₂D D (c • onesVec N) 0 = 0) :=
  semi_props_bbm_bbm_reflecting_upwind hN g c hm
    ⟨hSBP.1, hSBP.1, hSBP.2.1, hSBP.2.2, fun u ↦ by simp [massInner_apply]⟩ hDir hv_bnd

end ReflectingBoundary

end

end Papers.arxiv_2402_16669
