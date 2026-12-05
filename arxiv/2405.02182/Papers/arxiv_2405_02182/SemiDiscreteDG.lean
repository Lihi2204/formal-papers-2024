module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenPolynomials
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_02182.ModelDefs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Section 2 Semi-Discrete 1D Rusanov DG Operator and Linear Stability Analysis

Formalizes the semi-discrete 1D discontinuous Galerkin (DG) spatial operator with Rusanov
numerical flux for the linearized two-fluid plasma equations (Section 2 of Ho & Shumlak,
`arXiv:2405.02182`, lines 153–218 and 249–258), together with the line 190 index erratum,
constant-mode consistency at `kh = 0`, and degree-0 eigencurve stability.
-/

namespace Papers.arxiv_2405_02182

open Matrix Polynomial
open NumericalAnalysis.DiscontinuousGalerkin

public section

noncomputable section

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous fun ξ : ℝ ↦ p.eval ξ :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (p.hasDerivAt ξ).continuousAt

private lemma intervalIntegral_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | @insert k s hk ih =>
    have hs : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b :=
      (IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).congr
        fun x _ ↦ by simp
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (ξ : ℝ) :
    (∑ i ∈ s, f i).eval ξ = ∑ i ∈ s, (f i).eval ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simp [Finset.sum_insert hk, Polynomial.eval_add, ih]

private lemma sum_mul_doubleSum {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [CommSemiring δ] (w : α → δ) (f : α → β → γ → δ) :
    (∑ g : α, w g * ∑ c : β, ∑ d : γ, f g c d) = ∑ c : β, ∑ d : γ, ∑ g : α, w g * f g c d := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]

/-! ### 1. Reference DG Operators on `[-1, 1]` -/

section ReferenceDG

/-- Reference-element mass matrix `M_{a,b} = (h / 2) * ∫_{-1}^1 φ_a(ξ) φ_b(ξ) dξ` (eq. 200). -/
def dgMassMatrix {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ (h / 2) * ∫ ξ in (-1 : ℝ)..1, (φ a).eval ξ * (φ b).eval ξ

/-- Definitional unfolding of `dgMassMatrix`. -/
theorem dgMassMatrix_def {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) : dgMassMatrix h φ =
    Matrix.of fun a b ↦ (h / 2) * ∫ ξ in (-1 : ℝ)..1, (φ a).eval ξ * (φ b).eval ξ := by rfl

/-- Entry evaluation of `dgMassMatrix`. -/
@[simp]
theorem dgMassMatrix_apply {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) (a b : Fin M) :
    dgMassMatrix h φ a b = (h / 2) * ∫ ξ in (-1 : ℝ)..1, (φ a).eval ξ * (φ b).eval ξ := by rfl

/-- `dgMassMatrix h φ` is symmetric for any `h` and `φ`. -/
theorem isSymm_dgMassMatrix {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) : (dgMassMatrix h φ).IsSymm := by
  ext a b; simp only [transpose_apply, dgMassMatrix_apply]; congr 1
  exact intervalIntegral.integral_congr fun ξ _ ↦ mul_comm _ _

private lemma isHermitian_dgMassMatrix {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) :
    (dgMassMatrix h φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_dgMassMatrix h φ

private lemma dotProduct_dgMassMatrix_mulVec {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) (x : Fin M → ℝ) :
    x ⬝ᵥ (dgMassMatrix h φ *ᵥ x) =
      (h / 2) * ∫ ξ in (-1 : ℝ)..1, (∑ a : Fin M, x a • φ a).eval ξ ^ 2 := by
  have hint_ab : ∀ a b : Fin M, IntervalIntegrable
      (fun ξ : ℝ ↦ (x a * (φ a).eval ξ) * (x b * (φ b).eval ξ)) MeasureTheory.volume (-1) 1 :=
    fun a b ↦ ((continuous_const.mul (continuous_poly_eval (φ a))).mul
      (continuous_const.mul (continuous_poly_eval (φ b)))).intervalIntegrable _ _
  have hint_a : ∀ a : Fin M, IntervalIntegrable
      (fun ξ : ℝ ↦ ∑ b : Fin M, (x a * (φ a).eval ξ) * (x b * (φ b).eval ξ))
      MeasureTheory.volume (-1) 1 := fun a ↦
    (IntervalIntegrable.sum Finset.univ fun b _ ↦ hint_ab a b).congr fun ξ _ ↦ by simp
  have hsum_ab : (∑ a : Fin M, ∑ b : Fin M,
        x a * (∫ ξ in (-1 : ℝ)..1, (φ a).eval ξ * (φ b).eval ξ) * x b) =
      ∫ ξ in (-1 : ℝ)..1, (∑ a : Fin M, x a • φ a).eval ξ ^ 2 := by
    calc (∑ a : Fin M, ∑ b : Fin M,
            x a * (∫ ξ in (-1 : ℝ)..1, (φ a).eval ξ * (φ b).eval ξ) * x b)
        = ∑ a : Fin M, ∑ b : Fin M,
            ∫ ξ in (-1 : ℝ)..1, (x a * (φ a).eval ξ) * (x b * (φ b).eval ξ) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [show (fun ξ : ℝ ↦ (x a * (φ a).eval ξ) * (x b * (φ b).eval ξ)) =
            fun ξ : ℝ ↦ (x a * x b) * ((φ a).eval ξ * (φ b).eval ξ) from funext fun ξ ↦ by ring,
            intervalIntegral.integral_const_mul]; ring
      _ = ∑ a : Fin M,
            ∫ ξ in (-1 : ℝ)..1, ∑ b : Fin M, (x a * (φ a).eval ξ) * (x b * (φ b).eval ξ) :=
          Finset.sum_congr rfl fun a _ ↦ (intervalIntegral_finset_sum fun b _ ↦ hint_ab a b).symm
      _ = ∫ ξ in (-1 : ℝ)..1,
            ∑ a : Fin M, ∑ b : Fin M, (x a * (φ a).eval ξ) * (x b * (φ b).eval ξ) :=
          (intervalIntegral_finset_sum fun a _ ↦ hint_a a).symm
      _ = ∫ ξ in (-1 : ℝ)..1, (∑ a : Fin M, x a • φ a).eval ξ ^ 2 := by
          refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
          rw [eval_finset_sum_real, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by simp [smul_eq_mul]
  calc x ⬝ᵥ (dgMassMatrix h φ *ᵥ x)
      = (h / 2) * ∑ a : Fin M, ∑ b : Fin M,
          x a * (∫ ξ in (-1 : ℝ)..1, (φ a).eval ξ * (φ b).eval ξ) * x b := by
        simp only [dotProduct, mulVec, dgMassMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
    _ = (h / 2) * ∫ ξ in (-1 : ℝ)..1, (∑ a : Fin M, x a • φ a).eval ξ ^ 2 := by rw [hsum_ab]

/-- `dgMassMatrix h φ` is positive semidefinite whenever `0 ≤ h`. -/
theorem posSemidef_dgMassMatrix {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (φ : Fin M → ℝ[X]) :
    (dgMassMatrix h φ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨isHermitian_dgMassMatrix h φ, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_dgMassMatrix_mulVec]
  exact mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg (by norm_num) fun ξ _ ↦ sq_nonneg _)

/-- `dgMassMatrix h φ` is positive definite when `0 < h` and `φ` is `ℝ`-linearly independent. -/
theorem posDef_dgMassMatrix {M : ℕ} {h : ℝ} (hh : 0 < h) {φ : Fin M → ℝ[X]}
    (hφ : LinearIndependent ℝ φ) : (dgMassMatrix h φ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]; refine ⟨isHermitian_dgMassMatrix h φ, fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_dgMassMatrix_mulVec]
  have hnn : 0 ≤ ∫ ξ in (-1 : ℝ)..1, (∑ a : Fin M, x a • φ a).eval ξ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun ξ _ ↦ sq_nonneg _
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact mul_pos (by linarith) hlt
  · exfalso; exact hx (funext (Fintype.linearIndependent_iff.mp hφ x
      (eq_zero_of_integral_sq_eq_zero (by norm_num : (-1 : ℝ) < 1) heq.symm)))

/-- `dgMassMatrix h φ` is invertible when `0 < h` and `φ` is `ℝ`-linearly independent. -/
theorem isUnit_dgMassMatrix {M : ℕ} {h : ℝ} (hh : 0 < h) {φ : Fin M → ℝ[X]}
    (hφ : LinearIndependent ℝ φ) : IsUnit (dgMassMatrix h φ) :=
  (posDef_dgMassMatrix hh hφ).isUnit

/-- Reference stiffness matrix `S_{a,b} = ∫_{-1}^1 φ_b(ξ) ∂_ξ φ_a(ξ) dξ` (eq. 201). -/
def dgStiffnessMatrix {M : ℕ} (φ : Fin M → ℝ[X]) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ∫ ξ in (-1 : ℝ)..1, (φ b).eval ξ * (φ a).derivative.eval ξ

/-- Definitional unfolding of `dgStiffnessMatrix`. -/
theorem dgStiffnessMatrix_def {M : ℕ} (φ : Fin M → ℝ[X]) : dgStiffnessMatrix φ =
    Matrix.of fun a b ↦ ∫ ξ in (-1 : ℝ)..1, (φ b).eval ξ * (φ a).derivative.eval ξ := by rfl

/-- Entry evaluation of `dgStiffnessMatrix`. -/
@[simp]
theorem dgStiffnessMatrix_apply {M : ℕ} (φ : Fin M → ℝ[X]) (a b : Fin M) :
    dgStiffnessMatrix φ a b = ∫ ξ in (-1 : ℝ)..1, (φ b).eval ξ * (φ a).derivative.eval ξ := by rfl

/-- Reference advection matrix `A = M⁻¹ * S` (eq. 201). -/
def dgAdvectionMatrix {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) : Matrix (Fin M) (Fin M) ℝ :=
  (dgMassMatrix h φ)⁻¹ * dgStiffnessMatrix φ

/-- Definitional unfolding of `dgAdvectionMatrix`. -/
theorem dgAdvectionMatrix_def {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) :
    dgAdvectionMatrix h φ = (dgMassMatrix h φ)⁻¹ * dgStiffnessMatrix φ := by rfl

/-- Entry evaluation of `dgAdvectionMatrix`. -/
@[simp]
theorem dgAdvectionMatrix_apply {M : ℕ} (h : ℝ) (φ : Fin M → ℝ[X]) (a b : Fin M) :
    dgAdvectionMatrix h φ a b = ∑ c : Fin M, (dgMassMatrix h φ)⁻¹ a c *
      ∫ ξ in (-1 : ℝ)..1, (φ b).eval ξ * (φ c).derivative.eval ξ := by
  simp [dgAdvectionMatrix_def, Matrix.mul_apply]

/-- Left boundary lift evaluation `L⁻_a = φ_a(-1)` (eq. 202). -/
def dgLiftLeft {M : ℕ} (φ : Fin M → ℝ[X]) (a : Fin M) : ℝ := (φ a).eval (-1)

/-- Definitional unfolding of `dgLiftLeft`. -/
theorem dgLiftLeft_def {M : ℕ} (φ : Fin M → ℝ[X]) :
    dgLiftLeft φ = fun a ↦ (φ a).eval (-1) := by rfl

/-- Evaluation of `dgLiftLeft`. -/
@[simp]
theorem dgLiftLeft_apply {M : ℕ} (φ : Fin M → ℝ[X]) (a : Fin M) :
    dgLiftLeft φ a = (φ a).eval (-1) := by rfl

/-- Right boundary lift evaluation `L⁺_a = φ_a(1)` (eq. 203). -/
def dgLiftRight {M : ℕ} (φ : Fin M → ℝ[X]) (a : Fin M) : ℝ := (φ a).eval 1

/-- Definitional unfolding of `dgLiftRight`. -/
theorem dgLiftRight_def {M : ℕ} (φ : Fin M → ℝ[X]) :
    dgLiftRight φ = fun a ↦ (φ a).eval 1 := by rfl

/-- Evaluation of `dgLiftRight`. -/
@[simp]
theorem dgLiftRight_apply {M : ℕ} (φ : Fin M → ℝ[X]) (a : Fin M) :
    dgLiftRight φ a = (φ a).eval 1 := by rfl

/-- The linear polynomial basis `![1, X]` on `Fin 2` is linearly independent over `ℝ`. -/
theorem linearIndependent_affineBasis2 :
    LinearIndependent ℝ (![1, Polynomial.X] : Fin 2 → ℝ[X]) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 : (∑ j : Fin 2, c j • (![1, Polynomial.X] : Fin 2 → ℝ[X]) j).coeff 0 = 0 := by
    rw [hc, Polynomial.coeff_zero]
  have h1 : (∑ j : Fin 2, c j • (![1, Polynomial.X] : Fin 2 → ℝ[X]) j).coeff 1 = 0 := by
    rw [hc, Polynomial.coeff_zero]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.coeff_add,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_one,
    Polynomial.coeff_X] at h0 h1
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- Non-vacuity witness: `dgMassMatrix 2 ![1, X]` is positive definite and invertible. -/
theorem exists_posDef_dgMassMatrix_witness :
    let φ : Fin 2 → ℝ[X] := ![1, Polynomial.X]
    (dgMassMatrix 2 φ).PosDef ∧ IsUnit (dgMassMatrix 2 φ) :=
  ⟨posDef_dgMassMatrix (by norm_num) linearIndependent_affineBasis2,
    isUnit_dgMassMatrix (by norm_num) linearIndependent_affineBasis2⟩

end ReferenceDG

/-! ### 2. Rusanov Wave Speeds and Numerical Flux -/

section Rusanov

/-- Ion Rusanov fastest wave speed `τ_i = |u_{x,i}| + √(γ P_i / ρ_i)` (eqs. 209–210). -/
def rusanovSpeedI (P : TwoFluidParameters) (rhoI pIx UI : ℝ) : ℝ :=
  |pIx / rhoI| + Real.sqrt (P.gamma * fluidPressure P.gamma UI / rhoI)

/-- Definitional unfolding of `rusanovSpeedI`. -/
theorem rusanovSpeedI_def (P : TwoFluidParameters) (rhoI pIx UI : ℝ) :
    rusanovSpeedI P rhoI pIx UI =
      |pIx / rhoI| + Real.sqrt (P.gamma * fluidPressure P.gamma UI / rhoI) := by rfl

/-- Electron Rusanov fastest wave speed `τ_e = |u_{x,e}| + √(γ P_e / ρ_e)` (eqs. 212–213). -/
def rusanovSpeedE (P : TwoFluidParameters) (rhoE pEx UE : ℝ) : ℝ :=
  |pEx / rhoE| + Real.sqrt (P.gamma * fluidPressure P.gamma UE / rhoE)

/-- Definitional unfolding of `rusanovSpeedE`. -/
theorem rusanovSpeedE_def (P : TwoFluidParameters) (rhoE pEx UE : ℝ) :
    rusanovSpeedE P rhoE pEx UE =
      |pEx / rhoE| + Real.sqrt (P.gamma * fluidPressure P.gamma UE / rhoE) := by rfl

/-- Electromagnetic Rusanov fastest wave speed `τ_{EM} = c_0 / V_A` (eq. 215). -/
def rusanovSpeedEM (P : TwoFluidParameters) : ℝ := P.lightSpeedRatio

/-- Definitional unfolding of `rusanovSpeedEM`. -/
theorem rusanovSpeedEM_def (P : TwoFluidParameters) :
    rusanovSpeedEM P = P.lightSpeedRatio := by rfl

/-- `rusanovSpeedI` is strictly positive for `0 < rhoI`, `0 < P.gamma`, and positive pressure. -/
theorem rusanovSpeedI_pos {P : TwoFluidParameters} {rhoI pIx UI : ℝ} (hrho : 0 < rhoI)
    (hgam : 0 < P.gamma) (hP : 0 < fluidPressure P.gamma UI) :
    0 < rusanovSpeedI P rhoI pIx UI := by
  rw [rusanovSpeedI_def]; exact add_pos_of_nonneg_of_pos (abs_nonneg _)
    (Real.sqrt_pos.mpr (div_pos (mul_pos hgam hP) hrho))

/-- `rusanovSpeedE` is strictly positive for `0 < rhoE`, `0 < P.gamma`, and positive pressure. -/
theorem rusanovSpeedE_pos {P : TwoFluidParameters} {rhoE pEx UE : ℝ} (hrho : 0 < rhoE)
    (hgam : 0 < P.gamma) (hP : 0 < fluidPressure P.gamma UE) :
    0 < rusanovSpeedE P rhoE pEx UE := by
  rw [rusanovSpeedE_def]; exact add_pos_of_nonneg_of_pos (abs_nonneg _)
    (Real.sqrt_pos.mpr (div_pos (mul_pos hgam hP) hrho))

/-- `rusanovSpeedEM` is strictly positive for physical parameters. -/
theorem rusanovSpeedEM_pos {P : TwoFluidParameters} (hP : P.IsPhysical) :
    0 < rusanovSpeedEM P := by
  rw [rusanovSpeedEM_def]; exact ((TwoFluidParameters.isPhysical_def P).mp hP).2.2.2.2.2

/-- Single-speed Rusanov numerical flux `(J_A u_L + J_A u_R)/2 + (τ/2)(u_L - u_R)`. -/
def rusanovFlux {B : ℕ} (J_A : Matrix (Fin B) (Fin B) ℝ) (tau : ℝ) (uL uR : Fin B → ℝ) :
    Fin B → ℝ := (1 / 2 : ℝ) • (J_A *ᵥ uL + J_A *ᵥ uR) + (tau / 2) • (uL - uR)

/-- Definitional unfolding of `rusanovFlux`. -/
theorem rusanovFlux_def {B : ℕ} (J_A : Matrix (Fin B) (Fin B) ℝ) (tau : ℝ) (uL uR : Fin B → ℝ) :
    rusanovFlux J_A tau uL uR =
      (1 / 2 : ℝ) • (J_A *ᵥ uL + J_A *ᵥ uR) + (tau / 2) • (uL - uR) := by rfl

/-- Component evaluation of `rusanovFlux`. -/
@[simp]
theorem rusanovFlux_apply {B : ℕ} (J_A : Matrix (Fin B) (Fin B) ℝ) (tau : ℝ) (uL uR : Fin B → ℝ)
    (b : Fin B) : rusanovFlux J_A tau uL uR b =
      (1 / 2 : ℝ) * ((J_A *ᵥ uL) b + (J_A *ᵥ uR) b) + (tau / 2) * (uL b - uR b) := by rfl

/-- Consistency of `rusanovFlux` when left and right states agree. -/
@[simp]
theorem rusanovFlux_self {B : ℕ} (J_A : Matrix (Fin B) (Fin B) ℝ) (tau : ℝ) (u : Fin B → ℝ) :
    rusanovFlux J_A tau u u = J_A *ᵥ u := by
  ext b; simp only [rusanovFlux_apply, sub_self, mul_zero, add_zero]; ring

/-- Componentwise-speed Rusanov numerical flux over a field `R` (matching eq. 191). -/
def blockRusanovFlux {B : ℕ} {R : Type*} [Field R] (J_A : Matrix (Fin B) (Fin B) R)
    (tau : Fin B → R) (uL uR : Fin B → R) : Fin B → R :=
  fun b ↦ (1 / 2 : R) * ((J_A *ᵥ uL) b + (J_A *ᵥ uR) b) + (tau b / 2) * (uL b - uR b)

/-- Definitional unfolding of `blockRusanovFlux`. -/
theorem blockRusanovFlux_def {B : ℕ} {R : Type*} [Field R] (J_A : Matrix (Fin B) (Fin B) R)
    (tau : Fin B → R) (uL uR : Fin B → R) : blockRusanovFlux J_A tau uL uR =
      fun b ↦ (1 / 2 : R) * ((J_A *ᵥ uL) b + (J_A *ᵥ uR) b) + (tau b / 2) * (uL b - uR b) := by
  rfl

/-- Component evaluation of `blockRusanovFlux`. -/
@[simp]
theorem blockRusanovFlux_apply {B : ℕ} {R : Type*} [Field R] (J_A : Matrix (Fin B) (Fin B) R)
    (tau : Fin B → R) (uL uR : Fin B → R) (b : Fin B) : blockRusanovFlux J_A tau uL uR b =
      (1 / 2 : R) * ((J_A *ᵥ uL) b + (J_A *ᵥ uR) b) + (tau b / 2) * (uL b - uR b) := by rfl

/-- Consistency of `blockRusanovFlux` when left and right states agree. -/
@[simp]
theorem blockRusanovFlux_self {B : ℕ} {R : Type*} [Field R] [CharZero R]
    (J_A : Matrix (Fin B) (Fin B) R) (tau : Fin B → R) (u : Fin B → R) :
    blockRusanovFlux J_A tau u u = J_A *ᵥ u := by
  ext b; simp only [blockRusanovFlux_apply, sub_self, mul_zero, add_zero]; ring

/-- Specialization of `blockRusanovFlux` to a constant speed equals `rusanovFlux`. -/
theorem blockRusanovFlux_const {B : ℕ} (J_A : Matrix (Fin B) (Fin B) ℝ) (tau : ℝ)
    (uL uR : Fin B → ℝ) :
    blockRusanovFlux J_A (fun _ ↦ tau) uL uR = rusanovFlux J_A tau uL uR := by rfl

end Rusanov

/-! ### 3. Semi-Discrete Bloch-Mode DG Operator and Weak-Form Derivation -/

section SemiDiscreteOperator

private lemma exp_I_mul_ofReal (kh : ℝ) :
    Complex.exp (Complex.I * (kh : ℂ)) = (Real.cos kh : ℂ) + Complex.I * (Real.sin kh : ℂ) ∧
    Complex.exp (-(Complex.I * (kh : ℂ))) =
      (Real.cos kh : ℂ) - Complex.I * (Real.sin kh : ℂ) := by
  constructor
  · rw [mul_comm Complex.I (kh : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; ring
  · rw [show -(Complex.I * (kh : ℂ)) = ((-kh : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma complex_map_mulVec_inv_mul {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : IsUnit A)
    (v : Fin M → ℂ) : (A.map (algebraMap ℝ ℂ)) *ᵥ ((A⁻¹.map (algebraMap ℝ ℂ)) *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), one_mulVec]

private lemma complex_map_inv_mul_mulVec {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : IsUnit A)
    (v : Fin M → ℂ) : (A⁻¹.map (algebraMap ℝ ℂ)) *ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _), one_mulVec]

/-- Rusanov boundary dissipation lift kernel
`L⁻_g (L⁺_c e^{-jkh} - L⁻_c) - L⁺_g (L⁺_c - L⁻_c e^{jkh})` (eq. 191). -/
def dgDissLift {M : ℕ} (φ : Fin M → ℝ[X]) (kh : ℝ) (g c : Fin M) : ℂ :=
  (dgLiftLeft φ g : ℂ) *
      ((dgLiftRight φ c : ℂ) * Complex.exp (-(Complex.I * (kh : ℂ))) - (dgLiftLeft φ c : ℂ)) -
    (dgLiftRight φ g : ℂ) *
      ((dgLiftRight φ c : ℂ) - (dgLiftLeft φ c : ℂ) * Complex.exp (Complex.I * (kh : ℂ)))

/-- Definitional unfolding of `dgDissLift`. -/
theorem dgDissLift_def {M : ℕ} (φ : Fin M → ℝ[X]) (kh : ℝ) (g c : Fin M) : dgDissLift φ kh g c =
    (dgLiftLeft φ g : ℂ) * ((dgLiftRight φ c : ℂ) * Complex.exp (-(Complex.I * (kh : ℂ))) -
        (dgLiftLeft φ c : ℂ)) - (dgLiftRight φ g : ℂ) * ((dgLiftRight φ c : ℂ) -
      (dgLiftLeft φ c : ℂ) * Complex.exp (Complex.I * (kh : ℂ))) := by rfl

/-- Evaluation of `dgDissLift` at `kh = 0`. -/
@[simp]
theorem dgDissLift_zero {M : ℕ} (φ : Fin M → ℝ[X]) (g c : Fin M) : dgDissLift φ 0 g c =
    -((dgLiftLeft φ g : ℂ) - (dgLiftRight φ g : ℂ)) *
      ((dgLiftLeft φ c : ℂ) - (dgLiftRight φ c : ℂ)) := by
  rw [dgDissLift_def]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]; ring

/-- Rusanov boundary central-flux lift kernel
`L⁻_g (L⁻_c + L⁺_c e^{-jkh}) - L⁺_g (L⁺_c + L⁻_c e^{jkh})` (eqs. 193–195). -/
def dgFluxLift {M : ℕ} (φ : Fin M → ℝ[X]) (kh : ℝ) (g c : Fin M) : ℂ :=
  (dgLiftLeft φ g : ℂ) *
      ((dgLiftLeft φ c : ℂ) + (dgLiftRight φ c : ℂ) * Complex.exp (-(Complex.I * (kh : ℂ)))) -
    (dgLiftRight φ g : ℂ) *
      ((dgLiftRight φ c : ℂ) + (dgLiftLeft φ c : ℂ) * Complex.exp (Complex.I * (kh : ℂ)))

/-- Definitional unfolding of `dgFluxLift`. -/
theorem dgFluxLift_def {M : ℕ} (φ : Fin M → ℝ[X]) (kh : ℝ) (g c : Fin M) : dgFluxLift φ kh g c =
    (dgLiftLeft φ g : ℂ) * ((dgLiftLeft φ c : ℂ) + (dgLiftRight φ c : ℂ) *
        Complex.exp (-(Complex.I * (kh : ℂ)))) - (dgLiftRight φ g : ℂ) * ((dgLiftRight φ c : ℂ) +
      (dgLiftLeft φ c : ℂ) * Complex.exp (Complex.I * (kh : ℂ))) := by rfl

/-- Evaluation of `dgFluxLift` at `kh = 0`. -/
@[simp]
theorem dgFluxLift_zero {M : ℕ} (φ : Fin M → ℝ[X]) (g c : Fin M) : dgFluxLift φ 0 g c =
    ((dgLiftLeft φ g : ℂ) - (dgLiftRight φ g : ℂ)) *
      ((dgLiftLeft φ c : ℂ) + (dgLiftRight φ c : ℂ)) := by
  rw [dgFluxLift_def]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]; ring

/-- Element-local weak-form residual tested against `(φ a, e_b)` for a modal state `G` under the
periodic Bloch ansatz `q_R = e^{jkh} q_0`, `q_L = e^{-jkh} q_0` and Rusanov boundary fluxes. -/
def semiDiscreteWeakFormResidual (M B : ℕ) (h : ℝ) (φ : Fin M → ℝ[X])
    (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (kh : ℝ)
    (G : Fin M × Fin B → ℂ) (a : Fin M) (b : Fin B) : ℂ :=
  ((h / 2 : ℝ) : ℂ) * (∫ ξ in (-1 : ℝ)..1, ((Polynomial.eval ξ (φ a) : ℝ) : ℂ) *
      ((J_S.map (algebraMap ℝ ℂ)) *ᵥ
        fun d ↦ ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d)) b) +
    (∫ ξ in (-1 : ℝ)..1, ((Polynomial.eval ξ (φ a).derivative : ℝ) : ℂ) *
      ((J_A.map (algebraMap ℝ ℂ)) *ᵥ
        fun d ↦ ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d)) b) +
    ((dgLiftLeft φ a : ℂ) * blockRusanovFlux (J_A.map (algebraMap ℝ ℂ)) (fun d ↦ (tau d : ℂ))
        (Complex.exp (-(Complex.I * (kh : ℂ))) •
          fun d ↦ ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d))
        (fun d ↦ ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)) b -
      (dgLiftRight φ a : ℂ) * blockRusanovFlux (J_A.map (algebraMap ℝ ℂ)) (fun d ↦ (tau d : ℂ))
        (fun d ↦ ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d))
        (Complex.exp (Complex.I * (kh : ℂ)) •
          fun d ↦ ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)) b)

/-- Definitional unfolding of `semiDiscreteWeakFormResidual`. -/
theorem semiDiscreteWeakFormResidual_def (M B : ℕ) (h : ℝ) (φ : Fin M → ℝ[X])
    (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (kh : ℝ)
    (G : Fin M × Fin B → ℂ) (a : Fin M) (b : Fin B) :
    semiDiscreteWeakFormResidual M B h φ J_A J_S tau kh G a b =
      ((h / 2 : ℝ) : ℂ) * (∫ ξ in (-1 : ℝ)..1, ((Polynomial.eval ξ (φ a) : ℝ) : ℂ) *
          ((J_S.map (algebraMap ℝ ℂ)) *ᵥ
            fun d ↦ ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d)) b) +
        (∫ ξ in (-1 : ℝ)..1, ((Polynomial.eval ξ (φ a).derivative : ℝ) : ℂ) *
          ((J_A.map (algebraMap ℝ ℂ)) *ᵥ
            fun d ↦ ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d)) b) +
        ((dgLiftLeft φ a : ℂ) * blockRusanovFlux (J_A.map (algebraMap ℝ ℂ))
            (fun d ↦ (tau d : ℂ))
            (Complex.exp (-(Complex.I * (kh : ℂ))) •
              fun d ↦ ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d))
            (fun d ↦ ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)) b -
          (dgLiftRight φ a : ℂ) * blockRusanovFlux (J_A.map (algebraMap ℝ ℂ))
            (fun d ↦ (tau d : ℂ))
            (fun d ↦ ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d))
            (Complex.exp (Complex.I * (kh : ℂ)) •
              fun d ↦ ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)) b) := by
  rfl

/-- Semi-discrete 1D Rusanov DG operator `D(kh)` (eqs. 188–195, with repaired advection index
`A_{a,c}` replacing the eq. 190 typo `A_{a,b}`). -/
def semiDiscreteD (M B : ℕ) (h : ℝ) (φ : Fin M → ℝ[X])
    (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (kh : ℝ) :
    Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ :=
  Matrix.of fun (a, b) (c, d) ↦
    ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a c : ℂ)) + (if a = c then (J_S b d : ℂ) else 0) +
    (if b = d then ((tau b / 2 : ℝ) : ℂ) *
        ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
    ((J_A b d / 2 : ℝ) : ℂ) *
      ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c

/-- Definitional unfolding of `semiDiscreteD`. -/
theorem semiDiscreteD_def (M B : ℕ) (h : ℝ) (φ : Fin M → ℝ[X])
    (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (kh : ℝ) :
    semiDiscreteD M B h φ J_A J_S tau kh = Matrix.of fun (a, b) (c, d) ↦
      ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a c : ℂ)) + (if a = c then (J_S b d : ℂ) else 0) +
      (if b = d then ((tau b / 2 : ℝ) : ℂ) *
          ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
      ((J_A b d / 2 : ℝ) : ℂ) *
        ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c := by rfl

/-- Entry evaluation of `semiDiscreteD`. -/
@[simp]
theorem semiDiscreteD_apply (M B : ℕ) (h : ℝ) (φ : Fin M → ℝ[X])
    (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (kh : ℝ)
    (a c : Fin M) (b d : Fin B) : semiDiscreteD M B h φ J_A J_S tau kh (a, b) (c, d) =
      ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a c : ℂ)) + (if a = c then (J_S b d : ℂ) else 0) +
      (if b = d then ((tau b / 2 : ℝ) : ℂ) *
          ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
      ((J_A b d / 2 : ℝ) : ℂ) *
        ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c := by rfl

private lemma weakForm_mat_integral_eq {M B : ℕ} (p : ℝ[X]) (φ : Fin M → ℝ[X])
    (J : Matrix (Fin B) (Fin B) ℝ) (G : Fin M × Fin B → ℂ) (b : Fin B) :
    (∫ ξ in (-1 : ℝ)..1, ((Polynomial.eval ξ p : ℝ) : ℂ) *
        ((J.map (algebraMap ℝ ℂ)) *ᵥ
          (fun d ↦ ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d))) b) =
      ∑ c : Fin M, ∑ d : Fin B,
        ((∫ ξ in (-1 : ℝ)..1, (φ c).eval ξ * p.eval ξ : ℝ) : ℂ) * ((J b d : ℂ) * G (c, d)) := by
  have hint_cd : ∀ c : Fin M, ∀ d : Fin B, IntervalIntegrable (fun ξ : ℝ ↦
      ((Polynomial.eval ξ (φ c) * Polynomial.eval ξ p : ℝ) : ℂ) * ((J b d : ℂ) * G (c, d)))
      MeasureTheory.volume (-1) 1 := fun c d ↦ ((Continuous.comp Complex.continuous_ofReal
    ((continuous_poly_eval (φ c)).mul (continuous_poly_eval p))).mul
    continuous_const).intervalIntegrable _ _
  have hint_c : ∀ c : Fin M, IntervalIntegrable (fun ξ : ℝ ↦ ∑ d : Fin B,
      ((Polynomial.eval ξ (φ c) * Polynomial.eval ξ p : ℝ) : ℂ) * ((J b d : ℂ) * G (c, d)))
      MeasureTheory.volume (-1) 1 := fun c ↦
    (IntervalIntegrable.sum Finset.univ fun d _ ↦ hint_cd c d).congr fun ξ _ ↦ by simp
  have hfun : (fun ξ : ℝ ↦ ((Polynomial.eval ξ p : ℝ) : ℂ) * ((J.map (algebraMap ℝ ℂ)) *ᵥ
        (fun d ↦ ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d))) b) =
      fun ξ : ℝ ↦ ∑ c : Fin M, ∑ d : Fin B,
        ((Polynomial.eval ξ (φ c) * Polynomial.eval ξ p : ℝ) : ℂ) * ((J b d : ℂ) * G (c, d)) := by
    ext ξ
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_; push_cast; ring
  rw [hfun, intervalIntegral_finset_sum fun c _ ↦ hint_c c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [intervalIntegral_finset_sum fun d _ ↦ hint_cd c d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]

private lemma weakForm_boundary_eq (M B : ℕ) (φ : Fin M → ℝ[X])
    (J_A : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (kh : ℝ)
    (G : Fin M × Fin B → ℂ) (g : Fin M) (b : Fin B) :
    (dgLiftLeft φ g : ℂ) * blockRusanovFlux (J_A.map (algebraMap ℝ ℂ)) (fun d ↦ (tau d : ℂ))
        (Complex.exp (-(Complex.I * (kh : ℂ))) •
          fun d ↦ ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d))
        (fun d ↦ ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)) b -
      (dgLiftRight φ g : ℂ) * blockRusanovFlux (J_A.map (algebraMap ℝ ℂ)) (fun d ↦ (tau d : ℂ))
        (fun d ↦ ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d))
        (Complex.exp (Complex.I * (kh : ℂ)) •
          fun d ↦ ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)) b =
      ∑ c : Fin M, ∑ d : Fin B,
        ((if b = d then ((tau b / 2 : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
          ((J_A b d / 2 : ℝ) : ℂ) * dgFluxLift φ kh g c) * G (c, d) := by
  let q1 (d : Fin B) : ℂ := ∑ c : Fin M, ((Polynomial.eval 1 (φ c) : ℝ) : ℂ) * G (c, d)
  let qm1 (d : Fin B) : ℂ := ∑ c : Fin M, ((Polynomial.eval (-1) (φ c) : ℝ) : ℂ) * G (c, d)
  let em : ℂ := Complex.exp (-(Complex.I * (kh : ℂ)))
  let ep : ℂ := Complex.exp (Complex.I * (kh : ℂ))
  have htau : (dgLiftLeft φ g : ℂ) * (((tau b : ℂ) / 2) * (em * q1 b - qm1 b)) -
      (dgLiftRight φ g : ℂ) * (((tau b : ℂ) / 2) * (q1 b - ep * qm1 b)) =
      ∑ c : Fin M, ∑ d : Fin B,
        (if b = d then ((tau b / 2 : ℝ) : ℂ) * dgDissLift φ kh g c else 0) * G (c, d) := by
    have hrhs : ∀ c : Fin M, (∑ d : Fin B, (if b = d then ((tau b / 2 : ℝ) : ℂ) *
          dgDissLift φ kh g c else 0) * G (c, d)) =
        ((tau b / 2 : ℝ) : ℂ) * dgDissLift φ kh g c * G (c, b) := fun c ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hrhs, q1, qm1, dgDissLift_def, dgLiftLeft_apply, dgLiftRight_apply, em, ep]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; push_cast; ring
  have hflux : (dgLiftLeft φ g : ℂ) * ((1 / 2 : ℂ) *
        (∑ d : Fin B, (J_A b d : ℂ) * (em * q1 d) + ∑ d : Fin B, (J_A b d : ℂ) * qm1 d)) -
      (dgLiftRight φ g : ℂ) * ((1 / 2 : ℂ) *
        (∑ d : Fin B, (J_A b d : ℂ) * q1 d + ∑ d : Fin B, (J_A b d : ℂ) * (ep * qm1 d))) =
      ∑ c : Fin M, ∑ d : Fin B, ((J_A b d / 2 : ℝ) : ℂ) * dgFluxLift φ kh g c * G (c, d) := by
    rw [Finset.sum_comm]
    simp only [q1, qm1, dgFluxLift_def, dgLiftLeft_apply, dgLiftRight_apply, em, ep,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_; push_cast; ring
  simp only [blockRusanovFlux_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Matrix.map_apply, Complex.coe_algebraMap]
  change (dgLiftLeft φ g : ℂ) * ((1 / 2 : ℂ) * (∑ d : Fin B, (J_A b d : ℂ) * (em * q1 d) +
        ∑ d : Fin B, (J_A b d : ℂ) * qm1 d) + ((tau b : ℂ) / 2) * (em * q1 b - qm1 b)) -
    (dgLiftRight φ g : ℂ) * ((1 / 2 : ℂ) * (∑ d : Fin B, (J_A b d : ℂ) * q1 d +
        ∑ d : Fin B, (J_A b d : ℂ) * (ep * qm1 d)) + ((tau b : ℂ) / 2) * (q1 b - ep * qm1 b)) = _
  rw [show ∀ L R a1 b1 a2 b2 : ℂ, L * (a1 + b1) - R * (a2 + b2) = (L * a1 - R * a2) +
      (L * b1 - R * b2) from fun _ _ _ _ _ _ ↦ by ring,
    hflux, htau, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- **Weak-form derivation of `semiDiscreteD`**: applying `M⁻¹` on the test-function index to
`semiDiscreteWeakFormResidual` equals `(semiDiscreteD *ᵥ G)` when `dgMassMatrix h φ` is a unit. -/
theorem semiDiscreteD_eq_weakForm {M B : ℕ} {h : ℝ} {φ : Fin M → ℝ[X]}
    (hM : IsUnit (dgMassMatrix h φ)) (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ)
    (kh : ℝ) (G : Fin M × Fin B → ℂ) (a : Fin M) (b : Fin B) :
    (semiDiscreteD M B h φ J_A J_S tau kh *ᵥ G) (a, b) =
      ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
        semiDiscreteWeakFormResidual M B h φ J_A J_S tau kh G g b := by
  have hM_inv : (dgMassMatrix h φ)⁻¹ * dgMassMatrix h φ = 1 :=
    Matrix.nonsing_inv_mul _ ((dgMassMatrix h φ).isUnit_iff_isUnit_det.mp hM)
  have hsource_inv : (∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
        ∑ c : Fin M, ∑ d : Fin B, ((dgMassMatrix h φ g c : ℝ) : ℂ) * ((J_S b d : ℂ) * G (c, d))) =
      ∑ c : Fin M, ∑ d : Fin B, (if a = c then (J_S b d : ℂ) else 0) * G (c, d) := by
    rw [sum_mul_doubleSum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have h2 : ∑ g : Fin M, (dgMassMatrix h φ)⁻¹ a g * dgMassMatrix h φ g c =
        if a = c then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hM_inv a) c
    have hid : (∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
          ((dgMassMatrix h φ g c : ℝ) : ℂ)) = if a = c then 1 else 0 := by
      have hcast : (∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
            ((dgMassMatrix h φ g c : ℝ) : ℂ)) =
          ((∑ g : Fin M, (dgMassMatrix h φ)⁻¹ a g * dgMassMatrix h φ g c : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, h2]; split_ifs <;> simp
    calc ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
            (((dgMassMatrix h φ g c : ℝ) : ℂ) * ((J_S b d : ℂ) * G (c, d)))
        = (∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
            ((dgMassMatrix h φ g c : ℝ) : ℂ)) * ((J_S b d : ℂ) * G (c, d)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_; ring
      _ = (if a = c then (J_S b d : ℂ) else 0) * G (c, d) := by rw [hid]; split_ifs <;> ring
  have hadv : (∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * ∑ c : Fin M, ∑ d : Fin B,
        ((dgStiffnessMatrix φ g c : ℝ) : ℂ) * ((J_A b d : ℂ) * G (c, d))) =
      ∑ c : Fin M, ∑ d : Fin B, ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a c : ℂ)) * G (c, d) := by
    rw [sum_mul_doubleSum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [dgAdvectionMatrix_def, Matrix.mul_apply, dgStiffnessMatrix_apply]
    push_cast; simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  have hbdry : (∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * ∑ c : Fin M, ∑ d : Fin B,
        ((if b = d then ((tau b / 2 : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
          ((J_A b d / 2 : ℝ) : ℂ) * dgFluxLift φ kh g c) * G (c, d)) =
      ∑ c : Fin M, ∑ d : Fin B, ((if b = d then ((tau b / 2 : ℝ) : ℂ) *
          ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
        ((J_A b d / 2 : ℝ) : ℂ) * ∑ g : Fin M,
          (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c) * G (c, d) := by
    rw [sum_mul_doubleSum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hbd : b = d
    · subst hbd; simp only [↓reduceIte, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul]; congr 1 <;> refine Finset.sum_congr rfl fun g _ ↦ by ring
    · simp only [hbd, ↓reduceIte, zero_add, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ by ring
  have hsplit : ∀ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
        semiDiscreteWeakFormResidual M B h φ J_A J_S tau kh G g b =
      (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * (∑ c : Fin M, ∑ d : Fin B,
        ((dgMassMatrix h φ g c : ℝ) : ℂ) * ((J_S b d : ℂ) * G (c, d))) +
      (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * (∑ c : Fin M, ∑ d : Fin B,
        ((dgStiffnessMatrix φ g c : ℝ) : ℂ) * ((J_A b d : ℂ) * G (c, d))) +
      (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * (∑ c : Fin M, ∑ d : Fin B,
        ((if b = d then ((tau b / 2 : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
          ((J_A b d / 2 : ℝ) : ℂ) * dgFluxLift φ kh g c) * G (c, d)) := fun g ↦ by
    rw [semiDiscreteWeakFormResidual_def, weakForm_mat_integral_eq,
      weakForm_mat_integral_eq, weakForm_boundary_eq]
    have hsrc : ((h / 2 : ℝ) : ℂ) * ∑ c : Fin M, ∑ d : Fin B,
          ((∫ ξ in (-1 : ℝ)..1, (φ c).eval ξ * (φ g).eval ξ : ℝ) : ℂ) *
            ((J_S b d : ℂ) * G (c, d)) =
        ∑ c : Fin M, ∑ d : Fin B,
          ((dgMassMatrix h φ g c : ℝ) : ℂ) * ((J_S b d : ℂ) * G (c, d)) := by
      simp only [Finset.mul_sum, dgMassMatrix_apply]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show ∫ ξ in (-1 : ℝ)..1, (φ g).eval ξ * (φ c).eval ξ =
          ∫ ξ in (-1 : ℝ)..1, (φ c).eval ξ * (φ g).eval ξ from
        intervalIntegral.integral_congr fun ξ _ ↦ mul_comm _ _]; push_cast; ring
    simp only [← dgStiffnessMatrix_apply, hsrc]; ring
  calc (semiDiscreteD M B h φ J_A J_S tau kh *ᵥ G) (a, b)
      = ∑ c : Fin M, ∑ d : Fin B, semiDiscreteD M B h φ J_A J_S tau kh (a, b) (c, d) * G (c, d) :=
        by simp only [mulVec, dotProduct, Fintype.sum_prod_type]
    _ = ∑ c : Fin M, ∑ d : Fin B, (if a = c then (J_S b d : ℂ) else 0) * G (c, d) +
        ∑ c : Fin M, ∑ d : Fin B, ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a c : ℂ)) * G (c, d) +
        ∑ c : Fin M, ∑ d : Fin B, ((if b = d then ((tau b / 2 : ℝ) : ℂ) *
            ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
          ((J_A b d / 2 : ℝ) : ℂ) * ∑ g : Fin M,
            (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c) * G (c, d) := by
        simp only [← Finset.sum_add_distrib, ← add_mul, semiDiscreteD_apply]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_; ring
    _ = ∑ g : Fin M, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) *
          semiDiscreteWeakFormResidual M B h φ J_A J_S tau kh G g b := by
        rw [← hsource_inv, ← hadv, ← hbdry]; simp_rw [hsplit, Finset.sum_add_distrib]

/-- Equivalent forward mass-matrix formulation: multiplying `(semiDiscreteD *ᵥ G)` by
`dgMassMatrix h φ` recovers `semiDiscreteWeakFormResidual` when `dgMassMatrix h φ` is a unit. -/
theorem weakFormResidual_eq_mul_semiDiscreteD {M B : ℕ} {h : ℝ} {φ : Fin M → ℝ[X]}
    (hM : IsUnit (dgMassMatrix h φ)) (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ)
    (kh : ℝ) (G : Fin M × Fin B → ℂ) (a : Fin M) (b : Fin B) :
    ∑ c : Fin M, ((dgMassMatrix h φ a c : ℝ) : ℂ) *
        (semiDiscreteD M B h φ J_A J_S tau kh *ᵥ G) (c, b) =
      semiDiscreteWeakFormResidual M B h φ J_A J_S tau kh G a b := by
  have hmul := congrFun (complex_map_mulVec_inv_mul hM
    (fun g : Fin M ↦ semiDiscreteWeakFormResidual M B h φ J_A J_S tau kh G g b)) a
  simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap] at hmul
  simpa only [semiDiscreteD_eq_weakForm hM J_A J_S tau kh G _ b] using hmul

end SemiDiscreteOperator

/-! ### 4. Line 190 Index Erratum, Constant-Mode Consistency, and Degree-0 Eigencurve -/

section StabilityAndErratum

/-- Literal eq. (190) formula from `siam_tf_hdg_paper.tex:188-195` in the square case `M = B = N`,
containing the index typo `J_{A,b,d} A_{a,b}` instead of `J_{A,b,d} A_{a,c}`. -/
def literalLine190D (N : ℕ) (h : ℝ) (φ : Fin N → ℝ[X])
    (J_A J_S : Matrix (Fin N) (Fin N) ℝ) (tau : Fin N → ℝ) (kh : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun (a, b) (c, d) ↦
    ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a b : ℂ)) + (if a = c then (J_S b d : ℂ) else 0) +
    (if b = d then ((tau b / 2 : ℝ) : ℂ) *
        ∑ g : Fin N, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
    ((J_A b d / 2 : ℝ) : ℂ) *
      ∑ g : Fin N, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c

/-- Definitional unfolding of `literalLine190D`. -/
theorem literalLine190D_def (N : ℕ) (h : ℝ) (φ : Fin N → ℝ[X])
    (J_A J_S : Matrix (Fin N) (Fin N) ℝ) (tau : Fin N → ℝ) (kh : ℝ) :
    literalLine190D N h φ J_A J_S tau kh = Matrix.of fun (a, b) (c, d) ↦
      ((J_A b d : ℂ) * (dgAdvectionMatrix h φ a b : ℂ)) + (if a = c then (J_S b d : ℂ) else 0) +
      (if b = d then ((tau b / 2 : ℝ) : ℂ) *
          ∑ g : Fin N, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgDissLift φ kh g c else 0) +
      ((J_A b d / 2 : ℝ) : ℂ) *
        ∑ g : Fin N, (((dgMassMatrix h φ)⁻¹ a g : ℝ) : ℂ) * dgFluxLift φ kh g c := by rfl

private lemma integral_id_negOne_one : (∫ ξ in (-1 : ℝ)..1, ξ) = 0 := by
  have hd : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ ((1 / 2 : ℝ) • (Polynomial.X ^ 2 : ℝ[X])).eval x) ξ ξ := fun ξ _ ↦
    by convert ((1 / 2 : ℝ) • (Polynomial.X ^ 2 : ℝ[X])).hasDerivAt ξ using 1; simp; ring
  have h :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul] at h
  norm_num at h; exact h

private lemma integral_sq_negOne_one : (∫ ξ in (-1 : ℝ)..1, ξ * ξ) = 2 / 3 := by
  have hd : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ ((1 / 3 : ℝ) • (Polynomial.X ^ 3 : ℝ[X])).eval x) (ξ * ξ) ξ :=
    fun ξ _ ↦ by
      convert ((1 / 3 : ℝ) • (Polynomial.X ^ 3 : ℝ[X])).hasDerivAt ξ using 1; simp; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul continuous_id).intervalIntegrable _ _)
  simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul] at h
  norm_num at h; exact h

private lemma dgMassMatrix_affine2 : dgMassMatrix 2 (![1, Polynomial.X] : Fin 2 → ℝ[X]) =
    Matrix.of ![![(2 : ℝ), 0], ![0, 2 / 3]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [dgMassMatrix_apply, integral_id_negOne_one, integral_sq_negOne_one]; norm_num

private lemma dgMassMatrix_affine2_inv :
    (dgMassMatrix 2 (![1, Polynomial.X] : Fin 2 → ℝ[X]))⁻¹ =
      Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 3 / 2]] := by
  rw [dgMassMatrix_affine2]; apply Matrix.inv_eq_left_inv; ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma dgStiffnessMatrix_affine2 : dgStiffnessMatrix (![1, Polynomial.X] : Fin 2 → ℝ[X]) =
    Matrix.of ![![(0 : ℝ), 0], ![2, 0]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [dgStiffnessMatrix_apply, integral_id_negOne_one]; norm_num

private lemma dgAdvectionMatrix_affine2 :
    dgAdvectionMatrix 2 (![1, Polynomial.X] : Fin 2 → ℝ[X]) =
      Matrix.of ![![(0 : ℝ), 0], ![3, 0]] := by
  rw [dgAdvectionMatrix_def, dgMassMatrix_affine2_inv, dgStiffnessMatrix_affine2]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Source Erratum (line 190)**: for `M ≥ 2` (`φ = ![1, X]`, `h = 2`), the literal eq. (190)
term `J_{A,b,d} A_{a,b}` disagrees with the true volume advection entry `J_{A,b,d} A_{a,c}`,
violating weak-form integration-by-parts consistency. -/
theorem erratum_line190_advection_index :
    let φ : Fin 2 → ℝ[X] := ![1, Polynomial.X]
    let J_A : Matrix (Fin 2) (Fin 2) ℝ := 1; let J_S : Matrix (Fin 2) (Fin 2) ℝ := 0
    let tau : Fin 2 → ℝ := 0; let G : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (1, 0) then 1 else 0
    literalLine190D 2 2 φ J_A J_S tau 0 ≠ semiDiscreteD 2 2 2 φ J_A J_S tau 0 ∧
      ∑ c : Fin 2, ((dgMassMatrix 2 φ 1 c : ℝ) : ℂ) *
          (literalLine190D 2 2 φ J_A J_S tau 0 *ᵥ G) (c, 0) ≠
        semiDiscreteWeakFormResidual 2 2 2 φ J_A J_S tau 0 G 1 0 := by
  intro φ J_A J_S tau G
  have hA := dgAdvectionMatrix_affine2
  have hdiff : literalLine190D 2 2 φ J_A J_S tau 0 (1, 0) (1, 0) -
      semiDiscreteD 2 2 2 φ J_A J_S tau 0 (1, 0) (1, 0) = 3 := by
    simp only [literalLine190D_def, semiDiscreteD_apply, Matrix.of_apply, J_A, J_S, tau,
      Matrix.one_apply_eq, Pi.zero_apply, zero_div, Complex.ofReal_zero, zero_mul, ↓reduceIte,
      Complex.ofReal_one, one_mul, φ, hA, add_zero]; norm_num
  refine ⟨fun heq ↦ by rw [heq, sub_self] at hdiff; norm_num at hdiff, ?_⟩
  have hM : IsUnit (dgMassMatrix 2 φ) :=
    isUnit_dgMassMatrix (by norm_num) linearIndependent_affineBasis2
  rw [← weakFormResidual_eq_mul_semiDiscreteD hM J_A J_S tau 0 G 1 0]
  have h0_eq : literalLine190D 2 2 φ J_A J_S tau 0 (0, 0) (1, 0) =
      semiDiscreteD 2 2 2 φ J_A J_S tau 0 (0, 0) (1, 0) := by
    simp only [literalLine190D_def, semiDiscreteD_apply, Matrix.of_apply, J_A,
      Matrix.one_apply_eq, φ, hA, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro heq
  have hsum_sub : ∑ c : Fin 2, ((dgMassMatrix 2 φ 1 c : ℝ) : ℂ) *
      (literalLine190D 2 2 φ J_A J_S tau 0 (c, 0) (1, 0) -
        semiDiscreteD 2 2 2 φ J_A J_S tau 0 (c, 0) (1, 0)) = 0 := by
    simp only [mulVec, dotProduct, G, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at heq
    simp_rw [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq
  rw [Fin.sum_univ_two, h0_eq, sub_self, mul_zero, zero_add, hdiff] at hsum_sub
  have hm11 : dgMassMatrix 2 φ 1 1 = 2 / 3 := by dsimp only [φ]; rw [dgMassMatrix_affine2]; simp
  rw [hm11] at hsum_sub; norm_num at hsum_sub

/-- **Order-zero constant-mode consistency at `kh = 0` (`siam_tf_hdg_paper.tex:254`)**:
for `M = 1` with constant basis `φ 0 = 1`, `semiDiscreteD` at `kh = 0` equals `J_S`. -/
theorem semiDiscreteD_orderZero_zero_kh (B : ℕ) (h : ℝ)
    (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ) (b d : Fin B) :
    semiDiscreteD 1 B h (fun _ ↦ 1) J_A J_S tau 0 (0, b) (0, d) = (J_S b d : ℂ) := by
  simp [semiDiscreteD_apply, dgAdvectionMatrix_apply, dgLiftLeft_apply, dgLiftRight_apply]

/-- **General constant-mode consistency at `kh = 0`**: for any polynomial basis `φ : Fin M → ℝ[X]`
with invertible mass matrix that represents `1 = ∑ c, coeff c • φ c`, `semiDiscreteD ... 0` maps
`coeff ⊗ v` to `coeff ⊗ (J_S *ᵥ v)`. -/
theorem semiDiscreteD_constMode_zero_kh {M B : ℕ} {h : ℝ} {φ : Fin M → ℝ[X]}
    (hM : IsUnit (dgMassMatrix h φ)) (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ)
    (constCoeff : Fin M → ℝ) (hconst : (∑ c : Fin M, constCoeff c • φ c) = 1)
    (v : Fin B → ℂ) (a : Fin M) (b : Fin B) :
    (semiDiscreteD M B h φ J_A J_S tau 0 *ᵥ
        (fun p : Fin M × Fin B ↦ (constCoeff p.1 : ℂ) * v p.2)) (a, b) =
      (constCoeff a : ℂ) * ((J_S.map (algebraMap ℝ ℂ)) *ᵥ v) b := by
  let G : Fin M × Fin B → ℂ := fun p ↦ (constCoeff p.1 : ℂ) * v p.2
  rw [semiDiscreteD_eq_weakForm hM J_A J_S tau 0 G a b]
  have hce : ∀ ξ : ℝ, (∑ c : Fin M, constCoeff c * (φ c).eval ξ) = 1 := fun ξ ↦ by
    simpa [eval_finset_sum_real, Polynomial.eval_smul, smul_eq_mul] using
      congrArg (Polynomial.eval ξ) hconst
  have hqAt : ∀ ξ : ℝ, ∀ d : Fin B,
      (∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * G (c, d)) = v d := fun ξ d ↦ by
    have hceC : (∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * (constCoeff c : ℂ)) = 1 := by
      exact_mod_cast (by simpa only [mul_comm] using hce ξ :
        (∑ c : Fin M, (φ c).eval ξ * constCoeff c) = 1)
    calc ∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * ((constCoeff c : ℂ) * v d)
        = (∑ c : Fin M, ((Polynomial.eval ξ (φ c) : ℝ) : ℂ) * (constCoeff c : ℂ)) * v d := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = v d := by rw [hceC, one_mul]
  have hres : ∀ g : Fin M, semiDiscreteWeakFormResidual M B h φ J_A J_S tau 0 G g b =
      ∑ c : Fin M, ((dgMassMatrix h φ g c : ℝ) : ℂ) *
        ((constCoeff c : ℂ) * ((J_S.map (algebraMap ℝ ℂ)) *ᵥ v) b) := fun g ↦ by
    rw [semiDiscreteWeakFormResidual_def]; simp_rw [hqAt]
    rw [show -(Complex.I * ((0 : ℝ) : ℂ)) = 0 by simp, show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp,
      Complex.exp_zero, one_smul, blockRusanovFlux_self]
    have hftc : (∫ ξ in (-1 : ℝ)..1, ((Polynomial.eval ξ (φ g).derivative : ℝ) : ℂ) *
          ((J_A.map (algebraMap ℝ ℂ)) *ᵥ v) b) +
        ((dgLiftLeft φ g : ℂ) * ((J_A.map (algebraMap ℝ ℂ)) *ᵥ v) b -
          (dgLiftRight φ g : ℂ) * ((J_A.map (algebraMap ℝ ℂ)) *ᵥ v) b) = 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ (φ g).hasDerivAt ξ)
          ((continuous_poly_eval (φ g).derivative).intervalIntegrable _ _),
        dgLiftRight_apply, dgLiftLeft_apply]; push_cast; ring
    rw [add_assoc, hftc, add_zero, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
    have hM_sum : ((h / 2 : ℝ) : ℂ) * ((∫ ξ in (-1 : ℝ)..1, (φ g).eval ξ : ℝ) : ℂ) =
        ∑ c : Fin M, ((dgMassMatrix h φ g c : ℝ) : ℂ) * (constCoeff c : ℂ) := by
      have hreal : (h / 2) * ∫ ξ in (-1 : ℝ)..1, (φ g).eval ξ =
          ∑ c : Fin M, dgMassMatrix h φ g c * constCoeff c := by
        have h1 : (fun ξ : ℝ ↦ (φ g).eval ξ) =
            fun ξ : ℝ ↦ ∑ c : Fin M, constCoeff c * ((φ g).eval ξ * (φ c).eval ξ) := by
          ext ξ
          calc (φ g).eval ξ = (φ g).eval ξ * ∑ c : Fin M, constCoeff c * (φ c).eval ξ := by
                rw [hce ξ, mul_one]
            _ = ∑ c : Fin M, constCoeff c * ((φ g).eval ξ * (φ c).eval ξ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
        have hint : ∀ c : Fin M, IntervalIntegrable (fun ξ : ℝ ↦
              constCoeff c * ((φ g).eval ξ * (φ c).eval ξ)) MeasureTheory.volume (-1) 1 :=
          fun c ↦ (continuous_const.mul ((continuous_poly_eval (φ g)).mul
            (continuous_poly_eval (φ c)))).intervalIntegrable _ _
        rw [h1, intervalIntegral_finset_sum fun c _ ↦ hint c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, dgMassMatrix_apply]; ring
      exact_mod_cast hreal
    rw [← mul_assoc, hM_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  simp_rw [hres]
  have hmul := congrFun (complex_map_inv_mul_mulVec hM
    (fun c : Fin M ↦ (constCoeff c : ℂ) * ((J_S.map (algebraMap ℝ ℂ)) *ᵥ v) b)) a
  simpa only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap] using hmul

/-- Every eigenvalue `μ` of `J_S` is an exact eigenvalue of `semiDiscreteD ... 0` at `kh = 0`
whenever the basis represents `1` (`siam_tf_hdg_paper.tex:254`). -/
theorem semiDiscreteD_eigenvalue_zero_kh {M B : ℕ} {h : ℝ} {φ : Fin M → ℝ[X]}
    (hM : IsUnit (dgMassMatrix h φ)) (J_A J_S : Matrix (Fin B) (Fin B) ℝ) (tau : Fin B → ℝ)
    (constCoeff : Fin M → ℝ) (hconst : (∑ c : Fin M, constCoeff c • φ c) = 1)
    {μ : ℂ} {v : Fin B → ℂ} (hv : v ≠ 0) (heig : (J_S.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    ∃ w : Fin M × Fin B → ℂ, w ≠ 0 ∧ semiDiscreteD M B h φ J_A J_S tau 0 *ᵥ w = μ • w := by
  refine ⟨fun p ↦ (constCoeff p.1 : ℂ) * v p.2, ?_, ?_⟩
  · intro hw; have hcoeff0 : constCoeff = 0 := by
      ext c; by_contra hc; apply hv; ext b
      exact (mul_eq_zero.mp (congrFun hw (c, b))).resolve_left (Complex.ofReal_ne_zero.mpr hc)
    rw [hcoeff0] at hconst; simp at hconst
  · ext ⟨a, b⟩; rw [semiDiscreteD_constMode_zero_kh hM J_A J_S tau constCoeff hconst v a b, heig]
    simp [Pi.smul_apply, smul_eq_mul]; ring

/-- **Degree-0 (`N = 0, M = 1`) scalar stability eigencurve**: for constant basis `φ 0 = 1`,
`B = 1`, and scalar `jA, jS, τ`, the unique entry (and exact eigenvalue) of `semiDiscreteD` is
`jS - (τ / h) * (1 - cos kh) - i * (jA / h) * sin kh`. -/
theorem semiDiscreteD_scalarOrderZero_entry {h : ℝ} (hh : h ≠ 0) (jA jS τ kh : ℝ) :
    semiDiscreteD 1 1 h (fun _ ↦ 1) (Matrix.of fun _ _ ↦ jA) (Matrix.of fun _ _ ↦ jS)
        (fun _ ↦ τ) kh (0, 0) (0, 0) =
      (jS : ℂ) - ((τ / h : ℝ) : ℂ) * (1 - (Real.cos kh : ℂ)) -
        Complex.I * (((jA / h : ℝ) : ℂ) * (Real.sin kh : ℂ)) := by
  have hM : dgMassMatrix h (fun _ : Fin 1 ↦ (1 : ℝ[X])) = Matrix.of fun _ _ ↦ h := by
    ext a b; fin_cases a; fin_cases b; simp [dgMassMatrix_apply]; ring
  have hMinv : (dgMassMatrix h (fun _ : Fin 1 ↦ (1 : ℝ[X])))⁻¹ 0 0 = h⁻¹ := by
    have hinv : (dgMassMatrix h (fun _ : Fin 1 ↦ (1 : ℝ[X])))⁻¹ = Matrix.of fun _ _ ↦ h⁻¹ := by
      rw [hM]; apply Matrix.inv_eq_left_inv
      ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, inv_mul_cancel₀ hh]
    rw [hinv]; rfl
  have hTrig := exp_I_mul_ofReal kh
  simp only [semiDiscreteD_apply, dgAdvectionMatrix_apply, Polynomial.derivative_one,
    Polynomial.eval_zero, mul_zero, intervalIntegral.integral_zero, Finset.sum_const_zero,
    ↓reduceIte, dgDissLift_def, dgFluxLift_def, dgLiftLeft_apply, dgLiftRight_apply,
    Polynomial.eval_one, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hMinv, hTrig.1, hTrig.2]
  push_cast; ring

private lemma semiDiscreteD_scalarOrderZero_eq {h : ℝ} (hh : h ≠ 0) (jA jS τ kh : ℝ) :
    semiDiscreteD 1 1 h (fun _ ↦ 1) (Matrix.of fun _ _ ↦ jA) (Matrix.of fun _ _ ↦ jS)
        (fun _ ↦ τ) kh (0, 0) (0, 0) =
      ((jS - (τ / h) * (1 - Real.cos kh) : ℝ) : ℂ) -
        Complex.I * (((jA / h) * Real.sin kh : ℝ) : ℂ) := by
  rw [semiDiscreteD_scalarOrderZero_entry hh jA jS τ kh]; push_cast; ring

/-- Real part of the degree-0 scalar stability eigencurve. -/
theorem semiDiscreteD_scalarOrderZero_re {h : ℝ} (hh : h ≠ 0) (jA jS τ kh : ℝ) :
    (semiDiscreteD 1 1 h (fun _ ↦ 1) (Matrix.of fun _ _ ↦ jA) (Matrix.of fun _ _ ↦ jS)
        (fun _ ↦ τ) kh (0, 0) (0, 0)).re = jS - (τ / h) * (1 - Real.cos kh) := by
  rw [semiDiscreteD_scalarOrderZero_eq hh jA jS τ kh]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]

/-- Imaginary part of the degree-0 scalar stability eigencurve. -/
theorem semiDiscreteD_scalarOrderZero_im {h : ℝ} (hh : h ≠ 0) (jA jS τ kh : ℝ) :
    (semiDiscreteD 1 1 h (fun _ ↦ 1) (Matrix.of fun _ _ ↦ jA) (Matrix.of fun _ _ ↦ jS)
        (fun _ ↦ τ) kh (0, 0) (0, 0)).im = -(jA / h) * Real.sin kh := by
  rw [semiDiscreteD_scalarOrderZero_eq hh jA jS τ kh]
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add, zero_sub]; ring

/-- For `h > 0` and `τ ≥ 0`, Rusanov dissipation ensures `Re(λ(kh)) ≤ jS`, with `Re(λ(kh)) ≤ 0`
and `Re(λ(0)) = 0` when `jS = 0` (`siam_tf_hdg_paper.tex:251, 254`). -/
theorem semiDiscreteD_scalarOrderZero_re_le {h : ℝ} (hh : 0 < h) {τ : ℝ} (hτ : 0 ≤ τ)
    (jA jS kh : ℝ) :
    (semiDiscreteD 1 1 h (fun _ ↦ 1) (Matrix.of fun _ _ ↦ jA) (Matrix.of fun _ _ ↦ jS)
        (fun _ ↦ τ) kh (0, 0) (0, 0)).re ≤ jS ∧
      (semiDiscreteD 1 1 h (fun _ ↦ 1) (Matrix.of fun _ _ ↦ jA) (Matrix.of fun _ _ ↦ 0)
          (fun _ ↦ τ) 0 (0, 0) (0, 0)).re = 0 := by
  rw [semiDiscreteD_scalarOrderZero_re hh.ne' jA jS τ kh,
    semiDiscreteD_scalarOrderZero_re hh.ne' jA 0 τ 0]
  exact ⟨sub_le_self _ (mul_nonneg (div_nonneg hτ hh.le) (sub_nonneg.mpr (Real.cos_le_one kh))),
    by simp⟩

end StabilityAndErratum

end

end

end Papers.arxiv_2405_02182
