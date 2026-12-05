module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v1),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimItoExt
public import Papers.arxiv_2407_06378.UnconditionalEntropy
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.BrownianMotion.QuadraticVariation

/-!
# Exact Trajectory Entropy Production Along Homodyne Quantum Trajectories

Formalization of the main trajectory entropy production theorem (`thm:main`, `eq:SME`, `eq:dS`)
and exact spectral-Hessian formulation of John E. Gough and Nina H. Amini, *An Exact Formula
for Quantum Entropy Production along Quantum Trajectories* (`arXiv:2407.06378v1`):

- **Homodyne SME & exact entropy production (`main.tex`, ll. 117–155, 174)**:
  `innovationDiffOp`, `exactEntropyProd` (always nonpositive for faithful states, reducing to
  $-2\eta\,\mathrm{Var}_\rho(L)$ when self-adjoint $L$ commutes with $\rho$, and nonzero for mixed
  $\rho = \tfrac{1}{2} I_2$, $L = \sigma_z$), `IsHomodyneSME`,
  `ito_formula_vonNeumannEntropy_homodyneSME`,
  `ito_formula_vonNeumannEntropy_homodyneSME_of_continuous`,
  `ito_formula_vonNeumannEntropy_homodyneSME_of_eta_zero`, the missing-$\sqrt{\eta}$ disproof
  `not_printed_eq_dS_diffusion_of_eta_zero` at $\eta = 0$, and the non-commuting faithful witness
  `exists_nontrivial_stochastic_homodyneSME`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder NNReal ENNReal Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2407_06378

/-! ### Section 1: Homodyne Innovation Operator and Exact Entropy Production -/

section ExactEntropyProduction

/-- Homodyne innovation diffusion matrix
$\sqrt{\eta}(L\rho + \rho L^\ast - \lambda_\rho \rho)$. -/
def innovationDiffOp {s : Type*} [Fintype s] (η : ℝ) (L ρ : Matrix s s ℂ) : Matrix s s ℂ :=
  (Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)

theorem innovationDiffOp_def {s : Type*} [Fintype s] (η : ℝ) (L ρ : Matrix s s ℂ) :
    innovationDiffOp η L ρ =
      (Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) := by
  rfl

@[simp, grind =] theorem innovationDiffOp_apply {s : Type*} [Fintype s]
    (η : ℝ) (L ρ : Matrix s s ℂ) (i j : s) :
    innovationDiffOp η L ρ i j =
      (Real.sqrt η : ℂ) * ((L * ρ + ρ * Lᴴ) i j - (homodyneSignal L ρ : ℂ) * ρ i j) := by
  rfl

theorem innovationDiffOp_of_nonpos {s : Type*} [Fintype s] {η : ℝ} (hη : η ≤ 0)
    (L ρ : Matrix s s ℂ) : innovationDiffOp η L ρ = 0 := by
  rw [innovationDiffOp_def, Real.sqrt_eq_zero_of_nonpos hη, Complex.ofReal_zero, zero_smul]

theorem innovationDiffOp_zero_eta {s : Type*} [Fintype s] (L ρ : Matrix s s ℂ) :
    innovationDiffOp 0 L ρ = 0 :=
  innovationDiffOp_of_nonpos le_rfl L ρ

theorem innovationDiffOp_eq_sqrt_smul {s : Type*} [Fintype s] (η : ℝ) (L ρ : Matrix s s ℂ) :
    innovationDiffOp η L ρ = Real.sqrt η • innovationDiffOp 1 L ρ := by
  rw [innovationDiffOp_def, innovationDiffOp_def, Real.sqrt_one, Complex.ofReal_one, one_smul]
  ext i j; simp [Complex.real_smul]

theorem isHermitian_innovationDiffOp {s : Type*} [Fintype s] (η : ℝ) (L : Matrix s s ℂ)
    {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) : (innovationDiffOp η L ρ).IsHermitian := by
  rw [Matrix.IsHermitian, innovationDiffOp_def, Matrix.conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hρ.eq, add_comm (ρ * Lᴴ)]

theorem trace_innovationDiffOp {s : Type*} [Fintype s] (η : ℝ) (L : Matrix s s ℂ)
    {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    (innovationDiffOp η L ρ).trace = 0 := by
  rw [innovationDiffOp_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm L ρ, ← Matrix.trace_add, ← Matrix.mul_add,
    trace_mul_add_conjTranspose_eq_homodyneSignal hρ L, Matrix.trace_smul, htr]
  simp

/-- Exact trajectory entropy production rate
$\Sigma_{\mathrm{exact}}(\rho) = \frac{1}{2} D^2 S(\rho)(D_\eta(\rho), D_\eta(\rho))$. -/
def exactEntropyProd {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L ρ : Matrix s s ℂ) : ℝ :=
  (1 / 2) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
    (hermProjCLM (innovationDiffOp η L ρ)) (hermProjCLM (innovationDiffOp η L ρ)))

theorem exactEntropyProd_def {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L ρ : Matrix s s ℂ) :
    exactEntropyProd η L ρ =
      (1 / 2) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
        (hermProjCLM (innovationDiffOp η L ρ)) (hermProjCLM (innovationDiffOp η L ρ))) := by
  rfl

theorem exactEntropyProd_eq_eta_mul {s : Type*} [Fintype s] [DecidableEq s]
    {η : ℝ} (hη : 0 ≤ η) (L ρ : Matrix s s ℂ) :
    exactEntropyProd η L ρ = η * exactEntropyProd 1 L ρ := by
  rw [exactEntropyProd_def, exactEntropyProd_def, innovationDiffOp_eq_sqrt_smul η L ρ]
  simp only [map_smul, smul_apply, RCLike.smul_re, ← mul_assoc, Real.mul_self_sqrt hη]
  ring

theorem exactEntropyProd_of_nonpos {s : Type*} [Fintype s] [DecidableEq s]
    {η : ℝ} (hη : η ≤ 0) (L ρ : Matrix s s ℂ) : exactEntropyProd η L ρ = 0 := by
  simp [exactEntropyProd_def, innovationDiffOp_of_nonpos hη]

@[simp, grind =] theorem exactEntropyProd_zero_eta {s : Type*} [Fintype s] [DecidableEq s]
    (L ρ : Matrix s s ℂ) : exactEntropyProd 0 L ρ = 0 :=
  exactEntropyProd_of_nonpos le_rfl L ρ

/-- Concavity nonpositivity: $\Sigma_{\mathrm{exact}}(\rho) \le 0$ for positive-definite $\rho$. -/
theorem exactEntropyProd_nonpos {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) :
    exactEntropyProd η L ρ ≤ 0 := by
  rw [exactEntropyProd_def]
  have hmem : hermProjCLM ρ ∈ posDefSA :=
    (mem_posDefSA (hermProjCLM ρ)).mpr (by rw [hermProjCLM_of_isHermitian hρ.isHermitian]; exact hρ)
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (re_traceSpectralHessianCLM_self_negMulLog_nonpos hmem _)

/-- Commuting self-adjoint $L$ variance identity: when $L = L^\ast$ commutes with faithful density
matrix $\rho$, $\Sigma_{\mathrm{exact}}(\rho) = -2\eta\,\mathrm{Var}_\rho(L)$. -/
theorem exactEntropyProd_of_commute_hermitian {s : Type*} [Fintype s] [DecidableEq s]
    {η : ℝ} (hη : 0 ≤ η) {L ρ : Matrix s s ℂ} (hL : L.IsHermitian) (hρ : ρ.IsDensityMatrix)
    (hρ_pd : ρ.PosDef) (hcomm : Commute L ρ) :
    exactEntropyProd η L ρ =
      -2 * η * RCLike.re (ρ * (L - (RCLike.re (ρ * L).trace : ℂ) • 1) ^ 2).trace := by
  rw [exactEntropyProd_eq_eta_mul hη, exactEntropyProd_def]
  set D := innovationDiffOp 1 L ρ
  have hD_herm : D.IsHermitian := isHermitian_innovationDiffOp 1 L hρ.isHermitian
  let D_sa : selfAdjoint (Matrix s s ℂ) := hermProjCLM D
  let ρ_sa : selfAdjoint (Matrix s s ℂ) := hermProjCLM ρ
  have hD_sa : (D_sa : Matrix s s ℂ) = D := hermProjCLM_of_isHermitian hD_herm
  have hρ_sa : (ρ_sa : Matrix s s ℂ) = ρ := hermProjCLM_of_isHermitian hρ.isHermitian
  have hlam : homodyneSignal L ρ = 2 * RCLike.re (ρ * L).trace := by
    rw [homodyneSignal_def, hL.eq, Matrix.mul_add, Matrix.trace_add, map_add, two_mul]
  let μ : ℝ := RCLike.re (ρ * L).trace
  have hD_eq : D = (2 : ℂ) • ((L - (μ : ℂ) • 1) * ρ) := by
    dsimp only [D]
    rw [innovationDiffOp_def, Real.sqrt_one, Complex.ofReal_one, one_smul, hL.eq, ← hcomm.eq,
      ← two_smul ℂ (L * ρ), hlam]
    ext i j; simp [μ, sub_mul, two_smul]; ring
  have hD_comm : Commute D ρ := by
    rw [hD_eq, Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    congr 1
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_assoc, hcomm.eq]
  set hH := hρ.isHermitian
  set U : Matrix s s ℂ := ↑hH.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : ρ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  let M : Matrix s s ℂ := Uᴴ * D * U
  have hM_comm : M * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * M := by
    dsimp only [M]
    calc Uᴴ * D * U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
        = Uᴴ * (D * ((U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) * U)) := by
          simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
      _ = Uᴴ * (ρ * D) * U := by
          rw [← hspec, ← hD_comm.eq]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ) * D) * U := by
          rw [← hspec]
      _ = (Uᴴ * U) * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (Uᴴ * D * U)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (Uᴴ * D * U) := by
          rw [hU2, Matrix.one_mul]
  have hM_zero {i j : s} (hij : hH.eigenvalues i ≠ hH.eigenvalues j) : M i j = 0 := by
    have hij' := congrArg (fun A : Matrix s s ℂ ↦ A i j) hM_comm
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij'
    have hdiff : ((hH.eigenvalues j : ℂ) - (hH.eigenvalues i : ℂ)) * M i j = 0 := by
      linear_combination hij'
    exact (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr (fun h ↦ hij (Complex.ofReal_injective h).symm))
  have hhess : RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog ρ_sa D_sa D_sa) =
      ∑ i : s, ∑ j : s, -(hH.eigenvalues i)⁻¹ * ‖M i j‖ ^ 2 := by
    have hρ_eig :
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr ρ_sa.2).eigenvalues = hH.eigenvalues := by
      congr! 2
    have hUeq : (↑(Matrix.isHermitian_iff_isSelfAdjoint.mpr ρ_sa.2).eigenvectorUnitary :
        Matrix s s ℂ) = U := by
      congr! 2
    rw [Matrix.re_traceSpectralHessianCLM_self_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hρ_eig, hUeq, hD_sa]
    change dslope (deriv Real.negMulLog) (hH.eigenvalues i) (hH.eigenvalues j) * ‖M i j‖ ^ 2 = _
    rcases eq_or_ne (hH.eigenvalues i) (hH.eigenvalues j) with hij | hij
    · rw [← hij, dslope_same]
      have hev : deriv Real.negMulLog =ᶠ[𝓝 (hH.eigenvalues i)] fun x ↦ -(1 + Real.log x) := by
        filter_upwards [isOpen_Ioi.mem_nhds (hρ_pd.eigenvalues_pos i)] with x hx
        exact (Real.deriv_negMulLog hx.ne').trans (by ring)
      rw [hev.deriv_eq, show deriv (fun x : ℝ ↦ -(1 + Real.log x)) (hH.eigenvalues i) =
          -(hH.eigenvalues i)⁻¹ by simp [Real.deriv_log]]
    · simp [hM_zero hij]
  have htr_inv : RCLike.re (cfc (fun x : ℝ ↦ -x⁻¹) ρ * D ^ 2).trace =
      ∑ i : s, ∑ j : s, -(hH.eigenvalues i)⁻¹ * ‖M i j‖ ^ 2 := by
    rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    have hsq : M * M = Uᴴ * D ^ 2 * U := by
      dsimp only [M]; rw [sq, Matrix.mul_assoc (Uᴴ * D) U, ← Matrix.mul_assoc U (Uᴴ * D),
        ← Matrix.mul_assoc U Uᴴ, hU1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have htr1 : (U * Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ -x⁻¹) ∘ hH.eigenvalues) * Uᴴ *
        D ^ 2).trace = (Matrix.diagonal (fun i ↦ ((-(hH.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
        (M * M)).trace := by
      rw [hsq, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]; rfl
    rw [htr1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hMh : M.IsHermitian := by
      dsimp only [M]; simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]
    rw [show ((-(hH.eigenvalues i)⁻¹ : ℝ) : ℂ) = RCLike.ofReal (-(hH.eigenvalues i)⁻¹) from rfl,
      RCLike.re_ofReal_mul, ← hMh.apply j i, RCLike.star_def, RCLike.mul_conj,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hcfc_inv : cfc (fun x : ℝ ↦ -x⁻¹) ρ = -ρ⁻¹ := by
    have hinv_r : ρ * (U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ)⁻¹)) * Uᴴ) = 1 := by
      conv_lhs => arg 1; rw [hspec]
      calc U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ)⁻¹)) * Uᴴ)
          = U * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ)⁻¹))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            exact congrArg (fun A ↦ U * A * Uᴴ) (congrArg Matrix.diagonal (funext fun i ↦
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ_pd.eigenvalues_pos i).ne')))
        _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
    rw [Matrix.inv_eq_right_inv hinv_r, hH.cfc_eq, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ← Matrix.neg_mul,
      ← Matrix.mul_neg, Matrix.diagonal_neg]
    exact congrArg (fun A ↦ U * A * Uᴴ) (congrArg Matrix.diagonal (funext fun i ↦ by simp))
  have hD_sq : -ρ⁻¹ * D ^ 2 = (-4 : ℂ) • (ρ * (L - (μ : ℂ) • 1) ^ 2) := by
    let B := L - (μ : ℂ) • 1
    have hD_B : D = (2 : ℂ) • (B * ρ) := hD_eq
    have hB_comm : Commute B ρ := by
      dsimp only [B]; simp only [Commute, SemiconjBy, sub_mul, mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcomm.eq]
    have hinv_mul : ρ⁻¹ * ρ = 1 :=
      Matrix.nonsing_inv_mul ρ ((Matrix.isUnit_iff_isUnit_det ρ).mp hρ_pd.isUnit)
    rw [hD_B, sq, smul_mul_smul_comm, show (2 : ℂ) * 2 = 4 by norm_num, Matrix.neg_mul,
      Matrix.mul_smul]
    calc -((4 : ℂ) • (ρ⁻¹ * (B * ρ * (B * ρ))))
        = (-4 : ℂ) • (ρ⁻¹ * (B * ρ * (B * ρ))) := (neg_smul (4 : ℂ) _).symm
      _ = (-4 : ℂ) • (ρ⁻¹ * (ρ * B * (B * ρ))) := by rw [hB_comm.eq]
      _ = (-4 : ℂ) • ((ρ⁻¹ * ρ) * (B * (B * ρ))) := by simp only [Matrix.mul_assoc]
      _ = (-4 : ℂ) • (ρ * B ^ 2) := by
          rw [hinv_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← sq, (hB_comm.pow_left 2).eq]
  have hfinal : RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog ρ_sa D_sa D_sa) =
      -4 * RCLike.re (ρ * (L - (μ : ℂ) • 1) ^ 2).trace := by
    rw [hhess, ← htr_inv, hcfc_inv, hD_sq, Matrix.trace_smul, smul_eq_mul,
      show (-4 : ℂ) = RCLike.ofReal (-4) by norm_num, RCLike.re_ofReal_mul]
  rw [hfinal]; ring

/-- Explicit `Fin 2` counterexample refuting the remark that $\Sigma(\hat{\rho})$ vanishes whenever
$\hat{\rho}$ is diagonal in the eigenbasis of a self-adjoint collapse operator $L$:
taking $\rho = \tfrac{1}{2} I_2$, $L = \sigma_z$, and $\eta = 1$ gives
$\Sigma_{\mathrm{exact}}(\rho) = -2 \neq 0$. -/
theorem exactEntropyProd_commuting_fin2_ne_zero :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let L : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
    L.IsHermitian ∧ ρ.IsDensityMatrix ∧ ρ.PosDef ∧ Commute L ρ ∧
      exactEntropyProd 1 L ρ = -2 ∧ exactEntropyProd 1 L ρ ≠ 0 := by
  intro ρ L
  have hL : L.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]
  have hρ_pd : ρ.PosDef := (Matrix.PosDef.one (n := Fin 2) (R := ℂ)).smul (by norm_num)
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ_pd.posSemidef, by
    simp [ρ, Matrix.trace_one, Fintype.card_fin]⟩
  have hcomm : Commute L ρ := by
    simp only [ρ, Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hμ : RCLike.re (ρ * L).trace = 0 := by
    simp [ρ, L, Matrix.trace_smul, TauCeti.trace_pauli]
  have hL2 : L * L = 1 := by
    simpa [L, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![0, 0, 1]
  have hexact : exactEntropyProd 1 L ρ = -2 := by
    rw [exactEntropyProd_of_commute_hermitian zero_le_one hL hρ hρ_pd hcomm, hμ,
      Complex.ofReal_zero, zero_smul, sub_zero, sq, hL2, Matrix.mul_one, hρ.re_trace]
    norm_num
  exact ⟨hL, hρ, hρ_pd, hcomm, hexact, by linarith⟩

end ExactEntropyProduction

/-! ### Section 2: Homodyne SME, Exact Entropy Production Formula, and Erratum Witness -/

section HomodyneSME

/-- Filtered continuous-time homodyne stochastic master equation (`eq:SME`) on `Matrix s s ℂ`:
$$d\hat{\rho}_t = \mathcal{L}^\star(\hat{\rho}_t)\,dt +
\sqrt{\eta}\,(L\hat{\rho}_t + \hat{\rho}_t L^\ast - \lambda_t \hat{\rho}_t)\,dI(t).$$ -/
structure IsHomodyneSME {s ι Ω : Type*} [Fintype s] [DecidableEq s] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : Matrix s s ℂ) (L_env : ι → Matrix s s ℂ) (L : Matrix s s ℂ) (η : ℝ)
    (ρhat₀ : Ω → Matrix s s ℂ) (ρhat : ℝ≥0 → Ω → Matrix s s ℂ) : Prop where
  hH : H.IsHermitian
  hη : η ∈ Set.Icc (0 : ℝ) 1
  ito : ProbabilityTheory.IsFiniteDimItoProcess hW ρhat₀
    (fun t ω ↦ Matrix.gklsGenerator H L_env (ρhat t ω))
    (fun t ω ↦ innovationDiffOp η L (ρhat t ω)) ρhat
  posDef_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ρhat t ω).PosDef
  isDensityMatrix_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ρhat t ω).IsDensityMatrix

@[simp, grind =] theorem isHomodyneSME_iff {s ι Ω : Type*} [Fintype s] [DecidableEq s]
    [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    {H : Matrix s s ℂ} {L_env : ι → Matrix s s ℂ} {L : Matrix s s ℂ} {η : ℝ}
    {ρhat₀ : Ω → Matrix s s ℂ} {ρhat : ℝ≥0 → Ω → Matrix s s ℂ} :
    IsHomodyneSME hW H L_env L η ρhat₀ ρhat ↔
      H.IsHermitian ∧ η ∈ Set.Icc (0 : ℝ) 1 ∧
      ProbabilityTheory.IsFiniteDimItoProcess hW ρhat₀
        (fun t ω ↦ Matrix.gklsGenerator H L_env (ρhat t ω))
        (fun t ω ↦ innovationDiffOp η L (ρhat t ω)) ρhat ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ρhat t ω).PosDef) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (ρhat t ω).IsDensityMatrix) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem fderiv_vonNeumannEntropyHerm_innovationDiffOp {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ_pd : ρ.PosDef)
    (hρ : ρ.IsDensityMatrix) :
    fderiv ℝ vonNeumannEntropyHerm ρ (innovationDiffOp η L ρ) =
      -(Real.sqrt η) * RCLike.re ((L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
        cfc Real.log ρ).trace := by
  rw [fderiv_vonNeumannEntropyHerm_of_trace_zero hρ_pd
      (isHermitian_innovationDiffOp η L hρ.isHermitian)
      (trace_innovationDiffOp η L hρ.isHermitian hρ.trace),
    innovationDiffOp_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← Complex.real_smul, RCLike.smul_re]
  ring

theorem ae_forall_fderiv_vonNeumannEntropyHerm_innovationDiffOp {s ι Ω : Type*} [Fintype s]
    [DecidableEq s] [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    {H : Matrix s s ℂ} {L_env : ι → Matrix s s ℂ} {L : Matrix s s ℂ} {η : ℝ}
    {ρhat₀ : Ω → Matrix s s ℂ} {ρhat : ℝ≥0 → Ω → Matrix s s ℂ}
    (hSME : IsHomodyneSME hW H L_env L η ρhat₀ ρhat) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      fderiv ℝ vonNeumannEntropyHerm (ProbabilityTheory.predictableLeftSample ρhat s ω)
          (innovationDiffOp η L (ρhat s ω)) =
        -(Real.sqrt η) * RCLike.re ((L * ρhat s ω + ρhat s ω * Lᴴ -
          (homodyneSignal L (ρhat s ω) : ℂ) • ρhat s ω) * cfc Real.log (ρhat s ω)).trace := by
  filter_upwards [hSME.ito.ae_continuous, hSME.posDef_ae, hSME.isDensityMatrix_ae]
    with ω hcω hpdω hdmω s
  rw [ProbabilityTheory.predictableLeftSample_eq_of_continuous hcω s]
  exact fderiv_vonNeumannEntropyHerm_innovationDiffOp η L (hpdω s) (hdmω s)

/-- **Theorem 1 (`thm:main`, `eq:dS`) — Exact trajectory entropy production formula**:
for any faithful density-valued homodyne SME solution $\hat{\rho}_t > 0$,
$$S(\hat{\rho}_t) = S(\hat{\rho}_0) + \int_0^t \bigl(-\mathrm{Re}\,\mathrm{tr}(\hat{\rho}_s
\mathcal{L}(\ln\hat{\rho}_s)) + \Sigma_{\mathrm{exact}}(\hat{\rho}_s)\bigr)\,ds
+ \int_0^t D S(\hat{\rho}_{s-})(D_\eta(\hat{\rho}_s))\,dI_s,$$
where the diffusion integrand agrees `P`-a.s. for all $s$ with
$-\sqrt{\eta}\,\mathrm{Re}\,\mathrm{tr}\bigl((L\hat{\rho}_s + \hat{\rho}_s L^\ast -
\lambda_s\hat{\rho}_s)\ln\hat{\rho}_s\bigr)$
(`ae_forall_fderiv_vonNeumannEntropyHerm_innovationDiffOp`). -/
theorem ito_formula_vonNeumannEntropy_homodyneSME {s ι Ω : Type*} [Fintype s] [DecidableEq s]
    [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : Matrix s s ℂ} {L_env : ι → Matrix s s ℂ} {L : Matrix s s ℂ} {η : ℝ}
    {ρhat₀ : Ω → Matrix s s ℂ} {ρhat : ℝ≥0 → Ω → Matrix s s ℂ}
    (hSME : IsHomodyneSME hW H L_env L η ρhat₀ ρhat) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (ρhat t ω).vonNeumannEntropy = (ρhat₀ ω).vonNeumannEntropy +
        (∫ s in Ioc 0 t, (-RCLike.re (ρhat s ω *
            heisenbergGKLS H L_env (cfc Real.log (ρhat s ω))).trace +
          exactEntropyProd η L (ρhat s ω)) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦
          fderiv ℝ vonNeumannEntropyHerm (ProbabilityTheory.predictableLeftSample ρhat s ω')
            (innovationDiffOp η L (ρhat s ω'))) t ω := by
  have hmem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ρhat t ω ∈ posDefHermSet :=
    hSME.posDef_ae.mono fun _ hω t ↦ mem_posDefHermSet_of_posDef (hω t)
  have hito := hSME.ito.ito_formula_contDiffOn hW_cont isOpen_posDefHermSet
    contDiffOn_vonNeumannEntropyHerm hmem
  filter_upwards [hito, hSME.ito.zero_ae_eq, hSME.posDef_ae, hSME.isDensityMatrix_ae]
    with ω hω h0 hpdω hdmω t
  have hS_t : vonNeumannEntropyHerm (ρhat t ω) = (ρhat t ω).vonNeumannEntropy :=
    vonNeumannEntropyHerm_of_isHermitian (hdmω t).isHermitian
  have hS_0 : vonNeumannEntropyHerm (ρhat₀ ω) = (ρhat₀ ω).vonNeumannEntropy :=
    vonNeumannEntropyHerm_of_isHermitian (h0 ▸ (hdmω 0).isHermitian)
  have hspec := hω t
  rw [hS_t, hS_0] at hspec
  refine hspec.trans (congrArg (fun v ↦ (ρhat₀ ω).vonNeumannEntropy + v + _)
    (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_))
  have hL_herm : (Matrix.gklsGenerator H L_env (ρhat s ω)).IsHermitian :=
    (Matrix.gklsGenerator_conjTranspose hSME.hH L_env (ρhat s ω)).symm.trans
      (congrArg (Matrix.gklsGenerator H L_env) (hdmω s).isHermitian.eq)
  rw [fderiv_vonNeumannEntropyHerm_of_trace_zero (hpdω s) hL_herm
      (Matrix.trace_gklsGenerator_apply H L_env (ρhat s ω)),
    trace_mul_heisenbergGKLS H L_env (ρhat s ω) (cfc Real.log (ρhat s ω)),
    fderiv2_vonNeumannEntropyHerm_of_posDef (hpdω s)]
  rfl

/-- Strongly predictable pathwise-continuous form of `ito_formula_vonNeumannEntropy_homodyneSME`
with the literal trace integrand inside `hW.localItoIntegral`. -/
theorem ito_formula_vonNeumannEntropy_homodyneSME_of_continuous {s ι Ω : Type*} [Fintype s]
    [DecidableEq s] [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : Matrix s s ℂ} {L_env : ι → Matrix s s ℂ} {L : Matrix s s ℂ} {η : ℝ}
    {ρhat₀ : Ω → Matrix s s ℂ} {ρhat : ℝ≥0 → Ω → Matrix s s ℂ}
    (hSME : IsHomodyneSME hW H L_env L η ρhat₀ ρhat)
    (hcX : ∀ ω, Continuous (fun t ↦ ρhat t ω))
    (hpd_all : ∀ t ω, (ρhat t ω).PosDef)
    (hdm_all : ∀ t ω, (ρhat t ω).IsDensityMatrix) :
    IsStronglyPredictable ℱ (fun s ω' ↦ -(Real.sqrt η) * RCLike.re ((L * ρhat s ω' +
        ρhat s ω' * Lᴴ - (homodyneSignal L (ρhat s ω') : ℂ) • ρhat s ω') *
      cfc Real.log (ρhat s ω')).trace) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (ρhat t ω).vonNeumannEntropy = (ρhat₀ ω).vonNeumannEntropy +
        (∫ s in Ioc 0 t, (-RCLike.re (ρhat s ω *
            heisenbergGKLS H L_env (cfc Real.log (ρhat s ω))).trace +
          exactEntropyProd η L (ρhat s ω)) ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ -(Real.sqrt η) * RCLike.re ((L * ρhat s ω' +
          ρhat s ω' * Lᴴ - (homodyneSignal L (ρhat s ω') : ℂ) • ρhat s ω') *
          cfc Real.log (ρhat s ω')).trace) t ω := by
  let G_fn : Matrix s s ℂ → ℝ := fun X ↦ fderiv ℝ vonNeumannEntropyHerm X (innovationDiffOp η L X)
  let G_proc : ℝ≥0 → Ω → ℝ := fun s ω' ↦ G_fn (ρhat s ω')
  let lit : ℝ≥0 → Ω → ℝ := fun s ω' ↦ -(Real.sqrt η) * RCLike.re ((L * ρhat s ω' +
    ρhat s ω' * Lᴴ - (homodyneSignal L (ρhat s ω') : ℂ) • ρhat s ω') *
    cfc Real.log (ρhat s ω')).trace
  have hG_eq_lit : G_proc = lit := funext₂ fun s ω' ↦
    fderiv_vonNeumannEntropyHerm_innovationDiffOp η L (hpd_all s ω') (hdm_all s ω')
  have hdf_cont : ContinuousOn (fderiv ℝ (vonNeumannEntropyHerm (s := s))) posDefHermSet :=
    (contDiffOn_vonNeumannEntropyHerm.continuousOn_fderivWithin
      isOpen_posDefHermSet.uniqueDiffOn (by norm_num)).congr
        fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm
  have hD_cont : Continuous (fun X : Matrix s s ℂ ↦ innovationDiffOp η L X) := by
    have hlam_cont : Continuous (fun X : Matrix s s ℂ ↦ homodyneSignal L X) := by
      simp_rw [homodyneSignal_def]
      have htr : Continuous (fun X : Matrix s s ℂ ↦ (X * (L + Lᴴ)).trace) := by
        unfold Matrix.trace; fun_prop
      exact Complex.continuous_re.comp htr
    simp_rw [innovationDiffOp_def]
    exact (continuous_const (y := (Real.sqrt η : ℂ))).smul
      (((continuous_const.matrix_mul continuous_id).add
        (continuous_id.matrix_mul continuous_const)).sub
        ((Complex.continuous_ofReal.comp hlam_cont).smul continuous_id))
  have hG_fn_cont : ContinuousOn G_fn posDefHermSet :=
    hdf_cont.clm_apply hD_cont.continuousOn
  have hG_ad : Adapted ℱ G_proc := hSME.ito.adapted_comp_continuousOn isOpen_posDefHermSet
    hG_fn_cont (fun t ω ↦ mem_posDefHermSet_of_posDef (hpd_all t ω))
  have hG_pred : IsStronglyPredictable ℱ G_proc :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦ (hG_ad t).stronglyMeasurable)
      fun ω ↦ hG_fn_cont.comp_continuous (hcX ω) fun t ↦ mem_posDefHermSet_of_posDef (hpd_all t ω)
  have hlit_pred : IsStronglyPredictable ℱ lit := hG_eq_lit ▸ hG_pred
  have hito := hSME.ito.ito_formula_contDiffOn_predictable hW_cont isOpen_posDefHermSet
    contDiffOn_vonNeumannEntropyHerm
    (.of_forall fun ω t ↦ mem_posDefHermSet_of_posDef (hpd_all t ω)) hG_pred
  refine ⟨hlit_pred, ?_⟩
  filter_upwards [hito, hSME.ito.zero_ae_eq] with ω hω h0 t
  have hS_t : vonNeumannEntropyHerm (ρhat t ω) = (ρhat t ω).vonNeumannEntropy :=
    vonNeumannEntropyHerm_of_isHermitian (hdm_all t ω).isHermitian
  have hS_0 : vonNeumannEntropyHerm (ρhat₀ ω) = (ρhat₀ ω).vonNeumannEntropy :=
    vonNeumannEntropyHerm_of_isHermitian (h0 ▸ (hdm_all 0 ω).isHermitian)
  have hspec := hω t
  rw [hS_t, hS_0, show (fun s ω' ↦
    fderiv ℝ vonNeumannEntropyHerm (ρhat s ω') (innovationDiffOp η L (ρhat s ω'))) =
      lit from hG_eq_lit] at hspec
  refine hspec.trans (congrArg (fun v ↦ (ρhat₀ ω).vonNeumannEntropy + v + _)
    (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_))
  have hL_herm : (Matrix.gklsGenerator H L_env (ρhat s ω)).IsHermitian :=
    (Matrix.gklsGenerator_conjTranspose hSME.hH L_env (ρhat s ω)).symm.trans
      (congrArg (Matrix.gklsGenerator H L_env) (hdm_all s ω).isHermitian.eq)
  rw [fderiv_vonNeumannEntropyHerm_of_trace_zero (hpd_all s ω) hL_herm
      (Matrix.trace_gklsGenerator_apply H L_env (ρhat s ω)),
    trace_mul_heisenbergGKLS H L_env (ρhat s ω) (cfc Real.log (ρhat s ω)),
    fderiv2_vonNeumannEntropyHerm_of_posDef (hpd_all s ω)]
  rfl

/-- Unmonitored ($\eta = 0$) specialization of `ito_formula_vonNeumannEntropy_homodyneSME`:
the stochastic integral and $\Sigma_{\mathrm{exact}}$ vanish identically. -/
theorem ito_formula_vonNeumannEntropy_homodyneSME_of_eta_zero {s ι Ω : Type*} [Fintype s]
    [DecidableEq s] [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P}
    (hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : Matrix s s ℂ} {L_env : ι → Matrix s s ℂ} {L : Matrix s s ℂ}
    {ρhat₀ : Ω → Matrix s s ℂ} {ρhat : ℝ≥0 → Ω → Matrix s s ℂ}
    (hSME : IsHomodyneSME hW H L_env L 0 ρhat₀ ρhat) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (ρhat t ω).vonNeumannEntropy = (ρhat₀ ω).vonNeumannEntropy +
        ∫ s in Ioc 0 t,
          -RCLike.re (ρhat s ω * heisenbergGKLS H L_env (cfc Real.log (ρhat s ω))).trace
          ∂nnvolume := by
  have hdiff0 : (fun (s : ℝ≥0) (ω' : Ω) ↦
      fderiv ℝ vonNeumannEntropyHerm (ProbabilityTheory.predictableLeftSample ρhat s ω')
        (innovationDiffOp 0 L (ρhat s ω'))) = 0 := by
    ext s ω'; simp [innovationDiffOp_zero_eta]
  filter_upwards [ito_formula_vonNeumannEntropy_homodyneSME hW_cont hSME,
    hW.localItoIntegral_zero_indist hW_cont] with ω hω hz t
  have h1 := hω t
  rw [hdiff0] at h1
  have hz_t : hW.localItoIntegral 0 t ω = 0 := hz t
  rw [hz_t, add_zero] at h1
  simpa [exactEntropyProd_zero_eta] using h1

private lemma cfc_diagonal_ofReal {s : Type*} [Fintype s] [DecidableEq s]
    (a : s → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (a i : ℂ)) = Matrix.diagonal (fun i ↦ (f (a i) : ℂ)) := by
  have hD : (Matrix.diagonal fun i : s ↦ (a i : ℂ)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun s ℂ).toBasis.ext fun j ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis]
  have hact (w : s → ℂ) : (Matrix.diagonal w).toEuclideanLin (EuclideanSpace.basisFun s ℂ j) =
      (w j) • (EuclideanSpace.basisFun s ℂ j) := by
    ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases h : i = j <;> simp [h]
  have heig : (Matrix.diagonal fun i : s ↦ (a i : ℂ)).toEuclideanLin
      (EuclideanSpace.basisFun s ℂ j) =
      ((a j : ℝ) • (EuclideanSpace.basisFun s ℂ j)) := by
    rw [hact]
    ext i
    simp [Complex.real_smul, eq_comm]
  simpa [Complex.real_smul] using
    (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig).trans
      (hact (fun i ↦ (f (a i) : ℂ))).symm

/-- **Erratum #1 disproof (`eq:dS`)**: at $\eta = 0 \in [0, 1]$ with $H = 0$, $L = \sigma_z$, and
constant density matrix $\hat{\rho}_t = \mathrm{diag}(2/3, 1/3)$ on Wiener space, `IsHomodyneSME`
holds (`dS(\hat{\rho}_t) = 0`), whereas the printed `dI` coefficient (which omits $\sqrt{\eta}$) is
$-\tfrac{8}{9}\ln 2 \neq 0$, refuting the literal printed `eq:dS`. -/
theorem not_printed_eq_dS_diffusion_of_eta_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (H : Matrix (Fin 2) (Fin 2) ℂ) (L_env : Unit → Matrix (Fin 2) (Fin 2) ℂ)
      (L : Matrix (Fin 2) (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ),
      IsHomodyneSME hW H L_env L 0 (fun _ ↦ ρ₀) (fun _ _ ↦ ρ₀) ∧
      -RCLike.re ((L * ρ₀ + ρ₀ * Lᴴ - (homodyneSignal L ρ₀ : ℂ) • ρ₀) *
        cfc Real.log ρ₀).trace = -(8 / 9 : ℝ) * Real.log 2 ∧
      -(8 / 9 : ℝ) * Real.log 2 ≠ 0 ∧
      ¬ (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ρ₀.vonNeumannEntropy = ρ₀.vonNeumannEntropy +
          (∫ _ in Ioc 0 t, (-RCLike.re (ρ₀ * heisenbergGKLS H L_env (cfc Real.log ρ₀)).trace +
            exactEntropyProd 0 L ρ₀) ∂nnvolume) +
          hW.localItoIntegral (fun _ _ ↦ -RCLike.re ((L * ρ₀ + ρ₀ * Lᴴ -
            (homodyneSignal L ρ₀ : ℂ) • ρ₀) * cfc Real.log ρ₀).trace) t ω) := by
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let P := stdWienerInfinitePi
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  let H : Matrix (Fin 2) (Fin 2) ℂ := 0
  let L : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
  let L_env : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ L
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ)]
  have hL_herm : L.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]
  have hL_diag : L = Matrix.diagonal ![(1 : ℂ), -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, TauCeti.pauli_apply]
  have hρ₀_pd : ρ₀.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have hρ₀_dm : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ₀_pd.posSemidef, by
    simp [ρ₀, Matrix.trace, Fin.sum_univ_two]; norm_num⟩
  have hgkls : Matrix.gklsGenerator H L_env ρ₀ = 0 := by
    rw [Matrix.gklsGenerator_apply, Fintype.sum_unique, show L_env () = L from rfl, hL_herm.eq,
      hL_diag]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, ρ₀, Matrix.diagonal_mul_diagonal] <;> norm_num
  have h_ito : ProbabilityTheory.IsFiniteDimItoProcess hW (fun _ ↦ ρ₀)
      (fun _ _ ↦ Matrix.gklsGenerator H L_env ρ₀) (fun _ _ ↦ innovationDiffOp 0 L ρ₀)
      (fun _ _ ↦ ρ₀) := by
    rw [hgkls, innovationDiffOp_zero_eta]
    exact ProbabilityTheory.IsFiniteDimItoProcess.const_det hcW ρ₀
  have hSME : IsHomodyneSME hW H L_env L 0 (fun _ ↦ ρ₀) (fun _ _ ↦ ρ₀) :=
    ⟨Matrix.isHermitian_zero, ⟨le_rfl, zero_le_one⟩, h_ito, .of_forall fun _ _ ↦ hρ₀_pd,
      .of_forall fun _ _ ↦ hρ₀_dm⟩
  have hlam : homodyneSignal L ρ₀ = 2 / 3 := by
    rw [homodyneSignal_def, hL_herm.eq]
    have htr : (ρ₀ * (L + L)).trace = (2 / 3 : ℂ) := by
      norm_num [L, ρ₀, TauCeti.pauli_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    rw [htr]; norm_num
  have hcfc_log : cfc Real.log ρ₀ = Matrix.diagonal (fun i : Fin 2 ↦
      ((Real.log (if i = 0 then (2 / 3 : ℝ) else 1 / 3) : ℝ) : ℂ)) := by
    have hdiag_eq : ρ₀ = Matrix.diagonal (fun i : Fin 2 ↦
        ((if i = 0 then (2 / 3 : ℝ) else 1 / 3 : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀]
    rw [hdiag_eq, cfc_diagonal_ofReal]
  have hcoeff : -RCLike.re ((L * ρ₀ + ρ₀ * Lᴴ - (homodyneSignal L ρ₀ : ℂ) • ρ₀) *
      cfc Real.log ρ₀).trace = -(8 / 9 : ℝ) * Real.log 2 := by
    rw [hlam, hL_herm.eq, hL_diag, hcfc_log]
    have hleft : Matrix.diagonal ![(1 : ℂ), -1] * ρ₀ + ρ₀ * Matrix.diagonal ![(1 : ℂ), -1] -
        ((2 / 3 : ℝ) : ℂ) • ρ₀ = Matrix.diagonal ![(8 / 9 : ℂ), -(8 / 9 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ρ₀, Matrix.diagonal_mul_diagonal] <;> norm_num
    have hmat : (Matrix.diagonal ![(1 : ℂ), -1] * ρ₀ + ρ₀ * Matrix.diagonal ![(1 : ℂ), -1] -
        ((2 / 3 : ℝ) : ℂ) • ρ₀) *
        Matrix.diagonal (fun i : Fin 2 ↦
          ((Real.log (if i = 0 then (2 / 3 : ℝ) else 1 / 3) : ℝ) : ℂ)) =
        Matrix.diagonal ![(8 / 9 : ℂ) * (Real.log (2 / 3) : ℂ),
          -(8 / 9 : ℂ) * (Real.log (1 / 3) : ℂ)] := by
      rw [hleft, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmat]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add, RCLike.re_eq_complex_re]
    norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]; ring
  have hc_ne : -(8 / 9 : ℝ) * Real.log 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.log_pos one_lt_two).ne'
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, P, inferInstance, ℱ, gluedWienerProcess, hW,
    H, L_env, L, ρ₀, hSME, hcoeff, hc_ne, fun hfalse ↦ ?_⟩
  have hheis : heisenbergGKLS H L_env (cfc Real.log ρ₀) = 0 := by
    rw [heisenbergGKLS_apply, Fintype.sum_unique, hcfc_log]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, L_env, L, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hconst_int := hW.localItoIntegral_const_indist hcW
    (ξ := fun _ ↦ -(8 / 9 : ℝ) * Real.log 2) stronglyMeasurable_const
  have hW1_ae_zero : ∀ᵐ ω ∂P, gluedWienerProcess 1 ω - gluedWienerProcess 0 ω = 0 := by
    filter_upwards [hfalse, hconst_int.ae_eq_eval 1] with ω hω hI
    have h1 := hω 1
    rw [hcoeff, hheis, Matrix.mul_zero, Matrix.trace_zero, map_zero, neg_zero,
      exactEntropyProd_zero_eta, zero_add, MeasureTheory.integral_zero, add_zero] at h1
    change ρ₀.vonNeumannEntropy = ρ₀.vonNeumannEntropy +
      hW.localItoIntegral (fun _ _ ↦ -(8 / 9 : ℝ) * Real.log 2) 1 ω at h1
    rw [hI] at h1
    have hmul0 : -(8 / 9 : ℝ) * Real.log 2 *
        (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hc_ne
  have hsq_int := hW.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le_one : (0 : ℝ≥0) ≤ 1)
  have hsq_zero : ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae (hW1_ae_zero.mono fun ω h0 ↦ ?_)
    simp [gluedWienerProcess_zero] at h0
    simp [h0]
  rw [hsq_zero] at hsq_int
  norm_num at hsq_int

private lemma matrix_exp_I_smul_pauli_x (θ : ℝ) :
    NormedSpace.exp ((Complex.I * θ) • TauCeti.pauli ![1, 0, 0]) =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * Real.sin θ : ℂ) • TauCeti.pauli ![1, 0, 0] := by
  let : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.l2OpNormedAlgebraReal
  let sx := TauCeti.pauli ![1, 0, 0]
  have hsx2 : sx * sx = 1 := by
    simpa [sx, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![1, 0, 0]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • sx
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ↦ (Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t : ℂ) • sx
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ NormedSpace.exp ((-t) • A) * C t
  have hC_deriv (t : ℝ) :
      HasDerivAt C ((-(Real.sin t : ℂ) : ℂ) • 1 + (Complex.I * Real.cos t : ℂ) • sx) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin t : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.sin u : ℂ))
        (Complex.I * (Real.cos t : ℂ)) t :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).const_mul
        Complex.I).congr_deriv (by simp)
    exact (h1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add (h2.smul_const sx)
  have hexp_deriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • A))
      (NormedSpace.exp ((-t) • A) * (-A)) t := by
    have h0 := (hasDerivAt_exp_smul_const A (-t)).scomp t (hasDerivAt_id t).neg
    exact h0.congr_deriv (by simp [neg_smul])
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    refine ((hexp_deriv t).mul (hC_deriv t)).congr_deriv ?_
    rw [Matrix.mul_assoc]
    have hAC : (-A) * C t + ((-(Real.sin t : ℂ) : ℂ) • 1 +
        (Complex.I * Real.cos t : ℂ) • sx) = 0 := by
      dsimp only [A, C]
      rw [neg_smul, neg_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm,
        Matrix.mul_one, hsx2]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]
    rw [← Matrix.mul_add, hAC, Matrix.mul_zero]
  have hg_const : ∀ t : ℝ, g t = 1 := fun t ↦ by
    have h0 : g t = g 0 := convex_univ.is_const_of_fderivWithin_eq_zero
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [fderivWithin_univ, (hg_deriv u).hasFDerivAt.fderiv]; simp)
      (Set.mem_univ t) (Set.mem_univ 0)
    simpa [g, C, NormedSpace.exp_zero] using h0
  have hunit : NormedSpace.exp (θ • A) * NormedSpace.exp ((-θ) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hmul := congrArg (NormedSpace.exp (θ • A) * ·) (hg_const θ)
  dsimp only [g] at hmul
  rw [← Matrix.mul_assoc, hunit, Matrix.one_mul, Matrix.mul_one] at hmul
  have hsmul : (Complex.I * θ) • sx = θ • A := by
    dsimp only [A]; ext i j; simp; ring
  exact hsmul ▸ hmul.symm

private lemma pos_measure_gaussian_Ioo {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1) (Set.Ioo a b) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
  refine setLIntegral_pos_iff (measurable_gaussianPDFReal 0 1).ennreal_ofReal |>.mpr ?_
  have hsub : Set.Ioo a b ⊆
      (Function.support fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) ∩ Set.Ioo a b :=
    fun x hx ↦ ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero)), hx⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

/-- **Genuine non-commuting faithful stochastic `IsHomodyneSME` witness**:
with $\eta = 1$, $H = \tfrac{1}{2}\sigma_x$, $L = i\sigma_x + \tfrac{1}{2} I_2$, and
$\rho_0 = \mathrm{diag}(3/7, 4/7)$, the unitary-rotated state
$\hat{\rho}_t(\omega) = e^{i W_t(\omega)\sigma_x}\rho_0 e^{-i W_t(\omega)\sigma_x}$ satisfies
`IsHomodyneSME`, `[L, \hat{\rho}_0] \neq 0`, $\lambda_t = 1$, constant entropy
$S(\hat{\rho}_t) = S(\rho_0)$, and $P(\{\omega \mid \hat{\rho}_1(\omega) \neq \rho_0\}) > 0$. -/
theorem exists_nontrivial_stochastic_homodyneSME :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (H L ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ρhat : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℂ),
      IsHomodyneSME hW H (fun _ : Unit ↦ L) L 1 (fun _ ↦ ρ₀) ρhat ∧
      (¬ Commute L ρ₀) ∧
      (∀ t ω, homodyneSignal L (ρhat t ω) = 1) ∧
      (∀ t ω, (ρhat t ω).vonNeumannEntropy = ρ₀.vonNeumannEntropy) ∧
      0 < P {ω | ρhat 1 ω ≠ ρ₀} := by
  have hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let P := stdWienerInfinitePi
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hcW_ae : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) := .of_forall hcW
  let sx : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  have hsx_herm : sx.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]
  have hsx2 : sx * sx = 1 := by
    simpa [sx, dotProduct, Fin.sum_univ_three] using TauCeti.pauli_mul_self ![1, 0, 0]
  let H : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • sx
  let L : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • sx + (1 / 2 : ℂ) • 1
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 7 : ℂ), (4 / 7 : ℂ)]
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
    NormedSpace.exp ((Complex.I * θ) • sx)
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦ U θ * ρ₀ * U (-θ)
  let ρhat : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t ω ↦ F (gluedWienerProcess t ω)
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsx_herm.eq]
    ext i j; simp [H]
  have hρ₀_pd : ρ₀.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have hρ₀_dm : ρ₀.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr ⟨hρ₀_pd.posSemidef, by
    simp [ρ₀, Matrix.trace, Fin.sum_univ_two]; norm_num⟩
  have hU_exp (θ : ℝ) : U θ = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ : ℂ) • sx :=
    matrix_exp_I_smul_pauli_x θ
  have hU_adj (θ : ℝ) : (U θ)ᴴ = U (-θ) := by
    rw [hU_exp θ, hU_exp (-θ), Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hsx_herm.eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RCLike.star_def, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hU_unit (θ : ℝ) : U (-θ) * U θ = 1 := by
    rw [hU_exp θ, hU_exp (-θ), Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hsx2]
    have hc1 : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
        (Complex.I * -(Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) = 1 := by
      calc (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
            (Complex.I * -(Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))
          = (Real.cos θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 := by ring
        _ = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq θ]; norm_num
    have hc2 : (Real.cos θ : ℂ) * (Complex.I * (Real.sin θ : ℂ)) +
        (Complex.I * -(Real.sin θ : ℂ)) * (Real.cos θ : ℂ) = 0 := by ring
    have hrearr :
        ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.cos θ : ℂ) * (Complex.I * (Real.sin θ : ℂ))) • sx +
          (((Complex.I * -(Real.sin θ : ℂ)) * (Real.cos θ : ℂ)) • sx +
          ((Complex.I * -(Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
            (Complex.I * -(Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((Real.cos θ : ℂ) * (Complex.I * (Real.sin θ : ℂ)) +
            (Complex.I * -(Real.sin θ : ℂ)) * (Real.cos θ : ℂ)) • sx := by
      simp only [add_smul]; abel
    rw [hrearr, hc1, hc2, one_smul, zero_smul, add_zero]
  have hU_unit' (θ : ℝ) : U θ * U (-θ) = 1 := by simpa [neg_neg] using hU_unit (-θ)
  have hF_dm (θ : ℝ) : (F θ).IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · rw [show F θ = (U θ) * ρ₀ * (U θ)ᴴ from by rw [hU_adj]]
      exact hρ₀_pd.posSemidef.mul_mul_conjTranspose_same (U θ)
    · rw [show F θ = (U θ) * ρ₀ * (U θ)ᴴ from by rw [hU_adj],
        Matrix.trace_conj_of_conjTranspose_mul_self (by rw [hU_adj]; exact hU_unit θ),
        hρ₀_dm.trace]
  have hF_pd (θ : ℝ) : (F θ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (hF_dm θ).isHermitian fun x hx ↦ ?_
    have hy : U (-θ) *ᵥ x ≠ 0 := fun hz ↦ hx <| by
      have := congrArg (fun v ↦ U θ *ᵥ v) hz
      rwa [Matrix.mulVec_mulVec, hU_unit' θ, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hdot : star x ⬝ᵥ F θ *ᵥ x = star (U (-θ) *ᵥ x) ⬝ᵥ ρ₀ *ᵥ (U (-θ) *ᵥ x) := by
      rw [show F θ = U θ * ρ₀ * (U θ)ᴴ from by rw [hU_adj], Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.conjTranspose_conjTranspose (U θ), Matrix.vecMul_conjTranspose, star_star,
        hU_adj, Matrix.conjTranspose_conjTranspose]
    rw [hdot]; exact hρ₀_pd.dotProduct_mulVec_pos hy
  have hlam (θ : ℝ) : homodyneSignal L (F θ) = 1 := by
    have hLL : L + Lᴴ = 1 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hsx_herm.eq, Matrix.conjTranspose_one]
      ext i j; simp [L]; ring
    rw [homodyneSignal_def, hLL, Matrix.mul_one, (hF_dm θ).trace, RCLike.one_re]
  have hF_deriv1 (θ : ℝ) : HasDerivAt F (innovationDiffOp 1 L (F θ)) θ := by
    have hU_d (t : ℝ) : HasDerivAt U (Complex.I • (sx * U t)) t := by
      have hC : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ) • 1 + (Complex.I * Real.sin u : ℂ) • sx)
          ((-(Real.sin t : ℂ) : ℂ) • 1 + (Complex.I * Real.cos t : ℂ) • sx) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin t : ℂ)) t :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)).congr_deriv
            (by simp)
        have h2 : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.sin u : ℂ))
            (Complex.I * (Real.cos t : ℂ)) t :=
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).const_mul
            Complex.I).congr_deriv (by simp)
        exact (h1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add (h2.smul_const sx)
      refine (hC.congr_of_eventuallyEq (.of_forall fun u ↦ hU_exp u)).congr_deriv ?_
      rw [hU_exp t, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hsx2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]
    have hUn_d : HasDerivAt (fun u : ℝ ↦ U (-u)) (-(Complex.I • (U (-θ) * sx))) θ := by
      have hc : Commute sx (U (-θ)) := by
        rw [hU_exp (-θ), Commute, SemiconjBy, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      refine ((hU_d (-θ)).scomp θ (hasDerivAt_id θ).neg).congr_deriv ?_
      simp [hc.eq, neg_smul]
    have hm1 := ((hU_d θ).mul_const ρ₀).mul hUn_d
    refine hm1.congr_deriv ?_
    rw [innovationDiffOp_def, Real.sqrt_one, Complex.ofReal_one, one_smul, hlam θ]
    have hLL_adj : Lᴴ = -Complex.I • sx + (1 / 2 : ℂ) • 1 := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hsx_herm.eq, Matrix.conjTranspose_one]
      ext i j; simp
    rw [hLL_adj]
    ext i j
    simp only [F, L, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
      Complex.ofReal_one]
    ring
  have hF_deriv2 (θ : ℝ) : HasDerivAt (fun u ↦ innovationDiffOp 1 L (F u))
      ((2 : ℂ) • Matrix.gklsGenerator H (fun _ : Unit ↦ L) (F θ)) θ := by
    have hD_eq (u : ℝ) : innovationDiffOp 1 L (F u) = Complex.I • (sx * F u - F u * sx) := by
      rw [innovationDiffOp_def, Real.sqrt_one, Complex.ofReal_one, one_smul, hlam u,
        Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hsx_herm.eq, Matrix.conjTranspose_one]
      ext i j
      simp only [L, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one,
        RCLike.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
      ring
    have hd : HasDerivAt (fun u ↦ Complex.I • (sx * F u - F u * sx))
        (Complex.I • (sx * innovationDiffOp 1 L (F θ) - innovationDiffOp 1 L (F θ) * sx)) θ :=
      ((((hF_deriv1 θ).const_mul sx).sub ((hF_deriv1 θ).mul_const sx)).const_smul Complex.I)
    refine (hd.congr_of_eventuallyEq (.of_forall fun u ↦ hD_eq u)).congr_deriv ?_
    rw [hD_eq θ, Matrix.gklsGenerator_apply, Fintype.sum_unique]
    have hLL : Lᴴ * L = (5 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hsx_herm.eq, Matrix.conjTranspose_one]
      ext i j
      simp only [L, add_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hsx2,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num [Complex.I_sq] <;> ring
    have hLρL : L * F θ * Lᴴ = sx * F θ * sx +
        ((Complex.I * (1 / 2) : ℂ)) • (sx * F θ - F θ * sx) + (1 / 4 : ℂ) • F θ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        hsx_herm.eq, Matrix.conjTranspose_one]
      ext i j
      simp only [L, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        RCLike.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
      ring_nf; simp [Complex.I_sq]
    have hL_mul1 : Lᴴ * L * F θ = (5 / 4 : ℂ) • F θ := by rw [hLL, smul_mul_assoc, Matrix.one_mul]
    have hL_mul2 : F θ * Lᴴ * L = (5 / 4 : ℂ) • F θ := by
      rw [Matrix.mul_assoc, hLL, mul_smul_comm, Matrix.mul_one]
    have hsx_L : sx * (sx * F θ) = F θ := by rw [← Matrix.mul_assoc, hsx2, Matrix.one_mul]
    have hsx_R : F θ * sx * sx = F θ := by rw [Matrix.mul_assoc, hsx2, Matrix.mul_one]
    rw [hL_mul1, hL_mul2, hLρL]
    simp only [H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hsx_L, hsx_R, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]
  have hU_c2 : ContDiff ℝ 2 U := by
    have hU_eq : U = fun θ : ℝ ↦ (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * Real.sin θ : ℂ) • sx := funext hU_exp
    rw [hU_eq]
    exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.of_le le_top)).smul
      contDiff_const).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.of_le le_top))).smul contDiff_const)
  have hF_c2 : ContDiff ℝ 2 F :=
    (hU_c2.mul contDiff_const).mul (hU_c2.comp contDiff_neg)
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hW_brown : ProbabilityTheory.IsBrownianItoProcess hW 0 0 1 gluedWienerProcess :=
    isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, h1_bi,
      fun t ↦ (hW.adapted t).stronglyMeasurable, hcW_ae, fun t ↦ by
        filter_upwards [(hW.itoIntegral_one_indist hcW_ae).ae_eq_eval t] with ω hI1
        have hI1' : hW.itoIntegral 1 t ω = gluedWienerProcess t ω := hI1
        simp [hI1']⟩
  have hW_fd : ProbabilityTheory.IsFiniteDimItoProcess hW 0 0 1 gluedWienerProcess :=
    hW_brown.isFiniteDimItoProcess hcW_ae
  have hF0 : F 0 = ρ₀ := by
    simp [F, U, NormedSpace.exp_zero]
  have h_ito : ProbabilityTheory.IsFiniteDimItoProcess hW (fun _ ↦ ρ₀)
      (fun t ω ↦ Matrix.gklsGenerator H (fun _ : Unit ↦ L) (ρhat t ω))
      (fun t ω ↦ innovationDiffOp 1 L (ρhat t ω)) ρhat := by
    refine ⟨hcW_ae.mono fun _ hc ↦ hF_c2.continuous.comp hc,
      .of_forall fun ω ↦ by simp [ρhat, gluedWienerProcess_zero, hF0],
      fun ℓ t ↦ (ℓ.continuous.comp hF_c2.continuous).measurable.comp (hW.adapted t),
      fun ℓ ↦ .of_forall fun ω t ↦ ?_,
      fun ℓ ↦ ?_, fun ℓ t ↦ ?_⟩
    · refine Continuous.integrableOn_Ioc ?_
      have hG_cont : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦
          Matrix.gklsGenerator H (fun _ : Unit ↦ L) X) :=
        ((Matrix.gklsGenerator H (fun _ : Unit ↦ L)).restrictScalars
          ℝ).continuous_of_finiteDimensional
      exact ℓ.continuous.comp (hG_cont.comp (hF_c2.continuous.comp (hcW ω)))
    · have hcomp := hW_fd.comp_contDiff hcW_ae (ℓ.contDiff.comp hF_c2)
      have hdiff_eq : (fun (s : ℝ≥0) ω' ↦ fderiv ℝ (ℓ ∘ F)
          (ProbabilityTheory.predictableLeftSample gluedWienerProcess s ω')
            ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω')) =
          fun s ω' ↦ ℓ (innovationDiffOp 1 L (ρhat s ω')) := by
        ext s ω'
        rw [ProbabilityTheory.predictableLeftSample_eq_of_continuous (hcW ω') s,
          (ℓ.hasFDerivAt.comp (gluedWienerProcess s ω')
            (hF_deriv1 (gluedWienerProcess s ω')).hasFDerivAt).fderiv]
        simp; rfl
      simpa only [ContinuousLinearMap.id_apply, hdiff_eq] using
        hcomp.diff_locallyBrownianIntegrable (ContinuousLinearMap.id ℝ ℝ)
    · have hito := (hW_fd.ito_formula_contDiff hcW_ae (ℓ.contDiff.comp hF_c2)).mono fun ω hω ↦ hω t
      have hdiff_eq : (fun (s : ℝ≥0) ω' ↦ fderiv ℝ (ℓ ∘ F)
          (ProbabilityTheory.predictableLeftSample gluedWienerProcess s ω')
            ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω')) =
          fun s ω' ↦ ℓ (innovationDiffOp 1 L (ρhat s ω')) := by
        ext s ω'
        rw [ProbabilityTheory.predictableLeftSample_eq_of_continuous (hcW ω') s,
          (ℓ.hasFDerivAt.comp (gluedWienerProcess s ω')
            (hF_deriv1 (gluedWienerProcess s ω')).hasFDerivAt).fderiv]
        simp; rfl
      have hdrift_eq (s : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
          fderiv ℝ (ℓ ∘ F) (gluedWienerProcess s ω) ((0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω) +
            (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (ℓ ∘ F)) (gluedWienerProcess s ω)
              ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω)
              ((1 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) s ω) =
            ℓ (Matrix.gklsGenerator H (fun _ : Unit ↦ L) (ρhat s ω)) := by
        simp only [Pi.zero_apply, Pi.one_apply, map_zero, zero_add]
        have hdf1_eq : fderiv ℝ (ℓ ∘ F) = fun θ ↦
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (ℓ (innovationDiffOp 1 L (F θ))) := by
          ext θ
          have h1 : HasDerivAt (ℓ ∘ F) (ℓ (innovationDiffOp 1 L (F θ))) θ :=
            ℓ.hasFDerivAt.comp_hasDerivAt θ (hF_deriv1 θ)
          rw [h1.hasFDerivAt.fderiv]; simp
        have hd2_eq : fderiv ℝ (fderiv ℝ (ℓ ∘ F)) (gluedWienerProcess s ω) 1 1 =
            ℓ ((2 : ℂ) • Matrix.gklsGenerator H (fun _ : Unit ↦ L)
              (F (gluedWienerProcess s ω))) := by
          have h2 : HasDerivAt (fun u ↦ ℓ (innovationDiffOp 1 L (F u)))
              (ℓ ((2 : ℂ) • Matrix.gklsGenerator H (fun _ : Unit ↦ L)
                (F (gluedWienerProcess s ω)))) (gluedWienerProcess s ω) :=
            ℓ.hasFDerivAt.comp_hasDerivAt _ (hF_deriv2 _)
          have hclm : HasDerivAt (fun u ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (ℓ (innovationDiffOp 1 L (F u))))
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                (ℓ ((2 : ℂ) • Matrix.gklsGenerator H (fun _ : Unit ↦ L)
                  (F (gluedWienerProcess s ω))))) (gluedWienerProcess s ω) :=
            (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).hasFDerivAt.comp_hasDerivAt _ h2
          rw [hdf1_eq, hclm.hasFDerivAt.fderiv]; simp
        have h2smul : ((2 : ℂ) • Matrix.gklsGenerator H (fun _ : Unit ↦ L)
              (F (gluedWienerProcess s ω))) =
            (2 : ℝ) • Matrix.gklsGenerator H (fun _ : Unit ↦ L)
              (F (gluedWienerProcess s ω)) := by
          ext i j; simp [Complex.real_smul]; ring
        rw [hd2_eq, h2smul, ℓ.map_smul, smul_eq_mul, ← mul_assoc]
        norm_num [ρhat]
      filter_upwards [hito] with ω hω
      simp only [Function.comp_apply, Pi.zero_apply, hF0, hdiff_eq] at hω
      refine hω.trans (congrArg (fun v ↦ ℓ ρ₀ + v +
        hW.localItoIntegral (fun s ω' ↦ ℓ (innovationDiffOp 1 L (ρhat s ω'))) t ω)
        (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hdrift_eq s ω))
  have hSME : IsHomodyneSME hW H (fun _ : Unit ↦ L) L 1 (fun _ ↦ ρ₀) ρhat :=
    ⟨hH_herm, ⟨zero_le_one, le_rfl⟩, h_ito,
      .of_forall fun _ t ↦ hF_pd (gluedWienerProcess t _),
      .of_forall fun _ t ↦ hF_dm (gluedWienerProcess t _)⟩
  have hnot_comm : ¬ Commute L ρ₀ := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.eq
    norm_num [L, sx, ρ₀, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01
    have h01_im := congrArg Complex.im h01
    norm_num at h01_im
  have hent_const (t : ℝ≥0) (ω : ℕ → C(unitInterval, ℝ)) :
      (ρhat t ω).vonNeumannEntropy = ρ₀.vonNeumannEntropy := by
    dsimp only [ρhat, F]
    rw [show U (gluedWienerProcess t ω) * ρ₀ * U (-gluedWienerProcess t ω) =
        U (gluedWienerProcess t ω) * ρ₀ * (U (gluedWienerProcess t ω))ᴴ by
      rw [hU_adj]]
    exact Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
      (by rw [hU_adj]; exact hU_unit (gluedWienerProcess t ω)) ρ₀
  have hpos_meas : 0 < P {ω | ρhat 1 ω ≠ ρ₀} := by
    have hlaw := hW.toIsPreBrownianReal.hasLaw_sub_of_le (zero_le_one : (0 : ℝ≥0) ≤ 1)
    have hW1_eq : (gluedWienerProcess 1 - gluedWienerProcess 0) = gluedWienerProcess 1 := by
      ext ω; simp [gluedWienerProcess_zero]
    rw [hW1_eq, tsub_zero] at hlaw
    have hmap : P ((gluedWienerProcess 1) ⁻¹' Set.Ioo 0 Real.pi) =
        (gaussianReal 0 1) (Set.Ioo 0 Real.pi) := by
      calc P ((gluedWienerProcess 1) ⁻¹' Set.Ioo 0 Real.pi)
          = (Measure.map (gluedWienerProcess 1) P) (Set.Ioo 0 Real.pi) :=
              (Measure.map_apply (μ := P) ((hW.adapted 1).mono (ℱ.le 1) le_rfl)
                measurableSet_Ioo).symm
        _ = (gaussianReal 0 1) (Set.Ioo 0 Real.pi) := by rw [hlaw.map_eq]
    have hsub : (gluedWienerProcess 1) ⁻¹' Set.Ioo 0 Real.pi ⊆ {ω | ρhat 1 ω ≠ ρ₀} := by
      intro ω hω heq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
      have hsin_pos : 0 < Real.sin (gluedWienerProcess 1 ω) :=
        Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2
      have hsx00 : sx 0 0 = 0 := by simp [sx, TauCeti.pauli_apply]
      have hsx01 : sx 0 1 = 1 := by simp [sx, TauCeti.pauli_apply]
      have hsx10 : sx 1 0 = 1 := by simp [sx, TauCeti.pauli_apply]
      have hF00 : F (gluedWienerProcess 1 ω) 0 0 =
          (((3 / 7 : ℝ) + (1 / 7 : ℝ) * Real.sin (gluedWienerProcess 1 ω) ^ 2 : ℝ) : ℂ) := by
        set θ := gluedWienerProcess 1 ω
        have hdiag_mul : ((Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (Complex.I * (Real.sin θ : ℂ)) • sx) * ρ₀ *
            ((Real.cos (-θ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (Complex.I * (Real.sin (-θ) : ℂ)) • sx) =
            F θ := by
          dsimp only [F]; rw [hU_exp θ, hU_exp (-θ)]
        rw [← hdiag_mul]
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, hsx00, hsx01, hsx10, ρ₀, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ hne01, Matrix.diagonal_apply_ne _ hne10,
          Matrix.cons_val_zero, Matrix.cons_val_one, hne01, hne10, ↓reduceIte,
          mul_one, mul_zero, add_zero, zero_add]
        have halg :
            (Real.cos θ : ℂ) * (3 / 7 : ℂ) * (Real.cos θ : ℂ) +
              Complex.I * (Real.sin θ : ℂ) * (4 / 7 : ℂ) * (Complex.I * -(Real.sin θ : ℂ)) =
              (((Real.cos θ ^ 2 * (3 / 7 : ℝ) + Real.sin θ ^ 2 * (4 / 7 : ℝ) : ℝ) : ℂ)) := by
          simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_div, Complex.ofReal_ofNat]
          rw [show Complex.I * (Real.sin θ : ℂ) * (4 / 7 : ℂ) * (Complex.I * -(Real.sin θ : ℂ)) =
              -(Complex.I ^ 2) * (Real.sin θ : ℂ) ^ 2 * (4 / 7 : ℂ) by ring, Complex.I_sq]
          ring
        refine halg.trans ?_
        exact congrArg Complex.ofReal <| by nlinarith [Real.cos_sq_add_sin_sq θ]
      dsimp only [ρhat] at h00
      rw [hF00] at h00
      have h00' : (((3 / 7 : ℝ) + (1 / 7 : ℝ) * Real.sin (gluedWienerProcess 1 ω) ^ 2 : ℝ) : ℂ) =
          (((3 / 7 : ℝ) : ℝ) : ℂ) := by
        simpa only [ρ₀, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
          Complex.ofReal_div, Complex.ofReal_ofNat] using h00
      have hre := congrArg Complex.re h00'
      rw [Complex.ofReal_re, Complex.ofReal_re] at hre
      nlinarith [sq_pos_of_pos hsin_pos]
    exact (pos_measure_gaussian_Ioo Real.pi_pos).trans_le (hmap ▸ measure_mono hsub)
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, P, inferInstance, ℱ, gluedWienerProcess, hW,
    H, L, ρ₀, ρhat, hSME, hnot_comm, fun t ω ↦ hlam (gluedWienerProcess t ω), hent_const,
    hpos_meas⟩

end HomodyneSME

end Papers.arxiv_2407_06378
