module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Jain, Puneet Singla, Roshan Eapen,
   "Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation", arXiv:2411.10900,
   https://arxiv.org/abs/2411.10900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Fokker-Planck Equation, Log-PDF Regularization, and Hamiltonian Structure

This module formalizes the Fokker-Planck-Kolmogorov equation (FPKE) framework, exponential
log-PDF regularization, Gaussian weighting kernels, and Hamiltonian phase-space reduction from
Jain, Singla, and Eapen, *Leveraging Hamiltonian Structure for Accurate Uncertainty Propagation*
(`arXiv:2411.10900`).

## Main declarations

* `expPdf`, `regularizedPdf`, `gaussianWeight`, `gaussianPdf1D`, `logPdfBasis`: exponential
  log-PDF representation, multiplicative weighting regularization, positive-definite Gaussian
  weighting kernels with boundary decay (`gaussianWeight_tendsto_zero`) and 1D normalization
  (`gaussianPdf1D_integral_eq_one`), and linear basis expansion of the regularized log-PDF.
* `partialDeriv`, `fpkeSpatialOp`, `fpkeErratumPlusOp`: coordinate partial derivatives on
  `Fin n → ℝ` and the multivariate FPKE spatial operator.
* `logPdf_fpke_identity`, `logPdf_fpke_pde_iff`: exact equivalence between the FPKE for
  `p = exp ∘ β` and the quadratic log-PDF PDE.
* `PhaseSpace`, `partialDerivQ`, `partialDerivP`, `phaseHamiltonianDrift`, `phasePoissonBracket`,
  `phaseFpkeSpatialOp`: canonical Hamiltonian phase space `(Fin N → ℝ) × (Fin N → ℝ)`,
  mixed-partial cancellation (`hamiltonian_mixed_partials_cancel`), divergence-free Hamiltonian
  drift (`hamiltonian_drift_div_eq_zero`), reduction of the FPKE drift term to the Poisson
  bracket (`phaseFpkeSpatialOp_hamiltonian`), and stationary annihilation for functions of the
  Hamiltonian (`phasePoissonBracket_comp_eq_zero`, `phaseFpkeSpatialOp_hamiltonian_comp`,
  `phaseFpkeSpatialOp_hamiltonian_comp_zero_diffusion`).
* `separableHamiltonian`, `separableHamiltonian_drift_eq`: separable mechanical Hamiltonian
  `∑ i, p_i ^ 2 / (2 * m_i) + V(q)` and its canonical phase-space drift `(p_i / m_i, -∂V/∂q_i)`.
* `coupledOscillatorH`, `coupledOscillator_stationary_zero_diffusion`,
  `coupledOscillator_nondegenerate_witness`: concrete `N = 2` nonlinear coupled oscillator witness.
* `fpke_plus_drift_ou_counterexample`: 1D Ornstein-Uhlenbeck stationary density witness showing
  that the printed plus sign on the FPKE drift term fails stationarity (`-2 ≠ 0`).

## Source correspondence

* Exponential log-PDF, weighting regularization, and basis expansion: `src/02_prob.tex` (lines
  28-44, 151-152, 178-184).
* Multivariate FPKE spatial operator and log-PDF PDE identity: `src/02_prob.tex` (lines 15-19,
  178-184).
* Separable mechanical Hamiltonian (`separableHamiltonian`, lines 57-59), Hamiltonian
  phase-space FPKE reduction, and `ρ ∘ H` annihilation: `src/02_prob.tex` (lines 48-91).

## Formalization notes

* In `src/02_prob.tex` (line 17), the printed FPKE omits the minus sign on the drift divergence
  term `+ ∑ ∂(p f_i)/∂x_i` (whereas the minus sign appears in the Hamiltonian derivation at
  line 70 and in the Duffing FPKE at line 109). The 1D Ornstein-Uhlenbeck counterexample
  `fpke_plus_drift_ou_counterexample` exhibits this discrepancy explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2411_10900

open Bornology Filter Matrix MeasureTheory
open scoped Topology

/-! ### Exponential Log-PDF, Regularization, and Gaussian Weighting -/

/-- Exponential log-PDF parameterization `p(x) = exp(β(x))`. -/
noncomputable def expPdf {n : ℕ} (β : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (β x)

@[simp]
theorem expPdf_def {n : ℕ} (β : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    expPdf β x = Real.exp (β x) := rfl

theorem expPdf_pos {n : ℕ} (β : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : 0 < expPdf β x :=
  Real.exp_pos (β x)

theorem expPdf_nonneg {n : ℕ} (β : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : 0 ≤ expPdf β x :=
  (expPdf_pos β x).le

theorem expPdf_mul_expPdf {n : ℕ} (β₁ β₂ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    expPdf β₁ x * expPdf β₂ x = expPdf (fun y ↦ β₁ y + β₂ y) x := by
  simp [expPdf, ← Real.exp_add]

/-- Regularized density `p_A(x) = p(x) * W(x)` obtained by multiplying `p` by a weight `W`. -/
def regularizedPdf {n : ℕ} (p W : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  p x * W x

@[simp]
theorem regularizedPdf_def {n : ℕ} (p W : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    regularizedPdf p W x = p x * W x := rfl

theorem regularizedPdf_expPdf {n : ℕ} (β βW : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    regularizedPdf (expPdf β) (expPdf βW) x = expPdf (fun y ↦ β y + βW y) x :=
  expPdf_mul_expPdf β βW x

/-- Multivariate Gaussian weighting kernel with scale `c`, precision matrix `S`, and mean `μ`. -/
noncomputable def gaussianWeight {n : ℕ} (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (μ x : Fin n → ℝ) : ℝ :=
  c * Real.exp (- (1 / 2 : ℝ) * dotProduct (x - μ) (S *ᵥ (x - μ)))

@[simp]
theorem gaussianWeight_def {n : ℕ} (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (μ x : Fin n → ℝ) :
    gaussianWeight c S μ x =
      c * Real.exp (- (1 / 2 : ℝ) * dotProduct (x - μ) (S *ᵥ (x - μ))) := rfl

theorem gaussianWeight_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (S : Matrix (Fin n) (Fin n) ℝ)
    (μ x : Fin n → ℝ) : 0 < gaussianWeight c S μ x :=
  mul_pos hc (Real.exp_pos _)

theorem gaussianWeight_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (S : Matrix (Fin n) (Fin n) ℝ)
    (μ x : Fin n → ℝ) : 0 ≤ gaussianWeight c S μ x :=
  mul_nonneg hc (Real.exp_pos _).le

theorem gaussianWeight_eq_expPdf {n : ℕ} {c : ℝ} (hc : 0 < c) (S : Matrix (Fin n) (Fin n) ℝ)
    (μ x : Fin n → ℝ) :
    gaussianWeight c S μ x =
      expPdf (fun y ↦ Real.log c - (1 / 2 : ℝ) * dotProduct (y - μ) (S *ᵥ (y - μ))) x := by
  simp only [gaussianWeight_def, expPdf_def, sub_eq_add_neg, Real.exp_add, Real.exp_log hc]
  ring_nf

private lemma posDef_quadForm_lower_bound {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    ∃ lam > 0, ∀ v : Fin n → ℝ, lam * ‖v‖ ^ 2 ≤ dotProduct v (S *ᵥ v) := by
  by_cases hn : Nonempty (Fin n)
  · have hcomp : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
      let i0 : Fin n := Classical.arbitrary (Fin n)
      refine ⟨Pi.single i0 1, ?_⟩
      simp [Pi.norm_single]
    let q : (Fin n → ℝ) → ℝ := fun u ↦ dotProduct u (S *ᵥ u)
    have hcont : Continuous q := by
      simp only [q, dotProduct, mulVec]
      fun_prop
    obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have hnorm : ‖u₀‖ = 1 := by simpa using hu₀
      simp [h0] at hnorm
    have hlam : 0 < q u₀ := by
      simpa [q] using hS.dotProduct_mulVec_pos hu₀_ne
    refine ⟨q u₀, hlam, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · set r : ℝ := ‖v‖
      have hr : 0 < r := norm_pos_iff.mpr hv
      set u : Fin n → ℝ := r⁻¹ • v
      have hu : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [u, norm_smul, r, inv_mul_cancel₀ hr.ne']
      have hqu : q u₀ ≤ q u := hmin hu
      have hscale : q u = r⁻¹ ^ 2 * q v := by
        simp only [q, u, smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul]
        ring
      rw [hscale] at hqu
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hmul : q u₀ * r ^ 2 ≤ (r⁻¹ ^ 2 * q v) * r ^ 2 :=
        mul_le_mul_of_nonneg_right hqu hr2.le
      have hcancel : (r⁻¹ ^ 2 * q v) * r ^ 2 = q v := by
        field_simp [hr.ne']
      rw [hcancel] at hmul
      simpa [r] using hmul
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := by
      ext i
      exact False.elim (hn ⟨i⟩)
    simp [hv]

/-- A Gaussian weighting kernel with positive definite precision matrix decays to `0` along the
cobounded filter. -/
theorem gaussianWeight_tendsto_zero {n : ℕ} (c : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (μ : Fin n → ℝ) :
    Tendsto (gaussianWeight c S μ) (cobounded (Fin n → ℝ)) (𝓝 0) := by
  obtain ⟨lam, hlam, hbound⟩ := posDef_quadForm_lower_bound hS
  have hnorm_sub : Tendsto (fun x : Fin n → ℝ ↦ ‖x‖ - ‖μ‖)
      (cobounded (Fin n → ℝ)) atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_norm_cobounded_atTop.atTop_add (tendsto_const_nhds (x := -‖μ‖))
  have hnorm : Tendsto (fun x : Fin n → ℝ ↦ ‖x - μ‖)
      (cobounded (Fin n → ℝ)) atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x μ) hnorm_sub
  have hsq : Tendsto (fun x : Fin n → ℝ ↦ lam * ‖x - μ‖ ^ 2)
      (cobounded (Fin n → ℝ)) atTop :=
    tendsto_const_nhds.pos_mul_atTop hlam ((tendsto_pow_atTop two_ne_zero).comp hnorm)
  have hquad : Tendsto (fun x : Fin n → ℝ ↦ dotProduct (x - μ) (S *ᵥ (x - μ)))
      (cobounded (Fin n → ℝ)) atTop :=
    tendsto_atTop_mono (fun x ↦ hbound (x - μ)) hsq
  have hexp_arg : Tendsto (fun x : Fin n → ℝ ↦ - (1 / 2 : ℝ) * dotProduct (x - μ) (S *ᵥ (x - μ)))
      (cobounded (Fin n → ℝ)) atBot := by
    have hhalf : Tendsto (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * dotProduct (x - μ) (S *ᵥ (x - μ)))
        (cobounded (Fin n → ℝ)) atTop :=
      tendsto_const_nhds.pos_mul_atTop (by positivity) hquad
    have hneg := tendsto_neg_atTop_atBot.comp hhalf
    change Tendsto (fun x : Fin n → ℝ ↦ - ((1 / 2 : ℝ) * dotProduct (x - μ) (S *ᵥ (x - μ))))
        (cobounded (Fin n → ℝ)) atBot at hneg
    simp_rw [← neg_mul] at hneg
    exact hneg
  have hexp : Tendsto
      (fun x : Fin n → ℝ ↦ Real.exp (- (1 / 2 : ℝ) * dotProduct (x - μ) (S *ᵥ (x - μ))))
      (cobounded (Fin n → ℝ)) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hexp_arg
  have hmul := (tendsto_const_nhds (x := c)).mul hexp
  rw [mul_zero] at hmul
  exact hmul

theorem gaussianWeight_tendsto_zero_cocompact {n : ℕ} (c : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (μ : Fin n → ℝ) :
    Tendsto (gaussianWeight c S μ) (Filter.cocompact (Fin n → ℝ)) (𝓝 0) :=
  Metric.cobounded_eq_cocompact (α := Fin n → ℝ) ▸ gaussianWeight_tendsto_zero c hS μ

/-- Normalized one-dimensional Gaussian density with mean `μ` and standard deviation `σ`. -/
noncomputable def gaussianPdf1D (μ σ x : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (- (1 / 2 : ℝ)) * Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2))

@[simp]
theorem gaussianPdf1D_def (μ σ x : ℝ) :
    gaussianPdf1D μ σ x =
      (2 * Real.pi * σ ^ 2) ^ (- (1 / 2 : ℝ)) * Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2)) := rfl

theorem gaussianPdf1D_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < gaussianPdf1D μ σ x := by
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

theorem gaussianPdf1D_integral_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, gaussianPdf1D μ σ x = 1 := by
  have hnorm : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hshift :
      (∫ x : ℝ, Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2))) =
        ∫ x : ℝ, Real.exp (- (1 / (2 * σ ^ 2)) * x ^ 2) := by
    have hfun : (fun x : ℝ ↦ Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2))) =
        fun x : ℝ ↦ Real.exp (- (1 / (2 * σ ^ 2)) * (x - μ) ^ 2) := by
      ext x
      ring_nf
    rw [hfun]
    exact integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (- (1 / (2 * σ ^ 2)) * x ^ 2)) μ
  have hgauss :
      ∫ x : ℝ, Real.exp (- (1 / (2 * σ ^ 2)) * x ^ 2) = √(2 * Real.pi * σ ^ 2) := by
    rw [integral_gaussian (1 / (2 * σ ^ 2))]
    congr 1
    field_simp [hσ.ne']
  have hrpow : (2 * Real.pi * σ ^ 2) ^ (- (1 / 2 : ℝ)) = (√(2 * Real.pi * σ ^ 2))⁻¹ := by
    rw [Real.rpow_neg hnorm.le, ← Real.sqrt_eq_rpow]
  calc
    ∫ x : ℝ, gaussianPdf1D μ σ x
        = (2 * Real.pi * σ ^ 2) ^ (- (1 / 2 : ℝ)) *
            ∫ x : ℝ, Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2)) := by
          simp [gaussianPdf1D, integral_const_mul]
    _ = (√(2 * Real.pi * σ ^ 2))⁻¹ * √(2 * Real.pi * σ ^ 2) := by
          rw [hshift, hgauss, hrpow]
    _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hnorm).ne'

theorem gaussianWeight_oneD_eq (μ σ : ℝ) (x : Fin 1 → ℝ) :
    gaussianWeight ((2 * Real.pi * σ ^ 2) ^ (- (1 / 2 : ℝ)))
      (Matrix.of fun _ _ ↦ (σ ^ 2)⁻¹) (fun _ ↦ μ) x = gaussianPdf1D μ σ (x 0) := by
  rw [gaussianWeight_def, gaussianPdf1D_def]
  congr 2
  simp only [dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_one, Pi.sub_apply,
    div_eq_mul_inv, mul_inv]
  ring

/-- Linear basis expansion of the regularized log-PDF `β_A(x) = (c + c_W)ᵀ Φ(x)`. -/
def logPdfBasis {n m : ℕ} (c cW : Fin m → ℝ) (Φ : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, (c j + cW j) * Φ x j

@[simp]
theorem logPdfBasis_def {n m : ℕ} (c cW : Fin m → ℝ) (Φ : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) :
    logPdfBasis c cW Φ x = ∑ j : Fin m, (c j + cW j) * Φ x j := rfl

theorem logPdfBasis_eq_add {n m : ℕ} (c cW : Fin m → ℝ) (Φ : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) :
    logPdfBasis c cW Φ x = (∑ j : Fin m, c j * Φ x j) + (∑ j : Fin m, cW j * Φ x j) := by
  simp [logPdfBasis, add_mul, Finset.sum_add_distrib]

/-! ### Coordinate Partial Derivatives and Multivariate FPKE Operator -/

/-- Coordinate partial derivative `∂f/∂x_i(x)` on `Fin n → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) := rfl

theorem partialDeriv_eq_deriv_line {n : ℕ} {i : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i f x = deriv (fun t : ℝ ↦ f (x + t • Pi.single i (1 : ℝ))) 0 := by
  let e : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    simpa using hsmul.const_add x
  have hpt : x + (0 : ℝ) • e = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    simpa [hpt] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) (fderiv ℝ f x e) 0 :=
    hf'.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

@[simp]
theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv, fderiv_fun_const]

theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_add hf hg]

theorem partialDeriv_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp [partialDeriv, fderiv_fun_sub hf hg]

@[simp]
theorem partialDeriv_neg {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y ↦ - f y) x = - partialDeriv i f x := by
  simp [partialDeriv, fderiv_fun_neg]

theorem partialDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  change fderiv ℝ (fun y ↦ c • f y) x (Pi.single i (1 : ℝ)) =
    c * fderiv ℝ f x (Pi.single i (1 : ℝ))
  rw [fderiv_fun_const_smul hf]
  simp

theorem partialDeriv_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_exp {n : ℕ} (i : Fin n) {β : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hβ : DifferentiableAt ℝ β x) :
    partialDeriv i (fun y ↦ Real.exp (β y)) x = Real.exp (β x) * partialDeriv i β x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (β y))
      (Real.exp (β x) • fderiv ℝ β x) x :=
    (Real.hasDerivAt_exp (β x)).comp_hasFDerivAt x hβ.hasFDerivAt
  rw [partialDeriv, hcomp.fderiv]
  simp [partialDeriv]

theorem partialDeriv_differentiableAt {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right_succ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := hf'.differentiableAt one_ne_zero
  let L : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  exact (L.hasFDerivAt.comp x hdiff.hasFDerivAt).differentiableAt

theorem partialDeriv_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right_succ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := hf'.differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have happly (k l : Fin n) :
      partialDeriv k (partialDeriv l f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single k (1 : ℝ)) (Pi.single l (1 : ℝ)) := by
    let L : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))
    have hcomp : HasFDerivAt (fun y ↦ L (fderiv ℝ f y))
        (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      L.hasFDerivAt.comp x hdiff.hasFDerivAt
    have hL : (fun y ↦ L (fderiv ℝ f y)) = partialDeriv l f := rfl
    rw [hL] at hcomp
    have heq : partialDeriv k (partialDeriv l f) x =
        (L.comp (fderiv ℝ (fderiv ℝ f) x)) (Pi.single k (1 : ℝ)) := by
      rw [partialDeriv, hcomp.fderiv]
    simpa [L] using heq
  rw [happly i j, happly j i]
  exact hsymm (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

/-- Multivariate Fokker-Planck-Kolmogorov spatial operator with drift `f` and diffusion `D`. -/
noncomputable def fpkeSpatialOp {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  - ∑ i : Fin n, partialDeriv i (fun y ↦ p y * f y i) x +
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      partialDeriv i (partialDeriv j (fun y ↦ D y i j * p y)) x

@[simp]
theorem fpkeSpatialOp_def {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fpkeSpatialOp f D p x =
      - ∑ i : Fin n, partialDeriv i (fun y ↦ p y * f y i) x +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          partialDeriv i (partialDeriv j (fun y ↦ D y i j * p y)) x := rfl

/-- Variant of the FPKE spatial operator with a plus sign on the drift divergence term. -/
noncomputable def fpkeErratumPlusOp {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y ↦ p y * f y i) x +
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      partialDeriv i (partialDeriv j (fun y ↦ D y i j * p y)) x

@[simp]
theorem fpkeErratumPlusOp_def {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fpkeErratumPlusOp f D p x =
      ∑ i : Fin n, partialDeriv i (fun y ↦ p y * f y i) x +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          partialDeriv i (partialDeriv j (fun y ↦ D y i j * p y)) x := rfl

/-- Log-PDF transformation identity for the multivariate FPKE spatial operator with spatially
constant diffusion matrix `D`. -/
theorem logPdf_fpke_identity {n : ℕ} {β : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} (D : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ}
    (hβ : ContDiff ℝ 2 β) (hf : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) :
    fpkeSpatialOp f (fun _ ↦ D) (expPdf β) x =
      expPdf β x *
        (- (∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x +
            ∑ i : Fin n, f x i * partialDeriv i β x -
            (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, D i j *
              (partialDeriv i β x * partialDeriv j β x +
               partialDeriv i (partialDeriv j β) x))) := by
  have hβ_diff : ∀ y, DifferentiableAt ℝ β y :=
    fun y ↦ hβ.contDiffAt.differentiableAt two_ne_zero
  have hexp_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ Real.exp (β z)) y :=
    fun y ↦ (hβ_diff y).exp
  have hdrift :
      ∑ i : Fin n, partialDeriv i (fun y ↦ expPdf β y * f y i) x =
        expPdf β x *
          (∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x +
           ∑ i : Fin n, f x i * partialDeriv i β x) := by
    have hterm (i : Fin n) :
        partialDeriv i (fun y ↦ expPdf β y * f y i) x =
          expPdf β x * (partialDeriv i (fun y ↦ f y i) x + f x i * partialDeriv i β x) := by
      simp only [expPdf_def]
      rw [partialDeriv_mul i (hexp_diff x) (hf i), partialDeriv_exp i (hβ_diff x)]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hdiff :
      ∑ i : Fin n, ∑ j : Fin n,
        partialDeriv i (partialDeriv j (fun y ↦ D i j * expPdf β y)) x =
        expPdf β x *
          ∑ i : Fin n, ∑ j : Fin n, D i j *
            (partialDeriv i β x * partialDeriv j β x +
             partialDeriv i (partialDeriv j β) x) := by
    have hfirst (i j : Fin n) :
        partialDeriv j (fun y ↦ D i j * expPdf β y) =
          fun y ↦ D i j * (Real.exp (β y) * partialDeriv j β y) := by
      ext y
      simp only [expPdf_def]
      rw [partialDeriv_const_mul j (D i j) (hexp_diff y), partialDeriv_exp j (hβ_diff y)]
    have hsecond (i j : Fin n) :
        partialDeriv i (partialDeriv j (fun y ↦ D i j * expPdf β y)) x =
          expPdf β x *
            (D i j * (partialDeriv i β x * partialDeriv j β x +
              partialDeriv i (partialDeriv j β) x)) := by
      rw [hfirst i j]
      have hβj_diff : DifferentiableAt ℝ (partialDeriv j β) x :=
        partialDeriv_differentiableAt j hβ.contDiffAt
      have hprod_diff : DifferentiableAt ℝ (fun y ↦ Real.exp (β y) * partialDeriv j β y) x :=
        (hexp_diff x).mul hβj_diff
      rw [partialDeriv_const_mul i (D i j) hprod_diff]
      rw [partialDeriv_mul i (hexp_diff x) hβj_diff, partialDeriv_exp i (hβ_diff x)]
      simp only [expPdf_def]
      ring
    simp_rw [hsecond, ← Finset.mul_sum]
  rw [fpkeSpatialOp_def, hdrift, hdiff]
  ring

/-- Pointwise equivalence between the FPKE for `p = exp ∘ β` and the log-PDF PDE. -/
theorem logPdf_fpke_pde_iff {n : ℕ} {β : (Fin n → ℝ) → ℝ}
    {f : (Fin n → ℝ) → Fin n → ℝ} (D : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ}
    (dtβ : ℝ) (hβ : ContDiff ℝ 2 β) (hf : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) :
    expPdf β x * dtβ = fpkeSpatialOp f (fun _ ↦ D) (expPdf β) x ↔
      dtβ + ∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x +
        ∑ i : Fin n, f x i * partialDeriv i β x -
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, D i j *
          (partialDeriv i β x * partialDeriv j β x +
           partialDeriv i (partialDeriv j β) x) = 0 := by
  rw [logPdf_fpke_identity D hβ hf]
  have hp : expPdf β x ≠ 0 := (expPdf_pos β x).ne'
  constructor
  · intro h
    have h' : dtβ =
        - (∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x +
           ∑ i : Fin n, f x i * partialDeriv i β x -
           (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, D i j *
             (partialDeriv i β x * partialDeriv j β x +
              partialDeriv i (partialDeriv j β) x)) :=
      mul_left_cancel₀ hp h
    linarith
  · intro h
    have h' : dtβ =
        - (∑ i : Fin n, partialDeriv i (fun y ↦ f y i) x +
           ∑ i : Fin n, f x i * partialDeriv i β x -
           (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, D i j *
             (partialDeriv i β x * partialDeriv j β x +
              partialDeriv i (partialDeriv j β) x)) := by
      linarith
    rw [h']

/-! ### Hamiltonian Phase-Space Structure and FPKE Reduction -/

/-- Canonical `2N`-dimensional Hamiltonian phase space `(q, p)`. -/
abbrev PhaseSpace (N : ℕ) := (Fin N → ℝ) × (Fin N → ℝ)

/-- Coordinate basis vector in `PhaseSpace N` indexed by `Fin N ⊕ Fin N`. -/
def phaseBasisVec {N : ℕ} : Fin N ⊕ Fin N → PhaseSpace N
  | Sum.inl i => (Pi.single i (1 : ℝ), 0)
  | Sum.inr i => (0, Pi.single i (1 : ℝ))

/-- Coordinate component extraction on `PhaseSpace N` indexed by `Fin N ⊕ Fin N`. -/
def phaseVecComp {N : ℕ} : Fin N ⊕ Fin N → PhaseSpace N → ℝ
  | Sum.inl i, v => v.1 i
  | Sum.inr i, v => v.2 i

/-- Coordinate partial derivative on `PhaseSpace N`. -/
noncomputable def phasePartialDeriv {N : ℕ} (α : Fin N ⊕ Fin N) (F : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : ℝ :=
  fderiv ℝ F z (phaseBasisVec α)

/-- Generalized position partial derivative `∂F/∂q_i` on `PhaseSpace N`. -/
noncomputable def partialDerivQ {N : ℕ} (i : Fin N) (F : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : ℝ :=
  phasePartialDeriv (Sum.inl i) F z

/-- Generalized momentum partial derivative `∂F/∂p_i` on `PhaseSpace N`. -/
noncomputable def partialDerivP {N : ℕ} (i : Fin N) (F : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : ℝ :=
  phasePartialDeriv (Sum.inr i) F z

theorem phasePartialDeriv_def {N : ℕ} (α : Fin N ⊕ Fin N) (F : PhaseSpace N → ℝ)
    (z : PhaseSpace N) :
    phasePartialDeriv α F z = fderiv ℝ F z (phaseBasisVec α) := rfl

@[simp]
theorem partialDerivQ_def {N : ℕ} (i : Fin N) (F : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    partialDerivQ i F z = fderiv ℝ F z (Pi.single i (1 : ℝ), 0) := rfl

@[simp]
theorem partialDerivP_def {N : ℕ} (i : Fin N) (F : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    partialDerivP i F z = fderiv ℝ F z (0, Pi.single i (1 : ℝ)) := rfl

theorem phasePartialDeriv_eq_deriv_line {N : ℕ} {α : Fin N ⊕ Fin N} {F : PhaseSpace N → ℝ}
    {z : PhaseSpace N} (hF : DifferentiableAt ℝ F z) :
    phasePartialDeriv α F z = deriv (fun t : ℝ ↦ F (z + t • phaseBasisVec α)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • phaseBasisVec α) (phaseBasisVec α) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • phaseBasisVec α) (phaseBasisVec α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (phaseBasisVec α)
    simpa using hsmul.const_add z
  have hpt : z + (0 : ℝ) • phaseBasisVec α = z := by simp
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • phaseBasisVec α) := by
    simpa [hpt] using hF.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (z + t • phaseBasisVec α))
      (fderiv ℝ F z (phaseBasisVec α)) 0 :=
    hF'.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

@[simp]
theorem phasePartialDeriv_const {N : ℕ} (α : Fin N ⊕ Fin N) (c : ℝ) (z : PhaseSpace N) :
    phasePartialDeriv α (fun _ ↦ c) z = 0 := by
  simp [phasePartialDeriv, fderiv_fun_const]

@[simp]
theorem phasePartialDeriv_neg {N : ℕ} (α : Fin N ⊕ Fin N) (F : PhaseSpace N → ℝ)
    (z : PhaseSpace N) :
    phasePartialDeriv α (fun w ↦ - F w) z = - phasePartialDeriv α F z := by
  simp [phasePartialDeriv, fderiv_fun_neg]

theorem phasePartialDeriv_mul {N : ℕ} (α : Fin N ⊕ Fin N) {F G : PhaseSpace N → ℝ}
    {z : PhaseSpace N} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    phasePartialDeriv α (fun w ↦ F w * G w) z =
      phasePartialDeriv α F z * G z + F z * phasePartialDeriv α G z := by
  simp only [phasePartialDeriv, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_eq_mul]
  ring

theorem phasePartialDeriv_comp_real {N : ℕ} (α : Fin N ⊕ Fin N) {ρ : ℝ → ℝ}
    {H : PhaseSpace N → ℝ} {z : PhaseSpace N}
    (hρ : DifferentiableAt ℝ ρ (H z)) (hH : DifferentiableAt ℝ H z) :
    phasePartialDeriv α (fun w ↦ ρ (H w)) z = deriv ρ (H z) * phasePartialDeriv α H z := by
  have hcomp : HasFDerivAt (fun w ↦ ρ (H w)) (deriv ρ (H z) • fderiv ℝ H z) z :=
    hρ.hasDerivAt.comp_hasFDerivAt z hH.hasFDerivAt
  rw [phasePartialDeriv, hcomp.fderiv]
  simp [phasePartialDeriv]

theorem phasePartialDeriv_differentiableAt {N : ℕ} (α : Fin N ⊕ Fin N)
    {F : PhaseSpace N → ℝ} {z : PhaseSpace N} (hF : ContDiffAt ℝ 2 F z) :
    DifferentiableAt ℝ (phasePartialDeriv α F) z := by
  have hF' : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right_succ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) z := hF'.differentiableAt one_ne_zero
  let L : (PhaseSpace N →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (phaseBasisVec α)
  exact (L.hasFDerivAt.comp z hdiff.hasFDerivAt).differentiableAt

theorem phasePartialDeriv_comm {N : ℕ} (α β : Fin N ⊕ Fin N)
    {F : PhaseSpace N → ℝ} {z : PhaseSpace N} (hF : ContDiffAt ℝ 2 F z) :
    phasePartialDeriv α (phasePartialDeriv β F) z =
      phasePartialDeriv β (phasePartialDeriv α F) z := by
  have hF' : ContDiffAt ℝ 1 (fderiv ℝ F) z := hF.fderiv_right_succ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) z := hF'.differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ F z := hF.isSymmSndFDerivAt (by simp)
  have happly (γ δ : Fin N ⊕ Fin N) :
      phasePartialDeriv γ (phasePartialDeriv δ F) z =
        fderiv ℝ (fderiv ℝ F) z (phaseBasisVec γ) (phaseBasisVec δ) := by
    let L : (PhaseSpace N →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (phaseBasisVec δ)
    have hcomp : HasFDerivAt (fun w ↦ L (fderiv ℝ F w))
        (L.comp (fderiv ℝ (fderiv ℝ F) z)) z :=
      L.hasFDerivAt.comp z hdiff.hasFDerivAt
    have hL : (fun w ↦ L (fderiv ℝ F w)) = phasePartialDeriv δ F := rfl
    rw [hL] at hcomp
    have heq : phasePartialDeriv γ (phasePartialDeriv δ F) z =
        (L.comp (fderiv ℝ (fderiv ℝ F) z)) (phaseBasisVec γ) := by
      rw [phasePartialDeriv, hcomp.fderiv]
    simpa [L] using heq
  rw [happly α β, happly β α]
  exact hsymm (phaseBasisVec α) (phaseBasisVec β)

/-- Hamiltonian vector field `(∂H/∂p, -∂H/∂q)` on `PhaseSpace N`. -/
noncomputable def phaseHamiltonianDrift {N : ℕ} (H : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : PhaseSpace N :=
  (fun i ↦ partialDerivP i H z, fun i ↦ - partialDerivQ i H z)

@[simp]
theorem phaseHamiltonianDrift_def {N : ℕ} (H : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    phaseHamiltonianDrift H z =
      (fun i ↦ partialDerivP i H z, fun i ↦ - partialDerivQ i H z) := rfl

/-- Canonical Poisson bracket `{F, G} = ∑ i, (∂F/∂q_i ∂G/∂p_i - ∂F/∂p_i ∂G/∂q_i)`. -/
noncomputable def phasePoissonBracket {N : ℕ} (F G : PhaseSpace N → ℝ)
    (z : PhaseSpace N) : ℝ :=
  ∑ i : Fin N, (partialDerivQ i F z * partialDerivP i G z -
    partialDerivP i F z * partialDerivQ i G z)

@[simp]
theorem phasePoissonBracket_def {N : ℕ} (F G : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    phasePoissonBracket F G z =
      ∑ i : Fin N, (partialDerivQ i F z * partialDerivP i G z -
        partialDerivP i F z * partialDerivQ i G z) := rfl

/-- Fokker-Planck spatial operator on canonical `2N`-dimensional phase space `(q, p)`. -/
noncomputable def phaseFpkeSpatialOp {N : ℕ} (f : PhaseSpace N → PhaseSpace N)
    (D : PhaseSpace N → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (P : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  - ∑ α : Fin N ⊕ Fin N, phasePartialDeriv α (fun w ↦ P w * phaseVecComp α (f w)) z +
    (1 / 2 : ℝ) * ∑ α : Fin N ⊕ Fin N, ∑ β : Fin N ⊕ Fin N,
      phasePartialDeriv α (phasePartialDeriv β (fun w ↦ D w α β * P w)) z

@[simp]
theorem phaseFpkeSpatialOp_def {N : ℕ} (f : PhaseSpace N → PhaseSpace N)
    (D : PhaseSpace N → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (P : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    phaseFpkeSpatialOp f D P z =
      - ∑ α : Fin N ⊕ Fin N, phasePartialDeriv α (fun w ↦ P w * phaseVecComp α (f w)) z +
        (1 / 2 : ℝ) * ∑ α : Fin N ⊕ Fin N, ∑ β : Fin N ⊕ Fin N,
          phasePartialDeriv α (phasePartialDeriv β (fun w ↦ D w α β * P w)) z := rfl

/-- Clairaut cancellation of mixed second partial derivatives of a `C²` Hamiltonian. -/
theorem hamiltonian_mixed_partials_cancel {N : ℕ} {H : PhaseSpace N → ℝ} {z : PhaseSpace N}
    (hH : ContDiffAt ℝ 2 H z) :
    ∑ i : Fin N, (partialDerivQ i (partialDerivP i H) z -
      partialDerivP i (partialDerivQ i H) z) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomm : partialDerivQ i (partialDerivP i H) z = partialDerivP i (partialDerivQ i H) z :=
    phasePartialDeriv_comm (Sum.inl i) (Sum.inr i) hH
  linarith

/-- Divergence-free property (Liouville's theorem at the vector-field level) for the
Hamiltonian drift `phaseHamiltonianDrift H`. -/
theorem hamiltonian_drift_div_eq_zero {N : ℕ} {H : PhaseSpace N → ℝ} {z : PhaseSpace N}
    (hH : ContDiffAt ℝ 2 H z) :
    ∑ α : Fin N ⊕ Fin N,
      phasePartialDeriv α (fun w ↦ phaseVecComp α (phaseHamiltonianDrift H w)) z = 0 := by
  rw [Fintype.sum_sum_type]
  have hterm1 (i : Fin N) :
      phasePartialDeriv (Sum.inl i)
        (fun w ↦ phaseVecComp (Sum.inl i) (phaseHamiltonianDrift H w)) z =
      partialDerivQ i (partialDerivP i H) z := rfl
  have hterm2 (i : Fin N) :
      phasePartialDeriv (Sum.inr i)
        (fun w ↦ phaseVecComp (Sum.inr i) (phaseHamiltonianDrift H w)) z =
      - partialDerivP i (partialDerivQ i H) z := by
    change phasePartialDeriv (Sum.inr i) (fun w ↦ - partialDerivQ i H w) z = _
    rw [phasePartialDeriv_neg]
    rfl
  simp_rw [hterm1, hterm2, ← Finset.sum_add_distrib, ← sub_eq_add_neg]
  exact hamiltonian_mixed_partials_cancel hH

/-- Reduction of the Hamiltonian FPKE spatial operator to the negative Poisson bracket plus the
diffusion term. -/
theorem phaseFpkeSpatialOp_hamiltonian {N : ℕ} {H : PhaseSpace N → ℝ}
    (D : PhaseSpace N → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    {P : PhaseSpace N → ℝ} {z : PhaseSpace N}
    (hH : ContDiffAt ℝ 2 H z) (hP : DifferentiableAt ℝ P z) :
    phaseFpkeSpatialOp (phaseHamiltonianDrift H) D P z =
      - phasePoissonBracket P H z +
        (1 / 2 : ℝ) * ∑ α : Fin N ⊕ Fin N, ∑ β : Fin N ⊕ Fin N,
          phasePartialDeriv α (phasePartialDeriv β (fun w ↦ D w α β * P w)) z := by
  have hq_diff (i : Fin N) : DifferentiableAt ℝ (partialDerivQ i H) z :=
    phasePartialDeriv_differentiableAt (Sum.inl i) hH
  have hp_diff (i : Fin N) : DifferentiableAt ℝ (partialDerivP i H) z :=
    phasePartialDeriv_differentiableAt (Sum.inr i) hH
  have hdrift :
      ∑ α : Fin N ⊕ Fin N,
        phasePartialDeriv α (fun w ↦ P w * phaseVecComp α (phaseHamiltonianDrift H w)) z =
      phasePoissonBracket P H z := by
    rw [Fintype.sum_sum_type]
    have h1 (i : Fin N) :
        phasePartialDeriv (Sum.inl i)
          (fun w ↦ P w * phaseVecComp (Sum.inl i) (phaseHamiltonianDrift H w)) z =
          partialDerivQ i P z * partialDerivP i H z +
            P z * partialDerivQ i (partialDerivP i H) z := by
      simpa [phaseVecComp, partialDerivQ] using
        phasePartialDeriv_mul (Sum.inl i) hP (hp_diff i)
    have h2 (i : Fin N) :
        phasePartialDeriv (Sum.inr i)
          (fun w ↦ P w * phaseVecComp (Sum.inr i) (phaseHamiltonianDrift H w)) z =
          - (partialDerivP i P z * partialDerivQ i H z +
            P z * partialDerivP i (partialDerivQ i H) z) := by
      have hmul_neg :
          (fun w ↦ P w * phaseVecComp (Sum.inr i) (phaseHamiltonianDrift H w)) =
            fun w ↦ - (P w * partialDerivQ i H w) := by
        ext w
        simp [phaseVecComp]
      rw [hmul_neg, phasePartialDeriv_neg]
      simpa [partialDerivP] using
        congrArg Neg.neg (phasePartialDeriv_mul (Sum.inr i) hP (hq_diff i))
    simp_rw [h1, h2]
    have hsplit :
        (∑ i : Fin N, (partialDerivQ i P z * partialDerivP i H z +
            P z * partialDerivQ i (partialDerivP i H) z)) +
          (∑ i : Fin N, - (partialDerivP i P z * partialDerivQ i H z +
            P z * partialDerivP i (partialDerivQ i H) z)) =
        phasePoissonBracket P H z +
          P z * ∑ i : Fin N, (partialDerivQ i (partialDerivP i H) z -
            partialDerivP i (partialDerivQ i H) z) := by
      simp only [phasePoissonBracket, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hamiltonian_mixed_partials_cancel hH, mul_zero, add_zero]
  rw [phaseFpkeSpatialOp_def, hdrift]

/-- Any differentiable function of the Hamiltonian annihilates the Poisson bracket `{ρ ∘ H, H}`. -/
theorem phasePoissonBracket_comp_eq_zero {N : ℕ} {ρ : ℝ → ℝ} {H : PhaseSpace N → ℝ}
    {z : PhaseSpace N} (hρ : DifferentiableAt ℝ ρ (H z)) (hH : DifferentiableAt ℝ H z) :
    phasePoissonBracket (fun w ↦ ρ (H w)) H z = 0 := by
  rw [phasePoissonBracket_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hq : partialDerivQ i (fun w ↦ ρ (H w)) z = deriv ρ (H z) * partialDerivQ i H z :=
    phasePartialDeriv_comp_real (Sum.inl i) hρ hH
  have hp : partialDerivP i (fun w ↦ ρ (H w)) z = deriv ρ (H z) * partialDerivP i H z :=
    phasePartialDeriv_comp_real (Sum.inr i) hρ hH
  rw [hq, hp]
  ring

/-- For `P = ρ ∘ H`, the Hamiltonian FPKE spatial operator reduces purely to the diffusion term. -/
theorem phaseFpkeSpatialOp_hamiltonian_comp {N : ℕ} {ρ : ℝ → ℝ} {H : PhaseSpace N → ℝ}
    (D : PhaseSpace N → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) {z : PhaseSpace N}
    (hH : ContDiffAt ℝ 2 H z) (hρ : DifferentiableAt ℝ ρ (H z)) :
    phaseFpkeSpatialOp (phaseHamiltonianDrift H) D (fun w ↦ ρ (H w)) z =
      (1 / 2 : ℝ) * ∑ α : Fin N ⊕ Fin N, ∑ β : Fin N ⊕ Fin N,
        phasePartialDeriv α (phasePartialDeriv β (fun w ↦ D w α β * ρ (H w))) z := by
  have hH_diff : DifferentiableAt ℝ H z := hH.differentiableAt two_ne_zero
  have hP_diff : DifferentiableAt ℝ (fun w ↦ ρ (H w)) z := hρ.comp z hH_diff
  rw [phaseFpkeSpatialOp_hamiltonian D hH hP_diff,
    phasePoissonBracket_comp_eq_zero hρ hH_diff, neg_zero, zero_add]

/-- Zero-diffusion conservative stationary theorem: any `C¹` function of a `C²` Hamiltonian
satisfies the zero-diffusion FPKE `phaseFpkeSpatialOp (phaseHamiltonianDrift H) 0 (ρ ∘ H) = 0`. -/
theorem phaseFpkeSpatialOp_hamiltonian_comp_zero_diffusion {N : ℕ} {ρ : ℝ → ℝ}
    {H : PhaseSpace N → ℝ} {z : PhaseSpace N}
    (hH : ContDiffAt ℝ 2 H z) (hρ : DifferentiableAt ℝ ρ (H z)) :
    phaseFpkeSpatialOp (phaseHamiltonianDrift H) 0 (fun w ↦ ρ (H w)) z = 0 := by
  rw [phaseFpkeSpatialOp_hamiltonian_comp 0 hH hρ]
  have hzero (α β : Fin N ⊕ Fin N) :
      phasePartialDeriv α (phasePartialDeriv β (fun w ↦ (0 : Matrix _ _ ℝ) α β * ρ (H w))) z =
        0 := by
    have hfn : (fun w ↦ (0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) α β * ρ (H w)) =
        fun _ ↦ (0 : ℝ) := by
      ext w
      simp
    rw [hfn]
    have hconst : phasePartialDeriv β (fun _ : PhaseSpace N ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext w
      exact phasePartialDeriv_const β 0 w
    rw [hconst, phasePartialDeriv_const]
  change (1 / 2 : ℝ) * ∑ α : Fin N ⊕ Fin N, ∑ β : Fin N ⊕ Fin N,
      phasePartialDeriv α (phasePartialDeriv β (fun w ↦ (0 : Matrix _ _ ℝ) α β * ρ (H w))) z = 0
  simp_rw [hzero]
  simp

/-- Separable mechanical Hamiltonian `H(q, p) = ∑ i, p_i ^ 2 / (2 * m_i) + V(q)` on
`PhaseSpace N`. -/
noncomputable def separableHamiltonian {N : ℕ} (m : Fin N → ℝ) (V : (Fin N → ℝ) → ℝ)
    (z : PhaseSpace N) : ℝ :=
  (∑ i : Fin N, (z.2 i) ^ 2 / (2 * m i)) + V z.1

/-- Unfolding lemma for `separableHamiltonian`. -/
@[simp]
theorem separableHamiltonian_def {N : ℕ} (m : Fin N → ℝ) (V : (Fin N → ℝ) → ℝ)
    (z : PhaseSpace N) :
    separableHamiltonian m V z = (∑ i : Fin N, (z.2 i) ^ 2 / (2 * m i)) + V z.1 := rfl

private lemma separableHamiltonian_differentiableAt {N : ℕ} (m : Fin N → ℝ)
    {V : (Fin N → ℝ) → ℝ} {z : PhaseSpace N} (hV : DifferentiableAt ℝ V z.1) :
    DifferentiableAt ℝ (separableHamiltonian m V) z := by
  have hkin :
      DifferentiableAt ℝ (fun w : PhaseSpace N ↦ ∑ i : Fin N, (w.2 i) ^ 2 / (2 * m i)) z := by
    fun_prop
  have hpot : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ V w.1) z :=
    hV.comp z differentiableAt_fst
  exact hkin.add hpot

/-- Regularity of a separable mechanical Hamiltonian: if the potential `V` is `C²` at `z.1`, then
`separableHamiltonian m V` is `C²` at `z`. -/
theorem separableHamiltonian_contDiffAt {N : ℕ} (m : Fin N → ℝ) {V : (Fin N → ℝ) → ℝ}
    {z : PhaseSpace N} (hV : ContDiffAt ℝ 2 V z.1) :
    ContDiffAt ℝ 2 (separableHamiltonian m V) z := by
  have hkin :
      ContDiffAt ℝ 2 (fun w : PhaseSpace N ↦ ∑ i : Fin N, (w.2 i) ^ 2 / (2 * m i)) z := by
    fun_prop
  have hpot : ContDiffAt ℝ 2 (fun w : PhaseSpace N ↦ V w.1) z :=
    hV.comp z contDiffAt_fst
  exact hkin.add hpot

/-- Momentum partial derivative `∂H/∂p_i = p_i / m_i` of a separable mechanical Hamiltonian
with nonzero masses. -/
theorem separableHamiltonian_partialDerivP {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0)
    {V : (Fin N → ℝ) → ℝ} {z : PhaseSpace N} (hV : DifferentiableAt ℝ V z.1) (i : Fin N) :
    partialDerivP i (separableHamiltonian m V) z = z.2 i / m i := by
  have hdiff := separableHamiltonian_differentiableAt m hV
  rw [partialDerivP, phasePartialDeriv_eq_deriv_line hdiff]
  let e : Fin N → ℝ := Pi.single i (1 : ℝ)
  have hterm (j : Fin N) :
      HasDerivAt
        (fun t : ℝ ↦ ((z + t • phaseBasisVec (Sum.inr i)).2 j) ^ 2 / (2 * m j))
        ((2 * z.2 j * e j) / (2 * m j)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ z.2 j + t * e j) (e j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e j)).const_add (z.2 j)
    have hsq :
        HasDerivAt (fun t : ℝ ↦ (z.2 j + t * e j) ^ 2)
          (2 * (z.2 j + 0 * e j) ^ 1 * e j) 0 :=
      hlin.pow 2
    have hdiv := hsq.div_const (2 * m j)
    simpa [phaseBasisVec, e] using hdiv
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin N, ((z + t • phaseBasisVec (Sum.inr i)).2 j) ^ 2 / (2 * m j))
        (∑ j : Fin N, (2 * z.2 j * e j) / (2 * m j)) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hpot :
      HasDerivAt (fun t : ℝ ↦ V (z + t • phaseBasisVec (Sum.inr i)).1) 0 0 := by
    have hconst : (fun t : ℝ ↦ V (z + t • phaseBasisVec (Sum.inr i)).1) = fun _ ↦ V z.1 := by
      ext t
      simp [phaseBasisVec]
    rw [hconst]
    exact hasDerivAt_const 0 (V z.1)
  have htot :
      HasDerivAt (fun t : ℝ ↦ separableHamiltonian m V (z + t • phaseBasisVec (Sum.inr i)))
        ((∑ j : Fin N, (2 * z.2 j * e j) / (2 * m j)) + 0) 0 :=
    hsum.fun_add hpot
  rw [htot.deriv, add_zero]
  have hsingle :
      ∑ j : Fin N, (2 * z.2 j * e j) / (2 * m j) = (2 * z.2 i * e i) / (2 * m i) := by
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    simp [e, hj]
  have he : e i = 1 := by simp [e]
  rw [hsingle, he]
  have hmi : m i ≠ 0 := hm i
  field_simp [hmi]

/-- Position partial derivative `∂H/∂q_i = ∂V/∂q_i` of a separable mechanical Hamiltonian. -/
theorem separableHamiltonian_partialDerivQ {N : ℕ} (m : Fin N → ℝ) {V : (Fin N → ℝ) → ℝ}
    {z : PhaseSpace N} (hV : DifferentiableAt ℝ V z.1) (i : Fin N) :
    partialDerivQ i (separableHamiltonian m V) z = partialDeriv i V z.1 := by
  have hdiff := separableHamiltonian_differentiableAt m hV
  rw [partialDerivQ, phasePartialDeriv_eq_deriv_line hdiff, partialDeriv_eq_deriv_line hV]
  have hline :
      (fun t : ℝ ↦ separableHamiltonian m V (z + t • phaseBasisVec (Sum.inl i))) =
        fun t : ℝ ↦
          (∑ j : Fin N, (z.2 j) ^ 2 / (2 * m j)) + V (z.1 + t • Pi.single i (1 : ℝ)) := by
    ext t
    simp [separableHamiltonian, phaseBasisVec]
  rw [hline, deriv_const_add]

/-- Canonical Hamiltonian drift `(p_i / m_i, -∂V/∂q_i)` for a separable mechanical Hamiltonian
with nonzero masses. -/
theorem separableHamiltonian_drift_eq {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, m i ≠ 0)
    {V : (Fin N → ℝ) → ℝ} {z : PhaseSpace N} (hV : DifferentiableAt ℝ V z.1) :
    phaseHamiltonianDrift (separableHamiltonian m V) z =
      (fun i ↦ z.2 i / m i, fun i ↦ - partialDeriv i V z.1) := by
  rw [phaseHamiltonianDrift_def]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · dsimp only
    exact separableHamiltonian_partialDerivP hm hV i
  · dsimp only
    rw [separableHamiltonian_partialDerivQ m hV i]

/-! ### Non-Degenerate Intended-Domain Witness (`N = 2` Nonlinear Coupled Oscillator) -/

/-- Two-degree-of-freedom (`n = 4`) nonlinear coupled quartic oscillator Hamiltonian. -/
noncomputable def coupledOscillatorH (z : PhaseSpace 2) : ℝ :=
  (1 / 2 : ℝ) * ((z.2 0) ^ 2 + (z.2 1) ^ 2) +
    (1 / 2 : ℝ) * ((z.1 0) ^ 2 + (z.1 1) ^ 2) +
    (1 / 4 : ℝ) * ((z.1 0) ^ 2 + (z.1 1) ^ 2) ^ 2 +
    (1 / 2 : ℝ) * (z.1 0) ^ 2 * (z.1 1) ^ 2

theorem coupledOscillatorH_contDiff : ContDiff ℝ 2 coupledOscillatorH := by
  unfold coupledOscillatorH
  fun_prop

theorem coupledOscillator_stationary_zero_diffusion (z : PhaseSpace 2) :
    phaseFpkeSpatialOp (phaseHamiltonianDrift coupledOscillatorH) 0
      (fun w ↦ Real.exp (- coupledOscillatorH w)) z = 0 := by
  have hH : ContDiffAt ℝ 2 coupledOscillatorH z := coupledOscillatorH_contDiff.contDiffAt
  have hρ : DifferentiableAt ℝ (fun E : ℝ ↦ Real.exp (- E)) (coupledOscillatorH z) := by
    fun_prop
  exact phaseFpkeSpatialOp_hamiltonian_comp_zero_diffusion hH hρ

theorem coupledOscillator_nondegenerate_witness :
    let z₀ : PhaseSpace 2 := (fun _ ↦ 1, fun _ ↦ 1)
    phaseHamiltonianDrift coupledOscillatorH z₀ ≠ 0 ∧
      0 < Real.exp (- coupledOscillatorH z₀) := by
  intro z₀
  refine ⟨?_, Real.exp_pos _⟩
  have hH_diff : DifferentiableAt ℝ coupledOscillatorH z₀ :=
    coupledOscillatorH_contDiff.contDiffAt.differentiableAt two_ne_zero
  have hline :
      (fun t : ℝ ↦ coupledOscillatorH (z₀ + t • phaseBasisVec (Sum.inr (0 : Fin 2)))) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * ((1 + t) ^ 2 + 1) + 1 + 1 + 1 / 2 := by
    ext t
    simp only [coupledOscillatorH, phaseBasisVec, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
      smul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, z₀]
    norm_num
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((1 + t) ^ 2 + 1) + 1 + 1 + 1 / 2) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + (0 : ℝ)) ^ 1 * 1) 0 :=
      h1.pow 2
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((1 + t) ^ 2 + 1) + 1 + 1 + 1 / 2)
        ((1 / 2 : ℝ) * (2 * (1 + (0 : ℝ)) ^ 1 * 1)) 0 := by
      simpa using (((h2.add_const 1).const_mul (1 / 2 : ℝ)).add_const 1).add_const 1 |>.add_const
        (1 / 2 : ℝ)
    simpa using h3
  have hp0 : partialDerivP 0 coupledOscillatorH z₀ = 1 := by
    rw [partialDerivP, phasePartialDeriv_eq_deriv_line hH_diff, hline, hderiv.deriv]
  intro hzero
  have hcomp : (phaseHamiltonianDrift coupledOscillatorH z₀).1 0 = 0 := by
    rw [hzero]
    rfl
  simp only [phaseHamiltonianDrift_def] at hcomp
  linarith

/-! ### Source Erratum Counterexample: Printed FPKE Drift Sign -/

/-- For the 1D Ornstein-Uhlenbeck system `f(x) = -x`, `D = 2`, and `p(x) = exp(-x² / 2)`,
the true FPKE spatial operator vanishes identically, whereas the printed plus-sign variant
evaluates to `-2 ≠ 0` at `x = 0`. -/
theorem fpke_plus_drift_ou_counterexample :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun y _ ↦ - y 0
    let D : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 2
    let p : (Fin 1 → ℝ) → ℝ := fun y ↦ Real.exp (- (y 0) ^ 2 / 2)
    (∀ x, fpkeSpatialOp f D p x = 0) ∧
      fpkeErratumPlusOp f D p 0 = -2 ∧
      fpkeErratumPlusOp f D p 0 ≠ 0 := by
  intro f D p
  have hp_cd : ContDiff ℝ 2 p := by
    dsimp [p]
    fun_prop
  have hp_diff : ∀ y, DifferentiableAt ℝ p y :=
    fun y ↦ hp_cd.contDiffAt.differentiableAt two_ne_zero
  have hf_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ f z 0) y := by
    intro y
    dsimp [f]
    fun_prop
  have hdrift (y : Fin 1 → ℝ) :
      partialDeriv 0 (fun z ↦ p z * f z 0) y =
        Real.exp (- (y 0) ^ 2 / 2) * ((y 0) ^ 2 - 1) := by
    have hline :
        (fun t : ℝ ↦ p (y + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) *
          f (y + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0) =
          fun t : ℝ ↦ Real.exp (- (y 0 + t) ^ 2 / 2) * (- (y 0 + t)) := by
      ext t
      simp [p, f]
    have hlin : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hexp :
        HasDerivAt (fun t : ℝ ↦ Real.exp (- (y 0 + t) ^ 2 / 2))
          (Real.exp (- (y 0 + 0) ^ 2 / 2) * (- (2 * (y 0 + 0) ^ 1 * 1) / 2)) 0 :=
      (((hlin.pow 2).neg.div_const 2)).exp
    have hneg : HasDerivAt (fun t : ℝ ↦ - (y 0 + t)) (-1) 0 := by
      convert hlin.neg using 1
    have hprod :
        HasDerivAt (fun t : ℝ ↦ Real.exp (- (y 0 + t) ^ 2 / 2) * (- (y 0 + t)))
          (Real.exp (- (y 0 + 0) ^ 2 / 2) * (- (2 * (y 0 + 0) ^ 1 * 1) / 2) * (- (y 0 + 0)) +
            Real.exp (- (y 0 + 0) ^ 2 / 2) * (-1)) 0 := by
      convert hexp.mul hneg using 1
    have hpf_diff : DifferentiableAt ℝ (fun z ↦ p z * f z 0) y :=
      (hp_diff y).mul (hf_diff y)
    rw [partialDeriv_eq_deriv_line hpf_diff, hline, hprod.deriv]
    ring_nf
  have hdiff1 (y : Fin 1 → ℝ) :
      partialDeriv 0 (fun z ↦ D z 0 0 * p z) y =
        2 * (Real.exp (- (y 0) ^ 2 / 2) * (- y 0)) := by
    have hline :
        (fun t : ℝ ↦ D (y + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0 0 *
          p (y + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ))) =
          fun t : ℝ ↦ 2 * Real.exp (- (y 0 + t) ^ 2 / 2) := by
      ext t
      simp [D, p]
    have hlin : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hexp :
        HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (- (y 0 + t) ^ 2 / 2))
          (2 * (Real.exp (- (y 0 + 0) ^ 2 / 2) * (- (2 * (y 0 + 0) ^ 1 * 1) / 2))) 0 :=
      ((((hlin.pow 2).neg.div_const 2)).exp).const_mul 2
    rw [partialDeriv_eq_deriv_line ((hp_diff y).const_mul 2), hline, hexp.deriv]
    ring_nf
  have hdiff2 (y : Fin 1 → ℝ) :
      partialDeriv 0 (partialDeriv 0 (fun z ↦ D z 0 0 * p z)) y =
        2 * (Real.exp (- (y 0) ^ 2 / 2) * ((y 0) ^ 2 - 1)) := by
    have hfn : partialDeriv 0 (fun z ↦ D z 0 0 * p z) =
        fun z ↦ 2 * (Real.exp (- (z 0) ^ 2 / 2) * (- z 0)) := funext hdiff1
    rw [hfn]
    have hd : DifferentiableAt ℝ (fun z : Fin 1 → ℝ ↦ 2 * (Real.exp (- (z 0) ^ 2 / 2) * (- z 0)))
        y := by
      fun_prop
    have hline :
        (fun t : ℝ ↦ 2 * (Real.exp (- ((y + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0) ^ 2 / 2) *
          (- (y + t • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)) 0))) =
          fun t : ℝ ↦ 2 * (Real.exp (- (y 0 + t) ^ 2 / 2) * (- (y 0 + t))) := by
      ext t
      simp
    have hlin : HasDerivAt (fun t : ℝ ↦ y 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
    have hexp :
        HasDerivAt (fun t : ℝ ↦ Real.exp (- (y 0 + t) ^ 2 / 2))
          (Real.exp (- (y 0 + 0) ^ 2 / 2) * (- (2 * (y 0 + 0) ^ 1 * 1) / 2)) 0 :=
      (((hlin.pow 2).neg.div_const 2)).exp
    have hprod :
        HasDerivAt (fun t : ℝ ↦ 2 * (Real.exp (- (y 0 + t) ^ 2 / 2) * (- (y 0 + t))))
          (2 * (Real.exp (- (y 0 + 0) ^ 2 / 2) * (- (2 * (y 0 + 0) ^ 1 * 1) / 2) * (- (y 0 + 0)) +
            Real.exp (- (y 0 + 0) ^ 2 / 2) * (-1))) 0 := by
      simpa using (hexp.mul hlin.neg).const_mul 2
    rw [partialDeriv_eq_deriv_line hd, hline, hprod.deriv]
    ring_nf
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · simp only [fpkeSpatialOp_def, Fin.sum_univ_one, hdrift x, hdiff2 x]
    ring
  · simp only [fpkeErratumPlusOp_def, Fin.sum_univ_one, hdrift 0, hdiff2 0]
    norm_num
  · simp only [fpkeErratumPlusOp_def, Fin.sum_univ_one, hdrift 0, hdiff2 0]
    norm_num

end Papers.arxiv_2411_10900
