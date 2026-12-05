module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2407_08456.FloquetBloch
public import Papers.arxiv_2407_08456.Model1Homogenization

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Effective Macroscopic Behaviour for Model 1 with Constant Heat Capacity

Formalizes Section 5.1–5.2 of `arXiv:2407.08456v1`: dimensionalized leading-order
convection-diffusion behaviour (`\eqref{homog_order0_dim}`–`\eqref{GaussianInit}`), the
second-order macroscopic mean field for constant capacity $\gamma$
(`\eqref{def_mean_field_order2}`–`\eqref{beta1_2}`), explicit cell-problem coefficient reductions
(`\eqref{first_term_DD_Erho1}`, `L739`), strict positivity of the dispersive and dissipative
coefficients $\beta_1, \beta_2$ (`\eqref{def_betas}`), the energy dissipation identity
(`\eqref{energy_balance}`–`\eqref{def_energy}`), and closed-form bilayer formulas for
$\beta_1, \beta_2$ (`\eqref{beta1_2}`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.gamma0Dim`, `Papers.arxiv_2407_08456.sigma0Dim`,
  `Papers.arxiv_2407_08456.W0Dim`, `Papers.arxiv_2407_08456.effectiveReynolds`:
  dimensionalized leading-order effective parameters (`\eqref{dim_eff_param}`) and effective
  Reynolds/Péclet number, with scaling equivalence to `(gamma0, sigma0, W0)`.
* `Papers.arxiv_2407_08456.IsLeadingOrderPDEAdim`,
  `Papers.arxiv_2407_08456.IsLeadingOrderPDEDim`,
  `Papers.arxiv_2407_08456.isLeadingOrderPDEDim_iff_adim`: scaling equivalence between
  dimensionless `\eqref{homog_order0_adim}` and dimensionalized `\eqref{homog_order0_dim}`.
* `Papers.arxiv_2407_08456.gaussianInit`: Gaussian initial profile (`\eqref{GaussianInit}`),
  positivity, maximum `1` at `X0`, and reflection symmetry around `X0`.
* `Papers.arxiv_2407_08456.meanFieldOrder2`,
  `Papers.arxiv_2407_08456.model1SourceE_rho1_eq_betas`,
  `Papers.arxiv_2407_08456.secondOrderOpDimless_meanFieldOrder2`: second-order macroscopic mean
  field `\eqref{def_mean_field_order2}`, explicit $\mathcal{E}(\mathcal{T}_0)$ reduction, and
  $O(\eta^3)$ closure `\eqref{eq:def_eff_0}` $\to$ `\eqref{eq:final_eff_eq_rho1_non_dim}`.
* `Papers.arxiv_2407_08456.unitMean_sigma_mul_S_add_sigma_mul_M'_rho1`,
  `Papers.arxiv_2407_08456.unitMean_sigma_mul_N'_rho1`: explicit $\gamma \equiv 1$ cell-average
  identities (`\eqref{first_term_DD_Erho1}`, `L739`).
* `Papers.arxiv_2407_08456.beta1`, `Papers.arxiv_2407_08456.beta2`,
  `Papers.arxiv_2407_08456.beta1_pos`, `Papers.arxiv_2407_08456.beta2_pos`: dispersive and
  dissipative coefficients (`\eqref{def_betas}`) and strict positivity for non-constant $\sigma$.
* `Papers.arxiv_2407_08456.IsSecondOrderSolDimless`,
  `Papers.arxiv_2407_08456.IsSecondOrderSolDim`,
  `Papers.arxiv_2407_08456.isSecondOrderSolDim_iff_dimless`: scaling equivalence between
  `\eqref{eq:final_eff_eq_rho1_non_dim}` and `\eqref{eq:final_eff_eq_rho1}`.
* `Papers.arxiv_2407_08456.energyOrder2Interval`,
  `Papers.arxiv_2407_08456.energyOrder2Interval_hasDerivAt`,
  `Papers.arxiv_2407_08456.energyOrder2Real_hasDerivAt`,
  `Papers.arxiv_2407_08456.energyOrder2Real_deriv_nonpos`: interval and whole-line energy
  balance and monotonic decay (`\eqref{energy_balance}`–`\eqref{def_energy}`).
* `Papers.arxiv_2407_08456.beta1_bilayer`, `Papers.arxiv_2407_08456.beta2_bilayer`,
  `Papers.arxiv_2407_08456.bilayer_beta1_beta2_printed_neg_at_half`: closed-form bilayer
  formulas (`\eqref{beta1_2}`) and counterexample to the printed `-1 + \varphi^2` typo.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section 5.1, Eqs. `\eqref{homog_order0_dim}`–`\eqref{GaussianInit}` (L643–L679).
  * Section 5.2, Eqs. `\eqref{def_mean_field_order2}`–`\eqref{beta1_2}` (L693–L777).

## Formalization Notes

* In `\eqref{beta1_2}` (L775), both numerators print `(-1 + \varphi^2) \varphi^2` instead of
  `(-1 + \varphi)^2 \varphi^2 = (1 - \varphi)^2 \varphi^2`. For $\varphi = 1/2$ and
  $\bar\sigma_A \neq \bar\sigma_B$, `-1 + \varphi^2 = -3/4 < 0`, making both printed expressions
  strictly negative (`bilayer_beta1_beta2_printed_neg_at_half`) and contradicting
  $\beta_1 > 0, \beta_2 > 0$ in `\eqref{def_betas}` (L758).
-/

public section

namespace Papers.arxiv_2407_08456

open Filter MeasureTheory Set Topology intervalIntegral

private lemma hasDerivAt_fst_fderiv {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (x t : ℝ) :
    HasDerivAt (fun x' ↦ g x' t) (fderiv ℝ (Function.uncurry g) (x, t) (1, 0)) x := by
  have hd : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (x, t)) (x, t) :=
    (hg.differentiable one_ne_zero (x, t)).hasFDerivAt
  exact hd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private lemma hasDerivAt_snd_fderiv {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (x t : ℝ) :
    HasDerivAt (fun t' ↦ g x t') (fderiv ℝ (Function.uncurry g) (x, t) (0, 1)) t := by
  have hd : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (x, t)) (x, t) :=
    (hg.differentiable one_ne_zero (x, t)).hasFDerivAt
  exact hd.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

private lemma contDiff_deriv_fst {n : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (n + 1) (Function.uncurry g)) :
    ContDiff ℝ n (Function.uncurry (fun x t ↦ deriv (fun x' ↦ g x' t) x)) := by
  have hg1 : ContDiff ℝ 1 (Function.uncurry g) :=
    hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have heq : Function.uncurry (fun x t ↦ deriv (fun x' ↦ g x' t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (1, 0) :=
    funext fun ⟨x, t⟩ ↦ (hasDerivAt_fst_fderiv hg1 x t).deriv
  rw [heq]
  exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_deriv_snd {n : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (n + 1) (Function.uncurry g)) :
    ContDiff ℝ n (Function.uncurry (fun x t ↦ deriv (fun t' ↦ g x t') t)) := by
  have hg1 : ContDiff ℝ 1 (Function.uncurry g) :=
    hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have heq : Function.uncurry (fun x t ↦ deriv (fun t' ↦ g x t') t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (0, 1) :=
    funext fun ⟨x, t⟩ ↦ (hasDerivAt_snd_fderiv hg1 x t).deriv
  rw [heq]
  exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-! ### 1. Dimensionalized Leading-Order Behaviour (Section 5.1) -/

section LeadingOrderDim

/-- Dimensionalized effective heat capacity $\bar{\gamma}_0 = \langle \bar{\gamma} \rangle_h$
(`\eqref{dim_eff_param}`, L654). -/
noncomputable def gamma0Dim (h : ℝ) (gammaBar : ℝ → ℝ) : ℝ :=
  cellMean h gammaBar

theorem gamma0Dim_def (h : ℝ) (gammaBar : ℝ → ℝ) :
    gamma0Dim h gammaBar = cellMean h gammaBar := by
  unfold gamma0Dim; rfl

/-- Dimensionalized harmonic effective conductivity
$\bar{\sigma}_0 = \langle 1 / \bar{\sigma} \rangle_h^{-1}$ (`\eqref{dim_eff_param}`, L655). -/
noncomputable def sigma0Dim (h : ℝ) (sigmaBar : ℝ → ℝ) : ℝ :=
  (cellMean h (fun xi ↦ (sigmaBar xi)⁻¹))⁻¹

theorem sigma0Dim_def (h : ℝ) (sigmaBar : ℝ → ℝ) :
    sigma0Dim h sigmaBar = (cellMean h (fun xi ↦ (sigmaBar xi)⁻¹))⁻¹ := by
  unfold sigma0Dim; rfl

/-- Dimensionalized effective convective factor
$\mathcal{W}_0 = \langle \bar{\gamma} / \bar{\sigma} \rangle_h \bar{\sigma}_0 - \bar{\gamma}_0$
(`\eqref{dim_eff_param}`, L656). -/
noncomputable def W0Dim (h : ℝ) (sigmaBar gammaBar : ℝ → ℝ) : ℝ :=
  cellMean h (fun xi ↦ gammaBar xi / sigmaBar xi) * sigma0Dim h sigmaBar - gamma0Dim h gammaBar

theorem W0Dim_def (h : ℝ) (sigmaBar gammaBar : ℝ → ℝ) :
    W0Dim h sigmaBar gammaBar =
      cellMean h (fun xi ↦ gammaBar xi / sigmaBar xi) * sigma0Dim h sigmaBar -
        gamma0Dim h gammaBar := by
  unfold W0Dim; rfl

/-- Effective Péclet/Reynolds ratio $\frac{v_m \mathcal{W}_0}{\bar{\sigma}_0}$ (L671). -/
noncomputable def effectiveReynolds (vm h : ℝ) (sigmaBar gammaBar : ℝ → ℝ) : ℝ :=
  vm * W0Dim h sigmaBar gammaBar / sigma0Dim h sigmaBar

theorem effectiveReynolds_def (vm h : ℝ) (sigmaBar gammaBar : ℝ → ℝ) :
    effectiveReynolds vm h sigmaBar gammaBar =
      vm * W0Dim h sigmaBar gammaBar / sigma0Dim h sigmaBar := by
  unfold effectiveReynolds; rfl

/-- Periodicity equivalence between $h$-periodic $\bar{\sigma}$ and $1$-periodic
`p.sigmaUnit sigmaBar`. -/
theorem DiffusionScaling.sigmaUnit_periodic_iff (p : DiffusionScaling) (sigmaBar : ℝ → ℝ) :
    Function.Periodic (p.sigmaUnit sigmaBar) 1 ↔ Function.Periodic sigmaBar p.h := by
  refine ⟨fun hper xi ↦ ?_, p.sigmaUnit_periodic⟩
  have h1 := hper (xi / p.h)
  rw [p.sigmaUnit_def, p.sigmaUnit_def,
    show p.h * (xi / p.h + 1) = xi + p.h by field_simp [p.hh.ne'],
    mul_div_cancel₀ xi p.hh.ne'] at h1
  exact div_left_inj₀ p.hσ.ne' |>.mp h1

/-- Periodicity equivalence between $h$-periodic $\bar{\gamma}$ and $1$-periodic
`p.gammaUnit gammaBar`. -/
theorem DiffusionScaling.gammaUnit_periodic_iff (p : DiffusionScaling) (gammaBar : ℝ → ℝ) :
    Function.Periodic (p.gammaUnit gammaBar) 1 ↔ Function.Periodic gammaBar p.h := by
  refine ⟨fun hper xi ↦ ?_, p.gammaUnit_periodic⟩
  have h1 := hper (xi / p.h)
  rw [p.gammaUnit_def, p.gammaUnit_def,
    show p.h * (xi / p.h + 1) = xi + p.h by field_simp [p.hh.ne'],
    mul_div_cancel₀ xi p.hh.ne'] at h1
  exact div_left_inj₀ p.hγ.ne' |>.mp h1

/-- Scaling identity $\bar{\gamma}_0 = \gamma^\star \gamma_0$ (`\eqref{dim_eff_param}`). -/
theorem gamma0Dim_eq_gammaStar_mul_gamma0 (p : DiffusionScaling) (gammaBar : ℝ → ℝ) :
    gamma0Dim p.h gammaBar = p.gammaStar * gamma0 (p.gammaUnit gammaBar) := by
  rw [gamma0Dim_def, gamma0_def, p.unitMean_gammaUnit_eq]
  field_simp [p.hγ.ne']

/-- Scaling identity $\bar{\sigma}_0 = \sigma^\star \sigma_0$ (`\eqref{dim_eff_param}`). -/
theorem sigma0Dim_eq_sigmaStar_mul_sigma0 (p : DiffusionScaling) (sigmaBar : ℝ → ℝ) :
    sigma0Dim p.h sigmaBar = p.sigmaStar * sigma0 (p.sigmaUnit sigmaBar) := by
  rw [sigma0Dim_def, sigma0_def, cellMean_eq_unitMean_comp_mul p.hh]
  have heq : (fun y ↦ (p.sigmaUnit sigmaBar y)⁻¹) =
      fun y ↦ p.sigmaStar * (sigmaBar (p.h * y))⁻¹ := by
    ext y; rw [p.sigmaUnit_def]; field_simp [p.hσ.ne']
  rw [heq, unitMean_smul, mul_inv]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  field_simp

/-- Strict positivity of the dimensionalized effective heat capacity $\bar{\gamma}_0 > 0$. -/
theorem gamma0Dim_pos (p : DiffusionScaling) {B : Finset ℝ} {gammaBar : ℝ → ℝ}
    (hγ : IsPositiveLaminate B (p.gammaUnit gammaBar)) :
    0 < gamma0Dim p.h gammaBar := by
  rw [gamma0Dim_eq_gammaStar_mul_gamma0 p]; exact mul_pos p.hγ (gamma0_pos hγ)

/-- Strict positivity of the dimensionalized harmonic effective conductivity $\bar{\sigma}_0 > 0$.
-/
theorem sigma0Dim_pos (p : DiffusionScaling) {B : Finset ℝ} {sigmaBar : ℝ → ℝ}
    (hσ : IsPositiveLaminate B (p.sigmaUnit sigmaBar)) :
    0 < sigma0Dim p.h sigmaBar := by
  rw [sigma0Dim_eq_sigmaStar_mul_sigma0 p]; exact mul_pos p.hσ (sigma0_pos hσ)

/-- Scaling identity relating dimensionless $W_0$ to dimensionalized $\mathcal{W}_0$
(`\eqref{dim_eff_param}`): $v_m \mathcal{W}_0 = \sigma^\star \kappa^\star W_0$. -/
theorem vm_mul_W0Dim_eq_sigmaStar_mul_kappaStar_mul_W0 (p : DiffusionScaling) {B : Finset ℝ}
    {sigmaBar gammaBar P P' Q Q' : ℝ → ℝ} {vm : ℝ}
    (hσ : IsPositiveLaminate B (p.sigmaUnit sigmaBar))
    (hγ : IsPiecewiseReg B (p.gammaUnit gammaBar))
    (hP : IsCellP B (p.sigmaUnit sigmaBar) P P')
    (hQ : IsCellQ B (p.sigmaUnit sigmaBar) (p.gammaUnit gammaBar) (p.vDimless vm) Q Q') :
    vm * W0Dim p.h sigmaBar gammaBar =
      p.sigmaStar * p.kappaStar * W0 (p.sigmaUnit sigmaBar) Q' := by
  rw [W0_eq_dimless hσ hγ hP hQ, W0Dim_def, sigma0Dim_eq_sigmaStar_mul_sigma0 p,
    gamma0Dim_eq_gammaStar_mul_gamma0 p, cellMean_eq_unitMean_comp_mul p.hh,
    p.vDimless_def, p.vStar_def, p.alphaStar_def]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have hg : p.gammaStar ≠ 0 := p.hγ.ne'
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  rw [show (fun y ↦ p.gammaUnit gammaBar y * (p.sigmaUnit sigmaBar y)⁻¹) =
      fun y ↦ (p.sigmaStar / p.gammaStar) * (gammaBar (p.h * y) / sigmaBar (p.h * y)) by
    ext y; rw [p.gammaUnit_def, p.sigmaUnit_def]; field_simp, unitMean_smul]
  field_simp

/-- Scaling relation for the effective Péclet/Reynolds ratio (L671):
$\frac{v_m \mathcal{W}_0}{\bar{\sigma}_0} = \kappa^\star \frac{W_0}{\sigma_0}$. -/
theorem effectiveReynolds_eq_kappaStar_mul (p : DiffusionScaling) {B : Finset ℝ}
    {sigmaBar gammaBar P P' Q Q' : ℝ → ℝ} {vm : ℝ}
    (hσ : IsPositiveLaminate B (p.sigmaUnit sigmaBar))
    (hγ : IsPiecewiseReg B (p.gammaUnit gammaBar))
    (hP : IsCellP B (p.sigmaUnit sigmaBar) P P')
    (hQ : IsCellQ B (p.sigmaUnit sigmaBar) (p.gammaUnit gammaBar) (p.vDimless vm) Q Q') :
    effectiveReynolds vm p.h sigmaBar gammaBar =
      p.kappaStar * (W0 (p.sigmaUnit sigmaBar) Q' / sigma0 (p.sigmaUnit sigmaBar)) := by
  rw [effectiveReynolds_def, vm_mul_W0Dim_eq_sigmaStar_mul_kappaStar_mul_W0 p hσ hγ hP hQ,
    sigma0Dim_eq_sigmaStar_mul_sigma0 p]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  field_simp

/-- When $\bar{\gamma}$ is constant, $\mathcal{W}_0 = 0$ (L679). -/
theorem W0Dim_gamma_const {h : ℝ} (hh : h ≠ 0) {sigmaBar : ℝ → ℝ}
    (hinv : cellMean h (fun xi ↦ (sigmaBar xi)⁻¹) ≠ 0) (c : ℝ) :
    W0Dim h sigmaBar (fun _ ↦ c) = 0 := by
  rw [W0Dim_def, sigma0Dim_def, gamma0Dim_def, cellMean_const hh]
  have hc : cellMean h (fun xi ↦ c / sigmaBar xi) =
      c * cellMean h (fun xi ↦ (sigmaBar xi)⁻¹) := by
    rw [cellMean_def, cellMean_def]; simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hc, mul_assoc, mul_inv_cancel₀ hinv, mul_one, sub_self]

/-- When $\bar{\sigma}$ is a nonzero constant, $\mathcal{W}_0 = 0$ (L679). -/
theorem W0Dim_sigma_const {h c : ℝ} (hh : h ≠ 0) (hc : c ≠ 0) (gammaBar : ℝ → ℝ) :
    W0Dim h (fun _ ↦ c) gammaBar = 0 := by
  rw [W0Dim_def, sigma0Dim_def, gamma0Dim_def, cellMean_const hh, inv_inv]
  have hg : cellMean h (fun xi ↦ gammaBar xi / c) = c⁻¹ * cellMean h gammaBar := by
    rw [cellMean_def, cellMean_def]; simp_rw [div_eq_inv_mul]
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hg]; field_simp; ring

/-- Dimensionalized spacetime field $\Theta(X, \tau) = \Theta^\star T(\kappa^\star X,
(\kappa^\star)^2 \alpha^\star \tau)$ (`\eqref{eq:nondimparam}`, L344). -/
noncomputable def DiffusionScaling.dimField (p : DiffusionScaling) (T : ℝ → ℝ → ℝ)
    (X tau : ℝ) : ℝ :=
  p.thetaStar * T (p.xCoord X) (p.tCoord tau)

theorem DiffusionScaling.dimField_def (p : DiffusionScaling) (T : ℝ → ℝ → ℝ) (X tau : ℝ) :
    p.dimField T X tau = p.thetaStar * T (p.xCoord X) (p.tCoord tau) := by
  unfold dimField; rfl

/-- Dimensionalized heat source $F(X, \tau) = \sigma^\star \Theta^\star (\kappa^\star)^2
f(\kappa^\star X, (\kappa^\star)^2 \alpha^\star \tau)$ (`\eqref{eq:nondimparam}`, L344). -/
noncomputable def DiffusionScaling.dimSource (p : DiffusionScaling) (f : ℝ → ℝ → ℝ)
    (X tau : ℝ) : ℝ :=
  p.sigmaStar * p.thetaStar * p.kappaStar ^ 2 * f (p.xCoord X) (p.tCoord tau)

theorem DiffusionScaling.dimSource_def (p : DiffusionScaling) (f : ℝ → ℝ → ℝ) (X tau : ℝ) :
    p.dimSource f X tau =
      p.sigmaStar * p.thetaStar * p.kappaStar ^ 2 * f (p.xCoord X) (p.tCoord tau) := by
  unfold dimSource; rfl

/-- Pointwise dimensionless leading-order convection-diffusion PDE (`\eqref{homog_order0_adim}`,
L427): $\gamma_0 \partial_t \mathcal{T}_0 = \sigma_0 \partial^2_{xx}\mathcal{T}_0 +
W_0 \partial_x \mathcal{T}_0 + f$. -/
def IsLeadingOrderPDEAdim (gamma0Val sigma0Val W0Val : ℝ) (f T0 : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ T0 x t') t ∧
    Differentiable ℝ (fun x' ↦ T0 x' t) ∧
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ T0 x'' t) x') x ∧
    gamma0Val * deriv (fun t' ↦ T0 x t') t =
      sigma0Val * deriv (fun x' ↦ deriv (fun x'' ↦ T0 x'' t) x') x +
        W0Val * deriv (fun x' ↦ T0 x' t) x + f x t

theorem isLeadingOrderPDEAdim_def (gamma0Val sigma0Val W0Val : ℝ) (f T0 : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsLeadingOrderPDEAdim gamma0Val sigma0Val W0Val f T0 x t =
      (DifferentiableAt ℝ (fun t' ↦ T0 x t') t ∧
        Differentiable ℝ (fun x' ↦ T0 x' t) ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ T0 x'' t) x') x ∧
        gamma0Val * deriv (fun t' ↦ T0 x t') t =
          sigma0Val * deriv (fun x' ↦ deriv (fun x'' ↦ T0 x'' t) x') x +
            W0Val * deriv (fun x' ↦ T0 x' t) x + f x t) := by
  unfold IsLeadingOrderPDEAdim; rfl

/-- Pointwise dimensionalized leading-order convection-diffusion PDE (`\eqref{homog_order0_dim}`,
L647): $\bar{\gamma}_0 \partial_\tau \Theta_0 - v_m \mathcal{W}_0 \partial_X \Theta_0 =
\bar{\sigma}_0 \partial^2_{XX}\Theta_0 + F$. -/
def IsLeadingOrderPDEDim (gamma0Bar sigma0Bar vm W0Cal : ℝ) (F Theta0 : ℝ → ℝ → ℝ)
    (X tau : ℝ) : Prop :=
  DifferentiableAt ℝ (fun tau' ↦ Theta0 X tau') tau ∧
    Differentiable ℝ (fun X' ↦ Theta0 X' tau) ∧
    DifferentiableAt ℝ (fun X' ↦ deriv (fun X'' ↦ Theta0 X'' tau) X') X ∧
    gamma0Bar * deriv (fun tau' ↦ Theta0 X tau') tau -
        vm * W0Cal * deriv (fun X' ↦ Theta0 X' tau) X =
      sigma0Bar * deriv (fun X' ↦ deriv (fun X'' ↦ Theta0 X'' tau) X') X + F X tau

theorem isLeadingOrderPDEDim_def (gamma0Bar sigma0Bar vm W0Cal : ℝ) (F Theta0 : ℝ → ℝ → ℝ)
    (X tau : ℝ) :
    IsLeadingOrderPDEDim gamma0Bar sigma0Bar vm W0Cal F Theta0 X tau =
      (DifferentiableAt ℝ (fun tau' ↦ Theta0 X tau') tau ∧
        Differentiable ℝ (fun X' ↦ Theta0 X' tau) ∧
        DifferentiableAt ℝ (fun X' ↦ deriv (fun X'' ↦ Theta0 X'' tau) X') X ∧
        gamma0Bar * deriv (fun tau' ↦ Theta0 X tau') tau -
            vm * W0Cal * deriv (fun X' ↦ Theta0 X' tau) X =
          sigma0Bar * deriv (fun X' ↦ deriv (fun X'' ↦ Theta0 X'' tau) X') X + F X tau) := by
  unfold IsLeadingOrderPDEDim; rfl

private lemma differentiableAt_const_mul_comp_mul {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0)
    (g : ℝ → ℝ) (z : ℝ) :
    DifferentiableAt ℝ (fun s ↦ c * g (k * s)) z ↔ DifferentiableAt ℝ g (k * z) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ (h.comp z ((hasDerivAt_id' z).const_mul k).differentiableAt).const_mul c⟩
  rw [show z = k⁻¹ * (k * z) from (inv_mul_cancel_left₀ hk z).symm] at h
  have h1 : DifferentiableAt ℝ (fun u ↦ c⁻¹ * ((fun s ↦ c * g (k * s)) (k⁻¹ * u))) (k * z) :=
    (h.comp (k * z) ((hasDerivAt_id' (k * z)).const_mul k⁻¹).differentiableAt).const_mul c⁻¹
  rwa [show (fun u ↦ c⁻¹ * ((fun s ↦ c * g (k * s)) (k⁻¹ * u))) = g by
    ext u; dsimp only; rw [← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul, mul_inv_cancel_left₀ hk]]
    at h1

private lemma deriv_const_mul_comp_mul (c k : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    deriv (fun s ↦ c * g (k * s)) z = c * (k * deriv g (k * z)) := by
  rw [deriv_const_mul_field c, deriv_comp_mul_left k g z, smul_eq_mul]

/-- Exact scaling equivalence between the dimensionalized leading-order PDE
`\eqref{homog_order0_dim}` and the dimensionless leading-order PDE `\eqref{homog_order0_adim}`. -/
theorem isLeadingOrderPDEDim_iff_adim (p : DiffusionScaling) {B : Finset ℝ}
    {sigmaBar gammaBar P P' Q Q' : ℝ → ℝ} {vm : ℝ}
    (hσ : IsPositiveLaminate B (p.sigmaUnit sigmaBar))
    (hγ : IsPiecewiseReg B (p.gammaUnit gammaBar))
    (hP : IsCellP B (p.sigmaUnit sigmaBar) P P')
    (hQ : IsCellQ B (p.sigmaUnit sigmaBar) (p.gammaUnit gammaBar) (p.vDimless vm) Q Q')
    (f T0 : ℝ → ℝ → ℝ) (X tau : ℝ) :
    IsLeadingOrderPDEDim (gamma0Dim p.h gammaBar) (sigma0Dim p.h sigmaBar) vm
        (W0Dim p.h sigmaBar gammaBar) (p.dimSource f) (p.dimField T0) X tau ↔
      IsLeadingOrderPDEAdim (gamma0 (p.gammaUnit gammaBar)) (sigma0 (p.sigmaUnit sigmaBar))
        (W0 (p.sigmaUnit sigmaBar) Q') f T0 (p.xCoord X) (p.tCoord tau) := by
  rw [isLeadingOrderPDEDim_def, isLeadingOrderPDEAdim_def]
  have hΘ : p.thetaStar ≠ 0 := p.hΘ.ne'
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have hg : p.gammaStar ≠ 0 := p.hγ.ne'
  have htc : p.kappaStar ^ 2 * p.alphaStar ≠ 0 := (mul_pos (sq_pos_of_pos p.hk) p.alphaStar_pos).ne'
  have hdim_t : (fun tau' ↦ p.dimField T0 X tau') = fun tau' ↦
      p.thetaStar * (fun t' ↦ T0 (p.xCoord X) t') (p.kappaStar ^ 2 * p.alphaStar * tau') :=
    funext fun _ ↦ by rw [p.dimField_def, p.tCoord_def]
  have hdim_x : (fun X' ↦ p.dimField T0 X' tau) =
      fun X' ↦ p.thetaStar * (fun x' ↦ T0 x' (p.tCoord tau)) (p.kappaStar * X') :=
    funext fun _ ↦ by rw [p.dimField_def, p.xCoord_def]
  have hderiv_X_fun : (fun X' ↦ deriv (fun X'' ↦ p.dimField T0 X'' tau) X') =
      fun X' ↦ (p.thetaStar * p.kappaStar) *
        (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') (p.kappaStar * X') := by
    ext X'
    rw [hdim_x, deriv_const_mul_comp_mul p.thetaStar p.kappaStar
      (fun x'' ↦ T0 x'' (p.tCoord tau)) X']; ring
  have hd_tau : DifferentiableAt ℝ (fun tau' ↦ p.dimField T0 X tau') tau ↔
      DifferentiableAt ℝ (fun t' ↦ T0 (p.xCoord X) t') (p.tCoord tau) := by
    rw [hdim_t, p.tCoord_def]
    exact differentiableAt_const_mul_comp_mul hΘ htc (fun t' ↦ T0 (p.xCoord X) t') tau
  have hd_X : Differentiable ℝ (fun X' ↦ p.dimField T0 X' tau) ↔
      Differentiable ℝ (fun x' ↦ T0 x' (p.tCoord tau)) := by
    rw [hdim_x]
    refine ⟨fun h x ↦ ?_, fun h X' ↦ (differentiableAt_const_mul_comp_mul hΘ hk
      (fun x' ↦ T0 x' (p.tCoord tau)) X').mpr (h (p.kappaStar * X'))⟩
    simpa [mul_inv_cancel_left₀ hk] using (differentiableAt_const_mul_comp_mul hΘ hk
      (fun x' ↦ T0 x' (p.tCoord tau)) (p.kappaStar⁻¹ * x)).mp (h (p.kappaStar⁻¹ * x))
  have hd_XX : DifferentiableAt ℝ (fun X' ↦ deriv (fun X'' ↦ p.dimField T0 X'' tau) X') X ↔
      DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') (p.xCoord X) := by
    rw [hderiv_X_fun, p.xCoord_def]
    exact differentiableAt_const_mul_comp_mul (mul_ne_zero hΘ hk) hk
      (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') X
  have heq : (gamma0Dim p.h gammaBar * deriv (fun tau' ↦ p.dimField T0 X tau') tau -
        vm * W0Dim p.h sigmaBar gammaBar * deriv (fun X' ↦ p.dimField T0 X' tau) X =
      sigma0Dim p.h sigmaBar * deriv (fun X' ↦ deriv (fun X'' ↦ p.dimField T0 X'' tau) X') X +
        p.dimSource f X tau) ↔
      (gamma0 (p.gammaUnit gammaBar) * deriv (fun t' ↦ T0 (p.xCoord X) t') (p.tCoord tau) =
        sigma0 (p.sigmaUnit sigmaBar) *
          deriv (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') (p.xCoord X) +
          W0 (p.sigmaUnit sigmaBar) Q' * deriv (fun x' ↦ T0 x' (p.tCoord tau)) (p.xCoord X) +
          f (p.xCoord X) (p.tCoord tau)) := by
    have hdt : deriv (fun tau' ↦ p.dimField T0 X tau') tau =
        p.thetaStar * ((p.kappaStar ^ 2 * p.alphaStar) *
          deriv (fun t' ↦ T0 (p.xCoord X) t') (p.tCoord tau)) := by
      rw [hdim_t, p.tCoord_def]
      exact deriv_const_mul_comp_mul p.thetaStar (p.kappaStar ^ 2 * p.alphaStar)
        (fun t' ↦ T0 (p.xCoord X) t') tau
    have hdx : deriv (fun X' ↦ p.dimField T0 X' tau) X =
        p.thetaStar * (p.kappaStar * deriv (fun x' ↦ T0 x' (p.tCoord tau)) (p.xCoord X)) := by
      rw [hdim_x, p.xCoord_def]
      exact deriv_const_mul_comp_mul p.thetaStar p.kappaStar (fun x' ↦ T0 x' (p.tCoord tau)) X
    have hdxx : deriv (fun X' ↦ deriv (fun X'' ↦ p.dimField T0 X'' tau) X') X =
        (p.thetaStar * p.kappaStar) * (p.kappaStar *
          deriv (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') (p.xCoord X)) := by
      rw [hderiv_X_fun, p.xCoord_def]
      exact deriv_const_mul_comp_mul (p.thetaStar * p.kappaStar) p.kappaStar
        (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') X
    rw [hdt, hdx, hdxx, gamma0Dim_eq_gammaStar_mul_gamma0 p, sigma0Dim_eq_sigmaStar_mul_sigma0 p,
      vm_mul_W0Dim_eq_sigmaStar_mul_kappaStar_mul_W0 p hσ hγ hP hQ, p.dimSource_def,
      p.alphaStar_def]
    set S : ℝ := p.sigmaStar * p.thetaStar * p.kappaStar ^ 2
    have hS : S ≠ 0 := mul_ne_zero (mul_ne_zero hs hΘ) (pow_ne_zero 2 hk)
    set dt := deriv (fun t' ↦ T0 (p.xCoord X) t') (p.tCoord tau)
    set dx := deriv (fun x' ↦ T0 x' (p.tCoord tau)) (p.xCoord X)
    set dxx := deriv (fun x' ↦ deriv (fun x'' ↦ T0 x'' (p.tCoord tau)) x') (p.xCoord X)
    rw [show p.gammaStar * gamma0 (p.gammaUnit gammaBar) *
          (p.thetaStar * (p.kappaStar ^ 2 * (p.sigmaStar / p.gammaStar) * dt)) -
        p.sigmaStar * p.kappaStar * W0 (p.sigmaUnit sigmaBar) Q' *
          (p.thetaStar * (p.kappaStar * dx)) =
        S * (gamma0 (p.gammaUnit gammaBar) * dt - W0 (p.sigmaUnit sigmaBar) Q' * dx) by
      dsimp only [S]; field_simp,
      show p.sigmaStar * sigma0 (p.sigmaUnit sigmaBar) *
          (p.thetaStar * p.kappaStar * (p.kappaStar * dxx)) + S * f (p.xCoord X) (p.tCoord tau) =
        S * (sigma0 (p.sigmaUnit sigmaBar) * dxx + f (p.xCoord X) (p.tCoord tau)) by
      dsimp only [S]; ring, mul_eq_mul_left_iff, or_iff_left hS]
    constructor <;> intro h <;> linarith
  rw [hd_tau, hd_X, hd_XX, heq]

/-- Gaussian initial data $\theta_0(X) = \exp\left(-((X - X_0)/\nu)^2\right)$
(`\eqref{GaussianInit}`, L675). -/
noncomputable def gaussianInit (X0 nu X : ℝ) : ℝ :=
  Real.exp (-((X - X0) / nu) ^ 2)

theorem gaussianInit_def (X0 nu X : ℝ) :
    gaussianInit X0 nu X = Real.exp (-((X - X0) / nu) ^ 2) := by
  unfold gaussianInit; rfl

/-- Strict positivity of `gaussianInit` everywhere on $\mathbb{R}$. -/
theorem gaussianInit_pos (X0 nu X : ℝ) : 0 < gaussianInit X0 nu X := by
  rw [gaussianInit_def]
  exact Real.exp_pos _

/-- Peak value `1` of `gaussianInit` at its center `X0`. -/
@[simp]
theorem gaussianInit_center (X0 nu : ℝ) : gaussianInit X0 nu X0 = 1 := by
  rw [gaussianInit_def, sub_self, zero_div, sq, mul_zero, neg_zero, Real.exp_zero]

/-- Global upper bound `gaussianInit X0 nu X ≤ 1` attaining its maximum at `X0`. -/
theorem gaussianInit_le_one (X0 nu X : ℝ) : gaussianInit X0 nu X ≤ 1 := by
  rw [gaussianInit_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Strict maximum at `X0` whenever $\nu \neq 0$ and $X \neq X_0$. -/
theorem gaussianInit_lt_one_of_ne {X0 nu X : ℝ} (hnu : nu ≠ 0) (hX : X ≠ X0) :
    gaussianInit X0 nu X < 1 := by
  rw [gaussianInit_def, Real.exp_lt_one_iff, neg_lt_zero]
  exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hX) hnu)

/-- Symmetry of `gaussianInit` around `X0`. -/
theorem gaussianInit_symm (X0 nu d : ℝ) :
    gaussianInit X0 nu (X0 + d) = gaussianInit X0 nu (X0 - d) := by
  rw [gaussianInit_def, gaussianInit_def]
  congr 1
  ring

/-- Reflection invariance $\theta_0(2 X_0 - X) = \theta_0(X)$ around $X_0$. -/
theorem gaussianInit_reflect (X0 nu X : ℝ) :
    gaussianInit X0 nu (2 * X0 - X) = gaussianInit X0 nu X := by
  have h := gaussianInit_symm X0 nu (X0 - X)
  simpa [show X0 + (X0 - X) = 2 * X0 - X by ring] using h

end LeadingOrderDim

/-! ### 2. Second-Order Mean Field and Explicit Coefficients for $\gamma$ Constant (Section 5.2) -/

section SecondOrderMeanField

/-- Second-order macroscopic mean field
$\mathcal{T}^{(2)}(x, t) = \mathcal{T}_0(x, t) + \eta \mathcal{T}_1(x, t) +
\eta^2 \mathcal{T}_2(x, t)$ (`\eqref{def_mean_field_order2}`, L698). -/
def meanFieldOrder2 (eta : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  T0 x t + eta * T1 x t + eta ^ 2 * T2 x t

theorem meanFieldOrder2_def (eta : ℝ) (T0 T1 T2 : ℝ → ℝ → ℝ) (x t : ℝ) :
    meanFieldOrder2 eta T0 T1 T2 x t = T0 x t + eta * T1 x t + eta ^ 2 * T2 x t := by
  unfold meanFieldOrder2; rfl

@[simp]
theorem meanFieldOrder2_zero_eta (T0 T1 T2 : ℝ → ℝ → ℝ) (x t : ℝ) :
    meanFieldOrder2 0 T0 T1 T2 x t = T0 x t := by
  simp [meanFieldOrder2_def]

/-- Combining `\eqref{homog_order0_adim_recip}`, `\eqref{effective_eq_order1_rho1}`, and
`\eqref{effective_eq_order2_rho1}` when $f = 0$ yields `\eqref{eq:def_eff_0}` (L703):
$\partial_t \mathcal{T}^{(2)} - \sigma_0 \partial^2_{xx}\mathcal{T}^{(2)} =
\eta^2 \mathcal{E}(\mathcal{T}_0)$. -/
theorem meanFieldOrder2_heat_eq {eta sigma0Val E0 : ℝ} {T0 T1 T2 : ℝ → ℝ → ℝ} {x t : ℝ}
    (h0 : IsLeadingOrderPDEAdim 1 sigma0Val 0 (fun _ _ ↦ 0) T0 x t)
    (h1 : IsLeadingOrderPDEAdim 1 sigma0Val 0 (fun _ _ ↦ 0) T1 x t)
    (h2 : IsLeadingOrderPDEAdim 1 sigma0Val 0 (fun _ _ ↦ E0) T2 x t) :
    DifferentiableAt ℝ (fun t' ↦ meanFieldOrder2 eta T0 T1 T2 x t') t ∧
      Differentiable ℝ (fun x' ↦ meanFieldOrder2 eta T0 T1 T2 x' t) ∧
      DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ meanFieldOrder2 eta T0 T1 T2 x'' t) x') x ∧
      deriv (fun t' ↦ meanFieldOrder2 eta T0 T1 T2 x t') t -
          sigma0Val * deriv (fun x' ↦ deriv (fun x'' ↦ meanFieldOrder2 eta T0 T1 T2 x'' t) x') x =
        eta ^ 2 * E0 := by
  rw [isLeadingOrderPDEAdim_def] at h0 h1 h2
  obtain ⟨ht0, hx0, hxx0, heq0⟩ := h0
  obtain ⟨ht1, hx1, hxx1, heq1⟩ := h1
  obtain ⟨ht2, hx2, hxx2, heq2⟩ := h2
  have hd_t : HasDerivAt (fun t' ↦ meanFieldOrder2 eta T0 T1 T2 x t')
      (deriv (fun t' ↦ T0 x t') t + eta * deriv (fun t' ↦ T1 x t') t +
        eta ^ 2 * deriv (fun t' ↦ T2 x t') t) t := by
    simp only [meanFieldOrder2_def]
    exact (ht0.hasDerivAt.add (ht1.hasDerivAt.const_mul eta)).add
      (ht2.hasDerivAt.const_mul (eta ^ 2))
  have hdx_fun : (fun x' ↦ deriv (fun x'' ↦ meanFieldOrder2 eta T0 T1 T2 x'' t) x') =
      fun x' ↦ deriv (fun x'' ↦ T0 x'' t) x' + eta * deriv (fun x'' ↦ T1 x'' t) x' +
        eta ^ 2 * deriv (fun x'' ↦ T2 x'' t) x' := by
    ext x'
    apply HasDerivAt.deriv
    simp only [meanFieldOrder2_def]
    exact ((hx0 x').hasDerivAt.add ((hx1 x').hasDerivAt.const_mul eta)).add
      ((hx2 x').hasDerivAt.const_mul (eta ^ 2))
  have hd_xx : HasDerivAt (fun x' ↦ deriv (fun x'' ↦ meanFieldOrder2 eta T0 T1 T2 x'' t) x')
      (deriv (fun x' ↦ deriv (fun x'' ↦ T0 x'' t) x') x +
        eta * deriv (fun x' ↦ deriv (fun x'' ↦ T1 x'' t) x') x +
        eta ^ 2 * deriv (fun x' ↦ deriv (fun x'' ↦ T2 x'' t) x') x) x := by
    rw [hdx_fun]
    exact (hxx0.hasDerivAt.add (hxx1.hasDerivAt.const_mul eta)).add
      (hxx2.hasDerivAt.const_mul (eta ^ 2))
  refine ⟨hd_t.differentiableAt, fun x' ↦ ?_, hd_xx.differentiableAt, ?_⟩
  · simp only [meanFieldOrder2_def]
    exact ((hx0 x').add ((hx1 x').const_mul eta)).add ((hx2 x').const_mul (eta ^ 2))
  · rw [hd_t.deriv, hd_xx.deriv]
    linear_combination heq0 + eta * heq1 + eta ^ 2 * heq2

/-- Eq. `\eqref{first_term_DD_Erho1}` (L724): when $\gamma \equiv 1$,
$\langle \sigma S \rangle + \langle \sigma M' \rangle = \langle P^2 \rangle$. -/
theorem unitMean_sigma_mul_S_add_sigma_mul_M'_rho1 {B : Finset ℝ} {σ P P' S S' M M' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hS : IsCellS B σ (fun _ ↦ 1) P S S') (hM : IsCellM B σ (fun _ ↦ 1) P S S' M M') :
    unitMean (fun y ↦ σ y * S y) + unitMean (fun y ↦ σ y * M' y) =
      unitMean (fun y ↦ P y ^ 2) := by
  have hS0 := isCellS_iff.mp hS
  have hreg := IsPositiveLaminate.reg hσ
  have h1 : unitMean (fun y ↦ σ y * S y * P' y) = -unitMean (fun y ↦ σ y * S y) := by
    have heq : (fun y ↦ σ y * S y * P' y) = fun y ↦ sigma0 σ * S y - σ y * S y := by
      ext y
      have hs := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
      linear_combination S y * hs
    rw [heq, unitMean_sub (hS0.c1.toIsPiecewiseReg.const_mul (sigma0 σ)).intervalIntegrable
      (hreg.mul hS0.c1.toIsPiecewiseReg).intervalIntegrable, unitMean_smul, hS0.mean_zero,
      mul_zero, zero_sub]
  have h2 : unitMean (fun y ↦ σ y * S' y * P y) =
      -(sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y ^ 2) := by
    have heq : (fun y ↦ σ y * S' y * P y) = fun y ↦ -(sigma0 σ)⁻¹ * (σ y * P y ^ 2) := by
      ext y
      rw [S'_eq_neg_inv_sigma0_mul_P hσ hP hS y]
      ring
    rw [heq, unitMean_smul]
  linarith [eq_IPPM_rho1 hσ hP hS hM]

/-- Eq. at L739: when $\gamma \equiv 1$,
$\langle \sigma N' \rangle = v^2 \langle P^2 / \sigma \rangle$. -/
theorem unitMean_sigma_mul_N'_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' S V V' N N' : ℝ → ℝ}
    {v : ℝ} (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (hV : IsCellV B σ (fun _ ↦ 1) Q V V' v)
    (hN : IsCellN B σ (fun _ ↦ 1) P P' Q Q' R S V V' N N' v) :
    unitMean (fun y ↦ σ y * N' y) = v ^ 2 * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹) := by
  rw [eq_IPPN_rho1 hσ hP hQ hR hV hN]
  have heq : (fun y ↦ P y * R' y) = fun y ↦ -v * (P y ^ 2 * (σ y)⁻¹) := by
    ext y
    rw [R'_eq_rho1 hσ hP hQ hR y]
    ring
  rw [heq, unitMean_smul]
  ring

/-- Eq. `\eqref{eq:nonnulNbeta}` (L637 & L705): when $\gamma \equiv 1$,
$\langle \sigma R \rangle + \langle \sigma L' \rangle -
\frac{1}{\sigma_0}\langle \sigma P \rangle \langle \sigma R' \rangle = 2 v \langle P^2 \rangle$. -/
theorem coeff_N_sigma_rho1 {B : Finset ℝ} {σ P P' Q Q' R R' S S' L L' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hQ : IsCellQ B σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B σ (fun _ ↦ 1) P Q Q' R R' v)
    (hS : IsCellS B σ (fun _ ↦ 1) P S S')
    (hL : IsCellL B σ (fun _ ↦ 1) P Q Q' R R' S L L' v) :
    unitMean (fun y ↦ σ y * R y) + unitMean (fun y ↦ σ y * L' y) -
        (sigma0 σ)⁻¹ * unitMean (fun y ↦ σ y * P y) * unitMean (fun y ↦ σ y * R' y) =
      2 * v * unitMean (fun y ↦ P y ^ 2) := by
  have hR0 := isCellR_iff.mp hR
  have hRP' : unitMean (fun y ↦ σ y * R y * P' y) = -unitMean (fun y ↦ σ y * R y) := by
    rw [show (fun y ↦ σ y * R y * P' y) = fun y ↦ σ y * P' y * R y by ext y; ring]
    exact unitMean_sigma_mul_P'_mul_R hσ hP hR0.c1.toIsPiecewiseReg hR0.mean_zero
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  rw [eq_IPPL_rho1 hσ hP hQ hR hS hL, hRP', unitMean_sigma_mul_R'_mul_P_rho1 hσ hP hQ hR,
    unitMean_S'_mul_P_rho1 hσ hP hS]
  field_simp
  ring

/-- Second-order dispersive coefficient $\beta_1 = \langle P^2 \rangle$
(`\eqref{def_betas}`, L758). -/
noncomputable def beta1 (P : ℝ → ℝ) : ℝ :=
  unitMean (fun y ↦ P y ^ 2)

theorem beta1_def (P : ℝ → ℝ) : beta1 P = unitMean (fun y ↦ P y ^ 2) := by
  unfold beta1; rfl

/-- Second-order dissipative coefficient
$\beta_2 = \frac{1}{\sigma^\star} \langle P^2 / \sigma \rangle$ (`\eqref{def_betas}`, L758). -/
noncomputable def beta2 (sigmaStar : ℝ) (σ P : ℝ → ℝ) : ℝ :=
  sigmaStar⁻¹ * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹)

theorem beta2_def (sigmaStar : ℝ) (σ P : ℝ → ℝ) :
    beta2 sigmaStar σ P = sigmaStar⁻¹ * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹) := by
  unfold beta2; rfl

/-- Non-negativity of the dispersive coefficient $\beta_1 = \langle P^2 \rangle \ge 0$. -/
theorem beta1_nonneg (P : ℝ → ℝ) : 0 ≤ beta1 P := by
  rw [beta1_def]; exact unitMean_nonneg fun _ _ ↦ sq_nonneg _

/-- Non-negativity of the dissipative coefficient $\beta_2 \ge 0$ for $\sigma^\star > 0$. -/
theorem beta2_nonneg {B : Finset ℝ} {sigmaStar : ℝ} (hs : 0 < sigmaStar) {σ : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (P : ℝ → ℝ) :
    0 ≤ beta2 sigmaStar σ P := by
  rw [beta2_def]
  exact mul_nonneg (inv_pos.mpr hs).le
    (unitMean_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hσ.pos y).le))

/-- Strict positivity $\beta_1 = \langle P^2 \rangle > 0$ (`\eqref{def_betas}`, L758) whenever
$\sigma$ is not constant on $(0, 1) \setminus B$. -/
theorem beta1_pos {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hnonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = c) :
    0 < beta1 P := by
  have hP0 := isCellP_iff.mp hP
  refine lt_of_le_of_ne (beta1_nonneg P) fun h0 ↦ hnonconst ⟨sigma0 σ, fun y hy hyB ↦ ?_⟩
  rw [beta1_def] at h0
  have hP'0 := deriv_eq_zero_of_unitMean_sq_eq_zero hP0.c1 hP0.mean_zero
    (fun _ _ _ ↦ rfl) h0.symm y hy hyB
  simpa [hP'0] using sigma_mul_P'_add_one_eq_sigma0 hσ hP y

/-- Strict positivity $\beta_2 = \frac{1}{\sigma^\star}\langle P^2 / \sigma \rangle > 0$
(`\eqref{def_betas}`, L758) whenever $\sigma^\star > 0$ and $\sigma$ is not constant on
$(0, 1) \setminus B$. -/
theorem beta2_pos {B : Finset ℝ} {sigmaStar : ℝ} (hs : 0 < sigmaStar) {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P')
    (hnonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = c) :
    0 < beta2 sigmaStar σ P := by
  have hP0 := isCellP_iff.mp hP
  obtain ⟨M, hM⟩ := hσ.reg.bdd
  have hMpos : 0 < M := lt_of_lt_of_le (hσ.pos 0) ((le_abs_self (σ 0)).trans (hM 0))
  have hle : M⁻¹ * beta1 P ≤ unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹) := by
    rw [beta1_def, ← unitMean_smul, unitMean_def, unitMean_def]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hP0.c1.toIsPiecewiseReg.sq.const_mul M⁻¹).intervalIntegrable
      (hP0.c1.toIsPiecewiseReg.sq.mul hσ.inv_reg).intervalIntegrable fun y _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (hσ.pos y) ((le_abs_self (σ y)).trans (hM y))) (sq_nonneg _)
  rw [beta2_def]
  exact lt_of_lt_of_le
    (mul_pos (inv_pos.mpr hs) (mul_pos (inv_pos.mpr hMpos) (beta1_pos hσ hP hnonconst)))
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs.le))

/-- Dimensionless second-order effective differential operator for $\gamma \equiv 1$
(`\eqref{eq:final_eff_eq_rho1_non_dim}`, L745):
$\partial_t \mathcal{T} - \left(\sigma_0 + \eta^2 v^2 \langle P^2 / \sigma \rangle\right)
\partial^2_{xx}\mathcal{T} - 2 \eta^2 v \langle P^2 \rangle \partial^3_{xxx}\mathcal{T} -
\eta^2 \langle P^2 \rangle \partial^3_{txx}\mathcal{T}$. -/
noncomputable def secondOrderOpDimless (eta v : ℝ) (σ P : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ T x t') t -
    (sigma0 σ + eta ^ 2 * v ^ 2 * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹)) *
      deriv (deriv (fun x' ↦ T x' t)) x -
    2 * eta ^ 2 * v * beta1 P * deriv (deriv (deriv (fun x' ↦ T x' t))) x -
    eta ^ 2 * beta1 P * deriv (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) x) t

theorem secondOrderOpDimless_def (eta v : ℝ) (σ P : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    secondOrderOpDimless eta v σ P T x t =
      deriv (fun t' ↦ T x t') t -
        (sigma0 σ + eta ^ 2 * v ^ 2 * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹)) *
          deriv (deriv (fun x' ↦ T x' t)) x -
        2 * eta ^ 2 * v * beta1 P * deriv (deriv (deriv (fun x' ↦ T x' t))) x -
        eta ^ 2 * beta1 P * deriv (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) x) t := by
  unfold secondOrderOpDimless; rfl

/-- Explicit reduction of the second-order source operator $\mathcal{E}(\mathcal{T}_0)$ for
$\gamma \equiv 1$ (`\eqref{eq:source_term_E_rho1}`–`L739`):
$\mathcal{E}(\mathcal{T}_0) = 2 v \beta_1 \partial^3_{xxx}\mathcal{T}_0 +
\beta_1 \partial^3_{txx}\mathcal{T}_0 +
v^2 \langle P^2 / \sigma \rangle \partial^2_{xx}\mathcal{T}_0$. -/
theorem model1SourceE_rho1_eq_betas {B_set : Finset ℝ}
    {σ P P' Q Q' R R' S S' V V' L L' M M' N N' O O' : ℝ → ℝ} {v : ℝ}
    (hσ : IsPositiveLaminate B_set σ) (hP : IsCellP B_set σ P P')
    (hQ : IsCellQ B_set σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B_set σ (fun _ ↦ 1) P Q Q' R R' v)
    (hS : IsCellS B_set σ (fun _ ↦ 1) P S S') (hV : IsCellV B_set σ (fun _ ↦ 1) Q V V' v)
    (hL : IsCellL B_set σ (fun _ ↦ 1) P Q Q' R R' S L L' v)
    (hM : IsCellM B_set σ (fun _ ↦ 1) P S S' M M')
    (hN : IsCellN B_set σ (fun _ ↦ 1) P P' Q Q' R S V V' N N' v)
    (hO : IsCellO B_set σ (fun _ ↦ 1) V O O' v)
    (T0xxx T0txx T0tx T0tt T0xx T0x T0t : ℝ) :
    model1SourceE σ (fun _ ↦ 1) P P' Q Q' R R' S V L' M' N' O' v
        T0xxx T0txx T0tx T0tt T0xx T0x T0t =
      2 * v * beta1 P * T0xxx + beta1 P * T0txx +
        v ^ 2 * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹) * T0xx := by
  rw [model1SourceE_rho1 hσ hP hQ hR hS hV hO, nonRecipCoeffSigma_eq hσ hP hQ hR hS hL,
    unitMean_sigma_mul_S_add_sigma_mul_M'_rho1 hσ hP hS hM,
    unitMean_sigma_mul_N'_rho1 hσ hP hQ hR hV hN, beta1_def]

/-- Mean-field closure (`\eqref{eq:def_eff_0}` $\to$ `\eqref{eq:final_eff_eq_rho1_non_dim}`,
L703–L745): when $f = 0$ and $\gamma \equiv 1$, combining the homogenized hierarchy
$\partial_t \mathcal{T}_0 = \sigma_0 \partial^2_{xx}\mathcal{T}_0$,
$\partial_t \mathcal{T}_1 = \sigma_0 \partial^2_{xx}\mathcal{T}_1$, and
$\partial_t \mathcal{T}_2 - \sigma_0 \partial^2_{xx}\mathcal{T}_2 = \mathcal{E}(\mathcal{T}_0)$
for $C^3$ fields $\mathcal{T}_0, \mathcal{T}_1, \mathcal{T}_2$ proves both `\eqref{eq:def_eff_0}`
and that $\mathcal{T}^{(2)} = \mathcal{T}_0 + \eta \mathcal{T}_1 + \eta^2 \mathcal{T}_2$ satisfies
`secondOrderOpDimless` up to the explicit $O(\eta^3)$ remainder. -/
theorem secondOrderOpDimless_meanFieldOrder2 {B_set : Finset ℝ}
    {σ P P' Q Q' R R' S S' V V' L L' M M' N N' O O' : ℝ → ℝ} {eta v x t : ℝ}
    {T0 T1 T2 : ℝ → ℝ → ℝ}
    (hσ : IsPositiveLaminate B_set σ) (hP : IsCellP B_set σ P P')
    (hQ : IsCellQ B_set σ (fun _ ↦ 1) v Q Q') (hR : IsCellR B_set σ (fun _ ↦ 1) P Q Q' R R' v)
    (hS : IsCellS B_set σ (fun _ ↦ 1) P S S') (hV : IsCellV B_set σ (fun _ ↦ 1) Q V V' v)
    (hL : IsCellL B_set σ (fun _ ↦ 1) P Q Q' R R' S L L' v)
    (hM : IsCellM B_set σ (fun _ ↦ 1) P S S' M M')
    (hN : IsCellN B_set σ (fun _ ↦ 1) P P' Q Q' R S V V' N N' v)
    (hO : IsCellO B_set σ (fun _ ↦ 1) V O O' v)
    (hT0 : ContDiff ℝ 3 (Function.uncurry T0))
    (hT1 : ContDiff ℝ 3 (Function.uncurry T1))
    (hT2 : ContDiff ℝ 3 (Function.uncurry T2))
    (heq0 : deriv (fun t' ↦ T0 x t') t = sigma0 σ * deriv (deriv (fun x' ↦ T0 x' t)) x)
    (heq1 : deriv (fun t' ↦ T1 x t') t = sigma0 σ * deriv (deriv (fun x' ↦ T1 x' t)) x)
    (heq2 : deriv (fun t' ↦ T2 x t') t - sigma0 σ * deriv (deriv (fun x' ↦ T2 x' t)) x =
      model1SourceE σ (fun _ ↦ 1) P P' Q Q' R R' S V L' M' N' O' v
        (deriv (deriv (deriv (fun x' ↦ T0 x' t))) x)
        (deriv (fun t' ↦ deriv (deriv (fun x' ↦ T0 x' t')) x) t)
        (deriv (fun t' ↦ deriv (fun x' ↦ T0 x' t') x) t)
        (deriv (deriv (fun t' ↦ T0 x t')) t)
        (deriv (deriv (fun x' ↦ T0 x' t)) x)
        (deriv (fun x' ↦ T0 x' t) x)
        (deriv (fun t' ↦ T0 x t') t)) :
    let Tmean := meanFieldOrder2 eta T0 T1 T2
    let rem := fun W : ℝ → ℝ → ℝ ↦
      v ^ 2 * unitMean (fun y ↦ P y ^ 2 * (σ y)⁻¹) * deriv (deriv (fun x' ↦ W x' t)) x +
        2 * v * beta1 P * deriv (deriv (deriv (fun x' ↦ W x' t))) x +
        beta1 P * deriv (fun t' ↦ deriv (deriv (fun x' ↦ W x' t')) x) t
    deriv (fun t' ↦ Tmean x t') t - sigma0 σ * deriv (deriv (fun x' ↦ Tmean x' t)) x =
        eta ^ 2 * rem T0 ∧
      secondOrderOpDimless eta v σ P Tmean x t = -eta ^ 3 * (rem T1 + eta * rem T2) := by
  intro Tmean rem
  have hd_snd : ∀ {W : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (Function.uncurry W) →
      DifferentiableAt ℝ (fun t' ↦ W x t') t := fun hW ↦
    (hasDerivAt_snd_fderiv hW x t).differentiableAt
  have hd_fst : ∀ {W : ℝ → ℝ → ℝ}, ContDiff ℝ 1 (Function.uncurry W) → ∀ x' s,
      DifferentiableAt ℝ (fun x'' ↦ W x'' s) x' := fun hW x' s ↦
    (hasDerivAt_fst_fderiv hW x' s).differentiableAt
  have hc1_0 := contDiff_deriv_fst (n := 2) hT0
  have hc1_1 := contDiff_deriv_fst (n := 2) hT1
  have hc1_2 := contDiff_deriv_fst (n := 2) hT2
  have hc2_0 := contDiff_deriv_fst (n := 1) hc1_0
  have hc2_1 := contDiff_deriv_fst (n := 1) hc1_1
  have hc2_2 := contDiff_deriv_fst (n := 1) hc1_2
  have hdt : deriv (fun t' ↦ Tmean x t') t =
      deriv (fun t' ↦ T0 x t') t + eta * deriv (fun t' ↦ T1 x t') t +
        eta ^ 2 * deriv (fun t' ↦ T2 x t') t := by
    apply HasDerivAt.deriv
    simp only [Tmean, meanFieldOrder2_def]
    exact ((hd_snd (hT0.of_le (by norm_num))).hasDerivAt.add
      ((hd_snd (hT1.of_le (by norm_num))).hasDerivAt.const_mul eta)).add
      ((hd_snd (hT2.of_le (by norm_num))).hasDerivAt.const_mul (eta ^ 2))
  have hdx : ∀ s, deriv (fun x' ↦ Tmean x' s) = fun x' ↦
      deriv (fun x'' ↦ T0 x'' s) x' + eta * deriv (fun x'' ↦ T1 x'' s) x' +
        eta ^ 2 * deriv (fun x'' ↦ T2 x'' s) x' := fun s ↦ funext fun x' ↦ HasDerivAt.deriv <| by
    simp only [Tmean, meanFieldOrder2_def]
    exact ((hd_fst (hT0.of_le (by norm_num)) x' s).hasDerivAt.add
      ((hd_fst (hT1.of_le (by norm_num)) x' s).hasDerivAt.const_mul eta)).add
      ((hd_fst (hT2.of_le (by norm_num)) x' s).hasDerivAt.const_mul (eta ^ 2))
  have hdxx : ∀ s, deriv (deriv (fun x' ↦ Tmean x' s)) = fun x' ↦
      deriv (deriv (fun x'' ↦ T0 x'' s)) x' + eta * deriv (deriv (fun x'' ↦ T1 x'' s)) x' +
        eta ^ 2 * deriv (deriv (fun x'' ↦ T2 x'' s)) x' := fun s ↦ funext fun x' ↦ by
    rw [hdx s]
    exact HasDerivAt.deriv <|
      ((hd_fst (hc1_0.of_le one_le_two) x' s).hasDerivAt.add
        ((hd_fst (hc1_1.of_le one_le_two) x' s).hasDerivAt.const_mul eta)).add
        ((hd_fst (hc1_2.of_le one_le_two) x' s).hasDerivAt.const_mul (eta ^ 2))
  have hdxxx : deriv (deriv (deriv (fun x' ↦ Tmean x' t))) x =
      deriv (deriv (deriv (fun x' ↦ T0 x' t))) x +
        eta * deriv (deriv (deriv (fun x' ↦ T1 x' t))) x +
        eta ^ 2 * deriv (deriv (deriv (fun x' ↦ T2 x' t))) x := by
    rw [hdxx t]
    exact HasDerivAt.deriv <|
      ((hd_fst hc2_0 x t).hasDerivAt.add ((hd_fst hc2_1 x t).hasDerivAt.const_mul eta)).add
        ((hd_fst hc2_2 x t).hasDerivAt.const_mul (eta ^ 2))
  have hdtxx : deriv (fun t' ↦ deriv (deriv (fun x' ↦ Tmean x' t')) x) t =
      deriv (fun t' ↦ deriv (deriv (fun x' ↦ T0 x' t')) x) t +
        eta * deriv (fun t' ↦ deriv (deriv (fun x' ↦ T1 x' t')) x) t +
        eta ^ 2 * deriv (fun t' ↦ deriv (deriv (fun x' ↦ T2 x' t')) x) t := by
    rw [show (fun t' ↦ deriv (deriv (fun x' ↦ Tmean x' t')) x) = fun t' ↦
      deriv (deriv (fun x'' ↦ T0 x'' t')) x + eta * deriv (deriv (fun x'' ↦ T1 x'' t')) x +
        eta ^ 2 * deriv (deriv (fun x'' ↦ T2 x'' t')) x from funext fun s ↦ congrFun (hdxx s) x]
    exact HasDerivAt.deriv <|
      ((hd_snd hc2_0).hasDerivAt.add ((hd_snd hc2_1).hasDerivAt.const_mul eta)).add
        ((hd_snd hc2_2).hasDerivAt.const_mul (eta ^ 2))
  rw [model1SourceE_rho1_eq_betas hσ hP hQ hR hS hV hL hM hN hO] at heq2
  have hpart1 : deriv (fun t' ↦ Tmean x t') t -
      sigma0 σ * deriv (deriv (fun x' ↦ Tmean x' t)) x = eta ^ 2 * rem T0 := by
    rw [hdt, congrFun (hdxx t) x]; dsimp only [rem]
    linear_combination heq0 + eta * heq1 + eta ^ 2 * heq2
  refine ⟨hpart1, ?_⟩
  rw [secondOrderOpDimless_def, hdt, congrFun (hdxx t) x, hdxxx, hdtxx]
  dsimp only [rem]
  linear_combination heq0 + eta * heq1 + eta ^ 2 * heq2

/-- Dimensionalized second-order effective differential operator for constant $\bar{\gamma}$
(`\eqref{eq:final_eff_eq_rho1}`, L752):
$\bar{\gamma} \partial_\tau \Theta - \left(\bar{\sigma}_0 + h^2 v_m^2 \bar{\gamma}^2 \beta_2\right)
\partial^2_{XX}\Theta - 2 h^2 v_m \bar{\gamma} \beta_1 \partial^3_{XXX}\Theta -
h^2 \bar{\gamma} \beta_1 \partial^3_{\tau XX}\Theta$. -/
noncomputable def secondOrderOpDim (sigma0Bar gammaBar h vm b1 b2 : ℝ) (Theta : ℝ → ℝ → ℝ)
    (X tau : ℝ) : ℝ :=
  gammaBar * deriv (fun tau' ↦ Theta X tau') tau -
    (sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2) *
      deriv (deriv (fun X' ↦ Theta X' tau)) X -
    2 * h ^ 2 * vm * gammaBar * b1 * deriv (deriv (deriv (fun X' ↦ Theta X' tau))) X -
    h ^ 2 * gammaBar * b1 * deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Theta X' tau')) X) tau

theorem secondOrderOpDim_def (sigma0Bar gammaBar h vm b1 b2 : ℝ) (Theta : ℝ → ℝ → ℝ)
    (X tau : ℝ) :
    secondOrderOpDim sigma0Bar gammaBar h vm b1 b2 Theta X tau =
      gammaBar * deriv (fun tau' ↦ Theta X tau') tau -
        (sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2) *
          deriv (deriv (fun X' ↦ Theta X' tau)) X -
        2 * h ^ 2 * vm * gammaBar * b1 * deriv (deriv (deriv (fun X' ↦ Theta X' tau))) X -
        h ^ 2 * gammaBar * b1 *
          deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Theta X' tau')) X) tau := by
  unfold secondOrderOpDim; rfl

/-- Classical $C^3$ solution predicate for the dimensionless second-order effective PDE
`\eqref{eq:final_eff_eq_rho1_non_dim}` (L745). -/
def IsSecondOrderSolDimless (eta v : ℝ) (σ P : ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry T) ∧ ∀ x t : ℝ, secondOrderOpDimless eta v σ P T x t = 0

theorem isSecondOrderSolDimless_def (eta v : ℝ) (σ P : ℝ → ℝ) (T : ℝ → ℝ → ℝ) :
    IsSecondOrderSolDimless eta v σ P T =
      (ContDiff ℝ 3 (Function.uncurry T) ∧
        ∀ x t : ℝ, secondOrderOpDimless eta v σ P T x t = 0) := by
  unfold IsSecondOrderSolDimless; rfl

/-- Classical $C^3$ solution predicate for the dimensionalized second-order effective PDE
`\eqref{eq:final_eff_eq_rho1}` (L752). -/
def IsSecondOrderSolDim (sigma0Bar gammaBar h vm b1 b2 : ℝ) (Theta : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry Theta) ∧
    ∀ X tau : ℝ, secondOrderOpDim sigma0Bar gammaBar h vm b1 b2 Theta X tau = 0

theorem isSecondOrderSolDim_def (sigma0Bar gammaBar h vm b1 b2 : ℝ) (Theta : ℝ → ℝ → ℝ) :
    IsSecondOrderSolDim sigma0Bar gammaBar h vm b1 b2 Theta =
      (ContDiff ℝ 3 (Function.uncurry Theta) ∧
        ∀ X tau : ℝ, secondOrderOpDim sigma0Bar gammaBar h vm b1 b2 Theta X tau = 0) := by
  unfold IsSecondOrderSolDim; rfl

/-- Pointwise operator scaling identity between `\eqref{eq:final_eff_eq_rho1}` and
`\eqref{eq:final_eff_eq_rho1_non_dim}` when $\bar{\gamma} = \gamma^\star$. -/
theorem secondOrderOpDim_dimField_eq (p : DiffusionScaling) (sigmaBar P : ℝ → ℝ) (vm : ℝ)
    (T : ℝ → ℝ → ℝ) (X tau : ℝ) :
    secondOrderOpDim (sigma0Dim p.h sigmaBar) p.gammaStar p.h vm (beta1 P)
        (beta2 p.sigmaStar (p.sigmaUnit sigmaBar) P) (p.dimField T) X tau =
      p.sigmaStar * p.thetaStar * p.kappaStar ^ 2 *
        secondOrderOpDimless p.eta (p.vDimless vm) (p.sigmaUnit sigmaBar) P T
          (p.xCoord X) (p.tCoord tau) := by
  have hd_tau : deriv (fun tau' ↦ p.dimField T X tau') tau =
      p.thetaStar * ((p.kappaStar ^ 2 * p.alphaStar) *
        deriv (fun t' ↦ T (p.xCoord X) t') (p.tCoord tau)) := by
    rw [show (fun tau' ↦ p.dimField T X tau') = fun tau' ↦
      p.thetaStar * (fun t' ↦ T (p.xCoord X) t') (p.kappaStar ^ 2 * p.alphaStar * tau') by
      ext tau'; rw [p.dimField_def, p.tCoord_def], p.tCoord_def]
    exact deriv_const_mul_comp_mul p.thetaStar (p.kappaStar ^ 2 * p.alphaStar)
      (fun t' ↦ T (p.xCoord X) t') tau
  have h1_all : ∀ s X' : ℝ, deriv (fun X'' ↦ p.dimField T X'' s) X' =
      (p.thetaStar * p.kappaStar) * deriv (fun x'' ↦ T x'' (p.tCoord s)) (p.kappaStar * X') := by
    intro s X'
    rw [show (fun X'' ↦ p.dimField T X'' s) =
      fun X'' ↦ p.thetaStar * (fun x'' ↦ T x'' (p.tCoord s)) (p.kappaStar * X'') by
      ext X''; rw [p.dimField_def, p.xCoord_def],
      deriv_const_mul_comp_mul p.thetaStar p.kappaStar (fun x'' ↦ T x'' (p.tCoord s)) X']
    ring
  have h2_all : ∀ s X' : ℝ, deriv (deriv (fun X'' ↦ p.dimField T X'' s)) X' =
      (p.thetaStar * p.kappaStar ^ 2) *
        deriv (deriv (fun x'' ↦ T x'' (p.tCoord s))) (p.kappaStar * X') := by
    intro s X'
    rw [funext (h1_all s), deriv_const_mul_comp_mul (p.thetaStar * p.kappaStar) p.kappaStar
      (deriv (fun x''' ↦ T x''' (p.tCoord s))) X']
    ring
  have hxxx : deriv (deriv (deriv (fun X' ↦ p.dimField T X' tau))) X =
      p.thetaStar * p.kappaStar ^ 3 *
        deriv (deriv (deriv (fun x' ↦ T x' (p.tCoord tau)))) (p.xCoord X) := by
    rw [funext (h2_all tau), p.xCoord_def, deriv_const_mul_comp_mul
      (p.thetaStar * p.kappaStar ^ 2) p.kappaStar
      (deriv (deriv (fun x'' ↦ T x'' (p.tCoord tau)))) X]
    ring
  have htxx : deriv (fun tau' ↦ deriv (deriv (fun X' ↦ p.dimField T X' tau')) X) tau =
      (p.thetaStar * p.kappaStar ^ 2) * ((p.kappaStar ^ 2 * p.alphaStar) *
        deriv (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) (p.xCoord X)) (p.tCoord tau)) := by
    rw [show (fun tau' ↦ deriv (deriv (fun X' ↦ p.dimField T X' tau')) X) = fun s ↦
      (p.thetaStar * p.kappaStar ^ 2) *
        (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) (p.xCoord X))
          (p.kappaStar ^ 2 * p.alphaStar * s) from
      funext fun s ↦ by simpa [p.xCoord_def, p.tCoord_def] using h2_all s X, p.tCoord_def]
    exact deriv_const_mul_comp_mul (p.thetaStar * p.kappaStar ^ 2)
      (p.kappaStar ^ 2 * p.alphaStar) (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) (p.xCoord X)) tau
  rw [secondOrderOpDim_def, secondOrderOpDimless_def, hd_tau, h2_all tau X,
    ← p.xCoord_def, hxxx, htxx, sigma0Dim_eq_sigmaStar_mul_sigma0 p, beta2_def,
    p.eta_def, p.vDimless_def, p.vStar_def, p.alphaStar_def]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have hg : p.gammaStar ≠ 0 := p.hγ.ne'
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  field_simp

/-- Scaling equivalence between $C^3$ solutions of the dimensionalized second-order PDE
`\eqref{eq:final_eff_eq_rho1}` and the dimensionless second-order PDE
`\eqref{eq:final_eff_eq_rho1_non_dim}`. -/
theorem isSecondOrderSolDim_iff_dimless (p : DiffusionScaling) (sigmaBar P : ℝ → ℝ) (vm : ℝ)
    (T : ℝ → ℝ → ℝ) :
    IsSecondOrderSolDim (sigma0Dim p.h sigmaBar) p.gammaStar p.h vm (beta1 P)
        (beta2 p.sigmaStar (p.sigmaUnit sigmaBar) P) (p.dimField T) ↔
      IsSecondOrderSolDimless p.eta (p.vDimless vm) (p.sigmaUnit sigmaBar) P T := by
  rw [isSecondOrderSolDim_def, isSecondOrderSolDimless_def]
  have hΘ : p.thetaStar ≠ 0 := p.hΘ.ne'
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have htc : p.kappaStar ^ 2 * p.alphaStar ≠ 0 := (mul_pos (sq_pos_of_pos p.hk) p.alphaStar_pos).ne'
  have hlin : ∀ a b : ℝ, ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ (a * q.1, b * q.2)) := fun a b ↦
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hcd :
      ContDiff ℝ 3 (Function.uncurry (p.dimField T)) ↔ ContDiff ℝ 3 (Function.uncurry T) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hcomp := contDiff_const (c := p.thetaStar⁻¹).mul
        (h.comp (hlin p.kappaStar⁻¹ (p.kappaStar ^ 2 * p.alphaStar)⁻¹))
      rwa [show (fun x : ℝ × ℝ ↦ p.thetaStar⁻¹ * (Function.uncurry (p.dimField T) ∘
        fun q : ℝ × ℝ ↦ (p.kappaStar⁻¹ * q.1, (p.kappaStar ^ 2 * p.alphaStar)⁻¹ * q.2)) x) =
        Function.uncurry T by
        ext ⟨x, t⟩
        simp only [Function.comp_apply, Function.uncurry, DiffusionScaling.dimField_def,
          DiffusionScaling.xCoord_def, DiffusionScaling.tCoord_def]
        rw [inv_mul_cancel_left₀ hΘ, mul_inv_cancel_left₀ hk, mul_inv_cancel_left₀ htc]] at hcomp
    · have hcomp := contDiff_const (c := p.thetaStar).mul
        (h.comp (hlin p.kappaStar (p.kappaStar ^ 2 * p.alphaStar)))
      rwa [show (fun x : ℝ × ℝ ↦ p.thetaStar * (Function.uncurry T ∘
        fun q : ℝ × ℝ ↦ (p.kappaStar * q.1, (p.kappaStar ^ 2 * p.alphaStar * q.2))) x) =
        Function.uncurry (p.dimField T) by
        ext ⟨X, tau⟩
        simp [Function.uncurry, DiffusionScaling.dimField_def, DiffusionScaling.xCoord_def,
          DiffusionScaling.tCoord_def]] at hcomp
  have hS : p.sigmaStar * p.thetaStar * p.kappaStar ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs hΘ) (pow_ne_zero 2 hk)
  refine and_congr hcd ⟨fun h x t ↦ ?_, fun h X tau ↦ ?_⟩
  · have h1 := h (p.kappaStar⁻¹ * x) ((p.kappaStar ^ 2 * p.alphaStar)⁻¹ * t)
    rw [secondOrderOpDim_dimField_eq, p.xCoord_def, p.tCoord_def, mul_inv_cancel_left₀ hk,
      mul_inv_cancel_left₀ htc] at h1
    exact (mul_eq_zero.mp h1).resolve_left hS
  · rw [secondOrderOpDim_dimField_eq, h (p.xCoord X) (p.tCoord tau), mul_zero]

end SecondOrderMeanField

/-! ### 3. Energy Balance and Dissipation (`\eqref{energy_balance}`–`\eqref{def_energy}`) -/

section EnergyBalance

/-- Second-order macroscopic energy functional on an interval $[a, b]$ (`\eqref{def_energy}`,
L768): $\mathscr{E}_{[a, b]}(\tau) = \frac{\bar{\gamma}}{2} \int_a^b
\left(\Theta(X, \tau)^2 + h^2 \beta_1 (\partial_X \Theta(X, \tau))^2\right)\mathrm{d}X$. -/
noncomputable def energyOrder2Interval (gammaBar h b1 a b : ℝ) (Theta : ℝ → ℝ → ℝ)
    (tau : ℝ) : ℝ :=
  (gammaBar / 2) *
    ∫ X in a..b, (Theta X tau ^ 2 + h ^ 2 * b1 * deriv (fun X' ↦ Theta X' tau) X ^ 2)

theorem energyOrder2Interval_def (gammaBar h b1 a b : ℝ) (Theta : ℝ → ℝ → ℝ) (tau : ℝ) :
    energyOrder2Interval gammaBar h b1 a b Theta tau =
      (gammaBar / 2) *
        ∫ X in a..b, (Theta X tau ^ 2 + h ^ 2 * b1 * deriv (fun X' ↦ Theta X' tau) X ^ 2) := by
  unfold energyOrder2Interval; rfl

/-- Whole-line second-order macroscopic energy functional (`\eqref{def_energy}`, L768):
$\mathscr{E}(\tau) = \frac{\bar{\gamma}}{2} \int_{\mathbb{R}}
\left(\Theta(X, \tau)^2 + h^2 \beta_1 (\partial_X \Theta(X, \tau))^2\right)\mathrm{d}X$. -/
noncomputable def energyOrder2Real (gammaBar h b1 : ℝ) (Theta : ℝ → ℝ → ℝ) (tau : ℝ) : ℝ :=
  (gammaBar / 2) *
    ∫ X : ℝ, (Theta X tau ^ 2 + h ^ 2 * b1 * deriv (fun X' ↦ Theta X' tau) X ^ 2)

theorem energyOrder2Real_def (gammaBar h b1 : ℝ) (Theta : ℝ → ℝ → ℝ) (tau : ℝ) :
    energyOrder2Real gammaBar h b1 Theta tau =
      (gammaBar / 2) *
        ∫ X : ℝ, (Theta X tau ^ 2 + h ^ 2 * b1 * deriv (fun X' ↦ Theta X' tau) X ^ 2) := by
  unfold energyOrder2Real; rfl

private lemma mixed_partial_comm {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (x t : ℝ) :
    deriv (fun t' ↦ deriv (fun x' ↦ g x' t') x) t =
      deriv (fun x' ↦ deriv (fun t' ↦ g x' t') t) x := by
  have hg1 : ContDiff ℝ 1 (Function.uncurry g) := hg.of_le one_le_two
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (x, t) :=
    (hg.fderiv_right (m := (1 : ℕ)) le_rfl).differentiable one_ne_zero (x, t)
  have h1 : HasDerivAt (fun t' ↦ deriv (fun x' ↦ g x' t') x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, t) (0, 1) (1, 0)) t := by
    rw [show (fun t' ↦ deriv (fun x' ↦ g x' t') x) =
      (fun l : ℝ × ℝ →L[ℝ] ℝ ↦ l (1, 0)) ∘ fun t' ↦ fderiv ℝ (Function.uncurry g) (x, t') from
      funext fun t' ↦ (hasDerivAt_fst_fderiv hg1 x t').deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt t
      (hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)))
  have h2 : HasDerivAt (fun x' ↦ deriv (fun t' ↦ g x' t') t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (x, t) (1, 0) (0, 1)) x := by
    rw [show (fun x' ↦ deriv (fun t' ↦ g x' t') t) =
      (fun l : ℝ × ℝ →L[ℝ] ℝ ↦ l (0, 1)) ∘ fun x' ↦ fderiv ℝ (Function.uncurry g) (x', t) from
      funext fun x' ↦ (hasDerivAt_snd_fderiv hg1 x' t).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt x
      (hdf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t)))
  rw [h1.deriv, h2.deriv, second_derivative_symmetric_of_eventually_of_real
    (Filter.Eventually.of_forall fun y ↦ (hg1.differentiable one_ne_zero y).hasFDerivAt)
    hdf.hasFDerivAt (0, 1) (1, 0)]

/-- Energy balance on $[a, b]$ (`\eqref{energy_balance}`–`\eqref{def_energy}`, L762–L769):
for any $C^3$ field $\Theta$ satisfying the dimensionalized second-order effective PDE
`\eqref{eq:final_eff_eq_rho1}` on $[a, b]$ with vanishing boundary values of $\Theta$ and
$\partial_X \Theta$ at $a, b$,
$\frac{\mathrm{d}\mathscr{E}_{[a, b]}}{\mathrm{d}\tau} =
-(\bar{\sigma}_0 + h^2 v_m^2 \bar{\gamma}^2 \beta_2) \int_a^b (\partial_X \Theta)^2\,\mathrm{d}X$.
-/
theorem energyOrder2Interval_hasDerivAt {sigma0Bar gammaBar h vm b1 b2 a b tau : ℝ}
    {Theta : ℝ → ℝ → ℝ} (hTheta : ContDiff ℝ 3 (Function.uncurry Theta))
    (hpde : ∀ X ∈ uIcc a b, secondOrderOpDim sigma0Bar gammaBar h vm b1 b2 Theta X tau = 0)
    (ha0 : Theta a tau = 0) (hb0 : Theta b tau = 0)
    (ha1 : deriv (fun X' ↦ Theta X' tau) a = 0)
    (hb1 : deriv (fun X' ↦ Theta X' tau) b = 0) :
    HasDerivAt (energyOrder2Interval gammaBar h b1 a b Theta)
      (-(sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2) *
        ∫ X in a..b, deriv (fun X' ↦ Theta X' tau) X ^ 2) tau := by
  set ThetaX : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun X' ↦ Theta X' t) X
  set ThetaXX : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun X' ↦ ThetaX X' t) X
  set ThetaXXX : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun X' ↦ ThetaXX X' t) X
  set ThetaTau : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun t' ↦ Theta X t') t
  set ThetaXTau : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun t' ↦ ThetaX X t') t
  have hcd_Theta1 : ContDiff ℝ 1 (Function.uncurry Theta) := hTheta.of_le (by norm_num)
  have hcd_X2 : ContDiff ℝ 2 (Function.uncurry ThetaX) := contDiff_deriv_fst (n := 2) hTheta
  have hcd_X1 : ContDiff ℝ 1 (Function.uncurry ThetaX) := hcd_X2.of_le one_le_two
  have hcd_XX1 : ContDiff ℝ 1 (Function.uncurry ThetaXX) := contDiff_deriv_fst (n := 1) hcd_X2
  have hcd_XTau1 : ContDiff ℝ 1 (Function.uncurry ThetaXTau) := contDiff_deriv_snd (n := 1) hcd_X2
  set G : ℝ × ℝ → ℝ := fun p ↦ Theta p.2 p.1 ^ 2 + h ^ 2 * b1 * ThetaX p.2 p.1 ^ 2
  have hswap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hG_cd : ContDiff ℝ 1 G :=
    ((hcd_Theta1.comp hswap).pow 2).add (contDiff_const.mul ((hcd_X1.comp hswap).pow 2))
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG_cd.contDiffOn
    (x₀ := tau) (a := a) (b := b) (subset_univ _)).2
  have hfderiv_G : ∀ X : ℝ, fderiv ℝ G (tau, X) (1, 0) =
      2 * Theta X tau * ThetaTau X tau + 2 * h ^ 2 * b1 * ThetaX X tau * ThetaXTau X tau := by
    intro X
    have hd1 := (hasDerivAt_snd_fderiv hcd_Theta1 X tau).differentiableAt.hasDerivAt
    have hd2 := (hasDerivAt_snd_fderiv hcd_X1 X tau).differentiableAt.hasDerivAt
    have hdG : HasDerivAt (fun t' ↦ G (t', X))
        (2 * Theta X tau ^ (2 - 1) * ThetaTau X tau +
          h ^ 2 * b1 * (2 * ThetaX X tau ^ (2 - 1) * ThetaXTau X tau)) tau :=
      (hd1.pow 2).add ((hd2.pow 2).const_mul (h ^ 2 * b1))
    have hdf : HasDerivAt (fun t' ↦ G (t', X)) (fderiv ℝ G (tau, X) (1, 0)) tau := by
      change HasDerivAt (G ∘ fun t' : ℝ ↦ (t', X)) (fderiv ℝ G (tau, X) (1, 0)) tau
      exact (hG_cd.differentiable one_ne_zero (tau, X)).hasFDerivAt.comp_hasDerivAt tau
        ((hasDerivAt_id' tau).prodMk (hasDerivAt_const tau X))
    rw [hdf.unique hdG]; ring
  have hd_Theta : ∀ X, HasDerivAt (fun X' ↦ Theta X' tau) (ThetaX X tau) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_Theta1 X tau).differentiableAt.hasDerivAt
  have hd_X : ∀ X, HasDerivAt (fun X' ↦ ThetaX X' tau) (ThetaXX X tau) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_X1 X tau).differentiableAt.hasDerivAt
  have hd_XX : ∀ X, HasDerivAt (fun X' ↦ ThetaXX X' tau) (ThetaXXX X tau) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_XX1 X tau).differentiableAt.hasDerivAt
  have hd_XTau : ∀ X, HasDerivAt (fun X' ↦ ThetaXTau X' tau)
      (deriv (fun X' ↦ ThetaXTau X' tau) X) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_XTau1 X tau).differentiableAt.hasDerivAt
  have hc_slice : ∀ {f : ℝ → ℝ → ℝ}, ContDiff ℝ 0 (Function.uncurry f) →
      Continuous (fun X ↦ f X tau) := fun hf ↦
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hc_Theta : Continuous (fun X ↦ Theta X tau) := hc_slice (hcd_Theta1.of_le zero_le_one)
  have hc_X : Continuous (fun X ↦ ThetaX X tau) := hc_slice (hcd_X1.of_le zero_le_one)
  have hc_XX : Continuous (fun X ↦ ThetaXX X tau) := hc_slice (hcd_XX1.of_le zero_le_one)
  have hc_XXX : Continuous (fun X ↦ ThetaXXX X tau) :=
    hc_slice (contDiff_deriv_fst (n := 0) hcd_XX1)
  have hc_XTau : Continuous (fun X ↦ ThetaXTau X tau) := hc_slice (hcd_XTau1.of_le zero_le_one)
  have hc_dXTau : Continuous (fun X ↦ deriv (fun X' ↦ ThetaXTau X' tau) X) :=
    hc_slice (contDiff_deriv_fst (n := 0) hcd_XTau1)
  have hibp_XX : ∫ X in a..b, Theta X tau * ThetaXX X tau = -(∫ X in a..b, ThetaX X tau ^ 2) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun X _ ↦ hd_Theta X)
      (fun X _ ↦ hd_X X) (hc_X.intervalIntegrable a b) (hc_XX.intervalIntegrable a b)
    simpa [ha0, hb0, sq] using h
  have hibp_XXX : ∫ X in a..b, Theta X tau * ThetaXXX X tau = 0 := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun X _ ↦ hd_Theta X)
      (fun X _ ↦ hd_XX X) (hc_X.intervalIntegrable a b) (hc_XXX.intervalIntegrable a b)
    simp only [ha0, hb0, zero_mul, sub_zero, zero_sub] at h1
    have h2 : ∫ X in a..b, ThetaX X tau * ThetaXX X tau =
        ThetaX b tau ^ 2 / 2 - ThetaX a tau ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun X ↦ ThetaX X tau ^ 2 / 2)
        (fun X _ ↦ by convert ((hd_X X).pow 2).div_const 2 using 1; ring)
        ((hc_X.mul hc_XX).intervalIntegrable a b)
    simp only [ThetaX, ha1, hb1] at h2; linarith
  have hibp_XTau : ∫ X in a..b, Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X =
      -(∫ X in a..b, ThetaX X tau * ThetaXTau X tau) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun X _ ↦ hd_Theta X)
      (fun X _ ↦ hd_XTau X) (hc_X.intervalIntegrable a b) (hc_dXTau.intervalIntegrable a b)
    simpa [ha0, hb0] using h
  set c_diff := sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2
  have hcongr : ∫ X in a..b, (gammaBar / 2) * fderiv ℝ G (tau, X) (1, 0) =
      ∫ X in a..b, (c_diff * (Theta X tau * ThetaXX X tau) +
        2 * h ^ 2 * vm * gammaBar * b1 * (Theta X tau * ThetaXXX X tau) +
        h ^ 2 * gammaBar * b1 *
          (Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X +
            ThetaX X tau * ThetaXTau X tau)) := by
    refine intervalIntegral.integral_congr fun X hX ↦ ?_
    have hp := hpde X hX
    rw [secondOrderOpDim_def,
      show deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Theta X' tau')) X) tau =
        deriv (fun X' ↦ ThetaXTau X' tau) X by
        simpa only [ThetaX, ThetaXTau] using mixed_partial_comm hcd_X2 X tau] at hp
    change gammaBar * ThetaTau X tau - c_diff * ThetaXX X tau -
      2 * h ^ 2 * vm * gammaBar * b1 * ThetaXXX X tau -
      h ^ 2 * gammaBar * b1 * deriv (fun X' ↦ ThetaXTau X' tau) X = 0 at hp
    rw [hfderiv_G]; linear_combination Theta X tau * hp
  have hi1 : IntervalIntegrable (fun X ↦ c_diff * (Theta X tau * ThetaXX X tau)) volume a b :=
    ((hc_Theta.mul hc_XX).const_mul c_diff).intervalIntegrable a b
  have hi2 : IntervalIntegrable
      (fun X ↦ 2 * h ^ 2 * vm * gammaBar * b1 * (Theta X tau * ThetaXXX X tau)) volume a b :=
    ((hc_Theta.mul hc_XXX).const_mul _).intervalIntegrable a b
  have hi3a : IntervalIntegrable
      (fun X ↦ Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X) volume a b :=
    (hc_Theta.mul hc_dXTau).intervalIntegrable a b
  have hi3b : IntervalIntegrable (fun X ↦ ThetaX X tau * ThetaXTau X tau) volume a b :=
    (hc_X.mul hc_XTau).intervalIntegrable a b
  have hi3 : IntervalIntegrable (fun X ↦ h ^ 2 * gammaBar * b1 *
      (Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X + ThetaX X tau * ThetaXTau X tau))
      volume a b :=
    (hi3a.add hi3b).const_mul _
  have hint_eq : (gammaBar / 2) * ∫ X in a..b, fderiv ℝ G (tau, X) (1, 0) =
      -c_diff * ∫ X in a..b, ThetaX X tau ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, hcongr,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi3a hi3b, hibp_XX, hibp_XXX, hibp_XTau]
    ring
  rw [show energyOrder2Interval gammaBar h b1 a b Theta =
    fun t' ↦ (gammaBar / 2) * ∫ X in a..b, G (t', X) from
    funext fun t' ↦ energyOrder2Interval_def gammaBar h b1 a b Theta t', ← hint_eq]
  exact hparam.const_mul (gammaBar / 2)

/-- Monotonic energy dissipation $\frac{\mathrm{d}\mathscr{E}_{[a, b]}}{\mathrm{d}\tau} \le 0$
(`\eqref{energy_balance}`, L763 & L770). -/
theorem energyOrder2Interval_deriv_nonpos {sigma0Bar gammaBar h vm b1 b2 a b tau : ℝ}
    {Theta : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hdiss : 0 ≤ sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2)
    (hTheta : ContDiff ℝ 3 (Function.uncurry Theta))
    (hpde : ∀ X ∈ uIcc a b, secondOrderOpDim sigma0Bar gammaBar h vm b1 b2 Theta X tau = 0)
    (ha0 : Theta a tau = 0) (hb0 : Theta b tau = 0)
    (ha1 : deriv (fun X' ↦ Theta X' tau) a = 0)
    (hb1 : deriv (fun X' ↦ Theta X' tau) b = 0) :
    deriv (energyOrder2Interval gammaBar h b1 a b Theta) tau ≤ 0 := by
  rw [(energyOrder2Interval_hasDerivAt hTheta hpde ha0 hb0 ha1 hb1).deriv]
  have hint : 0 ≤ ∫ X in a..b, deriv (fun X' ↦ Theta X' tau) X ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  nlinarith

private lemma wholeLine_ibp_zero {f g f' g' : ℝ → ℝ}
    (hf : ∀ X : ℝ, HasDerivAt f (f' X) X)
    (hg : ∀ X : ℝ, HasDerivAt g (g' X) X)
    (h1 : Integrable (fun X ↦ f X * g' X) volume)
    (h2 : Integrable (fun X ↦ f' X * g X) volume)
    (hbot : Tendsto (fun X ↦ f X * g X) atBot (𝓝 0))
    (htop : Tendsto (fun X ↦ f X * g X) atTop (𝓝 0)) :
    (∫ X : ℝ, f X * g' X) + (∫ X : ℝ, f' X * g X) = 0 := by
  have hd : ∀ X : ℝ, HasDerivAt (fun z ↦ f z * g z) (f X * g' X + f' X * g X) X := fun X ↦ by
    convert (hf X).mul (hg X) using 1; ring
  have hint : Integrable (fun X ↦ f X * g' X + f' X * g X) volume := h1.add h2
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ X in (-R)..R, (f X * g' X + f' X * g X)) atTop
      (𝓝 (∫ X : ℝ, (f X * g' X + f' X * g X))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hftc : ∀ R : ℝ,
      (∫ X in (-R)..R, (f X * g' X + f' X * g X)) = f R * g R - f (-R) * g (-R) := fun R ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun X _ ↦ hd X) hint.intervalIntegrable
  have hlim2 : Tendsto (fun R : ℝ ↦ f R * g R - f (-R) * g (-R)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun R : ℝ ↦ f (-R) * g (-R)) atTop (𝓝 0) :=
      hbot.comp tendsto_neg_atTop_atBot
    simpa only [sub_zero] using htop.sub hneg
  rw [← integral_add h1 h2]
  exact tendsto_nhds_unique hlim1 (by simpa only [funext hftc] using hlim2)

/-- Non-vacuous whole-line energy balance (`\eqref{energy_balance}`–`\eqref{def_energy}`,
L762–L769): for any $C^3$ field $\Theta$ satisfying the dimensionalized second-order effective PDE
`\eqref{eq:final_eff_eq_rho1}` at time $\tau$ under whole-line $L^1$ integrability, dominated
temporal differentiation near $\tau$, and vanishing boundary products at $\pm\infty$,
$\frac{\mathrm{d}\mathscr{E}}{\mathrm{d}\tau} =
-(\bar{\sigma}_0 + h^2 v_m^2 \bar{\gamma}^2 \beta_2)
\int_{\mathbb{R}} (\partial_X \Theta)^2\,\mathrm{d}X$. -/
theorem energyOrder2Real_hasDerivAt {sigma0Bar gammaBar h vm b1 b2 tau : ℝ}
    {Theta : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hTheta : ContDiff ℝ 3 (Function.uncurry Theta))
    (hpde : ∀ X : ℝ, secondOrderOpDim sigma0Bar gammaBar h vm b1 b2 Theta X tau = 0)
    (hint_E : Integrable (fun X ↦
      Theta X tau ^ 2 + h ^ 2 * b1 * deriv (fun X' ↦ Theta X' tau) X ^ 2) volume)
    (hbound : Integrable bound volume)
    (hdom : ∀ᶠ t' in 𝓝 tau, ∀ X : ℝ,
      ‖2 * Theta X t' * deriv (fun s ↦ Theta X s) t' +
        2 * h ^ 2 * b1 * deriv (fun X' ↦ Theta X' t') X *
          deriv (fun s ↦ deriv (fun X' ↦ Theta X' s) X) t'‖ ≤ bound X)
    (hint_X2 : Integrable (fun X ↦ deriv (fun X' ↦ Theta X' tau) X ^ 2) volume)
    (hint_XX : Integrable (fun X ↦
      Theta X tau * deriv (deriv (fun X' ↦ Theta X' tau)) X) volume)
    (hint_XXX : Integrable (fun X ↦
      Theta X tau * deriv (deriv (deriv (fun X' ↦ Theta X' tau))) X) volume)
    (hint_X_XX : Integrable (fun X ↦
      deriv (fun X' ↦ Theta X' tau) X * deriv (deriv (fun X' ↦ Theta X' tau)) X) volume)
    (hint_XTau : Integrable (fun X ↦
      deriv (fun X' ↦ Theta X' tau) X *
        deriv (fun s ↦ deriv (fun X' ↦ Theta X' s) X) tau) volume)
    (hint_dXTau : Integrable (fun X ↦
      Theta X tau *
        deriv (fun X' ↦ deriv (fun s ↦ deriv (fun X'' ↦ Theta X'' s) X') tau) X) volume)
    (hbot_1 : Tendsto (fun X ↦ Theta X tau * deriv (fun X' ↦ Theta X' tau) X) atBot (𝓝 0))
    (htop_1 : Tendsto (fun X ↦ Theta X tau * deriv (fun X' ↦ Theta X' tau) X) atTop (𝓝 0))
    (hbot_2 : Tendsto (fun X ↦
      Theta X tau * deriv (deriv (fun X' ↦ Theta X' tau)) X) atBot (𝓝 0))
    (htop_2 : Tendsto (fun X ↦
      Theta X tau * deriv (deriv (fun X' ↦ Theta X' tau)) X) atTop (𝓝 0))
    (hbot_3 : Tendsto (fun X ↦ deriv (fun X' ↦ Theta X' tau) X ^ 2) atBot (𝓝 0))
    (htop_3 : Tendsto (fun X ↦ deriv (fun X' ↦ Theta X' tau) X ^ 2) atTop (𝓝 0))
    (hbot_4 : Tendsto (fun X ↦
      Theta X tau * deriv (fun s ↦ deriv (fun X' ↦ Theta X' s) X) tau) atBot (𝓝 0))
    (htop_4 : Tendsto (fun X ↦
      Theta X tau * deriv (fun s ↦ deriv (fun X' ↦ Theta X' s) X) tau) atTop (𝓝 0)) :
    HasDerivAt (energyOrder2Real gammaBar h b1 Theta)
      (-(sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2) *
        ∫ X : ℝ, deriv (fun X' ↦ Theta X' tau) X ^ 2) tau := by
  set ThetaX : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun X' ↦ Theta X' t) X
  set ThetaXX : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun X' ↦ ThetaX X' t) X
  set ThetaXXX : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun X' ↦ ThetaXX X' t) X
  set ThetaTau : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun t' ↦ Theta X t') t
  set ThetaXTau : ℝ → ℝ → ℝ := fun X t ↦ deriv (fun t' ↦ ThetaX X t') t
  have hcd_Theta1 : ContDiff ℝ 1 (Function.uncurry Theta) := hTheta.of_le (by norm_num)
  have hcd_X2 : ContDiff ℝ 2 (Function.uncurry ThetaX) := contDiff_deriv_fst (n := 2) hTheta
  have hcd_X1 : ContDiff ℝ 1 (Function.uncurry ThetaX) := hcd_X2.of_le one_le_two
  have hcd_XX1 : ContDiff ℝ 1 (Function.uncurry ThetaXX) := contDiff_deriv_fst (n := 1) hcd_X2
  have hcd_XTau1 : ContDiff ℝ 1 (Function.uncurry ThetaXTau) := contDiff_deriv_snd (n := 1) hcd_X2
  set F : ℝ → ℝ → ℝ := fun t X ↦ Theta X t ^ 2 + h ^ 2 * b1 * ThetaX X t ^ 2
  set F' : ℝ → ℝ → ℝ := fun t X ↦
    2 * Theta X t * ThetaTau X t + 2 * h ^ 2 * b1 * ThetaX X t * ThetaXTau X t
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t ↦ by
    have hc1 : Continuous (fun X ↦ Theta X t ^ 2) :=
      (hcd_Theta1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
    have hc2 : Continuous (fun X ↦ ThetaX X t ^ 2) :=
      (hcd_X1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
    exact (hc1.add (continuous_const.mul hc2)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' tau) volume := by
    have hc_Tau : Continuous (fun X ↦ ThetaTau X tau) :=
      (contDiff_deriv_snd (n := 0) (hTheta.of_le (by norm_num))).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hc_XTau : Continuous (fun X ↦ ThetaXTau X tau) :=
      hcd_XTau1.continuous.comp (continuous_id.prodMk continuous_const)
    have hc_Th : Continuous (fun X ↦ Theta X tau) :=
      hcd_Theta1.continuous.comp (continuous_id.prodMk continuous_const)
    have hc_X : Continuous (fun X ↦ ThetaX X tau) :=
      hcd_X1.continuous.comp (continuous_id.prodMk continuous_const)
    exact (((continuous_const.mul hc_Th).mul hc_Tau).add
      (((continuous_const.mul hc_X).mul hc_XTau))).aestronglyMeasurable
  have hd_F : ∀ X t : ℝ, HasDerivAt (fun t' ↦ F t' X) (F' t X) t := fun X t ↦ by
    have hd1 := (hasDerivAt_snd_fderiv hcd_Theta1 X t).differentiableAt.hasDerivAt
    have hd2 := (hasDerivAt_snd_fderiv hcd_X1 X t).differentiableAt.hasDerivAt
    convert (hd1.pow 2).add ((hd2.pow 2).const_mul (h ^ 2 * b1)) using 1
    simp only [F']; ring
  obtain ⟨U, hU_mem, hU_dom⟩ := Filter.eventually_iff_exists_mem.mp hdom
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU_mem
    (Filter.Eventually.of_forall hF_meas) hint_E hF'_meas
    (Filter.Eventually.of_forall fun X t ht ↦ hU_dom t ht X) hbound
    (Filter.Eventually.of_forall fun X t _ ↦ hd_F X t)).2
  have hd_Theta : ∀ X, HasDerivAt (fun X' ↦ Theta X' tau) (ThetaX X tau) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_Theta1 X tau).differentiableAt.hasDerivAt
  have hd_X : ∀ X, HasDerivAt (fun X' ↦ ThetaX X' tau) (ThetaXX X tau) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_X1 X tau).differentiableAt.hasDerivAt
  have hd_XX : ∀ X, HasDerivAt (fun X' ↦ ThetaXX X' tau) (ThetaXXX X tau) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_XX1 X tau).differentiableAt.hasDerivAt
  have hd_XTau : ∀ X, HasDerivAt (fun X' ↦ ThetaXTau X' tau)
      (deriv (fun X' ↦ ThetaXTau X' tau) X) X := fun X ↦
    (hasDerivAt_fst_fderiv hcd_XTau1 X tau).differentiableAt.hasDerivAt
  have hibp_XX : (∫ X : ℝ, Theta X tau * ThetaXX X tau) = -(∫ X : ℝ, ThetaX X tau ^ 2) := by
    have h0 := wholeLine_ibp_zero hd_Theta hd_X hint_XX
      (by simpa only [sq] using hint_X2) hbot_1 htop_1
    have hsq : (∫ X : ℝ, ThetaX X tau * ThetaX X tau) = ∫ X : ℝ, ThetaX X tau ^ 2 := by
      simp_rw [sq]
    linarith
  have hibp_XXX : (∫ X : ℝ, Theta X tau * ThetaXXX X tau) = 0 := by
    have h1 := wholeLine_ibp_zero hd_Theta hd_XX hint_XXX hint_X_XX hbot_2 htop_2
    have h2 := wholeLine_ibp_zero hd_X hd_X hint_X_XX
      (by simpa only [mul_comm] using hint_X_XX)
      (by simpa only [sq] using hbot_3) (by simpa only [sq] using htop_3)
    have hcomm : (∫ X : ℝ, ThetaXX X tau * ThetaX X tau) =
        ∫ X : ℝ, ThetaX X tau * ThetaXX X tau := by simp_rw [mul_comm]
    linarith
  have hibp_XTau : (∫ X : ℝ, Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X) =
      -(∫ X : ℝ, ThetaX X tau * ThetaXTau X tau) := by
    linarith [wholeLine_ibp_zero hd_Theta hd_XTau hint_dXTau hint_XTau hbot_4 htop_4]
  set c_diff := sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2
  have hcongr : (fun X ↦ (gammaBar / 2) * F' tau X) = fun X ↦
      c_diff * (Theta X tau * ThetaXX X tau) +
        2 * h ^ 2 * vm * gammaBar * b1 * (Theta X tau * ThetaXXX X tau) +
        h ^ 2 * gammaBar * b1 *
          (Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X +
            ThetaX X tau * ThetaXTau X tau) := funext fun X ↦ by
    have hp := hpde X
    rw [secondOrderOpDim_def,
      show deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Theta X' tau')) X) tau =
        deriv (fun X' ↦ ThetaXTau X' tau) X by
        simpa only [ThetaX, ThetaXTau] using mixed_partial_comm hcd_X2 X tau] at hp
    change gammaBar * ThetaTau X tau - c_diff * ThetaXX X tau -
      2 * h ^ 2 * vm * gammaBar * b1 * ThetaXXX X tau -
      h ^ 2 * gammaBar * b1 * deriv (fun X' ↦ ThetaXTau X' tau) X = 0 at hp
    dsimp only [F']; linear_combination Theta X tau * hp
  have hi1 : Integrable (fun X ↦ c_diff * (Theta X tau * ThetaXX X tau)) volume :=
    hint_XX.const_mul c_diff
  have hi2 : Integrable
      (fun X ↦ 2 * h ^ 2 * vm * gammaBar * b1 * (Theta X tau * ThetaXXX X tau)) volume :=
    hint_XXX.const_mul _
  have hi12 : Integrable (fun X ↦
      c_diff * (Theta X tau * ThetaXX X tau) +
        2 * h ^ 2 * vm * gammaBar * b1 * (Theta X tau * ThetaXXX X tau)) volume :=
    hi1.add hi2
  have hi3 : Integrable (fun X ↦ h ^ 2 * gammaBar * b1 *
      (Theta X tau * deriv (fun X' ↦ ThetaXTau X' tau) X + ThetaX X tau * ThetaXTau X tau))
      volume :=
    (hint_dXTau.add hint_XTau).const_mul _
  have hint_eq : (gammaBar / 2) * (∫ X : ℝ, F' tau X) =
      -c_diff * ∫ X : ℝ, ThetaX X tau ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, hcongr, integral_add hi12 hi3,
      integral_add hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_add hint_dXTau hint_XTau,
      hibp_XX, hibp_XXX, hibp_XTau]
    ring
  rw [show energyOrder2Real gammaBar h b1 Theta = fun t' ↦ (gammaBar / 2) * ∫ X : ℝ, F t' X from
    funext fun t' ↦ energyOrder2Real_def gammaBar h b1 Theta t', ← hint_eq]
  exact hparam.const_mul (gammaBar / 2)

/-- Whole-line monotonic energy dissipation $\frac{\mathrm{d}\mathscr{E}}{\mathrm{d}\tau} \le 0$
(`\eqref{energy_balance}`, L763 & L770). -/
theorem energyOrder2Real_deriv_nonpos {sigma0Bar gammaBar h vm b1 b2 tau : ℝ}
    {Theta : ℝ → ℝ → ℝ}
    (hdiss : 0 ≤ sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2)
    (hderiv : HasDerivAt (energyOrder2Real gammaBar h b1 Theta)
      (-(sigma0Bar + h ^ 2 * vm ^ 2 * gammaBar ^ 2 * b2) *
        ∫ X : ℝ, deriv (fun X' ↦ Theta X' tau) X ^ 2) tau) :
    deriv (energyOrder2Real gammaBar h b1 Theta) tau ≤ 0 := by
  rw [hderiv.deriv]
  have hint : 0 ≤ ∫ X : ℝ, deriv (fun X' ↦ Theta X' tau) X ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith

end EnergyBalance

/-! ### 4. Bilayer Formulas for $\beta_1$ and $\beta_2$ (Section 5.2, `\eqref{beta1_2}`) -/

section BilayerBetas

/-- Closed-form bilayer formula for $\beta_1$ (`\eqref{beta1_2}`, L775, with the true
`(-1 + \varphi)^2 = (1 - \varphi)^2` factor). -/
theorem beta1_bilayer (p : DiffusionScaling) {sigmaBarA sigmaBarB phi : ℝ} {P P' : ℝ → ℝ}
    (ha : 0 < sigmaBarA) (hb : 0 < sigmaBarB) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hP : IsCellP {phi} (p.sigmaUnit (bilayerDim sigmaBarA sigmaBarB phi p.h)) P P') :
    beta1 P =
      (sigmaBarA - sigmaBarB) ^ 2 * (-1 + phi) ^ 2 * phi ^ 2 /
        (12 * (sigmaBarA - sigmaBarA * phi + sigmaBarB * phi) ^ 2) := by
  rw [p.sigmaUnit_bilayerDim] at hP
  rw [beta1_def, hP.unitMean_sq_bilayerStep (div_pos ha p.hσ) (div_pos hb p.hσ) hphi0 hphi1]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have hD : sigmaBarA * (1 - phi) + sigmaBarB * phi ≠ 0 :=
    (add_pos (mul_pos ha (sub_pos.mpr hphi1)) (mul_pos hb hphi0)).ne'
  have hD' : sigmaBarA - sigmaBarA * phi + sigmaBarB * phi ≠ 0 := by convert hD using 1; ring
  field_simp; ring

/-- Closed-form bilayer formula for $\beta_2$ (`\eqref{beta1_2}`, L775, with the true
`(-1 + \varphi)^2 = (1 - \varphi)^2` factor; independent of the arbitrary scaling
$\sigma^\star$). -/
theorem beta2_bilayer (p : DiffusionScaling) {sigmaBarA sigmaBarB phi : ℝ} {P P' : ℝ → ℝ}
    (ha : 0 < sigmaBarA) (hb : 0 < sigmaBarB) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hP : IsCellP {phi} (p.sigmaUnit (bilayerDim sigmaBarA sigmaBarB phi p.h)) P P') :
    beta2 p.sigmaStar (p.sigmaUnit (bilayerDim sigmaBarA sigmaBarB phi p.h)) P =
      -(sigmaBarA - sigmaBarB) ^ 2 * (-1 + phi) ^ 2 * phi ^ 2 /
        (12 * sigmaBarA * sigmaBarB * (sigmaBarA * (-1 + phi) - sigmaBarB * phi)) := by
  rw [p.sigmaUnit_bilayerDim] at hP ⊢
  rw [beta2_def,
    hP.unitMean_sq_mul_inv_bilayerStep (div_pos ha p.hσ) (div_pos hb p.hσ) hphi0 hphi1]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have ha0 : sigmaBarA ≠ 0 := ha.ne'
  have hb0 : sigmaBarB ≠ 0 := hb.ne'
  have hD : sigmaBarA * (1 - phi) + sigmaBarB * phi ≠ 0 :=
    (add_pos (mul_pos ha (sub_pos.mpr hphi1)) (mul_pos hb hphi0)).ne'
  have hD' : sigmaBarA * (-1 + phi) - sigmaBarB * phi ≠ 0 := fun h0 ↦ hD (by linarith)
  field_simp; ring

/-- Counterexample refuting the printed `(-1 + \varphi^2)` numerators in `\eqref{beta1_2}` (L775):
at $\varphi = 1/2$ with $\bar\sigma_A \neq \bar\sigma_B$ ($\bar\sigma_A, \bar\sigma_B > 0$), both
printed expressions are strictly negative, contradicting $\beta_1 > 0$ and $\beta_2 > 0$ in
`\eqref{def_betas}` (L758). -/
theorem bilayer_beta1_beta2_printed_neg_at_half {sigmaBarA sigmaBarB : ℝ}
    (ha : 0 < sigmaBarA) (hb : 0 < sigmaBarB) (hne : sigmaBarA ≠ sigmaBarB) :
    (sigmaBarA - sigmaBarB) ^ 2 * (-1 + (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 /
        (12 * (sigmaBarA - sigmaBarA * (1 / 2 : ℝ) + sigmaBarB * (1 / 2 : ℝ)) ^ 2) < 0 ∧
      -((sigmaBarA - sigmaBarB) ^ 2 * (-1 + (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2) /
        (12 * sigmaBarA * sigmaBarB *
          (sigmaBarA * (-1 + (1 / 2 : ℝ)) - sigmaBarB * (1 / 2 : ℝ))) < 0 := by
  have hsq : 0 < (sigmaBarA - sigmaBarB) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hD : 0 < sigmaBarA + sigmaBarB := add_pos ha hb
  have hd2 : sigmaBarA + sigmaBarB ≠ 0 := hD.ne'
  refine ⟨?_, ?_⟩
  · have hd1 : sigmaBarA - sigmaBarA * (1 / 2 : ℝ) + sigmaBarB * (1 / 2 : ℝ) ≠ 0 := by linarith
    rw [show (sigmaBarA - sigmaBarB) ^ 2 * (-1 + (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 /
        (12 * (sigmaBarA - sigmaBarA * (1 / 2 : ℝ) + sigmaBarB * (1 / 2 : ℝ)) ^ 2) =
      -((sigmaBarA - sigmaBarB) ^ 2 / (16 * (sigmaBarA + sigmaBarB) ^ 2)) by field_simp; ring,
      neg_lt_zero]
    positivity
  · have ha0 : sigmaBarA ≠ 0 := ha.ne'
    have hb0 : sigmaBarB ≠ 0 := hb.ne'
    rw [show -((sigmaBarA - sigmaBarB) ^ 2 * (-1 + (1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2) =
        (3 / 16 : ℝ) * (sigmaBarA - sigmaBarB) ^ 2 by ring,
      show 12 * sigmaBarA * sigmaBarB *
        (sigmaBarA * (-1 + (1 / 2 : ℝ)) - sigmaBarB * (1 / 2 : ℝ)) =
        -(6 * sigmaBarA * sigmaBarB * (sigmaBarA + sigmaBarB)) by ring,
      show (3 / 16 : ℝ) * (sigmaBarA - sigmaBarB) ^ 2 /
        -(6 * sigmaBarA * sigmaBarB * (sigmaBarA + sigmaBarB)) =
        -((sigmaBarA - sigmaBarB) ^ 2 /
          (32 * sigmaBarA * sigmaBarB * (sigmaBarA + sigmaBarB))) by field_simp; ring,
      neg_lt_zero]
    positivity

end BilayerBetas

end Papers.arxiv_2407_08456
