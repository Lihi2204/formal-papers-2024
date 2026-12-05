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

public import Papers.arxiv_2407_08456.FloquetAsymptotics
public import Papers.arxiv_2407_08456.HarmonicDispersion
public import Papers.arxiv_2407_08456.Model1GammaConstant
public import Papers.arxiv_2407_08456.Model1Homogenization
public import Papers.arxiv_2407_08456.Model2Analysis
public import Papers.arxiv_2407_08456.Model2Homogenization

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Concrete Bilayer Realizations, Numerical Benchmarks, and Source-Discrepancy Witnesses

Instantiates all main homogenization, dispersion, energy-balance, and non-reciprocity theorems
of `arXiv:2407.08456v1` on the concrete physical bilayer parameter configurations of Sections 3.1,
5.1, 5.2, and 6.2 (`\eqref{eq:bilayer_param}`, `\eqref{eq:eff_param_both}`,
`\eqref{eq:bilayer_param_num}`, `\eqref{eq:bilayer_param_num_adv}`), verifying joint
non-vacuity on genuine piecewise-smooth periodic laminates and $C^3$ fields, and providing
compiling witnesses for every item documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2407_08456.bilayerStep_nonconst`: non-constancy witness for contrasted
  bilayers on $(0, 1) \setminus \{\varphi\}$.
* `Papers.arxiv_2407_08456.fig2_eff_params_exact`,
  `Papers.arxiv_2407_08456.fig2_eff_params_bounds`: exact rational values and rounded
  numerical bounds for `\eqref{eq:bilayer_param}` and `\eqref{eq:eff_param_both}` (L271,
  L662–L671), documenting both $v_m = 5 \times 10^{-3}$ ($\varphi = 0.3$) and the printed
  rounded values of `\eqref{eq:eff_param_both}`.
* `Papers.arxiv_2407_08456.witness_model1_sigma_only_nonrecip`: end-to-end `DiffusionScaling`
  instantiation of Model 1 conductivity-only second-order non-reciprocity
  (`\eqref{eq:nonnulNbeta}`), $\beta_1$, $\beta_2$ (`\eqref{beta1_2}`), effective dispersion
  `\eqref{eq:DD_order2}`, and real $C^3$ plane-wave solution on `\eqref{eq:bilayer_param_num}`
  (L780–L788).
* `Papers.arxiv_2407_08456.witness_energyOrder2Real_gaussian`: concrete $C^3$ Gaussian-envelope
  witness for whole-line energy balance and strict dissipation (`energyOrder2Real_hasDerivAt`).
* `Papers.arxiv_2407_08456.witness_model1_gamma_only_nonrecip`: end-to-end instantiation of
  Model 1 capacity-only second-order non-reciprocity (`\eqref{def_NR_term_sigma1}`, L591).
* `Papers.arxiv_2407_08456.witness_model2_rho_only_nonrecip`: end-to-end `DiffusionScaling`
  instantiation of Model 2 density-only second-order non-reciprocity
  (`\eqref{eq:Ncoeff_adv_final_sigma1}`), $\beta_3$ (`\eqref{eq:beta3_bilayer}`), and harmonic
  dispersion `advDispersionOmega` (L972) on `\eqref{eq:bilayer_param_num_adv}` (L974–L984).
* `Papers.arxiv_2407_08456.witness_model2_both_modulated_fig4`: end-to-end instantiation of
  Model 2 bilayer non-reciprocity (Section 6.3) on `\eqref{eq:bilayer_param}` (L324).
* `Papers.arxiv_2407_08456.erratum_roots_BF_missing_tilde`,
  `Papers.arxiv_2407_08456.erratum_leading_dispersion_missing_gamma`,
  `Papers.arxiv_2407_08456.erratum_cell_pb_N_continuity_flux`,
  `Papers.arxiv_2407_08456.erratum_bilayer_param_num_adv_units`,
  `Papers.arxiv_2407_08456.erratum_bilayer_Nadv_balanced_vs_unbalanced`: compiling witnesses
  for all source discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Eq. `\eqref{eq:bilayer_param}` (L271) & Eq. `\eqref{eq:eff_param_both}` (L662–L671).
  * Eq. `\eqref{eq:bilayer_param_num}` (L780–L788) & L827.
  * Eq. `\eqref{eq:bilayer_param_num_adv}` (L974–L984) & Section 6.3 (L1000–L1001).
-/

public section

namespace Papers.arxiv_2407_08456

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### 1. Non-Constancy Helper and Numerical Benchmark (`\eqref{eq:eff_param_both}`) -/

theorem bilayerStep_nonconst {a b phi : ℝ} (hphi0 : 0 < phi) (hphi1 : phi < 1) (hne : a ≠ b) :
    ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({phi} : Finset ℝ) → bilayerStep a b phi y = c := by
  rintro ⟨c, hc⟩
  have hy1_mem : phi / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy1_notB : phi / 2 ∉ ({phi} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    linarith
  have hy2_mem : (phi + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy2_notB : (phi + 1) / 2 ∉ ({phi} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    linarith
  have hv1 : bilayerStep a b phi (phi / 2) = a :=
    bilayerStep_of_mem_Ico_left hphi1.le ⟨by linarith, by linarith⟩
  have hv2 : bilayerStep a b phi ((phi + 1) / 2) = b :=
    bilayerStep_of_mem_Ico_right hphi0.le ⟨by linarith, by linarith⟩
  have heq1 := hc (phi / 2) hy1_mem hy1_notB
  have heq2 := hc ((phi + 1) / 2) hy2_mem hy2_notB
  rw [hv1] at heq1
  rw [hv2] at heq2
  exact hne (heq1.trans heq2.symm)

/-- Exact rational values of the dimensionalized leading-order effective parameters
$\bar{\gamma}_0$, $\bar{\sigma}_0$, $\mathcal{W}_0$, $v_m \mathcal{W}_0$, and
$\frac{v_m \mathcal{W}_0}{\bar{\sigma}_0}$ for the physical bilayer of `\eqref{eq:bilayer_param}`
(L271) and `\eqref{eq:eff_param_both}` (L662–L671):
$(\bar{\sigma}_A, \bar{\gamma}_A) = (10, 2 \times 10^6)$,
$(\bar{\sigma}_B, \bar{\gamma}_B) = (190, 1.4 \times 10^6)$, $\varphi = 0.3$, comparing
$v_m = 5 \times 10^{-3}$ (L281) and $v_m = 10^{-2}$ (L667, L671), as well as $\varphi = 0.6$
(L665). -/
theorem fig2_eff_params_exact {h : ℝ} (hh : 0 < h) :
    let sigmaBar := bilayerDim 10 190 (3 / 10) h
    let gammaBar := bilayerDim (2 * 10 ^ 6) (14 * 10 ^ 5) (3 / 10) h
    gamma0Dim h gammaBar = 1580000 ∧
      sigma0Dim h sigmaBar = 475 / 16 ∧
      W0Dim h sigmaBar gammaBar = 354375 ∧
      (5 * 10 ^ (-3 : ℤ)) * W0Dim h sigmaBar gammaBar = 14175 / 8 ∧
      effectiveReynolds (5 * 10 ^ (-3 : ℤ)) h sigmaBar gammaBar = 1134 / 19 ∧
      (10 ^ (-2 : ℤ)) * W0Dim h sigmaBar gammaBar = 14175 / 4 ∧
      effectiveReynolds (10 ^ (-2 : ℤ)) h sigmaBar gammaBar = 2268 / 19 ∧
      gamma0Dim h (bilayerDim (2 * 10 ^ 6) (14 * 10 ^ 5) (6 / 10) h) = 1760000 := by
  intro sigmaBar gammaBar
  have hphi0 : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have hphi1 : (3 / 10 : ℝ) ≤ 1 := by norm_num
  have hg0 : gamma0Dim h gammaBar = 1580000 := by
    rw [gamma0Dim_def]
    dsimp only [gammaBar]
    rw [cellMean_bilayerDim hh hphi0 hphi1]
    norm_num
  have hs0 : sigma0Dim h sigmaBar = 475 / 16 := by
    rw [sigma0Dim_def]
    dsimp only [sigmaBar]
    rw [cellMean_inv_bilayerDim hh hphi0 hphi1]
    norm_num
  have hw0_raw : W0Dim h sigmaBar gammaBar = 354375 := by
    rw [W0Dim_def, hs0, hg0]
    dsimp only [sigmaBar, gammaBar]
    rw [cellMean_div_bilayerDim hh hphi0 hphi1]
    norm_num
  have hw0_5 : (5 * 10 ^ (-3 : ℤ)) * W0Dim h sigmaBar gammaBar = 14175 / 8 := by
    rw [hw0_raw]; norm_num
  have hrey_5 : effectiveReynolds (5 * 10 ^ (-3 : ℤ)) h sigmaBar gammaBar = 1134 / 19 := by
    rw [effectiveReynolds_def, hw0_5, hs0]; norm_num
  have hw0_10 : (10 ^ (-2 : ℤ)) * W0Dim h sigmaBar gammaBar = 14175 / 4 := by
    rw [hw0_raw]; norm_num
  have hrey_10 : effectiveReynolds (10 ^ (-2 : ℤ)) h sigmaBar gammaBar = 2268 / 19 := by
    rw [effectiveReynolds_def, hw0_10, hs0]; norm_num
  have hg0_6 : gamma0Dim h (bilayerDim (2 * 10 ^ 6) (14 * 10 ^ 5) (6 / 10) h) = 1760000 := by
    rw [gamma0Dim_def, cellMean_bilayerDim hh (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hg0, hs0, hw0_raw, hw0_5, hrey_5, hw0_10, hrey_10, hg0_6⟩

/-- Rounded numerical comparisons for `\eqref{eq:bilayer_param}` and `\eqref{eq:eff_param_both}`
(L281 & L665–L671): at $\varphi = 0.3$, $\bar{\sigma}_0 = 29.6875 \approx 29.7$ and
$\bar{\gamma}_0 = 1.58 \times 10^6$; at $v_m = 5 \times 10^{-3}$ (L281),
$v_m \mathcal{W}_0 = 1771.875$ and $v_m\mathcal{W}_0 / \bar{\sigma}_0 \approx 59.68 > 59$, whereas
at $v_m = 10^{-2}$ we recover $v_m\mathcal{W}_0 \approx 3.54 \times 10^3$ (L667) and
$v_m\mathcal{W}_0 / \bar{\sigma}_0 \approx 119.37 \approx 119$ (L671). -/
theorem fig2_eff_params_bounds {h : ℝ} (hh : 0 < h) :
    let sigmaBar := bilayerDim 10 190 (3 / 10) h
    let gammaBar := bilayerDim (2 * 10 ^ 6) (14 * 10 ^ 5) (3 / 10) h
    |sigma0Dim h sigmaBar - 29.7| < 0.02 ∧
      |(5 * 10 ^ (-3 : ℤ)) * W0Dim h sigmaBar gammaBar - 1771.875| = 0 ∧
      59 < effectiveReynolds (5 * 10 ^ (-3 : ℤ)) h sigmaBar gammaBar ∧
      |(10 ^ (-2 : ℤ)) * W0Dim h sigmaBar gammaBar - 3.54 * 10 ^ 3| < 4 ∧
      |effectiveReynolds (10 ^ (-2 : ℤ)) h sigmaBar gammaBar - 119| < 0.5 := by
  obtain ⟨_, hs0, _, hw5, hrey5, hw10, hrey10, _⟩ := fig2_eff_params_exact hh
  dsimp only at hs0 hw5 hrey5 hw10 hrey10 ⊢
  rw [hs0, hw5, hrey5, hw10, hrey10]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### 2. Joint Non-Vacuity Witnesses for Main Homogenization Theorems -/

/-- Concrete `DiffusionScaling` witness for Model 1 conductivity-only modulation using the physical
bilayer parameters of `\eqref{eq:bilayer_param_num}` (L780–L788):
$\bar{\sigma}_A = 500$, $\bar{\sigma}_B = 10^5$, $\bar{\gamma} = 2 \times 10^6$,
$v_m = 5 \times 10^{-2}$, $\varphi = 0.2$, $h = 10^{-1}$, with $\sigma^\star = 1000$,
$\gamma^\star = 2 \times 10^6$, $\kappa^\star = 1$. Simultaneously inhabits cell problems
`P, Q, R, S, L`, verifies $\mathcal{N}_\sigma > 0$, exact closed-form `beta1_bilayer` and
`beta2_bilayer`, strict positivity of `beta1` and `beta2`, $\Re(\Omega) > 0$ for
`\eqref{eq:DD_order2}`, and a real $C^3$ plane-wave solution
(`realPlaneWaveOrder2_isSecondOrderSolDim`). -/
theorem witness_model1_sigma_only_nonrecip :
    let p : DiffusionScaling :=
      ⟨1 / 10, 1, 1000, 2 * 10 ^ 6, 1, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num⟩
    let sigmaBar := bilayerDim 500 100000 (1 / 5) p.h
    let σ := p.sigmaUnit sigmaBar
    let v : ℝ := p.vDimless (5 / 100)
    ∃ P P' Q Q' R R' S S' L L' : ℝ → ℝ,
      IsCellP {1 / 5} σ P P' ∧
      IsCellQ {1 / 5} σ (fun _ ↦ 1) v Q Q' ∧
      IsCellR {1 / 5} σ (fun _ ↦ 1) P Q Q' R R' v ∧
      IsCellS {1 / 5} σ (fun _ ↦ 1) P S S' ∧
      IsCellL {1 / 5} σ (fun _ ↦ 1) P Q Q' R R' S L L' v ∧
      0 < nonRecipCoeffSigma σ P R L' R' ∧
      beta1 P = 995 ^ 2 * 4 ^ 2 / (7500 * 204 ^ 2) ∧
      beta2 p.sigmaStar σ P = 995 ^ 2 / (3750000 * 12750) ∧
      0 < beta1 P ∧
      0 < beta2 p.sigmaStar σ P ∧
      0 < (effectiveDispersionOmega (sigma0Dim p.h sigmaBar) p.gammaStar p.h (5 / 100)
            (beta1 P) (beta2 p.sigmaStar σ P) 1).re ∧
      IsSecondOrderSolDim (sigma0Dim p.h sigmaBar) p.gammaStar p.h (5 / 100)
        (beta1 P) (beta2 p.sigmaStar σ P)
        (fun X tau ↦ (planeWaveOrder2 1
          (effectiveDispersionOmega (sigma0Dim p.h sigmaBar) p.gammaStar p.h (5 / 100)
            (beta1 P) (beta2 p.sigmaStar σ P) 1) X tau).re) := by
  intro p sigmaBar σ v
  have hσ_eq : σ = bilayerStep (500 / 1000 : ℝ) (100000 / 1000 : ℝ) (1 / 5) := by
    dsimp only [σ, sigmaBar]; rw [p.sigmaUnit_bilayerDim]
  have hσ_l2 : σ = bilayerStep (1 / 2) 100 (1 / 5) := by rw [hσ_eq]; norm_num
  have ha : (0 : ℝ) < 500 := by norm_num
  have hb : (0 : ℝ) < 100000 := by norm_num
  have hphi0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hphi1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hσ : IsPositiveLaminate {1 / 5} σ := by
    rw [hσ_l2]; exact bilayerStep_isPositiveLaminate (by norm_num) (by norm_num)
  have hγ : IsPositiveLaminate {1 / 5} (fun _ ↦ (1 : ℝ)) :=
    isPositiveLaminate_const {1 / 5} zero_lt_one
  have hnonconst : ¬ ∃ c : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({1 / 5} : Finset ℝ) → σ y = c := by
    rw [hσ_l2]; exact bilayerStep_nonconst hphi0 hphi1 (by norm_num)
  have hv_pos : 0 < v := by
    dsimp only [v]
    rw [DiffusionScaling.vDimless_def]
    exact div_pos (by norm_num) p.vStar_pos
  obtain ⟨P, P', hP⟩ := exists_isCellP hσ
  obtain ⟨Q, Q', hQ⟩ := exists_isCellQ hσ (IsPositiveLaminate.reg hγ) v
  obtain ⟨R, R', hR⟩ := exists_isCellR v hσ (IsPositiveLaminate.reg hγ) hP hQ
  obtain ⟨S, S', hS⟩ := exists_isCellS hσ (IsPositiveLaminate.reg hγ) hP
  obtain ⟨L, L', hL⟩ := exists_isCellL v hσ hγ hP hQ hR hS
  have hNpos : 0 < nonRecipCoeffSigma σ P R L' R' :=
    nonRecipCoeffSigma_pos hv_pos hσ hnonconst hP hQ hR hS hL
  have hb1_eq : beta1 P = 995 ^ 2 * 4 ^ 2 / (7500 * 204 ^ 2) := by
    have h := beta1_bilayer p ha hb hphi0 hphi1 hP
    rw [h]; norm_num
  have hb2_eq : beta2 p.sigmaStar σ P = 995 ^ 2 / (3750000 * 12750) := by
    have h := beta2_bilayer p ha hb hphi0 hphi1 hP
    rw [show p.sigmaUnit (bilayerDim 500 100000 (1 / 5) p.h) = σ from rfl] at h
    rw [h]; norm_num
  have hb1 : 0 < beta1 P := beta1_pos hσ hP hnonconst
  have hb2 : 0 < beta2 p.sigmaStar σ P := beta2_pos p.hσ hσ hP hnonconst
  have hre : 0 < (effectiveDispersionOmega (sigma0Dim p.h sigmaBar) p.gammaStar p.h (5 / 100)
      (beta1 P) (beta2 p.sigmaStar σ P) 1).re := by
    rw [effectiveDispersionOmega_re]
    have hp_h : (0 : ℝ) < p.h := p.hh
    positivity
  have hsol := (realPlaneWaveOrder2_isSecondOrderSolDim (sigma0Bar := sigma0Dim p.h sigmaBar)
    (h := p.h) (vm := 5 / 100) (b2 := beta2 p.sigmaStar σ P) (kappa := 1) p.hγ hb1.le).1
  exact ⟨P, P', Q, Q', R, R', S, S', L, L', hP, hQ, hR, hS, hL, hNpos,
    hb1_eq, hb2_eq, hb1, hb2, hre, hsol⟩

/-- Explicit $C^\infty$ Gaussian-envelope profile $\Theta(X, \tau) = \mathrm{e}^{-X^2}
(1 + \tau (4 X^2 - 2))$ solving the constant-coefficient heat equation at $\tau = 0$. -/
noncomputable def gaussianEnergyProfile (X tau : ℝ) : ℝ :=
  gaussianInit 0 1 X * (1 + tau * (4 * X ^ 2 - 2))

private lemma gaussianEnergyProfile_hasDeriv_t (X tau : ℝ) :
    HasDerivAt (fun s ↦ gaussianEnergyProfile X s)
      (gaussianInit 0 1 X * (4 * X ^ 2 - 2)) tau := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * (4 * X ^ 2 - 2)) (4 * X ^ 2 - 2) tau := by
    convert ((hasDerivAt_id' tau).mul_const (4 * X ^ 2 - 2)).const_add 1 using 1
    simp
  simpa [gaussianEnergyProfile] using h1.const_mul (gaussianInit 0 1 X)

private lemma gaussianInit_hasDeriv (X : ℝ) :
    HasDerivAt (fun X' : ℝ ↦ gaussianInit 0 1 X') (-2 * X * gaussianInit 0 1 X) X := by
  have heq : (fun X' : ℝ ↦ gaussianInit 0 1 X') = fun X' : ℝ ↦ Real.exp (-(X' ^ 2)) := by
    ext X'; rw [gaussianInit_def]; ring_nf
  rw [heq]
  have hd : HasDerivAt (fun X' : ℝ ↦ Real.exp (-(X' ^ 2)))
      (Real.exp (-(X ^ 2)) * -(2 * X)) X := by
    have hp : HasDerivAt (fun X' : ℝ ↦ -(X' ^ 2)) (-(2 * X)) X := by
      convert (hasDerivAt_pow 2 X).neg using 1
      simp only [Nat.cast_ofNat]; ring
    exact hp.exp
  rw [gaussianInit_def]
  convert hd using 1
  have hre : -((X - 0) / 1) ^ 2 = -(X ^ 2) := by ring
  rw [hre]; ring

private lemma gaussianInit_secondDeriv (X : ℝ) :
    deriv (deriv (fun X' : ℝ ↦ gaussianInit 0 1 X')) X =
      (4 * X ^ 2 - 2) * gaussianInit 0 1 X := by
  rw [show deriv (fun X' : ℝ ↦ gaussianInit 0 1 X') =
      fun X' ↦ -2 * X' * gaussianInit 0 1 X' from
      funext fun X' ↦ (gaussianInit_hasDeriv X').deriv]
  have hd : HasDerivAt (fun X' : ℝ ↦ -2 * X' * gaussianInit 0 1 X')
      ((-2) * gaussianInit 0 1 X + (-2 * X) * (-2 * X * gaussianInit 0 1 X)) X := by
    have hx : HasDerivAt (fun X' : ℝ ↦ -2 * X') (-2) X := by
      simpa using (hasDerivAt_id' X).const_mul (-2 : ℝ)
    convert hx.mul (gaussianInit_hasDeriv X) using 1
  rw [hd.deriv]; ring

private lemma integrable_poly_mul_gaussian (k : ℕ) :
    Integrable (fun X : ℝ ↦ |X| ^ k * Real.exp (-(X ^ 2))) volume := by
  have hIoi : IntegrableOn (fun X : ℝ ↦ |X| ^ k * Real.exp (-(X ^ 2))) (Ioi 0) volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
      (by linarith : (-1 : ℝ) < k)).congr_fun (fun X hX ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hX, Real.rpow_natCast, show (-1 : ℝ) * X ^ 2 = -(X ^ 2) by ring]
  have hIci : IntegrableOn (fun X : ℝ ↦ |X| ^ k * Real.exp (-(X ^ 2))) (Ici 0) volume :=
    Iff.mpr (integrableOn_Ici_iff_integrableOn_Ioi (by simp)) hIoi
  have hIio : IntegrableOn (fun X : ℝ ↦ |X| ^ k * Real.exp (-(X ^ 2))) (Iio 0) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun X : ℝ ↦ |X| ^ k * Real.exp (-(X ^ 2)))
      (s := Iio 0)
    rw [← hcomp]
    simpa [Function.comp_def, abs_neg, neg_sq] using hIoi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio.union hIci

private lemma poly_mul_gaussian_tendsto_zero (k : ℕ) :
    Tendsto (fun X : ℝ ↦ |X| ^ k * Real.exp (-(X ^ 2))) atTop (𝓝 0) := by
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hsq : Tendsto (fun X : ℝ ↦ X ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have h0 : Tendsto (fun X : ℝ ↦ |X| ^ (2 * k) * Real.exp (-(X ^ 2))) atTop (𝓝 0) := by
    have hcomp := hlim.comp hsq
    refine hcomp.congr' (Filter.eventually_atTop.mpr ⟨0, fun X hX ↦ ?_⟩)
    simp only [Function.comp_apply, abs_of_nonneg hX, pow_mul]
  have hle : ∀ᶠ X in atTop,
      |X| ^ k * Real.exp (-(X ^ 2)) ≤ |X| ^ (2 * k) * Real.exp (-(X ^ 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have h1 : 1 ≤ |X| := hX.trans (le_abs_self X)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega : k ≤ 2 * k))
      (Real.exp_pos _).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Filter.Eventually.of_forall fun X ↦ mul_nonneg (pow_nonneg (abs_nonneg X) k)
      (Real.exp_pos _).le) hle

/-- Concrete intended-domain witness for whole-line energy balance and strict dissipation
(`energyOrder2Real_hasDerivAt`, `energyOrder2Real_deriv_nonpos`, `\eqref{energy_balance}`–
`\eqref{GaussianInit}`, L675 & L762–L769): `Theta(X, τ) = exp(-X^2) (1 + τ (4 X^2 - 2))`
is $C^\infty$ (hence $C^3$), solves the $\tau = 0$ effective PDE `secondOrderOpDim 1 1 0 0 0 0`
identically on $\mathbb{R}$, satisfies all whole-line $L^1$ / dominated-differentiation /
vanishing-tail hypotheses of `energyOrder2Real_hasDerivAt`, and exhibits strict energy
dissipation at $\tau = 0$. -/
theorem witness_energyOrder2Real_gaussian :
    HasDerivAt (energyOrder2Real 1 0 0 gaussianEnergyProfile)
      (-(1 + 0 ^ 2 * 0 ^ 2 * 1 ^ 2 * 0) *
        ∫ X : ℝ, deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) 0 ∧
      deriv (energyOrder2Real 1 0 0 gaussianEnergyProfile) 0 < 0 := by
  have hcd_gauss : ContDiff ℝ 3 (fun X : ℝ ↦ gaussianInit 0 1 X) := by
    have heq : (fun X : ℝ ↦ gaussianInit 0 1 X) = fun X : ℝ ↦ Real.exp (-(X ^ 2)) := by
      ext X; rw [gaussianInit_def]; ring_nf
    rw [heq]; exact ((contDiff_id.pow 2).neg).exp
  have hcd_prof : ContDiff ℝ 3 (Function.uncurry gaussianEnergyProfile) := by
    have hc1 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gaussianInit 0 1 p.1) :=
      hcd_gauss.comp contDiff_fst
    have hc2 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ 1 + p.2 * (4 * p.1 ^ 2 - 2)) :=
      contDiff_const.add (contDiff_snd.mul ((contDiff_const.mul (contDiff_fst.pow 2)).sub
        contDiff_const))
    exact hc1.mul hc2
  have hslice0 : (fun X' ↦ gaussianEnergyProfile X' 0) = fun X' ↦ gaussianInit 0 1 X' := by
    ext X'; simp [gaussianEnergyProfile]
  have hpde : ∀ X : ℝ, secondOrderOpDim 1 1 0 0 0 0 gaussianEnergyProfile X 0 = 0 := fun X ↦ by
    rw [secondOrderOpDim_def]
    simp only [one_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, sub_zero]
    rw [(gaussianEnergyProfile_hasDeriv_t X 0).deriv, hslice0, gaussianInit_secondDeriv]
    ring
  have hg_eq : ∀ X : ℝ, gaussianInit 0 1 X = Real.exp (-(X ^ 2)) := fun X ↦ by
    rw [gaussianInit_def]; ring_nf
  have hdom_bd : Integrable (fun X : ℝ ↦
      4 * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) * Real.exp (-(2 * X ^ 2))) volume := by
    have hexp : ∀ X : ℝ, Real.exp (-(2 * X ^ 2)) ≤ Real.exp (-(X ^ 2)) := fun X ↦
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg X])
    have hint_poly : Integrable (fun X : ℝ ↦
        (24 * |X| ^ 0 + 80 * |X| ^ 2 + 64 * |X| ^ 4) * Real.exp (-(X ^ 2))) volume := by
      simp_rw [add_mul, mul_assoc]
      exact (((integrable_poly_mul_gaussian 0).const_mul 24).add
        ((integrable_poly_mul_gaussian 2).const_mul 80)).add
        ((integrable_poly_mul_gaussian 4).const_mul 64)
    have hcont_dom : Continuous (fun X : ℝ ↦
        4 * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) * Real.exp (-(2 * X ^ 2))) :=
      (((continuous_const.mul (continuous_const.add (continuous_const.mul
        ((continuous_const.mul (continuous_abs.pow 2)).add continuous_const)))).mul
        ((continuous_const.mul (continuous_abs.pow 2)).add continuous_const)).mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).neg)))
    refine hint_poly.mono' hcont_dom.aestronglyMeasurable (Filter.Eventually.of_forall fun X ↦ ?_)
    have hnn : 0 ≤ 4 * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    have hid : 4 * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) =
        24 * |X| ^ 0 + 80 * |X| ^ 2 + 64 * |X| ^ 4 := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (hexp X) (by positivity)
  have hbound_dom : ∀ᶠ t' in 𝓝 (0 : ℝ), ∀ X : ℝ,
      ‖2 * gaussianEnergyProfile X t' * deriv (fun s ↦ gaussianEnergyProfile X s) t' +
        2 * 0 ^ 2 * 0 * deriv (fun X' ↦ gaussianEnergyProfile X' t') X *
          deriv (fun s ↦ deriv (fun X' ↦ gaussianEnergyProfile X' s) X) t'‖ ≤
        4 * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) * Real.exp (-(2 * X ^ 2)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t' ht' X
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero]
    rw [(gaussianEnergyProfile_hasDeriv_t X t').deriv, gaussianEnergyProfile]
    have ht1 : |t'| ≤ 1 := abs_le.mpr ⟨ht'.1.le, ht'.2.le⟩
    have h4x : |4 * X ^ 2 - 2| ≤ 4 * |X| ^ 2 + 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1t : |1 + t' * (4 * X ^ 2 - 2)| ≤ 1 + 1 * (4 * |X| ^ 2 + 2) := by
      refine (abs_add_le _ _).trans (add_le_add (by norm_num) ?_)
      rw [abs_mul]; exact mul_le_mul ht1 h4x (abs_nonneg _) zero_le_one
    have hexp2 : (gaussianInit 0 1 X) ^ 2 = Real.exp (-(2 * X ^ 2)) := by
      rw [hg_eq, sq, ← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, show 2 * (gaussianInit 0 1 X * (1 + t' * (4 * X ^ 2 - 2))) *
        (gaussianInit 0 1 X * (4 * X ^ 2 - 2)) =
        2 * (gaussianInit 0 1 X) ^ 2 * (1 + t' * (4 * X ^ 2 - 2)) * (4 * X ^ 2 - 2) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg _), hexp2]
    calc 2 * Real.exp (-(2 * X ^ 2)) * |1 + t' * (4 * X ^ 2 - 2)| * |4 * X ^ 2 - 2|
        ≤ 2 * Real.exp (-(2 * X ^ 2)) * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) := by
          gcongr
      _ ≤ 4 * (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) * Real.exp (-(2 * X ^ 2)) := by
          have : 0 ≤ (1 + 1 * (4 * |X| ^ 2 + 2)) * (4 * |X| ^ 2 + 2) * Real.exp (-(2 * X ^ 2)) := by
            positivity
          linarith
  have hint_E : Integrable (fun X ↦
      gaussianEnergyProfile X 0 ^ 2 +
        0 ^ 2 * 0 * deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) volume := by
    have heq : (fun X ↦ gaussianEnergyProfile X 0 ^ 2 +
        0 ^ 2 * 0 * deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) =
        fun X ↦ Real.exp (-(2 * X ^ 2)) := by
      ext X; simp [gaussianEnergyProfile, hg_eq, sq, ← Real.exp_add]; ring
    have heq2 : (fun X : ℝ ↦ Real.exp (-(2 * X ^ 2))) =
        fun X : ℝ ↦ Real.exp ((X ^ 2) * (-2)) := by ext X; congr 1; ring
    rw [heq]
    exact (integrable_poly_mul_gaussian 0).mono'
      (heq2 ▸ (Real.continuous_exp.comp
        ((continuous_id.pow 2).mul_const (-2 : ℝ))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun X ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg X]))
  have hint_poly2 : ∀ (k : ℕ) (c : ℝ),
      Integrable (fun X : ℝ ↦ c * |X| ^ k * Real.exp (-(2 * X ^ 2))) volume := fun k c ↦ by
    have heq2 : (fun X : ℝ ↦ c * |X| ^ k * Real.exp (-(2 * X ^ 2))) =
        fun X : ℝ ↦ c * |X| ^ k * Real.exp ((X ^ 2) * (-2)) := by ext X; congr 2; ring
    refine ((integrable_poly_mul_gaussian k).const_mul |c|).mono'
      (heq2 ▸ ((continuous_const.mul (continuous_abs.pow k)).mul
        (Real.continuous_exp.comp
          ((continuous_id.pow 2).mul_const (-2 : ℝ)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg X) k),
      abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg X]))
        (pow_nonneg (abs_nonneg X) k)) (abs_nonneg c)
  have hint_X2 : Integrable (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) volume := by
    have heq : (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) =
        fun X ↦ 4 * |X| ^ 2 * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0, (gaussianInit_hasDeriv X).deriv, hg_eq]
      rw [show (-2 * X * Real.exp (-(X ^ 2))) ^ 2 =
        4 * X ^ 2 * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring, ← Real.exp_add,
        sq_abs]
      congr 2; ring
    rw [heq]; exact hint_poly2 2 4
  have hint_XX : Integrable (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) volume := by
    have heq : (fun X ↦ gaussianEnergyProfile X 0 *
        deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) =
        fun X ↦ (4 * |X| ^ 2 - 2 * |X| ^ 0) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0,
        show gaussianEnergyProfile X 0 = gaussianInit 0 1 X by simp [gaussianEnergyProfile],
        gaussianInit_secondDeriv, hg_eq]
      rw [show Real.exp (-(X ^ 2)) * ((4 * X ^ 2 - 2) * Real.exp (-(X ^ 2))) =
        (4 * X ^ 2 - 2) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring,
        ← Real.exp_add, sq_abs, pow_zero, mul_one]
      congr 2; ring
    rw [heq]
    simp_rw [sub_mul]
    exact (hint_poly2 2 4).sub (hint_poly2 0 2)
  have hint_XXX : Integrable (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0))) X) volume := by
    have h3 : ∀ X : ℝ, deriv (deriv (deriv (fun X' ↦ gaussianInit 0 1 X'))) X =
        (12 * X - 8 * X ^ 3) * gaussianInit 0 1 X := fun X ↦ by
      rw [show deriv (deriv (fun X' ↦ gaussianInit 0 1 X')) =
        fun X' ↦ (4 * X' ^ 2 - 2) * gaussianInit 0 1 X' from funext gaussianInit_secondDeriv]
      have hd : HasDerivAt (fun X' : ℝ ↦ (4 * X' ^ 2 - 2) * gaussianInit 0 1 X')
          ((8 * X) * gaussianInit 0 1 X +
            (4 * X ^ 2 - 2) * (-2 * X * gaussianInit 0 1 X)) X := by
        have hp : HasDerivAt (fun X' : ℝ ↦ 4 * X' ^ 2 - 2) (8 * X) X := by
          convert ((hasDerivAt_pow 2 X).const_mul 4).sub_const 2 using 1
          simp only [Nat.cast_ofNat]; ring
        exact hp.mul (gaussianInit_hasDeriv X)
      rw [hd.deriv]; ring
    have heq_f : (fun X ↦ gaussianEnergyProfile X 0 *
        deriv (deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0))) X) =
        fun X ↦ (12 * X - 8 * X ^ 3) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0, show gaussianEnergyProfile X 0 = gaussianInit 0 1 X by
          simp [gaussianEnergyProfile], h3, hg_eq]
      rw [show Real.exp (-(X ^ 2)) * ((12 * X - 8 * X ^ 3) * Real.exp (-(X ^ 2))) =
          (12 * X - 8 * X ^ 3) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring,
        ← Real.exp_add]
      congr 2; ring
    have hcont_f : Continuous fun X : ℝ ↦ (12 * X - 8 * X ^ 3) * Real.exp (-(2 * X ^ 2)) := by
      fun_prop
    rw [heq_f]
    refine ((hint_poly2 1 12).add (hint_poly2 3 8)).mono' hcont_f.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have htri : |12 * X - 8 * X ^ 3| ≤ 12 * |X| ^ 1 + 8 * |X| ^ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_of_pos (by norm_num : (0 : ℝ) < 8), pow_one]
    calc |12 * X - 8 * X ^ 3| * Real.exp (-(2 * X ^ 2))
        ≤ (12 * |X| ^ 1 + 8 * |X| ^ 3) * Real.exp (-(2 * X ^ 2)) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = 12 * |X| ^ 1 * Real.exp (-(2 * X ^ 2)) + 8 * |X| ^ 3 * Real.exp (-(2 * X ^ 2)) := by
          ring
  have hint_X_XX : Integrable (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X *
      deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) volume := by
    have heq_f : (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X *
        deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) =
        fun X ↦ (-8 * X ^ 3 + 4 * X) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0, (gaussianInit_hasDeriv X).deriv, gaussianInit_secondDeriv, hg_eq]
      rw [show -2 * X * Real.exp (-(X ^ 2)) * ((4 * X ^ 2 - 2) * Real.exp (-(X ^ 2))) =
          (-8 * X ^ 3 + 4 * X) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring,
        ← Real.exp_add]
      congr 2; ring
    have hcont_f : Continuous fun X : ℝ ↦ (-8 * X ^ 3 + 4 * X) * Real.exp (-(2 * X ^ 2)) := by
      fun_prop
    rw [heq_f]
    refine ((hint_poly2 3 8).add (hint_poly2 1 4)).mono' hcont_f.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have htri : |-8 * X ^ 3 + 4 * X| ≤ 8 * |X| ^ 3 + 4 * |X| ^ 1 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow]
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), pow_one]
    calc |-8 * X ^ 3 + 4 * X| * Real.exp (-(2 * X ^ 2))
        ≤ (8 * |X| ^ 3 + 4 * |X| ^ 1) * Real.exp (-(2 * X ^ 2)) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = 8 * |X| ^ 3 * Real.exp (-(2 * X ^ 2)) + 4 * |X| ^ 1 * Real.exp (-(2 * X ^ 2)) := by
          ring
  have hd_X_t : ∀ X s, deriv (fun X' ↦ gaussianEnergyProfile X' s) X =
      gaussianInit 0 1 X * (-2 * X * (1 + s * (4 * X ^ 2 - 2)) + s * (8 * X)) := fun X s ↦ by
    have hd : HasDerivAt (fun X' ↦ gaussianEnergyProfile X' s)
        ((-2 * X * gaussianInit 0 1 X) * (1 + s * (4 * X ^ 2 - 2)) +
          gaussianInit 0 1 X * (s * (8 * X))) X := by
      have hp : HasDerivAt (fun X' : ℝ ↦ 1 + s * (4 * X' ^ 2 - 2)) (s * (8 * X)) X := by
        convert (((((hasDerivAt_pow 2 X).const_mul 4).sub_const 2).const_mul s).const_add 1)
          using 1
        simp only [Nat.cast_ofNat]; ring
      exact (gaussianInit_hasDeriv X).mul hp
    rw [hd.deriv]; ring
  have hd_Xt_0 : ∀ X, deriv (fun s ↦ deriv (fun X' ↦ gaussianEnergyProfile X' s) X) 0 =
      (-8 * X ^ 3 + 12 * X) * gaussianInit 0 1 X := fun X ↦ by
    simp_rw [fun s ↦ hd_X_t X s]
    have hd : HasDerivAt (fun s ↦ gaussianInit 0 1 X *
        (-2 * X * (1 + s * (4 * X ^ 2 - 2)) + s * (8 * X)))
        (gaussianInit 0 1 X * (-2 * X * (4 * X ^ 2 - 2) + 8 * X)) 0 := by
      have hp : HasDerivAt (fun s : ℝ ↦ -2 * X * (1 + s * (4 * X ^ 2 - 2)) + s * (8 * X))
          (-2 * X * (4 * X ^ 2 - 2) + 8 * X) 0 := by
        convert ((((hasDerivAt_id' (0 : ℝ)).mul_const (4 * X ^ 2 - 2)).const_add 1).const_mul
          (-2 * X)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (8 * X)) using 1
        simp
      exact hp.const_mul (gaussianInit 0 1 X)
    rw [hd.deriv]; ring
  have hint_XTau : Integrable (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X *
      deriv (fun s ↦ deriv (fun X' ↦ gaussianEnergyProfile X' s) X) 0) volume := by
    simp_rw [hd_Xt_0, hslice0, (gaussianInit_hasDeriv _).deriv, hg_eq]
    have hcont_xtau : Continuous (fun X : ℝ ↦
        (-2 * X * Real.exp (-(X ^ 2))) *
          ((-8 * X ^ 3 + 12 * X) * Real.exp (-(X ^ 2)))) := by
      fun_prop
    refine ((hint_poly2 4 16).add (hint_poly2 2 24)).mono' hcont_xtau.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [show -2 * X * Real.exp (-(X ^ 2)) * ((-8 * X ^ 3 + 12 * X) * Real.exp (-(X ^ 2))) =
        (16 * X ^ 4 - 24 * X ^ 2) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring,
      ← Real.exp_add, show -(X ^ 2) + -(X ^ 2) = -(2 * X ^ 2) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have htri : |16 * X ^ 4 - 24 * X ^ 2| ≤ 16 * |X| ^ 4 + 24 * |X| ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16),
        abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    calc |16 * X ^ 4 - 24 * X ^ 2| * Real.exp (-(2 * X ^ 2))
        ≤ (16 * |X| ^ 4 + 24 * |X| ^ 2) * Real.exp (-(2 * X ^ 2)) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = 16 * |X| ^ 4 * Real.exp (-(2 * X ^ 2)) + 24 * |X| ^ 2 * Real.exp (-(2 * X ^ 2)) := by
          ring
  have hint_dXTau : Integrable (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (fun X' ↦ deriv (fun s ↦ deriv (fun X'' ↦ gaussianEnergyProfile X'' s) X') 0) X)
      volume := by
    have hdx : ∀ X : ℝ, deriv (fun X' ↦ deriv (fun s ↦
        deriv (fun X'' ↦ gaussianEnergyProfile X'' s) X') 0) X =
        (16 * X ^ 4 - 48 * X ^ 2 + 12) * gaussianInit 0 1 X := fun X ↦ by
      simp_rw [hd_Xt_0]
      have hd : HasDerivAt (fun X' ↦ (-8 * X' ^ 3 + 12 * X') * gaussianInit 0 1 X')
          ((-24 * X ^ 2 + 12) * gaussianInit 0 1 X +
            (-8 * X ^ 3 + 12 * X) * (-2 * X * gaussianInit 0 1 X)) X := by
        have hp : HasDerivAt (fun X' : ℝ ↦ -8 * X' ^ 3 + 12 * X') (-24 * X ^ 2 + 12) X := by
          convert (((hasDerivAt_pow 3 X).const_mul (-8 : ℝ)).add
            ((hasDerivAt_id' X).const_mul 12)) using 1
          simp only [Nat.cast_ofNat]; ring
        exact hp.mul (gaussianInit_hasDeriv X)
      rw [hd.deriv]; ring
    simp_rw [hdx, show ∀ X, gaussianEnergyProfile X 0 = gaussianInit 0 1 X by
      intro X; simp [gaussianEnergyProfile], hg_eq]
    have hcont_dxtau : Continuous (fun X : ℝ ↦ Real.exp (-(X ^ 2)) *
        ((16 * X ^ 4 - 48 * X ^ 2 + 12) * Real.exp (-(X ^ 2)))) := by
      fun_prop
    refine (((hint_poly2 4 16).add (hint_poly2 2 48)).add (hint_poly2 0 12)).mono'
      hcont_dxtau.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X ↦ ?_)
    rw [show Real.exp (-(X ^ 2)) * ((16 * X ^ 4 - 48 * X ^ 2 + 12) * Real.exp (-(X ^ 2))) =
        (16 * X ^ 4 - 48 * X ^ 2 + 12) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring,
      ← Real.exp_add, show -(X ^ 2) + -(X ^ 2) = -(2 * X ^ 2) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have htri : |16 * X ^ 4 - 48 * X ^ 2 + 12| ≤
        16 * |X| ^ 4 + 48 * |X| ^ 2 + 12 * |X| ^ 0 := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
      · rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16),
          abs_of_pos (by norm_num : (0 : ℝ) < 48)]
      · rw [pow_zero, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    calc |16 * X ^ 4 - 48 * X ^ 2 + 12| * Real.exp (-(2 * X ^ 2))
        ≤ (16 * |X| ^ 4 + 48 * |X| ^ 2 + 12 * |X| ^ 0) * Real.exp (-(2 * X ^ 2)) :=
          mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = 16 * |X| ^ 4 * Real.exp (-(2 * X ^ 2)) +
          48 * |X| ^ 2 * Real.exp (-(2 * X ^ 2)) + 12 * |X| ^ 0 * Real.exp (-(2 * X ^ 2)) := by
          ring
  have hlim_neg : ∀ {f : ℝ → ℝ}, (∀ k : ℕ, Tendsto (fun X ↦ |X| ^ k * Real.exp (-(X ^ 2)))
      atTop (𝓝 0)) → Tendsto f atTop (𝓝 0) → Tendsto (fun X ↦ f (-X)) atTop (𝓝 0) →
      Tendsto f atBot (𝓝 0) := fun _ _ hneg ↦ by
    simpa [Function.comp_def, neg_neg] using hneg.comp tendsto_neg_atBot_atTop
  have hlim_poly : ∀ (P : ℝ → ℝ) (k : ℕ) (C : ℝ), (∀ X, |P X| ≤ C * |X| ^ k + C) →
      Tendsto (fun X ↦ P X * Real.exp (-(2 * X ^ 2))) atTop (𝓝 0) ∧
      Tendsto (fun X ↦ P X * Real.exp (-(2 * X ^ 2))) atBot (𝓝 0) := fun P k C hP ↦ by
    have htop : ∀ Q : ℝ → ℝ, (∀ X, |Q X| ≤ C * |X| ^ k + C) →
        Tendsto (fun X ↦ Q X * Real.exp (-(2 * X ^ 2))) atTop (𝓝 0) := fun Q hQ ↦ by
      have hdom_lim : Tendsto (fun X ↦
          C * (|X| ^ k * Real.exp (-(X ^ 2))) + C * (|X| ^ 0 * Real.exp (-(X ^ 2))))
          atTop (𝓝 0) := by
        simpa using ((poly_mul_gaussian_tendsto_zero k).const_mul C).add
          ((poly_mul_gaussian_tendsto_zero 0).const_mul C)
      have hdom_neg : Tendsto (fun X ↦
          -(C * (|X| ^ k * Real.exp (-(X ^ 2))) + C * (|X| ^ 0 * Real.exp (-(X ^ 2)))))
          atTop (𝓝 0) := by
        simpa using hdom_lim.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdom_neg hdom_lim ?_ ?_
      · filter_upwards with X
        have h1 : |Q X * Real.exp (-(2 * X ^ 2))| ≤
            C * (|X| ^ k * Real.exp (-(X ^ 2))) + C * (|X| ^ 0 * Real.exp (-(X ^ 2))) := by
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          calc |Q X| * Real.exp (-(2 * X ^ 2))
              ≤ (C * |X| ^ k + C) * Real.exp (-(X ^ 2)) :=
                mul_le_mul (hQ X) (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg X]))
                  (Real.exp_pos _).le (le_trans (abs_nonneg _) (hQ X))
            _ = C * (|X| ^ k * Real.exp (-(X ^ 2))) + C * (|X| ^ 0 * Real.exp (-(X ^ 2))) := by
                rw [pow_zero]; ring
        linarith [(abs_le.mp h1).1]
      · filter_upwards with X
        have h1 : |Q X * Real.exp (-(2 * X ^ 2))| ≤
            C * (|X| ^ k * Real.exp (-(X ^ 2))) + C * (|X| ^ 0 * Real.exp (-(X ^ 2))) := by
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          calc |Q X| * Real.exp (-(2 * X ^ 2))
              ≤ (C * |X| ^ k + C) * Real.exp (-(X ^ 2)) :=
                mul_le_mul (hQ X) (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg X]))
                  (Real.exp_pos _).le (le_trans (abs_nonneg _) (hQ X))
            _ = C * (|X| ^ k * Real.exp (-(X ^ 2))) + C * (|X| ^ 0 * Real.exp (-(X ^ 2))) := by
                rw [pow_zero]; ring
        exact (abs_le.mp h1).2
    refine ⟨htop P hP, hlim_neg poly_mul_gaussian_tendsto_zero (htop P hP) ?_⟩
    have hPneg : ∀ X, |P (-X)| ≤ C * |X| ^ k + C := fun X ↦ by simpa using hP (-X)
    simpa [neg_sq] using htop (fun X ↦ P (-X)) hPneg
  have h1_lim : Tendsto (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (fun X' ↦ gaussianEnergyProfile X' 0) X) atTop (𝓝 0) ∧
      Tendsto (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (fun X' ↦ gaussianEnergyProfile X' 0) X) atBot (𝓝 0) := by
    have heq : (fun X ↦ gaussianEnergyProfile X 0 *
        deriv (fun X' ↦ gaussianEnergyProfile X' 0) X) =
        fun X ↦ (-2 * X) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0, show gaussianEnergyProfile X 0 = gaussianInit 0 1 X by
        simp [gaussianEnergyProfile], (gaussianInit_hasDeriv X).deriv, hg_eq]
      rw [show Real.exp (-(X ^ 2)) * (-2 * X * Real.exp (-(X ^ 2))) =
        (-2 * X) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact hlim_poly (fun X ↦ -2 * X) 1 2 fun X ↦ by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_one]; linarith
  have h2_lim : Tendsto (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) atTop (𝓝 0) ∧
      Tendsto (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) atBot (𝓝 0) := by
    have heq : (fun X ↦ gaussianEnergyProfile X 0 *
        deriv (deriv (fun X' ↦ gaussianEnergyProfile X' 0)) X) =
        fun X ↦ (4 * X ^ 2 - 2) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0, show gaussianEnergyProfile X 0 = gaussianInit 0 1 X by
        simp [gaussianEnergyProfile], gaussianInit_secondDeriv, hg_eq]
      rw [show Real.exp (-(X ^ 2)) * ((4 * X ^ 2 - 2) * Real.exp (-(X ^ 2))) =
        (4 * X ^ 2 - 2) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact hlim_poly (fun X ↦ 4 * X ^ 2 - 2) 2 4 fun X ↦ by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h3_lim : Tendsto (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2)
      atTop (𝓝 0) ∧
      Tendsto (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) atBot (𝓝 0) := by
    have heq : (fun X ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) =
        fun X ↦ (4 * X ^ 2) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hslice0, (gaussianInit_hasDeriv X).deriv, hg_eq]
      rw [show (-2 * X * Real.exp (-(X ^ 2))) ^ 2 =
        (4 * X ^ 2) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact hlim_poly (fun X ↦ 4 * X ^ 2) 2 4 fun X ↦ by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]; linarith
  have h4_lim : Tendsto (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (fun s ↦ deriv (fun X' ↦ gaussianEnergyProfile X' s) X) 0) atTop (𝓝 0) ∧
      Tendsto (fun X ↦ gaussianEnergyProfile X 0 *
      deriv (fun s ↦ deriv (fun X' ↦ gaussianEnergyProfile X' s) X) 0) atBot (𝓝 0) := by
    have heq : (fun X ↦ gaussianEnergyProfile X 0 *
        deriv (fun s ↦ deriv (fun X' ↦ gaussianEnergyProfile X' s) X) 0) =
        fun X ↦ (-8 * X ^ 3 + 12 * X) * Real.exp (-(2 * X ^ 2)) := by
      ext X
      rw [hd_Xt_0, show gaussianEnergyProfile X 0 = gaussianInit 0 1 X by
        simp [gaussianEnergyProfile], hg_eq]
      rw [show Real.exp (-(X ^ 2)) * ((-8 * X ^ 3 + 12 * X) * Real.exp (-(X ^ 2))) =
        (-8 * X ^ 3 + 12 * X) * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring,
        ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact hlim_poly (fun X ↦ -8 * X ^ 3 + 12 * X) 3 20 fun X ↦ by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow]
      by_cases hX : |X| ≤ 1
      · have h1 : |X| ^ 3 ≤ 1 := by
          have : |X| ^ 2 ≤ 1 := by nlinarith [abs_nonneg X]
          nlinarith [abs_nonneg X]
        have h2 : 8 * |X| ^ 3 + 12 * |X| ≤ 20 := by linarith [abs_nonneg X]
        have h3 : 0 ≤ 20 * |X| ^ 3 := by positivity
        linarith
      · have h1X : 1 < |X| := lt_of_not_ge hX
        have h2 : 1 ≤ |X| ^ 2 := by nlinarith
        have hle : |X| ≤ |X| ^ 3 := by nlinarith [abs_nonneg X]
        nlinarith [pow_nonneg (abs_nonneg X) 3]
  have hd_energy : HasDerivAt (energyOrder2Real 1 0 0 gaussianEnergyProfile)
      (-(1 + 0 ^ 2 * 0 ^ 2 * 1 ^ 2 * 0) *
        ∫ X : ℝ, deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) 0 := by
    refine energyOrder2Real_hasDerivAt hcd_prof hpde hint_E hdom_bd hbound_dom ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hint_X2
    · exact hint_XX
    · exact hint_XXX
    · exact hint_X_XX
    · exact hint_XTau
    · exact hint_dXTau
    · exact h1_lim.2
    · exact h1_lim.1
    · exact h2_lim.2
    · exact h2_lim.1
    · exact h3_lim.2
    · exact h3_lim.1
    · exact h4_lim.2
    · exact h4_lim.1
  refine ⟨hd_energy, ?_⟩
  rw [hd_energy.deriv]
  have hpos_int : 0 < ∫ X : ℝ, deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2 := by
    have hcont_X : Continuous fun X : ℝ ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2 := by
      have heq : (fun X : ℝ ↦ deriv (fun X' ↦ gaussianEnergyProfile X' 0) X ^ 2) =
          fun X : ℝ ↦ 4 * X ^ 2 * Real.exp (-(2 * X ^ 2)) := by
        ext X
        rw [hslice0, (gaussianInit_hasDeriv X).deriv, hg_eq]
        rw [show (-2 * X * Real.exp (-(X ^ 2))) ^ 2 =
          4 * X ^ 2 * (Real.exp (-(X ^ 2)) * Real.exp (-(X ^ 2))) by ring, ← Real.exp_add]
        congr 2; ring
      rw [heq]; fun_prop
    have h1_pos : 0 < deriv (fun X' ↦ gaussianEnergyProfile X' 0) 1 ^ 2 := by
      rw [hslice0, (gaussianInit_hasDeriv 1).deriv, hg_eq]; positivity
    exact integral_pos_of_integrable_nonneg_ne_zero hcont_X hint_X2 (fun X ↦ sq_nonneg _)
      (ne_of_gt h1_pos)
  nlinarith

/-- Concrete intended-domain witness for Model 1 capacity-only modulation ($\sigma \equiv 1$,
Section 4.5, `\eqref{def_NR_term_sigma1}`–L591) on a physical bilayer with
$\gamma_A = 2$, $\gamma_B = 7 / 5$, $\varphi = 3 / 10$, $v = 1$. -/
theorem witness_model1_gamma_only_nonrecip :
    let γ := bilayerStep 2 (7 / 5) (3 / 10)
    ∃ P P' Q Q' R R' : ℝ → ℝ,
      IsCellP {3 / 10} (fun _ ↦ 1) P P' ∧
      IsCellQ {3 / 10} (fun _ ↦ 1) γ 1 Q Q' ∧
      IsCellR {3 / 10} (fun _ ↦ 1) γ P Q Q' R R' 1 ∧
      0 < nonRecipCoeffGamma γ R := by
  intro γ
  have hσ := isPositiveLaminate_const ({3 / 10} : Finset ℝ) zero_lt_one
  have hγ_reg := bilayerStep_isPiecewiseReg 2 (7 / 5) (3 / 10)
  have hnonconst := bilayerStep_nonconst (by norm_num : (0 : ℝ) < 3 / 10)
    (by norm_num : (3 / 10 : ℝ) < 1) (by norm_num : (2 : ℝ) ≠ 7 / 5)
  obtain ⟨P, P', hP⟩ := exists_isCellP hσ
  obtain ⟨Q, Q', hQ⟩ := exists_isCellQ hσ hγ_reg 1
  obtain ⟨R, R', hR⟩ := exists_isCellR 1 hσ hγ_reg hP hQ
  exact ⟨P, P', Q, Q', R, R', hP, hQ, hR,
    nonRecipCoeffGamma_pos zero_lt_one hγ_reg hnonconst hP hQ hR⟩

/-- Concrete `DiffusionScaling` witness for Model 2 density-only modulation
(`\eqref{eq:Ncoeff_adv_final_sigma1}`, `\eqref{eq:beta3_bilayer}`, L972,
`\eqref{eq:bilayer_param_num_adv}`, L974–L984): $\bar\sigma \equiv 190$, $\bar c = 1000$,
$\bar\rho_A = 2000$, $\bar\rho_B = 1400$, $\varphi = 1 / 5$, $h = 5 \times 10^{-2}$,
$v_m = 5 \times 10^{-3}$, verifying $\mathcal{N}_{\mathrm{adv}} > 0$, $\beta_3 = 768$,
non-reciprocal propagation $\Re(\Omega_{\mathrm{adv}}) > 0$, and positive damping
$\Im(\Omega_{\mathrm{adv}}) > 0$. -/
theorem witness_model2_rho_only_nonrecip :
    let p : DiffusionScaling :=
      ⟨5 / 100, 1, 190, 1000, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let ρ := bilayerStep 2000 1400 (1 / 5)
    let v : ℝ := p.vDimless (5 / 1000)
    ∃ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ,
      IsCellP {1 / 5} (fun _ ↦ 1) P P' ∧
      IsCellS {1 / 5} (fun _ ↦ 1) (fun y ↦ 1 * ρ y) P S S' ∧
      IsCellRAdv {1 / 5} (fun _ ↦ 1) ρ P RAdv RAdv' 1 v ∧
      IsCellLAdv {1 / 5} (fun _ ↦ 1) ρ P S RAdv RAdv' LAdv LAdv' 1 v ∧
      0 < nonRecipCoeffAdv (fun _ ↦ 1) ρ RAdv S LAdv' v ∧
      beta3 1 S' = 768 ∧
      0 < (advDispersionOmega 1000 (1000 * 1520) 190 1520 (5 / 1000) p.h 768 1).re ∧
      0 < (advDispersionOmega 1000 (1000 * 1520) 190 1520 (5 / 1000) p.h 768 1).im := by
  intro p ρ v
  have hσ := isPositiveLaminate_const ({1 / 5} : Finset ℝ) zero_lt_one
  have hρ := bilayerStep_isPositiveLaminate (phi := 1 / 5) (by norm_num : (0 : ℝ) < 2000)
    (by norm_num : (0 : ℝ) < 1400)
  have hnonconst := bilayerStep_nonconst (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (1 / 5 : ℝ) < 1) (by norm_num : (2000 : ℝ) ≠ 1400)
  have hv_pos : 0 < v := by
    dsimp only [v]
    rw [DiffusionScaling.vDimless_def]
    exact div_pos (by norm_num) p.vStar_pos
  obtain ⟨P, P', hP⟩ := exists_isCellP hσ
  obtain ⟨S, S', hS⟩ := exists_isCellS hσ ((IsPositiveLaminate.reg hρ).const_mul 1) hP
  obtain ⟨RAdv, RAdv', hRAdv⟩ := exists_isCellRAdv 1 v hσ (IsPositiveLaminate.reg hρ) hP
  obtain ⟨LAdv, LAdv', hLAdv⟩ := exists_isCellLAdv 1 v hσ (IsPositiveLaminate.reg hρ) hP hS hRAdv
  have hNpos := nonRecipCoeffAdv_sigma_one_pos zero_lt_one hv_pos hρ hnonconst hP hS hRAdv hLAdv
  have hb3 : beta3 1 S' = 768 := by
    have hS' : IsCellS {1 / 5} (fun _ ↦ 1)
        (fun y ↦ 1 * (bilayerStep 2000 1400 (1 / 5) y / 1)) P S S' := by
      simpa [div_one] using hS
    rw [beta3_bilayer (by norm_num) (by norm_num) one_ne_zero hP hS']
    norm_num
  have hre : 0 < (advDispersionOmega 1000 (1000 * 1520) 190 1520 (5 / 1000) p.h 768 1).re := by
    rw [advDispersionOmega_re]; dsimp only [p]; norm_num
  have him : 0 < (advDispersionOmega 1000 (1000 * 1520) 190 1520 (5 / 1000) p.h 768 1).im := by
    rw [advDispersionOmega_im]; dsimp only [p]; norm_num
  exact ⟨P, P', S, S', RAdv, RAdv', LAdv, LAdv', hP, hS, hRAdv, hLAdv, hNpos, hb3, hre, him⟩

/-- Concrete intended-domain witness for Model 2 when both $\bar{\sigma}$ and $\bar{\rho}$ are
modulated using the Figure 4 bilayer parameters (L324, `\eqref{eq:bilayer_param}`):
$(\sigma_A, \rho_A) = (10, 2000)$, $(\sigma_B, \rho_B) = (190, 1400)$, $\varphi = 3 / 10$,
verifying $\rho_A \sigma_A = 20000 \neq 266000 = \rho_B \sigma_B$ and hence
$\mathcal{N}_{\mathrm{adv}} \neq 0$ (Section 6.3). -/
theorem witness_model2_both_modulated_fig4 :
    let σ := bilayerStep 10 190 (3 / 10)
    let ρ := bilayerStep 2000 1400 (3 / 10)
    ∃ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ,
      IsCellP {3 / 10} σ P P' ∧
      IsCellS {3 / 10} σ (fun y ↦ 1 * ρ y) P S S' ∧
      IsCellRAdv {3 / 10} σ ρ P RAdv RAdv' 1 1 ∧
      IsCellLAdv {3 / 10} σ ρ P S RAdv RAdv' LAdv LAdv' 1 1 ∧
      nonRecipCoeffAdv σ ρ RAdv S LAdv' 1 ≠ 0 := by
  intro σ ρ
  have hσ := bilayerStep_isPositiveLaminate (phi := 3 / 10) (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 190)
  have hρ := bilayerStep_isPositiveLaminate (phi := 3 / 10) (by norm_num : (0 : ℝ) < 2000)
    (by norm_num : (0 : ℝ) < 1400)
  obtain ⟨P, P', hP⟩ := exists_isCellP hσ
  obtain ⟨S, S', hS⟩ := exists_isCellS hσ ((IsPositiveLaminate.reg hρ).const_mul 1) hP
  obtain ⟨RAdv, RAdv', hRAdv⟩ := exists_isCellRAdv 1 1 hσ (IsPositiveLaminate.reg hρ) hP
  obtain ⟨LAdv, LAdv', hLAdv⟩ := exists_isCellLAdv 1 1 hσ (IsPositiveLaminate.reg hρ) hP hS hRAdv
  have hne := nonRecipCoeffAdv_bilayer_ne_zero (by norm_num : (1 : ℝ) * 1 ≠ 0)
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (2000 : ℝ) * 10 ≠ 1400 * 190) hP hS hRAdv hLAdv
  exact ⟨P, P', S, S', RAdv, RAdv', LAdv, LAdv', hP, hS, hRAdv, hLAdv, hne⟩

/-! ### 3. Compiling Witnesses for Documented Source Discrepancies
(`README.md#formalization-notes`) -/

/-- Erratum 1a witness (`\eqref{roots_BF}`, L266 & L322): for a homogeneous medium
$\bar{\sigma}_A = \bar{\sigma}_B = 1$, $\bar{\gamma}_A = \bar{\gamma}_B = 1$ with modulation speed
$v_m = 1$, period $h = \pi / 2$, volume fraction $\varphi = 1 / 2$, and wavenumber $\kappa = 1$,
the exact fixed-frame diffusive frequency $\Omega = \mathrm{i} \kappa^2 = \mathrm{i}$ satisfies
$\det \boldsymbol{M}(\kappa, \tilde{\Omega}) = 0$ for **both** Model 1 (L266) and Model 2 (L322)
at moving-frame frequency $\tilde{\Omega} = \Omega - v_m \kappa = \mathrm{i} - 1$, whereas
substituting the unshifted fixed-frame $\Omega = \mathrm{i}$ directly into `\eqref{roots_BF}` gives
a non-zero determinant in both models. -/
theorem erratum_roots_BF_missing_tilde :
    (floquetMatrixModel1 1 1 1 1 1 (1 / 2) (Real.pi / 2) 1
      (movingFrameOmega 1 1 Complex.I)).det = 0 ∧
    (floquetMatrixModel1 1 1 1 1 1 (1 / 2) (Real.pi / 2) 1 Complex.I).det ≠ 0 ∧
    (floquetMatrixModel2 1 1 1 1 1 (1 / 2) (Real.pi / 2) 1
      (movingFrameOmega 1 1 Complex.I)).det = 0 ∧
    (floquetMatrixModel2 1 1 1 1 1 (1 / 2) (Real.pi / 2) 1 Complex.I).det ≠ 0 := by
  have hm1_0 : (floquetMatrixModel1 1 1 1 1 1 (1 / 2) (Real.pi / 2) 1
      (movingFrameOmega 1 1 Complex.I)).det = 0 := by
    have h := det_floquetMatrixModel1_homogeneous_eq_zero one_ne_zero one_ne_zero
      1 (1 / 2) (Real.pi / 2) 1
    simpa using h
  have hm1_ne : (floquetMatrixModel1 1 1 1 1 1 (1 / 2) (Real.pi / 2) 1 Complex.I).det ≠ 0 := by
    intro hdet
    set Δ : ℂ := floquetDeltaModel1 1 1 1 Complex.I
    have hΔ : Δ = -3 := by
      dsimp only [Δ]; rw [floquetDeltaModel1_def]; push_cast
      rw [show (1 * 1 : ℂ) ^ 2 + 4 * 1 * 1 * Complex.I * Complex.I =
        1 + 4 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      norm_num
    set s : ℂ := Complex.sqrt Δ
    have hs_sq : s ^ 2 = -3 := by dsimp only [s]; rw [Complex.sq_sqrt, hΔ]
    set rp : ℂ := (-1 + s) / 2
    set rm : ℂ := (-1 - s) / 2
    have hrp : floquetRootModel1 true 1 1 1 Complex.I = rp := by
      rw [floquetRootModel1_def]; simp only [↓reduceIte, Complex.ofReal_one, mul_one, one_mul]
      dsimp only [Δ, s, rp]
    have hrm : floquetRootModel1 false 1 1 1 Complex.I = rm := by
      rw [floquetRootModel1_def]; simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one,
        mul_one]
      dsimp only [Δ, s, rm]; ring
    set h : ℝ := Real.pi / 2
    have hexp_k : Complex.exp (-Complex.I * (1 : ℝ) * (h : ℂ)) = -Complex.I := by
      have harg : -Complex.I * (1 : ℝ) * (h : ℂ) = (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [h]; push_cast; ring
      rw [harg, Complex.exp_mul_I]
      norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
    set M := floquetMatrixModel1 1 1 1 1 1 (1 / 2) h 1 Complex.I
    set z : ℂ := Complex.exp (-Complex.I * (1 : ℝ) * (h : ℂ))
    set ap : ℂ := Complex.exp (rp * ((1 / 2 : ℝ) : ℂ) * (h : ℂ))
    set am : ℂ := Complex.exp (rm * ((1 / 2 : ℝ) : ℂ) * (h : ℂ))
    set bp : ℂ := Complex.exp (rp * (h : ℂ))
    set bm : ℂ := Complex.exp (rm * (h : ℂ))
    have hM_explicit : M =
        !![z, z, -bp, -bm;
           rp * z, rm * z, -rp * bp, -rm * bm;
           ap, am, -ap, -am;
           (rp + 1) * ap, (rm + 1) * am, -(rp + 1) * ap, -(rm + 1) * am] := by
      dsimp only [M]; rw [floquetMatrixModel1_def]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [z, ap, am, bp, bm, hrp, hrm] <;> ring
    have hdet_factor : M.det = (rp - rm) ^ 2 * (ap * am) * (z - bp) * (z - bm) := by
      rw [hM_explicit, Matrix.det_fin_four]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdet_factor] at hdet
    have hrp_sub_rm : (rp - rm) ^ 2 ≠ 0 := by
      have hdiff : rp - rm = s := by dsimp only [rp, rm]; ring
      rw [hdiff, hs_sq]; norm_num
    have hexp_ne : ap * am ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hprod_zero : (z - bp) * (z - bm) = 0 := by
      rcases mul_eq_zero.mp hdet with h12 | h4
      · rcases mul_eq_zero.mp h12 with h1 | h3
        · exact False.elim ((mul_ne_zero hrp_sub_rm hexp_ne) h1)
        · rw [h3, zero_mul]
      · rw [h4, mul_zero]
    have hs_re : s.re = 0 := by
      have hre_sq : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by simp [sq, Complex.mul_re]
      have him_sq : (s ^ 2).im = 2 * s.re * s.im := by simp [sq, Complex.mul_im]; ring
      rw [hs_sq] at hre_sq him_sq
      have h3re : ((-3 : ℂ)).re = -3 := by norm_num
      have h3im : ((-3 : ℂ)).im = 0 := by norm_num
      rw [h3re] at hre_sq; rw [h3im] at him_sq
      rcases mul_eq_zero.mp him_sq.symm with h2re | him0
      · linarith
      · rw [him0] at hre_sq; nlinarith
    have hnot_re : ∀ r : ℂ, r.re = -1 / 2 → z - Complex.exp (r * (h : ℂ)) ≠ 0 := by
      intro r hr heq
      have hzk : z = -Complex.I := hexp_k
      rw [hzk, sub_eq_zero] at heq
      have hnorm := congrArg norm heq.symm
      rw [Complex.norm_exp, norm_neg, Complex.norm_I] at hnorm
      have hre_mul : (r * (h : ℂ)).re = -(Real.pi / 4) := by
        simp [Complex.mul_re, hr, h]; ring
      rw [hre_mul] at hnorm
      have hlt : Real.exp (-(Real.pi / 4)) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
      linarith
    have hrp_re : rp.re = -1 / 2 := by dsimp only [rp]; simp [hs_re]
    have hrm_re : rm.re = -1 / 2 := by dsimp only [rm]; simp [hs_re]
    rcases mul_eq_zero.mp hprod_zero with h1 | h2
    · exact hnot_re rp hrp_re h1
    · exact hnot_re rm hrm_re h2
  refine ⟨hm1_0, hm1_ne, ?_, ?_⟩
  · rwa [← det_floquetMatrixModel1_eq_model2]
  · rwa [← det_floquetMatrixModel1_eq_model2]

/-- Erratum 1b witness (Section 5.3, L827): at $h = 0$, the exact dimensionalized dispersion root
of `\eqref{eq:DD_order2}` yields $\Im(\Omega) = \frac{\bar\sigma_0}{\bar\gamma}\kappa^2$, whereas
L827 prints $\Im(\Omega) = \bar\sigma_0\kappa^2$, omitting the factor $1/\bar\gamma$
whenever $\bar\gamma \neq 1$ and $\bar\sigma_0 \kappa^2 \neq 0$ (e.g. `\eqref{eq:bilayer_param_num}`
with $\bar\gamma = 2 \times 10^6$). -/
theorem erratum_leading_dispersion_missing_gamma :
    (effectiveDispersionOmega 1000 (2 * 10 ^ 6) 0 (5 / 100) 1 1 1).im = 1000 / (2 * 10 ^ 6) ∧
      (effectiveDispersionOmega 1000 (2 * 10 ^ 6) 0 (5 / 100) 1 1 1).im ≠ 1000 * 1 ^ 2 := by
  have h := (effectiveDispersionOmega_zero_h 1000 (by norm_num : (2 * 10 ^ 6 : ℝ) ≠ 0)
    (5 / 100) 1 1 1).2
  rw [h]
  refine ⟨by norm_num, by norm_num⟩

private noncomputable def explicitCellS_witness (y : ℝ) : ℝ :=
  let t := Int.fract y
  if t < 1 / 2 then (-39 / 32) * t ^ 2 + (39 / 64) * t - 3 / 256
  else (21 / 32) * t ^ 2 - (63 / 64) * t + 81 / 256

private noncomputable def explicitCellSDeriv_witness (y : ℝ) : ℝ :=
  let t := Int.fract y
  if t < 1 / 2 then (-39 / 16) * t + 39 / 64
  else (21 / 16) * t - 63 / 64

private lemma continuous_comp_fract_unit {g : ℝ → ℝ} (hg : Continuous g) (h01 : g 0 = g 1) :
    Continuous (fun y : ℝ ↦ g (Int.fract y)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases hf0 : Int.fract y₀ = 0
  · set n : ℤ := ⌊y₀⌋
    have hy₀ : y₀ = (n : ℝ) := by
      have h := Int.floor_add_fract y₀; rw [hf0, add_zero] at h; exact h.symm
    rw [hy₀, continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · have heq : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝[≤] (n : ℝ)] fun y ↦ g (y - n + 1) := by
        filter_upwards [Ioc_mem_nhdsLE (by linarith : (n : ℝ) - 1 < n)] with y hy
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · simp [Int.fract_intCast, h01]
        · have hfr : Int.fract y = y - n + 1 := by
            conv_lhs => rw [show y = (y - n + 1) + (n - 1 : ℤ) by push_cast; ring]
            rw [Int.fract_add_intCast]
            exact Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith⟩
          rw [hfr]
      exact ((hg.comp ((continuous_id.sub continuous_const).add
        continuous_const)).continuousAt.continuousWithinAt).congr_of_eventuallyEq heq
        (by simp [Int.fract_intCast, h01])
    · have heq : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝[≥] (n : ℝ)] fun y ↦ g (y - n) := by
        filter_upwards [Ico_mem_nhdsGE (by linarith : (n : ℝ) < n + 1)] with y hy
        have hfr : Int.fract y = y - n := by
          conv_lhs => rw [show y = (y - n) + n by ring]
          rw [Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [hfr]
      exact ((hg.comp (continuous_id.sub
        continuous_const)).continuousAt.continuousWithinAt).congr_of_eventuallyEq heq
        (by simp [Int.fract_intCast])
  · set n : ℤ := ⌊y₀⌋
    have hy₀ : y₀ = (n : ℝ) + Int.fract y₀ := (Int.floor_add_fract y₀).symm
    have hpos : 0 < Int.fract y₀ := lt_of_le_of_ne (Int.fract_nonneg y₀) (Ne.symm hf0)
    have hlt1 : Int.fract y₀ < 1 := Int.fract_lt_one y₀
    have heq : (fun y : ℝ ↦ g (Int.fract y)) =ᶠ[𝓝 y₀] fun y ↦ g (y - n) := by
      filter_upwards [Ioo_mem_nhds (by linarith : (n : ℝ) < y₀) (by linarith : y₀ < n + 1)]
        with y hy
      have hfr : Int.fract y = y - n := by
        conv_lhs => rw [show y = (y - n) + n by ring]
        rw [Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hfr]
    exact ((hg.comp (continuous_id.sub continuous_const)).continuousAt).congr heq.symm

private lemma explicitCellS_witness_continuous : Continuous explicitCellS_witness := by
  set g : ℝ → ℝ := fun t ↦
    if t ≤ 1 / 2 then (-39 / 32) * t ^ 2 + (39 / 64) * t - 3 / 256
    else (21 / 32) * t ^ 2 - (63 / 64) * t + 81 / 256
  have hg_cont : Continuous g :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (fun t ht ↦ by rw [ht]; norm_num)
  have hfg : explicitCellS_witness = fun y ↦ g (Int.fract y) := by
    ext y; dsimp only [explicitCellS_witness, g]
    by_cases hlt : Int.fract y < 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ← heq]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
  rw [hfg]
  exact continuous_comp_fract_unit hg_cont (by dsimp only [g]; norm_num)

private lemma explicitCellS_witness_isCellS :
    let σ := bilayerStep 1 4 (1 / 2)
    let γ := bilayerStep 1 4 (1 / 2)
    IsCellS {1 / 2} σ γ (bilayerCellP 1 4 (1 / 2))
      explicitCellS_witness explicitCellSDeriv_witness := by
  intro σ γ
  have hper : Function.Periodic explicitCellS_witness 1 := fun y ↦ by
    simp only [explicitCellS_witness, Int.fract_add_one]
  have hd_reg : IsPiecewiseReg {1 / 2} explicitCellSDeriv_witness := by
    have hbnd : ∀ y : ℝ, |explicitCellSDeriv_witness y| ≤ 2 := fun y ↦ by
      have hf0 := Int.fract_nonneg y
      have hf1 := (Int.fract_lt_one y).le
      dsimp only [explicitCellSDeriv_witness]
      split_ifs with hlt <;> (rw [abs_le]; constructor <;> linarith)
    have hcont : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({1 / 2} : Finset ℝ) →
        ContinuousAt explicitCellSDeriv_witness y := by
      intro y hy hyB
      rcases lt_or_gt_of_ne (by simpa using hyB : y ≠ 1 / 2) with hlt | hgt
      · have heq : explicitCellSDeriv_witness =ᶠ[𝓝 y] fun z ↦ (-39 / 16) * z + 39 / 64 := by
          filter_upwards [Ioo_mem_nhds hy.1 hlt] with z hz
          dsimp only [explicitCellSDeriv_witness]
          have hz1 : z < 1 := by linarith [hz.2, hlt]
          have hz_half : z < 1 / 2 := by linarith [hz.2, hlt]
          rw [Int.fract_eq_self.mpr ⟨hz.1.le, hz1⟩,
            ite_eq_left_iff.mpr fun h ↦ absurd hz_half h]
        exact ((by fun_prop : Continuous fun z : ℝ ↦ (-39 / 16) * z + 39 / 64).continuousAt).congr
          heq.symm
      · have heq : explicitCellSDeriv_witness =ᶠ[𝓝 y] fun z ↦ (21 / 16) * z - 63 / 64 := by
          filter_upwards [Ioo_mem_nhds hgt hy.2] with z hz
          dsimp only [explicitCellSDeriv_witness]
          have hz0 : 0 ≤ z := by linarith [hz.1, hgt]
          have hz_half : ¬ z < 1 / 2 := not_lt.mpr (by linarith [hz.1, hgt])
          rw [Int.fract_eq_self.mpr ⟨hz0, hz.2⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h hz_half]
        exact ((by fun_prop : Continuous fun z : ℝ ↦ (21 / 16) * z - 63 / 64).continuousAt).congr
          heq.symm
    have hint : IntervalIntegrable explicitCellSDeriv_witness volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      set g : ℝ → ℝ := fun z ↦
        if z < 1 / 2 then (-39 / 16) * z + 39 / 64 else (21 / 16) * z - 63 / 64
      have hg_meas : Measurable g :=
        Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
      have hae_eq : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] explicitCellSDeriv_witness := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae ((Set.countable_singleton (1 : ℝ)).ae_notMem volume)] with z hz hz1
        simp only [g, explicitCellSDeriv_witness,
          Int.fract_eq_self.mpr ⟨hz.1.le, lt_of_le_of_ne hz.2 hz1⟩]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 1) volume).mono'
        (hg_meas.aestronglyMeasurable.congr hae_eq)
        (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbnd z)
    exact isPiecewiseReg_iff.mpr ⟨fun y ↦ by simp [explicitCellSDeriv_witness, Int.fract_add_one],
      hint, hcont, ⟨2, hbnd⟩⟩
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({1 / 2} : Finset ℝ) →
      HasDerivAt explicitCellS_witness (explicitCellSDeriv_witness y) y := by
    intro y hy hyB
    rcases lt_or_gt_of_ne (by simpa using hyB : y ≠ 1 / 2) with hlt | hgt
    · have heq : explicitCellS_witness =ᶠ[𝓝 y]
          fun z ↦ (-39 / 32) * z ^ 2 + (39 / 64) * z - 3 / 256 := by
        filter_upwards [Ioo_mem_nhds hy.1 hlt] with z hz
        dsimp only [explicitCellS_witness]
        have hz1 : z < 1 := by linarith [hz.2, hlt]
        have hz_half : z < 1 / 2 := by linarith [hz.2, hlt]
        rw [Int.fract_eq_self.mpr ⟨hz.1.le, hz1⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd hz_half h]
      have hd : HasDerivAt (fun z : ℝ ↦ (-39 / 32) * z ^ 2 + (39 / 64) * z - 3 / 256)
          ((-39 / 16) * y + 39 / 64) y := by
        convert (((hasDerivAt_pow 2 y).const_mul (-39 / 32)).add
          ((hasDerivAt_id' y).const_mul (39 / 64))).sub_const (3 / 256) using 1
        simp only [Nat.cast_ofNat]; ring
      dsimp only [explicitCellSDeriv_witness]
      rw [Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hlt]⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact hd.congr_of_eventuallyEq heq
    · have heq : explicitCellS_witness =ᶠ[𝓝 y]
          fun z ↦ (21 / 32) * z ^ 2 - (63 / 64) * z + 81 / 256 := by
        filter_upwards [Ioo_mem_nhds hgt hy.2] with z hz
        dsimp only [explicitCellS_witness]
        have hz0 : 0 ≤ z := by linarith [hz.1, hgt]
        have hz_half : ¬ z < 1 / 2 := not_lt.mpr (by linarith [hz.1, hgt])
        rw [Int.fract_eq_self.mpr ⟨hz0, hz.2⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h hz_half]
      have hd : HasDerivAt (fun z : ℝ ↦ (21 / 32) * z ^ 2 - (63 / 64) * z + 81 / 256)
          ((21 / 16) * y - 63 / 64) y := by
        convert (((hasDerivAt_pow 2 y).const_mul (21 / 32)).sub
          ((hasDerivAt_id' y).const_mul (63 / 64))).add_const (81 / 256) using 1
        simp only [Nat.cast_ofNat]; ring
      dsimp only [explicitCellSDeriv_witness]
      rw [Int.fract_eq_self.mpr ⟨by linarith [hgt], hy.2⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
      exact hd.congr_of_eventuallyEq heq
  have hc1 : IsPiecewiseC1Periodic {1 / 2} explicitCellS_witness explicitCellSDeriv_witness :=
    isPiecewiseC1Periodic_iff.mpr ⟨hper, explicitCellS_witness_continuous, hd_reg, hderiv⟩
  have hmean : unitMean explicitCellS_witness = 0 := by
    rw [unitMean_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hc1.toIsPiecewiseReg.intervalIntegrable_any 0 (1 / 2))
      (hc1.toIsPiecewiseReg.intervalIntegrable_any (1 / 2) 1)]
    have hI1 : ∫ y in (0 : ℝ)..(1 / 2), explicitCellS_witness y =
        ∫ y in (0 : ℝ)..(1 / 2), ((-39 / 32) * y ^ 2 + (39 / 64) * y - 3 / 256) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [explicitCellS_witness]
      rw [Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hy.2]⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]
    have hI2 : ∫ y in (1 / 2 : ℝ)..1, explicitCellS_witness y =
        ∫ y in (1 / 2 : ℝ)..1, ((21 / 32) * y ^ 2 - (63 / 64) * y + 81 / 256) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      dsimp only [explicitCellS_witness]
      rw [Int.fract_eq_self.mpr ⟨by linarith [hy.1], hy.2⟩,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.1.le)]
    have hv1 : ∫ y in (0 : ℝ)..(1 / 2),
        ((-39 / 32) * y ^ 2 + (39 / 64) * y - 3 / 256) = 5 / 256 := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun z : ℝ ↦ (-13 / 32) * z ^ 3 + (39 / 128) * z ^ 2 - (3 / 256) * z)
            ((-39 / 32) * y ^ 2 + (39 / 64) * y - 3 / 256) y := fun y _ ↦ by
        convert (((hasDerivAt_pow 3 y).const_mul (-13 / 32)).add
          ((hasDerivAt_pow 2 y).const_mul (39 / 128))).sub
          ((hasDerivAt_id' y).const_mul (3 / 256)) using 1
        simp only [Nat.cast_ofNat]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y : ℝ ↦
          (-39 / 32) * y ^ 2 + (39 / 64) * y - 3 / 256).intervalIntegrable 0 (1 / 2))]
      norm_num
    have hv2 : ∫ y in (1 / 2 : ℝ)..1,
        ((21 / 32) * y ^ 2 - (63 / 64) * y + 81 / 256) = -5 / 256 := by
      have hd : ∀ y ∈ uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun z : ℝ ↦ (7 / 32) * z ^ 3 - (63 / 128) * z ^ 2 + (81 / 256) * z)
            ((21 / 32) * y ^ 2 - (63 / 64) * y + 81 / 256) y := fun y _ ↦ by
        convert (((hasDerivAt_pow 3 y).const_mul (7 / 32)).sub
          ((hasDerivAt_pow 2 y).const_mul (63 / 128))).add
          ((hasDerivAt_id' y).const_mul (81 / 256)) using 1
        simp only [Nat.cast_ofNat]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y : ℝ ↦
          (21 / 32) * y ^ 2 - (63 / 64) * y + 81 / 256).intervalIntegrable (1 / 2) 1)]
      norm_num
    rw [hI1, hI2, hv1, hv2]; norm_num
  have hs0 : sigma0 σ = 8 / 5 := by
    rw [sigma0_bilayerStep 1 4 (by norm_num) (by norm_num)]; norm_num
  have hg0 : gamma0 γ = 5 / 2 := by
    rw [gamma0_def, unitMean_bilayerStep 1 4 (by norm_num) (by norm_num)]; norm_num
  set fluxS : ℝ → ℝ := fun y ↦
    σ y * explicitCellSDeriv_witness y + gamma0 γ / sigma0 σ * (σ y * bilayerCellP 1 4 (1 / 2) y)
  have hflux_eq : ∀ y : ℝ, fluxS y =
      if Int.fract y < 1 / 2 then (-3 / 2) * Int.fract y + 3 / 8
      else (3 / 2) * Int.fract y - 9 / 8 := fun y ↦ by
    dsimp only [fluxS, σ, explicitCellSDeriv_witness]
    rw [hs0, hg0, bilayerStep_def, bilayerCellP_def]
    split_ifs <;> ring
  have hflux_cont : Continuous fluxS := by
    set g : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then (-3 / 2) * t + 3 / 8 else (3 / 2) * t - 9 / 8
    have hg_cont : Continuous g :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (fun t ht ↦ by rw [ht]; norm_num)
    have hfg : fluxS = fun y ↦ g (Int.fract y) := by
      ext y; rw [hflux_eq y]; dsimp only [g]
      by_cases hlt : Int.fract y < 1 / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with heq | hgt
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ← heq]; norm_num
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    rw [hfg]
    exact continuous_comp_fract_unit hg_cont (by dsimp only [g]; norm_num)
  have hflux_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ ({1 / 2} : Finset ℝ) →
      HasDerivAt fluxS (γ y - gamma0 γ) y := by
    intro y hy hyB
    rcases lt_or_gt_of_ne (by simpa using hyB : y ≠ 1 / 2) with hlt | hgt
    · have heq : fluxS =ᶠ[𝓝 y] fun z ↦ (-3 / 2) * z + 3 / 8 := by
        filter_upwards [Ioo_mem_nhds hy.1 hlt] with z hz
        have hz1 : z < 1 := by linarith [hz.2, hlt]
        have hz_half : z < 1 / 2 := by linarith [hz.2, hlt]
        rw [hflux_eq z, Int.fract_eq_self.mpr ⟨hz.1.le, hz1⟩,
          ite_eq_left_iff.mpr fun h ↦ absurd hz_half h]
      have hd : HasDerivAt (fun z : ℝ ↦ (-3 / 2) * z + 3 / 8) (-3 / 2) y := by
        convert ((hasDerivAt_id' y).const_mul (-3 / 2)).add_const (3 / 8) using 1
        ring
      have hrhs : γ y - gamma0 γ = -3 / 2 := by
        dsimp only [γ]
        rw [bilayerStep_of_mem_Ico_left (by norm_num) ⟨hy.1.le, hlt⟩, hg0]
        norm_num
      rw [hrhs]
      exact hd.congr_of_eventuallyEq heq
    · have heq : fluxS =ᶠ[𝓝 y] fun z ↦ (3 / 2) * z - 9 / 8 := by
        filter_upwards [Ioo_mem_nhds hgt hy.2] with z hz
        have hz0 : 0 ≤ z := by linarith [hz.1, hgt]
        have hz_half : ¬ z < 1 / 2 := not_lt.mpr (by linarith [hz.1, hgt])
        rw [hflux_eq z, Int.fract_eq_self.mpr ⟨hz0, hz.2⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h hz_half]
      have hd : HasDerivAt (fun z : ℝ ↦ (3 / 2) * z - 9 / 8) (3 / 2) y := by
        convert ((hasDerivAt_id' y).const_mul (3 / 2)).sub_const (9 / 8) using 1
        ring
      have hrhs : γ y - gamma0 γ = 3 / 2 := by
        dsimp only [γ]
        rw [bilayerStep_of_mem_Ico_right (by norm_num) ⟨hgt.le, hy.2⟩, hg0]
        norm_num
      rw [hrhs]
      exact hd.congr_of_eventuallyEq heq
  have hflux_c1 : IsPiecewiseC1Periodic {1 / 2} fluxS (fun y ↦ γ y - gamma0 γ) :=
    isPiecewiseC1Periodic_iff.mpr ⟨fun y ↦ by rw [hflux_eq (y + 1), hflux_eq y, Int.fract_add_one],
      hflux_cont, (bilayerStep_isPiecewiseReg 1 4 (1 / 2)).sub
        (isPiecewiseReg_const {1 / 2} (gamma0 γ)), hflux_deriv⟩
  exact isCellS_iff.mpr (isCellSol_iff.mpr ⟨hc1, hmean, hflux_c1⟩)

/-- Erratum 3 witness (`\eqref{cell_pb_N}`, L1130–L1131): for the bilayer
$\sigma = \text{bilayerStep } 1\ 4\ (1/2)$, $\gamma = \text{bilayerStep } 1\ 4\ (1/2)$ with $v = 1$,
every solution `N, N'` of `IsCellN` has continuous true flux
$\sigma(N' + V + \mathcal{C}_2 P) + v\gamma(R + \frac{W_0}{\gamma_0} S)$ (L1130), whereas the
printed continuity-line expression
$\sigma(N' + V + \mathcal{C}_2 P) + v\gamma(R + \frac{W_0}{\sigma_0} S)$ (L1131, with $\sigma_0$
in place of $\gamma_0$) fails to be continuous at the interface $y = 1/2$. -/
theorem erratum_cell_pb_N_continuity_flux :
    let σ := bilayerStep 1 4 (1 / 2)
    let γ := bilayerStep 1 4 (1 / 2)
    ∃ P P' Q Q' R R' S S' V V' N N' : ℝ → ℝ,
      IsCellP {1 / 2} σ P P' ∧
      IsCellQ {1 / 2} σ γ 1 Q Q' ∧
      IsCellR {1 / 2} σ γ P Q Q' R R' 1 ∧
      IsCellS {1 / 2} σ γ P S S' ∧
      IsCellV {1 / 2} σ γ Q V V' 1 ∧
      IsCellN {1 / 2} σ γ P P' Q Q' R S V V' N N' 1 ∧
      Continuous (fun y ↦ σ y * (N' y + V y + coeffC2 σ γ P' Q Q' 1 * P y) +
        1 * γ y * (R y + W0 σ Q' / gamma0 γ * S y)) ∧
      ¬ ContinuousAt (fun y ↦ σ y * (N' y + V y + coeffC2 σ γ P' Q Q' 1 * P y) +
        1 * γ y * (R y + W0 σ Q' / sigma0 σ * S y)) (1 / 2) := by
  intro σ γ
  have hσ : IsPositiveLaminate {1 / 2} σ :=
    bilayerStep_isPositiveLaminate (by norm_num) (by norm_num)
  have hγ : IsPositiveLaminate {1 / 2} γ := hσ
  have hP : IsCellP {1 / 2} σ (bilayerCellP 1 4 (1 / 2)) (bilayerCellPDeriv 1 4 (1 / 2)) :=
    bilayerCellP_isCellP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Q, Q', hQ⟩ := exists_isCellQ hσ (IsPositiveLaminate.reg hγ) 1
  obtain ⟨R, R', hR⟩ := exists_isCellR 1 hσ (IsPositiveLaminate.reg hγ) hP hQ
  have hS : IsCellS {1 / 2} σ γ (bilayerCellP 1 4 (1 / 2))
      explicitCellS_witness explicitCellSDeriv_witness := explicitCellS_witness_isCellS
  obtain ⟨V, V', hV⟩ := exists_isCellV 1 hσ (IsPositiveLaminate.reg hγ) hQ
  obtain ⟨N, N', hN⟩ := exists_isCellN 1 hσ hγ hP hQ hR hS hV
  have hN_sol := isCellSol_iff.mp (isCellN_iff.mp hN)
  have htrue_cont : Continuous (fun y ↦ σ y * (N' y + V y +
      coeffC2 σ γ (bilayerCellPDeriv 1 4 (1 / 2)) Q Q' 1 * bilayerCellP 1 4 (1 / 2) y) +
      1 * γ y * (R y + W0 σ Q' / gamma0 γ * explicitCellS_witness y)) := by
    have heq : (fun y ↦ σ y * (N' y + V y +
        coeffC2 σ γ (bilayerCellPDeriv 1 4 (1 / 2)) Q Q' 1 * bilayerCellP 1 4 (1 / 2) y) +
        1 * γ y * (R y + W0 σ Q' / gamma0 γ * explicitCellS_witness y)) =
      fun y ↦ σ y * N' y + (σ y * (V y + coeffC2 σ γ (bilayerCellPDeriv 1 4 (1 / 2)) Q Q' 1 *
        bilayerCellP 1 4 (1 / 2) y) + 1 * γ y * (R y + W0 σ Q' / gamma0 γ *
          explicitCellS_witness y)) := by ext y; ring
    rw [heq]
    exact hN_sol.2.2.continuous
  refine ⟨bilayerCellP 1 4 (1 / 2), bilayerCellPDeriv 1 4 (1 / 2), Q, Q', R, R',
    explicitCellS_witness, explicitCellSDeriv_witness, V, V', N, N',
    hP, hQ, hR, hS, hV, hN, htrue_cont, ?_⟩
  intro hprinted_cont
  set diff : ℝ → ℝ := fun y ↦
    (W0 σ Q' / sigma0 σ - W0 σ Q' / gamma0 γ) * explicitCellS_witness y * γ y
  have hdiff_cont : ContinuousAt diff (1 / 2) := by
    have heq : diff = fun y ↦
        (σ y * (N' y + V y + coeffC2 σ γ (bilayerCellPDeriv 1 4 (1 / 2)) Q Q' 1 *
          bilayerCellP 1 4 (1 / 2) y) + 1 * γ y * (R y + W0 σ Q' / sigma0 σ *
            explicitCellS_witness y)) -
        (σ y * (N' y + V y + coeffC2 σ γ (bilayerCellPDeriv 1 4 (1 / 2)) Q Q' 1 *
          bilayerCellP 1 4 (1 / 2) y) + 1 * γ y * (R y + W0 σ Q' / gamma0 γ *
            explicitCellS_witness y)) := by ext y; dsimp only [diff]; ring
    rw [heq]
    exact hprinted_cont.sub htrue_cont.continuousAt
  have hs0 : sigma0 σ = 8 / 5 := by
    rw [sigma0_bilayerStep 1 4 (by norm_num) (by norm_num)]; norm_num
  have hg0 : gamma0 γ = 5 / 2 := by
    rw [gamma0_def, unitMean_bilayerStep 1 4 (by norm_num) (by norm_num)]; norm_num
  have hdiv_mean : unitMean (fun y ↦ γ y * (σ y)⁻¹) = 1 := by
    have heq : (fun y ↦ γ y * (σ y)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext y; dsimp only [σ, γ]; rw [bilayerStep_def]; split_ifs <;> norm_num
    rw [heq, unitMean_const]
  have hw0 : W0 σ Q' = -9 / 10 := by
    rw [W0_eq_dimless hσ (IsPositiveLaminate.reg hγ) hP hQ, hdiv_mean, hs0, hg0]; norm_num
  set c_jump : ℝ := (W0 σ Q' / sigma0 σ - W0 σ Q' / gamma0 γ) * explicitCellS_witness (1 / 2)
  have hc_jump : c_jump = 243 / 102400 := by
    have hfr_half : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    have hS_half : explicitCellS_witness (1 / 2) = -3 / 256 := by
      dsimp only [explicitCellS_witness]
      rw [hfr_half, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
      norm_num
    dsimp only [c_jump]
    rw [hw0, hs0, hg0, hS_half]
    norm_num
  have hval_half : diff (1 / 2) = 4 * c_jump := by
    dsimp only [diff, c_jump, γ]
    rw [bilayerStep_of_mem_Ico_right (by norm_num) ⟨le_rfl, by norm_num⟩]
    ring
  have hlim_left : Filter.Tendsto diff (𝓝[<] (1 / 2)) (𝓝 (1 * c_jump)) := by
    have hev : diff =ᶠ[𝓝[<] (1 / 2)]
        fun y ↦ (W0 σ Q' / sigma0 σ - W0 σ Q' / gamma0 γ) * explicitCellS_witness y := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      dsimp only [diff, γ]
      rw [bilayerStep_of_mem_Ico_left (by norm_num) ⟨hy.1.le, hy.2⟩, mul_one]
    rw [one_mul]
    refine Filter.Tendsto.congr' hev.symm ?_
    exact ((explicitCellS_witness_continuous.const_mul
      (W0 σ Q' / sigma0 σ - W0 σ Q' / gamma0 γ)).continuousAt
      (x := 1 / 2)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_val : Filter.Tendsto diff (𝓝[<] (1 / 2)) (𝓝 (diff (1 / 2))) :=
    hdiff_cont.tendsto.mono_left nhdsWithin_le_nhds
  have heq_lim := tendsto_nhds_unique hlim_left hlim_val
  rw [hval_half, hc_jump] at heq_lim
  norm_num at heq_lim

/-- Erratum 4 witness (`\eqref{eq:bilayer_param_num_adv}`, L974–L984 & Fig. 9): while
`\eqref{eq:beta3_bilayer}` (L969) is exact because $\bar{c}$ is explicitly factored out in
`\eqref{eq:final_eff_eq_adv}`, `\eqref{eq:bilayer_param_num_adv}` (L979–L980) prints the
capacities $\bar{\gamma}_A = 2 \times 10^6$, $\bar{\gamma}_B = 1.4 \times 10^6$ (with capacity
units $\mathrm{kg}\,\mathrm{m}^{-1}\,\mathrm{s}^{-2}\,\mathrm{K}^{-1}$) in place of the
densities $\bar{\rho}_A = 2000$, $\bar{\rho}_B = 1400$ (when $\bar{c} = 1000$). At
$(\kappa h = 3, h = 0.05, \varphi = 0.2, \bar\sigma = 190, v_m = 0.005)$, using true
$(\bar\rho_A, \bar\rho_B) = (2000, 1400)$ yields $\Im(\Omega_{\mathrm{adv}}) \approx 0.449$,
matching Figure 9 (`imag_adv.pdf`), whereas substituting $(2\times 10^6, 1.4\times 10^6)$ yields
$\Im(\Omega_{\mathrm{adv}}) \approx 0.597$. -/
theorem erratum_bilayer_param_num_adv_units :
    let h : ℝ := 5 / 100
    let kappa : ℝ := 3 / h
    let rho0True : ℝ := (1 / 5) * 2000 + (4 / 5) * 1400
    let b3True : ℝ := (2000 - 1400 : ℝ) ^ 2 * (-1 + 1 / 5) ^ 2 * (1 / 5) ^ 2 / 12
    let rho0Print : ℝ := (1 / 5) * (2 * 10 ^ 6) + (4 / 5) * (14 * 10 ^ 5)
    let b3Print : ℝ := (2 * 10 ^ 6 - 14 * 10 ^ 5 : ℝ) ^ 2 * (-1 + 1 / 5) ^ 2 * (1 / 5) ^ 2 / 12
    |(advDispersionOmega 1000 (1000 * rho0True) 190 rho0True (5 / 1000) h b3True kappa).im -
        0.4493| < 0.001 ∧
      0.59 < (advDispersionOmega 1000
        (1000 * rho0Print) 190 rho0Print (5 / 1000) h b3Print kappa).im := by
  intro h kappa rho0True b3True rho0Print b3Print
  rw [advDispersionOmega_im, advDispersionOmega_im]
  refine ⟨?_, ?_⟩ <;>
    (dsimp only [h, kappa, rho0True, b3True, rho0Print, b3Print]; norm_num [abs_lt])

/-- Erratum 5 witness (Section 6.3, L1000–L1001):
(1) for the unbalanced Figure 4 bilayer $(\sigma_A, \rho_A) = (10, 2000)$,
$(\sigma_B, \rho_B) = (190, 1400)$ ($\rho_A \sigma_A \neq \rho_B \sigma_B$),
$\mathcal{N}_{\mathrm{adv}}(\varphi) \neq 0$ for **every** $\varphi \in (0, 1)$ (zero interior
roots), and
(2) for a balanced contrasted bilayer $(\sigma_A, \rho_A) = (1, 2)$,
$(\sigma_B, \rho_B) = (2, 1)$ ($\rho_A \sigma_A = 2 = \rho_B \sigma_B$ with $\sigma_A \neq \sigma_B$
and $\rho_A \neq \rho_B$), $\mathcal{N}_{\mathrm{adv}}(\varphi) = 0$ identically for **every**
$\varphi \in (0, 1)$. -/
theorem erratum_bilayer_Nadv_balanced_vs_unbalanced :
    (∀ phi : ℝ, 0 < phi → phi < 1 →
      ∀ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ,
        IsCellP {phi} (bilayerStep 10 190 phi) P P' →
        IsCellS {phi} (bilayerStep 10 190 phi)
          (fun y ↦ 1 * bilayerStep 2000 1400 phi y) P S S' →
        IsCellRAdv {phi} (bilayerStep 10 190 phi) (bilayerStep 2000 1400 phi)
          P RAdv RAdv' 1 1 →
        IsCellLAdv {phi} (bilayerStep 10 190 phi) (bilayerStep 2000 1400 phi)
          P S RAdv RAdv' LAdv LAdv' 1 1 →
        nonRecipCoeffAdv (bilayerStep 10 190 phi) (bilayerStep 2000 1400 phi)
          RAdv S LAdv' 1 ≠ 0) ∧
    (∀ phi : ℝ, 0 < phi → phi < 1 →
      ∀ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ,
        IsCellP {phi} (bilayerStep 1 2 phi) P P' →
        IsCellS {phi} (bilayerStep 1 2 phi)
          (fun y ↦ 1 * bilayerStep 2 1 phi y) P S S' →
        IsCellRAdv {phi} (bilayerStep 1 2 phi) (bilayerStep 2 1 phi)
          P RAdv RAdv' 1 1 →
        IsCellLAdv {phi} (bilayerStep 1 2 phi) (bilayerStep 2 1 phi)
          P S RAdv RAdv' LAdv LAdv' 1 1 →
        nonRecipCoeffAdv (bilayerStep 1 2 phi) (bilayerStep 2 1 phi)
          RAdv S LAdv' 1 = 0) := by
  refine ⟨fun phi hphi0 hphi1 P P' S S' RAdv RAdv' LAdv LAdv' hP hS hR hL ↦
    nonRecipCoeffAdv_bilayer_ne_zero (by norm_num) hphi0 hphi1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (2000 : ℝ) * 10 ≠ 1400 * 190) hP hS hR hL,
    fun phi hphi0 hphi1 P P' S S' RAdv RAdv' LAdv LAdv' hP hS hR hL ↦
      (nonRecipCoeffAdv_bilayer_eq_zero_iff (by norm_num) hphi0 hphi1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP hS hR hL).mpr (by norm_num)⟩

end Papers.arxiv_2407_08456
