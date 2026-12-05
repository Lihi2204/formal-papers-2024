module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, Hillary Fairbanks,
   "Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models",
   arXiv:2405.11179 (v1), https://arxiv.org/abs/2405.11179. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11179.DarcyFlow
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Filtered Metropolis–Hastings and Preconditioned Crank–Nicolson MCMC

This module formalizes the single-level preconditioned Crank–Nicolson (pCN) proposal, the
two-stage surrogate-filtered Metropolis–Hastings algorithm, its detailed-balance and stationarity
proofs, normalization-constant invariance for Gaussian observation likelihoods, surrogate accuracy
limits, and Stage-2 versus Stage-1 acceptance-rate conditions in Sohail Reddy and Hillary
Fairbanks, *Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models*
(`arXiv:2405.11179v1`), under standard Lean axioms.

## Main declarations

- **Preconditioned Crank–Nicolson (pCN) proposal and prior–proposal symmetry**:
  `Papers.arxiv_2405_11179.pcnProposalKernel_multivariateGaussian_apply`,
  `Papers.arxiv_2405_11179.isReversible_pcnProposalKernel_multivariateGaussian`,
  `Papers.arxiv_2405_11179.pcnPriorPDF`,
  `Papers.arxiv_2405_11179.pcnProposalPDF`,
  `Papers.arxiv_2405_11179.pcn_prior_mul_proposalPDF_comm`,
  `Papers.arxiv_2405_11179.mhAcceptProb_prior_mul_eq_targetRatio`.
- **Two-stage filtered Metropolis–Hastings and detailed balance**:
  `Papers.arxiv_2405_11179.delayedAcceptanceProb_mul_prior_eq`,
  `Papers.arxiv_2405_11179.filteredStageTwoTransition`,
  `Papers.arxiv_2405_11179.filteredStageTwoTransition_eq_mul_min`,
  `Papers.arxiv_2405_11179.filteredStageTwoTransition_detailedBalance`,
  `Papers.arxiv_2405_11179.stageOneMHKernel`,
  `Papers.arxiv_2405_11179.filterProcedure`,
  `Papers.arxiv_2405_11179.filteredMHStep`,
  `Papers.arxiv_2405_11179.filteredMHKernel`,
  `Papers.arxiv_2405_11179.map_filteredMHStep_eq_filteredMHKernel`,
  `Papers.arxiv_2405_11179.isReversible_filteredMHKernel`,
  `Papers.arxiv_2405_11179.invariant_filteredMHKernel`,
  `Papers.arxiv_2405_11179.isReversible_filteredMHKernel_normalizedDensityMeasure`,
  `Papers.arxiv_2405_11179.invariant_filteredMHKernel_normalizedDensityMeasure`,
  `Papers.arxiv_2405_11179.isReversible_filteredPCN_gaussianObs`,
  `Papers.arxiv_2405_11179.filteredMHKernel_multivariateGaussianPDF_eq`,
  `Papers.arxiv_2405_11179.normalizedDensityMeasure_multivariateGaussianPDF_eq`.
- **Surrogate accuracy limit, filter idempotence, and acceptance-rate dominance**:
  `Papers.arxiv_2405_11179.tendsto_filterAcceptProb_one_of_tendsto_forwardMap`,
  `Papers.arxiv_2405_11179.filterProcedure_self`,
  `Papers.arxiv_2405_11179.filteredMHKernel_self_eq_stageOneMHKernel`,
  `Papers.arxiv_2405_11179.filteredMHKernel_eq_stageOneMHKernel_of_forwardMap_eq`,
  `Papers.arxiv_2405_11179.stageOneAccept_le_stageTwoAccept_iff`,
  `Papers.arxiv_2405_11179.stageOneAccept_le_stageTwoAccept_gaussianObs_iff`.

## Source correspondence

- `main.tex` (`arXiv:2405.11179v1`), `\label{subsec:MCMC:ML}`
  (Section 2.2, lines 647–712) and `\label{subsec:Results:Problem}` (Section 4.1, lines 799–800):
  - pCN proposal and Remark 1 (lines 647–654):
    `pcnProposalKernel_multivariateGaussian_apply`,
    `isReversible_pcnProposalKernel_multivariateGaussian`, `pcnPriorPDF`, `pcnProposalPDF`,
    `pcn_prior_mul_proposalPDF_comm`, `mhAcceptProb_prior_mul_eq_targetRatio`.
  - Algorithm 1 (`\label{Alg:FilterMCMC}`, lines 656–677):
    `stageOneMHKernel`, `filterProcedure`, `filteredMHStep`,
    `filteredMHStep_eq_comp_acceptRejectStep`, `filteredMHKernel`,
    `map_filteredMHStep_eq_filteredMHKernel`.
  - Proposition 1 (`\label{lemma:Filter}`, lines 684–704):
    `delayedAcceptanceProb_mul_prior_eq`, `filteredStageTwoTransition`,
    `filteredStageTwoTransition_eq_mul_min`, `filteredStageTwoTransition_detailedBalance`,
    `isReversible_filteredMHKernel`, `invariant_filteredMHKernel`,
    `isReversible_filteredMHKernel_normalizedDensityMeasure`,
    `invariant_filteredMHKernel_normalizedDensityMeasure`, `isReversible_filteredPCN_gaussianObs`,
    `filteredMHKernel_multivariateGaussianPDF_eq`,
    `normalizedDensityMeasure_multivariateGaussianPDF_eq`.
  - Remark 2 and Stage-2 vs Stage-1 acceptance dominance (lines 707–712):
    `tendsto_filterAcceptProb_one_of_tendsto_forwardMap`, `filterProcedure_self`,
    `filteredMHKernel_self_eq_stageOneMHKernel`,
    `filteredMHKernel_eq_stageOneMHKernel_of_forwardMap_eq`,
    `stageOneAccept_le_stageTwoAccept_iff`, `stageOneAccept_le_stageTwoAccept_gaussianObs_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11179

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory

/-! ### 1. Preconditioned Crank–Nicolson (pCN) Proposal and Prior–Proposal Symmetry -/

section PCNProposalAndSymmetry

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Conditional Gaussian transition law of the centered pCN proposal kernel driven by the
multivariate Gaussian prior $\mathcal{N}(0, W)$:
$q(\cdot \mid \zeta^C) = \mathcal{N}(\sqrt{1 - \beta^2}\,\zeta^C, \beta^2 W)$. -/
theorem pcnProposalKernel_multivariateGaussian_apply {W : Matrix κ κ ℝ} (hW : W.PosSemidef)
    (β : ℝ) (ζ_C : EuclideanSpace ℝ κ) :
    pcnProposalKernel (multivariateGaussian 0 W) β 0 ζ_C =
      multivariateGaussian (Real.sqrt (1 - β ^ 2) • ζ_C) (β ^ 2 • W) := by
  rw [pcnProposalKernel_apply]
  have hfun : pcnProposalMap β 0 ζ_C = fun z ↦ Real.sqrt (1 - β ^ 2) • ζ_C + β • z := by
    funext z
    exact pcnProposalMap_zero_mean β ζ_C z
  rw [hfun, TauCeti.Probability.map_add_smul_multivariateGaussian 0 hW
    (Real.sqrt (1 - β ^ 2) • ζ_C) β]
  simp

/-- Kernel-level pCN reversibility: for any covariance matrix $W$ and step size $|\beta| \le 1$,
the centered pCN proposal kernel driven by $\nu = \mathcal{N}(0, W)$ is reversible with respect
to $\nu$. -/
theorem isReversible_pcnProposalKernel_multivariateGaussian (W : Matrix κ κ ℝ) {β : ℝ}
    (hβ : |β| ≤ 1) :
    (pcnProposalKernel (multivariateGaussian 0 W) β 0).IsReversible
      (multivariateGaussian 0 W) :=
  isReversible_pcnProposalKernel_zero integral_id_multivariateGaussian hβ

/-- Prior Lebesgue probability density $\nu(\zeta)$ of $\mathcal{N}(0, W)$. -/
def pcnPriorPDF (W : Matrix κ κ ℝ) (ζ : EuclideanSpace ℝ κ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 W ζ

/-- Definitional expansion of `pcnPriorPDF`. -/
theorem pcnPriorPDF_def (W : Matrix κ κ ℝ) :
    pcnPriorPDF W = TauCeti.Probability.multivariateGaussianPDFReal 0 W := by rfl

/-- Pointwise evaluation of `pcnPriorPDF`. -/
@[simp, grind =]
theorem pcnPriorPDF_apply (W : Matrix κ κ ℝ) (ζ : EuclideanSpace ℝ κ) :
    pcnPriorPDF W ζ = TauCeti.Probability.multivariateGaussianPDFReal 0 W ζ := by rfl

/-- Conditional pCN proposal Lebesgue probability density
$q(\zeta^P \mid \zeta^C) = \mathcal{N}(\sqrt{1 - \beta^2}\,\zeta^C, \beta^2 W)(\zeta^P)$. -/
def pcnProposalPDF (W : Matrix κ κ ℝ) (β : ℝ) (ζ_C ζ_P : EuclideanSpace ℝ κ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (Real.sqrt (1 - β ^ 2) • ζ_C) (β ^ 2 • W) ζ_P

/-- Definitional expansion of `pcnProposalPDF`. -/
theorem pcnProposalPDF_def (W : Matrix κ κ ℝ) (β : ℝ) :
    pcnProposalPDF W β =
      fun ζ_C ζ_P ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (Real.sqrt (1 - β ^ 2) • ζ_C) (β ^ 2 • W) ζ_P := by rfl

/-- Pointwise evaluation of `pcnProposalPDF`. -/
@[simp, grind =]
theorem pcnProposalPDF_apply (W : Matrix κ κ ℝ) (β : ℝ) (ζ_C ζ_P : EuclideanSpace ℝ κ) :
    pcnProposalPDF W β ζ_C ζ_P =
      TauCeti.Probability.multivariateGaussianPDFReal
        (Real.sqrt (1 - β ^ 2) • ζ_C) (β ^ 2 • W) ζ_P := by rfl

private lemma inner_toEuclideanLin_symm {A : Matrix κ κ ℝ} (hA : A.IsHermitian)
    (x y : EuclideanSpace ℝ κ) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt]

/-- Pointwise Lebesgue density detailed balance for pCN: for positive definite covariance $W$ and
step size $0 < |\beta| \le 1$, the prior and pCN proposal densities satisfy
$\nu(\zeta^C)\,q(\zeta^P \mid \zeta^C) = \nu(\zeta^P)\,q(\zeta^C \mid \zeta^P)$ everywhere. -/
theorem pcn_prior_mul_proposalPDF_comm {W : Matrix κ κ ℝ} (hW : W.PosDef)
    {β : ℝ} (hβ_ne : β ≠ 0) (hβ : |β| ≤ 1) (ζ_C ζ_P : EuclideanSpace ℝ κ) :
    pcnPriorPDF W ζ_C * pcnProposalPDF W β ζ_C ζ_P =
      pcnPriorPDF W ζ_P * pcnProposalPDF W β ζ_P ζ_C := by
  have hβ2_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ_ne
  have hβ2_le : β ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg β) hβ 2
    rwa [sq_abs, one_pow] at h1
  set c : ℝ := Real.sqrt (1 - β ^ 2)
  have hc_sq : c ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hβ2_le)
  have hWinv_unit : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  have hsmul_inv : (β ^ 2 • W)⁻¹ = (β ^ 2)⁻¹ • W⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hβ2_pos.ne', one_smul,
      Matrix.mul_nonsing_inv W hWinv_unit]
  have hWinv_herm : W⁻¹.IsHermitian := hW.inv.isHermitian
  have hquad : ∀ x y : EuclideanSpace ℝ κ,
      -⟪x - 0, W⁻¹.toEuclideanLin (x - 0)⟫_ℝ / 2 +
          -⟪y - c • x, (β ^ 2 • W)⁻¹.toEuclideanLin (y - c • x)⟫_ℝ / 2 =
        -(1 / (2 * β ^ 2)) *
          (⟪x, W⁻¹.toEuclideanLin x⟫_ℝ + ⟪y, W⁻¹.toEuclideanLin y⟫_ℝ -
            2 * c * ⟪x, W⁻¹.toEuclideanLin y⟫_ℝ) := fun x y ↦ by
    rw [sub_zero, hsmul_inv, map_smul, LinearMap.smul_apply, inner_smul_right, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have hsymm : ⟪y, W⁻¹.toEuclideanLin x⟫_ℝ = ⟪x, W⁻¹.toEuclideanLin y⟫_ℝ :=
      inner_toEuclideanLin_symm hWinv_herm y x
    rw [hsymm]
    simp only [conj_trivial]
    field_simp [hβ2_pos.ne']
    have hcb : β ^ 2 + c ^ 2 = 1 := by linarith [hc_sq]
    linear_combination -⟪x, W⁻¹.toEuclideanLin x⟫_ℝ * hcb
  rw [pcnPriorPDF_apply, pcnProposalPDF_apply, pcnPriorPDF_apply, pcnProposalPDF_apply]
  have hp : ∀ x : EuclideanSpace ℝ κ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 W x =
        (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - 0, W⁻¹.toEuclideanLin (x - 0)⟫_ℝ / 2) := fun x ↦
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 W) x
  have hq : ∀ x y : EuclideanSpace ℝ κ,
      TauCeti.Probability.multivariateGaussianPDFReal (c • x) (β ^ 2 • W) y =
        (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * (β ^ 2 • W).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪y - c • x, (β ^ 2 • W)⁻¹.toEuclideanLin (y - c • x)⟫_ℝ / 2) := fun x y ↦
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (c • x) (β ^ 2 • W)) y
  change TauCeti.Probability.multivariateGaussianPDFReal 0 W ζ_C *
      TauCeti.Probability.multivariateGaussianPDFReal (c • ζ_C) (β ^ 2 • W) ζ_P =
    TauCeti.Probability.multivariateGaussianPDFReal 0 W ζ_P *
      TauCeti.Probability.multivariateGaussianPDFReal (c • ζ_P) (β ^ 2 • W) ζ_C
  rw [hp ζ_C, hq ζ_C ζ_P, hp ζ_P, hq ζ_P ζ_C]
  set pref : ℝ :=
    ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * (β ^ 2 • W).det ^ (-(1 : ℝ) / 2))
  calc
    (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ζ_C - 0, W⁻¹.toEuclideanLin (ζ_C - 0)⟫_ℝ / 2) *
      ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * (β ^ 2 • W).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪ζ_P - c • ζ_C, (β ^ 2 • W)⁻¹.toEuclideanLin (ζ_P - c • ζ_C)⟫_ℝ / 2))
      = pref * Real.exp
          (-⟪ζ_C - 0, W⁻¹.toEuclideanLin (ζ_C - 0)⟫_ℝ / 2 +
            -⟪ζ_P - c • ζ_C, (β ^ 2 • W)⁻¹.toEuclideanLin (ζ_P - c • ζ_C)⟫_ℝ / 2) := by
          rw [Real.exp_add]; dsimp [pref]; ring
    _ = pref * Real.exp
          (-⟪ζ_P - 0, W⁻¹.toEuclideanLin (ζ_P - 0)⟫_ℝ / 2 +
            -⟪ζ_C - c • ζ_P, (β ^ 2 • W)⁻¹.toEuclideanLin (ζ_C - c • ζ_P)⟫_ℝ / 2) := by
          rw [hquad ζ_C ζ_P, hquad ζ_P ζ_C, inner_toEuclideanLin_symm hWinv_herm ζ_P ζ_C]
          congr 2; ring
    _ = (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * W.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪ζ_P - 0, W⁻¹.toEuclideanLin (ζ_P - 0)⟫_ℝ / 2) *
        ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * (β ^ 2 • W).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪ζ_C - c • ζ_P, (β ^ 2 • W)⁻¹.toEuclideanLin (ζ_C - c • ζ_P)⟫_ℝ / 2)) := by
          rw [Real.exp_add]; dsimp [pref]; ring

/-- Prior–proposal cancellation in the Metropolis–Hastings acceptance ratio: when the target
density factorizes as $\pi(\zeta) = L(\zeta)\,\nu(\zeta)$ and the prior–proposal product satisfies
detailed balance $\nu(\zeta^C)\,q(\zeta^C, \zeta^P) = \nu(\zeta^P)\,q(\zeta^P, \zeta^C) \in
(0, \infty)$, the Metropolis–Hastings ratio simplifies to `targetRatioAcceptProb L ζ_C ζ_P`. -/
theorem mhAcceptProb_prior_mul_eq_targetRatio {Θ : Type*} {L ν : Θ → ℝ≥0∞} {q : Θ → Θ → ℝ≥0∞}
    {ζ_C ζ_P : Θ}
    (hbal : ν ζ_C * q ζ_C ζ_P = ν ζ_P * q ζ_P ζ_C)
    (hpos : 0 < ν ζ_C * q ζ_C ζ_P) (htop : ν ζ_C * q ζ_C ζ_P ≠ ⊤) :
    mhAcceptProb (fun ζ ↦ L ζ * ν ζ) q ζ_C ζ_P = targetRatioAcceptProb L ζ_C ζ_P := by
  have hmul : ∀ a b : Θ, L a * ν a * q a b = L a * (ν a * q a b) :=
    fun a b ↦ mul_assoc (L a) (ν a) (q a b)
  by_cases hL : L ζ_C = 0
  · rw [mhAcceptProb_of_mul_eq_zero (by rw [hmul, hL, zero_mul]),
      targetRatioAcceptProb_of_eq_zero hL]
  · have hfwd : L ζ_C * ν ζ_C * q ζ_C ζ_P ≠ 0 := by
      rw [hmul]; exact mul_ne_zero hL hpos.ne'
    rw [mhAcceptProb_of_mul_ne_zero hfwd, targetRatioAcceptProb_of_ne_zero hL, hmul, hmul,
      ← hbal, ENNReal.mul_div_mul_right (L ζ_P) (L ζ_C) hpos.ne' htop]

end PCNProposalAndSymmetry

/-! ### 2. Two-Stage Filtered Metropolis–Hastings and Detailed Balance -/

section FilteredMHAndDetailedBalance

variable {Θ : Type*}

/-- Prior-density cancellation in the Stage-2 delayed-acceptance probability: if
$\widehat{\pi} = \widehat{L}\,\nu$ and $\pi = L\,\nu$ with
$0 < \nu(\zeta^C), \nu(\zeta^P) < \infty$, then the prior factors cancel identically. -/
theorem delayedAcceptanceProb_mul_prior_eq {L_hat L ν_dens : Θ → ℝ≥0∞} {ζ_C ζ_P : Θ}
    (hνC_pos : 0 < ν_dens ζ_C) (hνC_top : ν_dens ζ_C ≠ ⊤)
    (hνP_pos : 0 < ν_dens ζ_P) (hνP_top : ν_dens ζ_P ≠ ⊤) :
    delayedAcceptanceProb (fun ζ ↦ L_hat ζ * ν_dens ζ) (fun ζ ↦ L ζ * ν_dens ζ) ζ_C ζ_P =
      delayedAcceptanceProb L_hat L ζ_C ζ_P := by
  have hν_ne : ν_dens ζ_C * ν_dens ζ_P ≠ 0 := mul_ne_zero hνC_pos.ne' hνP_pos.ne'
  have hν_top : ν_dens ζ_C * ν_dens ζ_P ≠ ⊤ := ENNReal.mul_ne_top hνC_top hνP_top
  have hden : (L ζ_C * ν_dens ζ_C) * (L_hat ζ_P * ν_dens ζ_P) =
      (L ζ_C * L_hat ζ_P) * (ν_dens ζ_C * ν_dens ζ_P) := by ring
  have hnum : (L ζ_P * ν_dens ζ_P) * (L_hat ζ_C * ν_dens ζ_C) =
      (L ζ_P * L_hat ζ_C) * (ν_dens ζ_C * ν_dens ζ_P) := by ring
  by_cases h0 : L ζ_C * L_hat ζ_P = 0
  · rw [delayedAcceptanceProb_of_mul_eq_zero
        (πHat := fun ζ ↦ L_hat ζ * ν_dens ζ) (πTilde := fun ζ ↦ L ζ * ν_dens ζ)
        (by rw [hden, h0, zero_mul]),
      delayedAcceptanceProb_of_mul_eq_zero h0]
  · have hden_ne : (L ζ_C * ν_dens ζ_C) * (L_hat ζ_P * ν_dens ζ_P) ≠ 0 := by
      rw [hden]; exact mul_ne_zero h0 hν_ne
    rw [delayedAcceptanceProb_of_mul_ne_zero
        (πHat := fun ζ ↦ L_hat ζ * ν_dens ζ) (πTilde := fun ζ ↦ L ζ * ν_dens ζ) hden_ne,
      delayedAcceptanceProb_of_mul_ne_zero h0,
      hden, hnum, ENNReal.mul_div_mul_right _ _ hν_ne hν_top]

/-- Pointwise Stage-2 transition kernel density
$G(\zeta^P \mid \zeta^C) = g(\zeta^P \mid \zeta^C)\,\alpha(\zeta^C, \zeta^P)$ of the filtered
Metropolis–Hastings transition. -/
def filteredStageTwoTransition (g_stage1 : Θ → Θ → ℝ≥0∞) (π_hat π_true : Θ → ℝ≥0∞)
    (ζ_C ζ_P : Θ) : ℝ≥0∞ :=
  g_stage1 ζ_C ζ_P * delayedAcceptanceProb π_hat π_true ζ_C ζ_P

/-- Definitional expansion of `filteredStageTwoTransition`. -/
theorem filteredStageTwoTransition_def (g_stage1 : Θ → Θ → ℝ≥0∞) (π_hat π_true : Θ → ℝ≥0∞) :
    filteredStageTwoTransition g_stage1 π_hat π_true =
      fun ζ_C ζ_P ↦ g_stage1 ζ_C ζ_P * delayedAcceptanceProb π_hat π_true ζ_C ζ_P := by rfl

/-- Pointwise evaluation of `filteredStageTwoTransition`. -/
@[simp, grind =]
theorem filteredStageTwoTransition_apply (g_stage1 : Θ → Θ → ℝ≥0∞) (π_hat π_true : Θ → ℝ≥0∞)
    (ζ_C ζ_P : Θ) :
    filteredStageTwoTransition g_stage1 π_hat π_true ζ_C ζ_P =
      g_stage1 ζ_C ζ_P * delayedAcceptanceProb π_hat π_true ζ_C ζ_P := by rfl

/-- Symmetric minimum factorization of the Stage-2 flux:
$\pi(\zeta^C)\,G(\zeta^P \mid \zeta^C) = \widehat{\pi}(\zeta^P)\,g(\zeta^C \mid \zeta^P)\,
\min(\pi(\zeta^C)/\widehat{\pi}(\zeta^C),\, \pi(\zeta^P)/\widehat{\pi}(\zeta^P))$. -/
theorem filteredStageTwoTransition_eq_mul_min {g_stage1 : Θ → Θ → ℝ≥0∞}
    {π_hat π_true : Θ → ℝ≥0∞} {ζ_C ζ_P : Θ}
    (hdb1 : π_hat ζ_C * g_stage1 ζ_C ζ_P = π_hat ζ_P * g_stage1 ζ_P ζ_C)
    (hHatC_pos : 0 < π_hat ζ_C) (hHatC_top : π_hat ζ_C ≠ ⊤)
    (hHatP_pos : 0 < π_hat ζ_P) (hHatP_top : π_hat ζ_P ≠ ⊤)
    (hTrueC_top : π_true ζ_C ≠ ⊤) :
    π_true ζ_C * filteredStageTwoTransition g_stage1 π_hat π_true ζ_C ζ_P =
      π_hat ζ_P * g_stage1 ζ_P ζ_C *
        min (π_true ζ_C / π_hat ζ_C) (π_true ζ_P / π_hat ζ_P) := by
  have hmul_min :
      (π_true ζ_C / π_hat ζ_C) * delayedAcceptanceProb π_hat π_true ζ_C ζ_P =
        min (π_true ζ_C / π_hat ζ_C) (π_true ζ_P / π_hat ζ_P) := by
    have hprod_top : π_true ζ_C * π_hat ζ_P ≠ ⊤ := ENNReal.mul_ne_top hTrueC_top hHatP_top
    have hmono : Monotone (fun x : ℝ≥0∞ ↦ x / (π_hat ζ_C * π_hat ζ_P)) :=
      fun _ _ hxy ↦ ENNReal.div_le_div_right hxy _
    have hlhs : (π_true ζ_C / π_hat ζ_C) * delayedAcceptanceProb π_hat π_true ζ_C ζ_P =
        (π_true ζ_C * π_hat ζ_P * delayedAcceptanceProb π_hat π_true ζ_C ζ_P) /
          (π_hat ζ_C * π_hat ζ_P) := by
      rw [ENNReal.mul_div_right_comm,
        ENNReal.mul_div_mul_right (π_true ζ_C) (π_hat ζ_C) hHatP_pos.ne' hHatP_top]
    rw [hlhs, mul_delayedAcceptanceProb_eq_min hprod_top, hmono.map_min,
      ENNReal.mul_div_mul_right _ _ hHatP_pos.ne' hHatP_top,
      mul_comm (π_hat ζ_C) (π_hat ζ_P),
      ENNReal.mul_div_mul_right _ _ hHatC_pos.ne' hHatC_top]
  calc
    π_true ζ_C * filteredStageTwoTransition g_stage1 π_hat π_true ζ_C ζ_P
      = (π_true ζ_C / π_hat ζ_C) * (π_hat ζ_C * g_stage1 ζ_C ζ_P) *
          delayedAcceptanceProb π_hat π_true ζ_C ζ_P := by
          rw [filteredStageTwoTransition_apply]
          have h1 : (π_true ζ_C / π_hat ζ_C) * π_hat ζ_C = π_true ζ_C :=
            ENNReal.div_mul_cancel hHatC_pos.ne' hHatC_top
          calc
            π_true ζ_C * (g_stage1 ζ_C ζ_P * delayedAcceptanceProb π_hat π_true ζ_C ζ_P)
              = ((π_true ζ_C / π_hat ζ_C) * π_hat ζ_C) *
                  (g_stage1 ζ_C ζ_P * delayedAcceptanceProb π_hat π_true ζ_C ζ_P) := by rw [h1]
            _ = (π_true ζ_C / π_hat ζ_C) * (π_hat ζ_C * g_stage1 ζ_C ζ_P) *
                  delayedAcceptanceProb π_hat π_true ζ_C ζ_P := by ring
    _ = π_hat ζ_P * g_stage1 ζ_P ζ_C *
          ((π_true ζ_C / π_hat ζ_C) * delayedAcceptanceProb π_hat π_true ζ_C ζ_P) := by
          rw [hdb1]; ring
    _ = π_hat ζ_P * g_stage1 ζ_P ζ_C *
          min (π_true ζ_C / π_hat ζ_C) (π_true ζ_P / π_hat ζ_P) := by rw [hmul_min]

/-- Pointwise detailed balance of the filtered Stage-2 transition density: assuming Stage-1
detailed balance $\widehat{\pi}(\zeta^C)\,g(\zeta^P \mid \zeta^C) = \widehat{\pi}(\zeta^P)\,
g(\zeta^C \mid \zeta^P)$, finiteness, and support domination
$\widehat{\pi} = 0 \Rightarrow \pi = 0$, the Stage-2 transition density satisfies
$\pi(\zeta^C)\,G(\zeta^P \mid \zeta^C) = \pi(\zeta^P)\,G(\zeta^C \mid \zeta^P)$. -/
theorem filteredStageTwoTransition_detailedBalance {g_stage1 : Θ → Θ → ℝ≥0∞}
    {π_hat π_true : Θ → ℝ≥0∞} {ζ_C ζ_P : Θ}
    (hdb1 : π_hat ζ_C * g_stage1 ζ_C ζ_P = π_hat ζ_P * g_stage1 ζ_P ζ_C)
    (hHatC_top : π_hat ζ_C ≠ ⊤) (hHatP_top : π_hat ζ_P ≠ ⊤)
    (hTrueC_top : π_true ζ_C ≠ ⊤) (hTrueP_top : π_true ζ_P ≠ ⊤)
    (hdomC : π_hat ζ_C = 0 → π_true ζ_C = 0)
    (hdomP : π_hat ζ_P = 0 → π_true ζ_P = 0) :
    π_true ζ_C * filteredStageTwoTransition g_stage1 π_hat π_true ζ_C ζ_P =
      π_true ζ_P * filteredStageTwoTransition g_stage1 π_hat π_true ζ_P ζ_C := by
  by_cases hC : π_hat ζ_C = 0
  · have hTC : π_true ζ_C = 0 := hdomC hC
    rw [hTC, zero_mul]
    by_cases hP : π_hat ζ_P = 0
    · rw [hdomP hP, zero_mul]
    · have hgP : g_stage1 ζ_P ζ_C = 0 := by
        have hzero : π_hat ζ_P * g_stage1 ζ_P ζ_C = 0 := by rw [← hdb1, hC, zero_mul]
        exact (mul_eq_zero.mp hzero).resolve_left hP
      rw [filteredStageTwoTransition_apply, hgP, zero_mul, mul_zero]
  · by_cases hP : π_hat ζ_P = 0
    · have hTP : π_true ζ_P = 0 := hdomP hP
      have hgC : g_stage1 ζ_C ζ_P = 0 := by
        have hzero : π_hat ζ_C * g_stage1 ζ_C ζ_P = 0 := by rw [hdb1, hP, zero_mul]
        exact (mul_eq_zero.mp hzero).resolve_left hC
      rw [hTP, zero_mul, filteredStageTwoTransition_apply, hgC, zero_mul, mul_zero]
    · have hHatC_pos : 0 < π_hat ζ_C := pos_iff_ne_zero.mpr hC
      have hHatP_pos : 0 < π_hat ζ_P := pos_iff_ne_zero.mpr hP
      rw [filteredStageTwoTransition_eq_mul_min hdb1 hHatC_pos hHatC_top hHatP_pos hHatP_top
            hTrueC_top,
        filteredStageTwoTransition_eq_mul_min hdb1.symm hHatP_pos hHatP_top hHatC_pos hHatC_top
            hTrueP_top,
        hdb1, min_comm]

/-- Stage-1 Metropolis–Hastings transition kernel using a prior-reversible proposal kernel $Q$ and
surrogate likelihood $\widehat{L}$. -/
def stageOneMHKernel [MeasurableSpace Θ] (Q : Kernel Θ Θ) (L_hat : Θ → ℝ≥0∞) : Kernel Θ Θ :=
  acceptRejectKernel Q (targetRatioAcceptProb L_hat)

/-- Definitional expansion of `stageOneMHKernel`. -/
theorem stageOneMHKernel_def [MeasurableSpace Θ] (Q : Kernel Θ Θ) (L_hat : Θ → ℝ≥0∞) :
    stageOneMHKernel Q L_hat = acceptRejectKernel Q (targetRatioAcceptProb L_hat) := by rfl

/-- Evaluation of `stageOneMHKernel` at a state $\zeta^C$. -/
@[simp, grind =]
theorem stageOneMHKernel_apply [MeasurableSpace Θ] (Q : Kernel Θ Θ) (L_hat : Θ → ℝ≥0∞)
    (ζ_C : Θ) :
    stageOneMHKernel Q L_hat ζ_C = acceptRejectKernel Q (targetRatioAcceptProb L_hat) ζ_C := by rfl

/-- `stageOneMHKernel` is a Markov kernel whenever $Q$ is Markov and $\widehat{L}$ is measurable. -/
theorem isMarkovKernel_stageOneMHKernel [MeasurableSpace Θ] (Q : Kernel Θ Θ) [IsMarkovKernel Q]
    {L_hat : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) :
    IsMarkovKernel (stageOneMHKernel Q L_hat) := by
  rw [stageOneMHKernel_def]
  exact isMarkovKernel_acceptRejectKernel Q (measurable_uncurry_targetRatioAcceptProb hLhat)
    (targetRatioAcceptProb_le_one L_hat)

/-- Procedural Stage-2 `Filter` subroutine: given current state $\zeta^C$, candidate $\zeta^P$, and
uniform draw $u_2 \in \mathbb{R}$, accepts $\zeta^P$ if $u_2 \le \alpha(\zeta^C, \zeta^P)$ and
otherwise returns $\zeta^C$. -/
def filterProcedure (L_hat L : Θ → ℝ≥0∞) (ζ_C ζ_P : Θ) (u₂ : ℝ) : Θ :=
  acceptRejectStep (delayedAcceptanceProb L_hat L) ζ_C (ζ_P, u₂)

/-- Definitional expansion of `filterProcedure`. -/
theorem filterProcedure_def (L_hat L : Θ → ℝ≥0∞) :
    filterProcedure L_hat L =
      fun ζ_C ζ_P u₂ ↦ acceptRejectStep (delayedAcceptanceProb L_hat L) ζ_C (ζ_P, u₂) := by rfl

/-- Pointwise evaluation of `filterProcedure`. -/
@[simp, grind =]
theorem filterProcedure_apply (L_hat L : Θ → ℝ≥0∞) (ζ_C ζ_P : Θ) (u₂ : ℝ) :
    filterProcedure L_hat L ζ_C ζ_P u₂ =
      acceptRejectStep (delayedAcceptanceProb L_hat L) ζ_C (ζ_P, u₂) := by rfl

/-- Procedural two-stage Filtered Metropolis–Hastings transition: given current state $\zeta^C$ and
auxiliary draws $(\zeta^P, u_1, u_2)$, accepts Stage 1 when
$u_1 \le \widehat{\alpha}(\zeta^C, \zeta^P)$ and passes $(\zeta^C, \zeta^P, u_2)$ to
`filterProcedure`, returning $\zeta^C$ immediately on Stage-1 rejection. -/
def filteredMHStep (L_hat L : Θ → ℝ≥0∞) (ζ_C : Θ) (s : Θ × ℝ × ℝ) : Θ :=
  if ENNReal.ofReal s.2.1 ≤ targetRatioAcceptProb L_hat ζ_C s.1 then
    filterProcedure L_hat L ζ_C s.1 s.2.2
  else ζ_C

/-- Definitional expansion of `filteredMHStep`. -/
theorem filteredMHStep_def (L_hat L : Θ → ℝ≥0∞) (ζ_C : Θ) :
    filteredMHStep L_hat L ζ_C = fun s ↦
      if ENNReal.ofReal s.2.1 ≤ targetRatioAcceptProb L_hat ζ_C s.1 then
        filterProcedure L_hat L ζ_C s.1 s.2.2
      else ζ_C := by rfl

/-- Pointwise evaluation of `filteredMHStep`. -/
@[simp, grind =]
theorem filteredMHStep_apply (L_hat L : Θ → ℝ≥0∞) (ζ_C : Θ) (s : Θ × ℝ × ℝ) :
    filteredMHStep L_hat L ζ_C s =
      if ENNReal.ofReal s.2.1 ≤ targetRatioAcceptProb L_hat ζ_C s.1 then
        filterProcedure L_hat L ζ_C s.1 s.2.2
      else ζ_C := by rfl

/-- Pointwise identity factoring `filteredMHStep` as two nested `acceptRejectStep` selections. -/
theorem filteredMHStep_eq_comp_acceptRejectStep (L_hat L : Θ → ℝ≥0∞) (ζ_C : Θ)
    (s : Θ × ℝ × ℝ) :
    filteredMHStep L_hat L ζ_C s =
      acceptRejectStep (delayedAcceptanceProb L_hat L) ζ_C
        (acceptRejectStep (targetRatioAcceptProb L_hat) ζ_C (s.1, s.2.1), s.2.2) := by
  rw [filteredMHStep_apply, filterProcedure_apply, acceptRejectStep_apply, acceptRejectStep_apply]
  by_cases h1 : ENNReal.ofReal s.2.1 ≤ targetRatioAcceptProb L_hat ζ_C s.1
  · simp [h1]
  · simp [h1]

/-- Two-stage Filtered Metropolis–Hastings transition kernel: delayed acceptance with true
likelihood $L$ applied to `stageOneMHKernel Q L_hat`. -/
def filteredMHKernel [MeasurableSpace Θ] (Q : Kernel Θ Θ) (L_hat L : Θ → ℝ≥0∞) : Kernel Θ Θ :=
  delayedAcceptanceKernel (stageOneMHKernel Q L_hat) L_hat L

/-- Definitional expansion of `filteredMHKernel`. -/
theorem filteredMHKernel_def [MeasurableSpace Θ] (Q : Kernel Θ Θ) (L_hat L : Θ → ℝ≥0∞) :
    filteredMHKernel Q L_hat L =
      delayedAcceptanceKernel (stageOneMHKernel Q L_hat) L_hat L := by rfl

/-- Evaluation of `filteredMHKernel` at a state $\zeta^C$. -/
@[simp, grind =]
theorem filteredMHKernel_apply [MeasurableSpace Θ] (Q : Kernel Θ Θ) (L_hat L : Θ → ℝ≥0∞)
    (ζ_C : Θ) :
    filteredMHKernel Q L_hat L ζ_C =
      delayedAcceptanceKernel (stageOneMHKernel Q L_hat) L_hat L ζ_C := by rfl

/-- `filteredMHKernel` is a Markov kernel whenever $Q$ is Markov and $\widehat{L}, L$ are
measurable. -/
theorem isMarkovKernel_filteredMHKernel [MeasurableSpace Θ] (Q : Kernel Θ Θ) [IsMarkovKernel Q]
    {L_hat L : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) (hL : Measurable L) :
    IsMarkovKernel (filteredMHKernel Q L_hat L) := by
  have : IsMarkovKernel (stageOneMHKernel Q L_hat) := isMarkovKernel_stageOneMHKernel Q hLhat
  rw [filteredMHKernel_def]
  exact isMarkovKernel_delayedAcceptanceKernel (stageOneMHKernel Q L_hat) hLhat hL

/-- Exact procedural-to-kernel equivalence for two-stage Filtered Metropolis–Hastings: pushing
forward $Q(\zeta^C) \otimes \mathcal{U}(0, 1) \otimes \mathcal{U}(0, 1)$ along
`filteredMHStep L_hat L ζ_C` yields `filteredMHKernel Q L_hat L ζ_C`. -/
theorem map_filteredMHStep_eq_filteredMHKernel [MeasurableSpace Θ] (Q : Kernel Θ Θ)
    [IsMarkovKernel Q] {L_hat L : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) (hL : Measurable L)
    (ζ_C : Θ) :
    Measure.map (filteredMHStep L_hat L ζ_C)
        ((Q ζ_C).prod ((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1))) =
      filteredMHKernel Q L_hat L ζ_C := by
  have h1_meas : Measurable (Function.uncurry (targetRatioAcceptProb L_hat)) :=
    measurable_uncurry_targetRatioAcceptProb hLhat
  have h2_meas : Measurable (Function.uncurry (delayedAcceptanceProb L_hat L)) :=
    measurable_uncurry_delayedAcceptanceProb hLhat hL
  let u := TauCeti.Probability.uniformMeasure 0 1
  let f₁ : Θ × ℝ → Θ := acceptRejectStep (targetRatioAcceptProb L_hat) ζ_C
  let f₂ : Θ × ℝ → Θ := acceptRejectStep (delayedAcceptanceProb L_hat L) ζ_C
  have hf₁ : Measurable f₁ := measurable_acceptRejectStep h1_meas ζ_C
  have hf₂ : Measurable f₂ := measurable_acceptRejectStep h2_meas ζ_C
  let e : Θ × ℝ × ℝ → (Θ × ℝ) × ℝ := (MeasurableEquiv.prodAssoc (α := Θ) (β := ℝ) (γ := ℝ)).symm
  have he : Measurable e := MeasurableEquiv.prodAssoc.symm.measurable
  have hcomp : filteredMHStep L_hat L ζ_C = f₂ ∘ Prod.map f₁ id ∘ e := by
    funext s
    exact filteredMHStep_eq_comp_acceptRejectStep L_hat L ζ_C s
  have hassoc : ((Q ζ_C).prod (u.prod u)).map e = ((Q ζ_C).prod u).prod u := by
    rw [← Measure.prodAssoc_prod (μ := Q ζ_C) (ν := u) (τ := u),
      Measure.map_map he MeasurableEquiv.prodAssoc.measurable]
    simp [e]
  have hMarkov1 : IsMarkovKernel (stageOneMHKernel Q L_hat) :=
    isMarkovKernel_stageOneMHKernel Q hLhat
  rw [hcomp, ← Measure.map_map hf₂ ((hf₁.prodMap measurable_id).comp he),
    ← Measure.map_map (hf₁.prodMap measurable_id) he, hassoc,
    ← Measure.map_prod_map ((Q ζ_C).prod u) u hf₁ measurable_id, Measure.map_id]
  have hstep1 : ((Q ζ_C).prod u).map f₁ = stageOneMHKernel Q L_hat ζ_C := by
    rw [stageOneMHKernel_apply]
    exact map_acceptRejectStep_prod_eq_acceptRejectKernel Q h1_meas
      (targetRatioAcceptProb_le_one L_hat) ζ_C
  rw [hstep1, filteredMHKernel_apply, delayedAcceptanceKernel_def]
  exact map_acceptRejectStep_prod_eq_acceptRejectKernel (stageOneMHKernel Q L_hat) h2_meas
    (delayedAcceptanceProb_le_one L_hat L) ζ_C

/-- Unnormalized measure-theoretic detailed balance of two-stage Filtered Metropolis–Hastings: if
$Q$ is a Markov proposal reversible with respect to a $\sigma$-finite prior $\nu$, $\widehat{L}$
and $L$ are measurable finite likelihoods, and $\widehat{L}(\zeta) = 0 \Rightarrow L(\zeta) = 0$
$\nu$-a.e., then `filteredMHKernel Q L_hat L` is reversible with respect to
$\nu.\mathrm{withDensity}(L)$. -/
theorem isReversible_filteredMHKernel [MeasurableSpace Θ] {ν : Measure Θ} [SigmaFinite ν]
    {Q : Kernel Θ Θ} [IsMarkovKernel Q] (hQ : Q.IsReversible ν)
    {L_hat L : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) (hL : Measurable L)
    (hLhat_top : ∀ ζ, L_hat ζ ≠ ⊤) (hL_top : ∀ ζ, L ζ ≠ ⊤)
    (hdom : ∀ᵐ ζ ∂ν, L_hat ζ = 0 → L ζ = 0) :
    (filteredMHKernel Q L_hat L).IsReversible (ν.withDensity L) := by
  have hMarkov1 : IsMarkovKernel (stageOneMHKernel Q L_hat) :=
    isMarkovKernel_stageOneMHKernel Q hLhat
  have hrev1 : (stageOneMHKernel Q L_hat).IsReversible (ν.withDensity L_hat) := by
    rw [stageOneMHKernel_def]
    exact isReversible_acceptRejectKernel_withDensity hQ hLhat hLhat_top
  rw [filteredMHKernel_def]
  exact isReversible_delayedAcceptanceKernel ν (stageOneMHKernel Q L_hat) hLhat hL
    hLhat_top hL_top hrev1 hdom

/-- Stationarity of the unnormalized posterior $\nu.\mathrm{withDensity}(L)$ under
`filteredMHKernel Q L_hat L`. -/
theorem invariant_filteredMHKernel [MeasurableSpace Θ] {ν : Measure Θ} [SigmaFinite ν]
    {Q : Kernel Θ Θ} [IsMarkovKernel Q] (hQ : Q.IsReversible ν)
    {L_hat L : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) (hL : Measurable L)
    (hLhat_top : ∀ ζ, L_hat ζ ≠ ⊤) (hL_top : ∀ ζ, L ζ ≠ ⊤)
    (hdom : ∀ᵐ ζ ∂ν, L_hat ζ = 0 → L ζ = 0) :
    (filteredMHKernel Q L_hat L).Invariant (ν.withDensity L) := by
  have : IsMarkovKernel (filteredMHKernel Q L_hat L) :=
    isMarkovKernel_filteredMHKernel Q hLhat hL
  exact (isReversible_filteredMHKernel hQ hLhat hL hLhat_top hL_top hdom).invariant

/-- Detailed balance of `filteredMHKernel Q L_hat L` with respect to the normalized posterior
`normalizedDensityMeasure ν L`. -/
theorem isReversible_filteredMHKernel_normalizedDensityMeasure [MeasurableSpace Θ]
    {ν : Measure Θ} [SigmaFinite ν] {Q : Kernel Θ Θ} [IsMarkovKernel Q] (hQ : Q.IsReversible ν)
    {L_hat L : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) (hL : Measurable L)
    (hLhat_top : ∀ ζ, L_hat ζ ≠ ⊤) (hL_top : ∀ ζ, L ζ ≠ ⊤)
    (hdom : ∀ᵐ ζ ∂ν, L_hat ζ = 0 → L ζ = 0) :
    (filteredMHKernel Q L_hat L).IsReversible (normalizedDensityMeasure ν L) := by
  rw [normalizedDensityMeasure_def]
  exact isReversible_smul_measure
    (isReversible_filteredMHKernel hQ hLhat hL hLhat_top hL_top hdom) _

/-- Stationarity of the normalized posterior `normalizedDensityMeasure ν L` under
`filteredMHKernel Q L_hat L`. -/
theorem invariant_filteredMHKernel_normalizedDensityMeasure [MeasurableSpace Θ]
    {ν : Measure Θ} [SigmaFinite ν] {Q : Kernel Θ Θ} [IsMarkovKernel Q] (hQ : Q.IsReversible ν)
    {L_hat L : Θ → ℝ≥0∞} (hLhat : Measurable L_hat) (hL : Measurable L)
    (hLhat_top : ∀ ζ, L_hat ζ ≠ ⊤) (hL_top : ∀ ζ, L ζ ≠ ⊤)
    (hdom : ∀ᵐ ζ ∂ν, L_hat ζ = 0 → L ζ = 0) :
    (filteredMHKernel Q L_hat L).Invariant (normalizedDensityMeasure ν L) := by
  have : IsMarkovKernel (filteredMHKernel Q L_hat L) :=
    isMarkovKernel_filteredMHKernel Q hLhat hL
  exact (isReversible_filteredMHKernel_normalizedDensityMeasure hQ hLhat hL hLhat_top hL_top
    hdom).invariant

/-- Unconditional detailed balance of two-stage filtered pCN under Gaussian observation
likelihoods: for noise standard deviation $\sigma_\eta > 0$, because `gaussianObsLikelihood` is
strictly positive and finite everywhere, the filtered pCN kernel is reversible with respect to the
Gaussian-observation posterior with no extra support-domination hypotheses. -/
theorem isReversible_filteredPCN_gaussianObs {κ Y : Type*} [Fintype κ] [DecidableEq κ]
    [SeminormedAddCommGroup Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (W : Matrix κ κ ℝ) {β : ℝ} (hβ : |β| ≤ 1)
    {F_hat F : EuclideanSpace ℝ κ → Y} (hFhat : Measurable F_hat) (hF : Measurable F)
    (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η) :
    (filteredMHKernel (pcnProposalKernel (multivariateGaussian 0 W) β 0)
      (gaussianObsLikelihood F_hat y_obs σ_η)
      (gaussianObsLikelihood F y_obs σ_η)).IsReversible
        (normalizedDensityMeasure (multivariateGaussian 0 W)
          (gaussianObsLikelihood F y_obs σ_η)) := by
  have hσ2 : 0 < 2 * σ_η ^ 2 := by positivity
  refine isReversible_filteredMHKernel_normalizedDensityMeasure
    (isReversible_pcnProposalKernel_multivariateGaussian W hβ)
    (measurable_gaussianObsLikelihood hFhat y_obs σ_η)
    (measurable_gaussianObsLikelihood hF y_obs σ_η)
    (fun ζ ↦ gaussianObsLikelihood_ne_top F_hat y_obs σ_η ζ)
    (fun ζ ↦ gaussianObsLikelihood_ne_top F y_obs σ_η ζ)
    (ae_of_all _ fun ζ h0 ↦ ?_)
  have hpos : 0 < ENNReal.ofReal (Real.exp (-((‖F_hat ζ - y_obs‖ ^ 2 * (2 * σ_η ^ 2)⁻¹) *
      (2 * σ_η ^ 2) / (2 * σ_η ^ 2)))) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  rw [inv_mul_cancel_right₀ hσ2.ne', ← gaussianMisfitPotential_apply,
    ← gaussianObsLikelihood_apply] at hpos
  exact absurd h0 hpos.ne'

/-- Positive finite constant rescaling of `L_hat` leaves `targetRatioAcceptProb` unchanged. -/
theorem targetRatioAcceptProb_const_mul_eq {c : ℝ≥0∞} (hc_pos : 0 < c) (hc_top : c ≠ ⊤)
    (L_hat : Θ → ℝ≥0∞) (ζ_C ζ_P : Θ) :
    targetRatioAcceptProb (fun ζ ↦ c * L_hat ζ) ζ_C ζ_P =
      targetRatioAcceptProb L_hat ζ_C ζ_P := by
  by_cases h0 : L_hat ζ_C = 0
  · rw [targetRatioAcceptProb_of_eq_zero (π := fun ζ ↦ c * L_hat ζ) (by rw [h0, mul_zero]),
      targetRatioAcceptProb_of_eq_zero h0]
  · rw [targetRatioAcceptProb_of_ne_zero (π := fun ζ ↦ c * L_hat ζ) (mul_ne_zero hc_pos.ne' h0),
      targetRatioAcceptProb_of_ne_zero h0, mul_comm c (L_hat ζ_P), mul_comm c (L_hat ζ_C),
      ENNReal.mul_div_mul_right _ _ hc_pos.ne' hc_top]

/-- Positive finite constant rescalings of `L_hat` and `L` leave `delayedAcceptanceProb`
unchanged. -/
theorem delayedAcceptanceProb_const_mul_eq {c₁ c₂ : ℝ≥0∞}
    (hc₁_pos : 0 < c₁) (hc₁_top : c₁ ≠ ⊤) (hc₂_pos : 0 < c₂) (hc₂_top : c₂ ≠ ⊤)
    (L_hat L : Θ → ℝ≥0∞) (ζ_C ζ_P : Θ) :
    delayedAcceptanceProb (fun ζ ↦ c₁ * L_hat ζ) (fun ζ ↦ c₂ * L ζ) ζ_C ζ_P =
      delayedAcceptanceProb L_hat L ζ_C ζ_P := by
  have hc_ne : c₂ * c₁ ≠ 0 := mul_ne_zero hc₂_pos.ne' hc₁_pos.ne'
  have hc_top : c₂ * c₁ ≠ ⊤ := ENNReal.mul_ne_top hc₂_top hc₁_top
  have hden : (c₂ * L ζ_C) * (c₁ * L_hat ζ_P) = (L ζ_C * L_hat ζ_P) * (c₂ * c₁) := by ring
  have hnum : (c₂ * L ζ_P) * (c₁ * L_hat ζ_C) = (L ζ_P * L_hat ζ_C) * (c₂ * c₁) := by ring
  by_cases h0 : L ζ_C * L_hat ζ_P = 0
  · rw [delayedAcceptanceProb_of_mul_eq_zero
        (πHat := fun ζ ↦ c₁ * L_hat ζ) (πTilde := fun ζ ↦ c₂ * L ζ)
        (by rw [hden, h0, zero_mul]),
      delayedAcceptanceProb_of_mul_eq_zero h0]
  · have hden_ne : (c₂ * L ζ_C) * (c₁ * L_hat ζ_P) ≠ 0 := by
      rw [hden]; exact mul_ne_zero h0 hc_ne
    rw [delayedAcceptanceProb_of_mul_ne_zero
        (πHat := fun ζ ↦ c₁ * L_hat ζ) (πTilde := fun ζ ↦ c₂ * L ζ) hden_ne,
      delayedAcceptanceProb_of_mul_ne_zero h0,
      hden, hnum, ENNReal.mul_div_mul_right _ _ hc_ne hc_top]

/-- Positive finite normalization constants in surrogate and reference Gaussian observation PDFs
cancel identically in `filteredMHKernel`: for $\sigma_\eta > 0$, using normalized
`TauCeti.Probability.multivariateGaussianPDF` equals using unnormalized `gaussianObsLikelihood`. -/
theorem filteredMHKernel_multivariateGaussianPDF_eq {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    (Q : Kernel Z Z) (F_hat F : Z → EuclideanSpace ℝ (Fin m))
    (y_obs : EuclideanSpace ℝ (Fin m)) {σ_η : ℝ} (hσ : 0 < σ_η) :
    filteredMHKernel Q
        (fun ζ ↦ TauCeti.Probability.multivariateGaussianPDF y_obs
          ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F_hat ζ))
        (fun ζ ↦ TauCeti.Probability.multivariateGaussianPDF y_obs
          ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F ζ)) =
      filteredMHKernel Q
        (gaussianObsLikelihood F_hat y_obs σ_η)
        (gaussianObsLikelihood F y_obs σ_η) := by
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * σ_η ^ 2) ^ (-(m : ℝ) / 2))
  have hσ2 : 0 < 2 * Real.pi * σ_η ^ 2 := by positivity
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hσ2 _)
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLhat : (fun ζ ↦ TauCeti.Probability.multivariateGaussianPDF y_obs
        ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F_hat ζ)) =
      fun ζ ↦ c * gaussianObsLikelihood F_hat y_obs σ_η ζ :=
    funext (multivariateGaussianPDF_eq_mul_gaussianObsLikelihood F_hat y_obs hσ)
  have hL : (fun ζ ↦ TauCeti.Probability.multivariateGaussianPDF y_obs
        ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F ζ)) =
      fun ζ ↦ c * gaussianObsLikelihood F y_obs σ_η ζ :=
    funext (multivariateGaussianPDF_eq_mul_gaussianObsLikelihood F y_obs hσ)
  rw [hLhat, hL, filteredMHKernel_def, filteredMHKernel_def, delayedAcceptanceKernel_def,
    delayedAcceptanceKernel_def, stageOneMHKernel_def, stageOneMHKernel_def]
  have hα1 : targetRatioAcceptProb (fun ζ ↦ c * gaussianObsLikelihood F_hat y_obs σ_η ζ) =
      targetRatioAcceptProb (gaussianObsLikelihood F_hat y_obs σ_η) :=
    funext₂ (targetRatioAcceptProb_const_mul_eq hc_pos hc_top _)
  have hα2 : delayedAcceptanceProb (fun ζ ↦ c * gaussianObsLikelihood F_hat y_obs σ_η ζ)
        (fun ζ ↦ c * gaussianObsLikelihood F y_obs σ_η ζ) =
      delayedAcceptanceProb (gaussianObsLikelihood F_hat y_obs σ_η)
        (gaussianObsLikelihood F y_obs σ_η) :=
    funext₂ (delayedAcceptanceProb_const_mul_eq hc_pos hc_top hc_pos hc_top _ _)
  rw [hα1, hα2]

/-- For any measure $\nu$, measurable forward map $F$, and noise standard deviation
$\sigma_\eta > 0$, the normalized posterior measure formed from
`TauCeti.Probability.multivariateGaussianPDF` coincides with that formed from unnormalized
`gaussianObsLikelihood`. -/
theorem normalizedDensityMeasure_multivariateGaussianPDF_eq {Z : Type*} [MeasurableSpace Z]
    {m : ℕ} (ν : Measure Z)
    {F : Z → EuclideanSpace ℝ (Fin m)} (hF : Measurable F)
    (y_obs : EuclideanSpace ℝ (Fin m)) {σ_η : ℝ} (hσ : 0 < σ_η) :
    normalizedDensityMeasure ν
        (fun ζ ↦ TauCeti.Probability.multivariateGaussianPDF y_obs
          ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F ζ)) =
      normalizedDensityMeasure ν (gaussianObsLikelihood F y_obs σ_η) := by
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * σ_η ^ 2) ^ (-(m : ℝ) / 2))
  have hσ2 : 0 < 2 * Real.pi * σ_η ^ 2 := by positivity
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hσ2 _)
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let L := gaussianObsLikelihood F y_obs σ_η
  have hL_meas : Measurable L := measurable_gaussianObsLikelihood hF y_obs σ_η
  have hfun : (fun ζ ↦ TauCeti.Probability.multivariateGaussianPDF y_obs
        ((σ_η ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) (F ζ)) = fun ζ ↦ c * L ζ :=
    funext (multivariateGaussianPDF_eq_mul_gaussianObsLikelihood F y_obs hσ)
  rw [hfun]
  ext s hs
  rw [normalizedDensityMeasure_apply _ _ hs, normalizedDensityMeasure_apply _ _ hs,
    lintegral_const_mul c hL_meas, lintegral_const_mul c hL_meas]
  by_cases hZ0 : ∫⁻ ζ, L ζ ∂ν = 0
  · have hs0 : ∫⁻ ζ in s, L ζ ∂ν = 0 :=
      le_antisymm ((setLIntegral_le_lintegral s L).trans_eq hZ0) bot_le
    rw [hZ0, hs0, mul_zero, mul_zero]
  · rw [ENNReal.mul_inv (Or.inl hc_pos.ne') (Or.inl hc_top)]
    calc
      (c⁻¹ * (∫⁻ ζ, L ζ ∂ν)⁻¹) * (c * ∫⁻ ζ in s, L ζ ∂ν)
        = (c⁻¹ * c) * ((∫⁻ ζ, L ζ ∂ν)⁻¹ * ∫⁻ ζ in s, L ζ ∂ν) := by ring
      _ = (∫⁻ ζ, L ζ ∂ν)⁻¹ * ∫⁻ ζ in s, L ζ ∂ν := by
          rw [ENNReal.inv_mul_cancel hc_pos.ne' hc_top, one_mul]

end FilteredMHAndDetailedBalance

/-! ### 3. Surrogate Convergence, Filter Idempotence, and Stage-2 vs Stage-1 Acceptance -/

section SurrogateConvergenceAndAcceptance

/-- Surrogate convergence of the Stage-2 filter acceptance ratio: for noise standard deviation
$\sigma_\eta > 0$, as surrogate forward evaluations converge to the reference forward evaluations
at both $\zeta^C$ and $\zeta^P$, the Stage-2 filter acceptance probability converges to `1`. -/
theorem tendsto_filterAcceptProb_one_of_tendsto_forwardMap {ι Z Y : Type*}
    [SeminormedAddCommGroup Y] {l : Filter ι} {F_hat : ι → Z → Y} {F : Z → Y}
    (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η) {ζ_C ζ_P : Z}
    (hC : Tendsto (fun k ↦ F_hat k ζ_C) l (𝓝 (F ζ_C)))
    (hP : Tendsto (fun k ↦ F_hat k ζ_P) l (𝓝 (F ζ_P))) :
    Tendsto
      (fun k ↦ delayedAcceptanceProb
        (gaussianObsLikelihood (F_hat k) y_obs σ_η)
        (gaussianObsLikelihood F y_obs σ_η) ζ_C ζ_P)
      l (𝓝 1) := by
  have hLC := tendsto_gaussianObsLikelihood y_obs hσ hC
  have hLP := tendsto_gaussianObsLikelihood y_obs hσ hP
  have hLC_pos : 0 < gaussianObsLikelihood F y_obs σ_η ζ_C :=
    gaussianObsLikelihood_pos F y_obs σ_η ζ_C
  have hLP_pos : 0 < gaussianObsLikelihood F y_obs σ_η ζ_P :=
    gaussianObsLikelihood_pos F y_obs σ_η ζ_P
  have hLC_top : gaussianObsLikelihood F y_obs σ_η ζ_C ≠ ⊤ :=
    gaussianObsLikelihood_ne_top F y_obs σ_η ζ_C
  have hLP_top : gaussianObsLikelihood F y_obs σ_η ζ_P ≠ ⊤ :=
    gaussianObsLikelihood_ne_top F y_obs σ_η ζ_P
  have hnum : Tendsto
      (fun k ↦ gaussianObsLikelihood F y_obs σ_η ζ_P *
        gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_C)
      l (𝓝 (gaussianObsLikelihood F y_obs σ_η ζ_P *
        gaussianObsLikelihood F y_obs σ_η ζ_C)) :=
    ENNReal.Tendsto.const_mul hLC (Or.inr hLP_top)
  have hden : Tendsto
      (fun k ↦ gaussianObsLikelihood F y_obs σ_η ζ_C *
        gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_P)
      l (𝓝 (gaussianObsLikelihood F y_obs σ_η ζ_C *
        gaussianObsLikelihood F y_obs σ_η ζ_P)) :=
    ENNReal.Tendsto.const_mul hLP (Or.inr hLC_top)
  have hprod_ne0 : gaussianObsLikelihood F y_obs σ_η ζ_C *
      gaussianObsLikelihood F y_obs σ_η ζ_P ≠ 0 := mul_ne_zero hLC_pos.ne' hLP_pos.ne'
  have hprod_ne0' : gaussianObsLikelihood F y_obs σ_η ζ_P *
      gaussianObsLikelihood F y_obs σ_η ζ_C ≠ 0 := mul_ne_zero hLP_pos.ne' hLC_pos.ne'
  have hprod_top : gaussianObsLikelihood F y_obs σ_η ζ_C *
      gaussianObsLikelihood F y_obs σ_η ζ_P ≠ ⊤ := ENNReal.mul_ne_top hLC_top hLP_top
  have hratio : Tendsto
      (fun k ↦ (gaussianObsLikelihood F y_obs σ_η ζ_P *
          gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_C) /
        (gaussianObsLikelihood F y_obs σ_η ζ_C *
          gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_P))
      l (𝓝 1) := by
    have hdiv := ENNReal.Tendsto.div hnum (Or.inl hprod_ne0') hden (Or.inl hprod_top)
    rwa [mul_comm (gaussianObsLikelihood F y_obs σ_η ζ_P),
      ENNReal.div_self hprod_ne0 hprod_top] at hdiv
  have hmin : Tendsto
      (fun k ↦ min (1 : ℝ≥0∞) ((gaussianObsLikelihood F y_obs σ_η ζ_P *
          gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_C) /
        (gaussianObsLikelihood F y_obs σ_η ζ_C *
          gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_P)))
      l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min hratio
    rwa [min_self] at h
  refine hmin.congr fun k ↦ ?_
  have hne : gaussianObsLikelihood F y_obs σ_η ζ_C *
      gaussianObsLikelihood (F_hat k) y_obs σ_η ζ_P ≠ 0 :=
    mul_ne_zero hLC_pos.ne' (gaussianObsLikelihood_pos (F_hat k) y_obs σ_η ζ_P).ne'
  exact (delayedAcceptanceProb_of_mul_ne_zero hne).symm

/-- Procedural filter idempotence: when $\widehat{L} = L$ is finite, `filterProcedure L L ζ_C ζ_P u`
accepts every proposal whenever `ENNReal.ofReal u ≤ 1`. -/
theorem filterProcedure_self {Θ : Type*} {L : Θ → ℝ≥0∞} (hL_top : ∀ ζ, L ζ ≠ ⊤)
    (ζ_C ζ_P : Θ) {u : ℝ} (hu : ENNReal.ofReal u ≤ 1) :
    filterProcedure L L ζ_C ζ_P u = ζ_P := by
  rw [filterProcedure_apply, acceptRejectStep_apply, delayedAcceptanceProb_self_density hL_top]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- Kernel-level filter idempotence: when $\widehat{L} = L$ is finite and measurable,
`filteredMHKernel Q L L` equals the single-stage Metropolis–Hastings kernel `stageOneMHKernel Q L`.
-/
theorem filteredMHKernel_self_eq_stageOneMHKernel {Θ : Type*} [MeasurableSpace Θ]
    (Q : Kernel Θ Θ) [IsMarkovKernel Q] {L : Θ → ℝ≥0∞}
    (hL : Measurable L) (hL_top : ∀ ζ, L ζ ≠ ⊤) :
    filteredMHKernel Q L L = stageOneMHKernel Q L := by
  have : IsMarkovKernel (stageOneMHKernel Q L) := isMarkovKernel_stageOneMHKernel Q hL
  rw [filteredMHKernel_def]
  exact delayedAcceptanceKernel_self_density (stageOneMHKernel Q L) hL_top

/-- Exact forward-model equivalence: for noise standard deviation $\sigma_\eta > 0$, when
$\widehat{\mathcal{F}} = \mathcal{F}$, the two-stage filtered kernel under `gaussianObsLikelihood`
reduces identically to single-stage Metropolis–Hastings. -/
theorem filteredMHKernel_eq_stageOneMHKernel_of_forwardMap_eq {Z Y : Type*}
    [MeasurableSpace Z] [SeminormedAddCommGroup Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Q : Kernel Z Z) [IsMarkovKernel Q] {F_hat F : Z → Y} (hF : Measurable F)
    (heq : F_hat = F) (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η) :
    filteredMHKernel Q (gaussianObsLikelihood F_hat y_obs σ_η)
        (gaussianObsLikelihood F y_obs σ_η) =
      stageOneMHKernel Q (gaussianObsLikelihood F y_obs σ_η) := by
  have hden_ne : 2 * σ_η ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hmeas_g : Measurable (gaussianObsLikelihood F y_obs σ_η) := by
    rw [gaussianObsLikelihood_def]
    have hcont : Continuous (fun y : Y ↦
        ENNReal.ofReal (Real.exp (-‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop (disch := exact hden_ne))
    have hfn : (fun ζ ↦ ENNReal.ofReal (Real.exp (-gaussianMisfitPotential y_obs σ_η (F ζ)))) =
        (fun y : Y ↦ ENNReal.ofReal (Real.exp (-‖y - y_obs‖ ^ 2 / (2 * σ_η ^ 2)))) ∘ F := by
      funext ζ; rw [Function.comp_apply, gaussianMisfitPotential_apply, neg_div]
    rw [hfn]
    exact hcont.measurable.comp hF
  rw [heq]
  exact filteredMHKernel_self_eq_stageOneMHKernel Q hmeas_g
    (fun ζ ↦ gaussianObsLikelihood_ne_top F y_obs σ_η ζ)

/-- Necessary and sufficient likelihood-ratio criterion for Stage-2 acceptance to dominate Stage-1
acceptance: for positive finite likelihood values at $(\zeta^C, \zeta^P)$, Stage-2 acceptance is at
least Stage-1 acceptance iff $(\widehat{r} \le 1 \Rightarrow \widehat{r}^2 \le r)$ and
$(1 < \widehat{r} \Rightarrow \widehat{r} \le r)$, where
$\widehat{r} = \widehat{L}(\zeta^P)/\widehat{L}(\zeta^C)$ and $r = L(\zeta^P)/L(\zeta^C)$. -/
theorem stageOneAccept_le_stageTwoAccept_iff {Θ : Type*} {L_hat L : Θ → ℝ≥0∞} {ζ_C ζ_P : Θ}
    (hLhatC_pos : 0 < L_hat ζ_C) (hLhatC_top : L_hat ζ_C ≠ ⊤)
    (hLhatP_pos : 0 < L_hat ζ_P) (hLhatP_top : L_hat ζ_P ≠ ⊤)
    (hLC_pos : 0 < L ζ_C) (hLC_top : L ζ_C ≠ ⊤) :
    targetRatioAcceptProb L_hat ζ_C ζ_P ≤ delayedAcceptanceProb L_hat L ζ_C ζ_P ↔
      (L_hat ζ_P / L_hat ζ_C ≤ 1 → (L_hat ζ_P / L_hat ζ_C) ^ 2 ≤ L ζ_P / L ζ_C) ∧
        (1 < L_hat ζ_P / L_hat ζ_C → L_hat ζ_P / L_hat ζ_C ≤ L ζ_P / L ζ_C) := by
  set r_hat : ℝ≥0∞ := L_hat ζ_P / L_hat ζ_C
  set r : ℝ≥0∞ := L ζ_P / L ζ_C
  have hrhat_pos : 0 < r_hat := ENNReal.div_pos hLhatP_pos.ne' hLhatC_top
  have hrhat_top : r_hat ≠ ⊤ := ENNReal.div_ne_top hLhatP_top hLhatC_pos.ne'
  have hratio_eq : (L ζ_P * L_hat ζ_C) / (L ζ_C * L_hat ζ_P) = r / r_hat := by
    have h1 : (L ζ_P * L_hat ζ_C) / (L ζ_C * L_hat ζ_P) =
        r * (L_hat ζ_C / L_hat ζ_P) := by
      dsimp [r]
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hLC_pos.ne') (Or.inl hLC_top)]
      simp only [div_eq_mul_inv]; ring
    have hinv : r_hat⁻¹ = L_hat ζ_C / L_hat ζ_P := by
      dsimp [r_hat]
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hLhatP_pos.ne') (Or.inl hLhatP_top),
        inv_inv, mul_comm, ← div_eq_mul_inv]
    rw [h1, div_eq_mul_inv r r_hat, hinv]
  have h1 : targetRatioAcceptProb L_hat ζ_C ζ_P = min 1 r_hat :=
    targetRatioAcceptProb_of_ne_zero hLhatC_pos.ne'
  have h2 : delayedAcceptanceProb L_hat L ζ_C ζ_P = min 1 (r / r_hat) := by
    rw [delayedAcceptanceProb_of_mul_ne_zero (mul_ne_zero hLC_pos.ne' hLhatP_pos.ne'), hratio_eq]
  rw [h1, h2]
  by_cases hle : r_hat ≤ 1
  · have hnot : ¬ (1 < r_hat) := not_lt.mpr hle
    rw [min_eq_right hle, le_min_iff]
    simp only [hle, true_imp_iff, hnot, false_imp_iff, and_true, true_and]
    constructor
    · intro h
      have hmul : r_hat * r_hat ≤ (r / r_hat) * r_hat :=
        mul_le_mul_left h r_hat
      rw [ENNReal.div_mul_cancel hrhat_pos.ne' hrhat_top] at hmul
      rwa [sq]
    · intro hsq
      exact (ENNReal.le_div_iff_mul_le (Or.inl hrhat_pos.ne') (Or.inl hrhat_top)).mpr
        (by simpa only [sq] using hsq)
  · have hlt : 1 < r_hat := lt_of_not_ge hle
    rw [min_eq_left hlt.le, le_min_iff]
    simp only [hle, false_imp_iff, true_and, hlt, true_imp_iff, le_rfl]
    constructor
    · intro h
      have hmul : 1 * r_hat ≤ (r / r_hat) * r_hat := mul_le_mul_left h r_hat
      rwa [one_mul, ENNReal.div_mul_cancel hrhat_pos.ne' hrhat_top] at hmul
    · intro hr
      exact (ENNReal.le_div_iff_mul_le (Or.inl hrhat_pos.ne') (Or.inl hrhat_top)).mpr
        (by simpa only [one_mul] using hr)

/-- Gaussian misfit-difference criterion for Stage-2 acceptance dominance: for noise standard
deviation $\sigma_\eta > 0$ and `gaussianObsLikelihood` with surrogate misfit increment
$\Delta\widehat{\Phi} = \widehat{\Phi}(\zeta^P) - \widehat{\Phi}(\zeta^C)$ and true misfit
increment $\Delta\Phi = \Phi(\zeta^P) - \Phi(\zeta^C)$, Stage-2 acceptance is at least Stage-1
acceptance iff $(\Delta\widehat{\Phi} \ge 0 \Rightarrow \Delta\Phi \le 2\,\Delta\widehat{\Phi})$
and $(\Delta\widehat{\Phi} < 0 \Rightarrow \Delta\Phi \le \Delta\widehat{\Phi})$. -/
theorem stageOneAccept_le_stageTwoAccept_gaussianObs_iff {Z Y : Type*}
    [SeminormedAddCommGroup Y] (F_hat F : Z → Y) (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η)
    (ζ_C ζ_P : Z) :
    targetRatioAcceptProb (gaussianObsLikelihood F_hat y_obs σ_η) ζ_C ζ_P ≤
        delayedAcceptanceProb (gaussianObsLikelihood F_hat y_obs σ_η)
          (gaussianObsLikelihood F y_obs σ_η) ζ_C ζ_P ↔
      (0 ≤ gaussianMisfitPotential y_obs σ_η (F_hat ζ_P) -
            gaussianMisfitPotential y_obs σ_η (F_hat ζ_C) →
          gaussianMisfitPotential y_obs σ_η (F ζ_P) -
              gaussianMisfitPotential y_obs σ_η (F ζ_C) ≤
            2 * (gaussianMisfitPotential y_obs σ_η (F_hat ζ_P) -
              gaussianMisfitPotential y_obs σ_η (F_hat ζ_C))) ∧
        (gaussianMisfitPotential y_obs σ_η (F_hat ζ_P) -
            gaussianMisfitPotential y_obs σ_η (F_hat ζ_C) < 0 →
          gaussianMisfitPotential y_obs σ_η (F ζ_P) -
              gaussianMisfitPotential y_obs σ_η (F ζ_C) ≤
            gaussianMisfitPotential y_obs σ_η (F_hat ζ_P) -
              gaussianMisfitPotential y_obs σ_η (F_hat ζ_C)) := by
  have hden_pos : 0 < 2 * σ_η ^ 2 := by positivity
  set dHat : ℝ := gaussianMisfitPotential y_obs σ_η (F_hat ζ_P) -
      gaussianMisfitPotential y_obs σ_η (F_hat ζ_C)
  set dTrue : ℝ := gaussianMisfitPotential y_obs σ_η (F ζ_P) -
      gaussianMisfitPotential y_obs σ_η (F ζ_C)
  have hdHat_mul : dHat * (2 * σ_η ^ 2) = ‖F_hat ζ_P - y_obs‖ ^ 2 - ‖F_hat ζ_C - y_obs‖ ^ 2 := by
    dsimp [dHat]
    rw [gaussianMisfitPotential_apply, gaussianMisfitPotential_apply, ← sub_div,
      div_mul_cancel₀ _ hden_pos.ne']
  rw [stageOneAccept_le_stageTwoAccept_iff
    (gaussianObsLikelihood_pos F_hat y_obs σ_η ζ_C)
    (gaussianObsLikelihood_ne_top F_hat y_obs σ_η ζ_C)
    (gaussianObsLikelihood_pos F_hat y_obs σ_η ζ_P)
    (gaussianObsLikelihood_ne_top F_hat y_obs σ_η ζ_P)
    (gaussianObsLikelihood_pos F y_obs σ_η ζ_C)
    (gaussianObsLikelihood_ne_top F y_obs σ_η ζ_C)]
  have hdiv_hat : gaussianObsLikelihood F_hat y_obs σ_η ζ_P /
      gaussianObsLikelihood F_hat y_obs σ_η ζ_C =
      ENNReal.ofReal (Real.exp (-((‖F_hat ζ_P - y_obs‖ ^ 2 - ‖F_hat ζ_C - y_obs‖ ^ 2) /
        (2 * σ_η ^ 2)))) := by
    rw [gaussianObsLikelihood_apply, gaussianObsLikelihood_apply,
      ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub, ← hdHat_mul,
      mul_div_cancel_right₀ _ hden_pos.ne']
    congr 2; dsimp [dHat]; ring
  have hdiv_hat' : ENNReal.ofReal (Real.exp (-((‖F_hat ζ_P - y_obs‖ ^ 2 -
      ‖F_hat ζ_C - y_obs‖ ^ 2) / (2 * σ_η ^ 2)))) = ENNReal.ofReal (Real.exp (-dHat)) := by
    rw [← hdHat_mul, mul_div_cancel_right₀ _ hden_pos.ne']
  rw [hdiv_hat'] at hdiv_hat
  have hdiv_true : gaussianObsLikelihood F y_obs σ_η ζ_P /
      gaussianObsLikelihood F y_obs σ_η ζ_C = ENNReal.ofReal (Real.exp (-dTrue)) := by
    rw [gaussianObsLikelihood_apply, gaussianObsLikelihood_apply,
      ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2; dsimp [dTrue]; ring
  have hsq_hat : (ENNReal.ofReal (Real.exp (-dHat))) ^ 2 =
      ENNReal.ofReal (Real.exp (-(2 * dHat))) := by
    rw [sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hle1 : ENNReal.ofReal (Real.exp (-dHat)) ≤ 1 ↔ 0 ≤ dHat := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
      Real.exp_le_one_iff, neg_nonpos]
  have hgt1 : 1 < ENNReal.ofReal (Real.exp (-dHat)) ↔ dHat < 0 := by
    rw [← not_le, hle1, not_le]
  have hcmp1 : ENNReal.ofReal (Real.exp (-(2 * dHat))) ≤ ENNReal.ofReal (Real.exp (-dTrue)) ↔
      dTrue ≤ 2 * dHat := by
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
  have hcmp2 : ENNReal.ofReal (Real.exp (-dHat)) ≤ ENNReal.ofReal (Real.exp (-dTrue)) ↔
      dTrue ≤ dHat := by
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
  rw [hdiv_hat, hdiv_true, hsq_hat, hle1, hgt1, hcmp1, hcmp2]

end SurrogateConvergenceAndAcceptance

end Papers.arxiv_2405_11179

end

end
