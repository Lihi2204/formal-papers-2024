module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyeon Kim, Joonhun Lee, Namhoon Cho,
   Sungjun Han, Wooseop Hwang, "Generalized Gaussian Temporal Difference Error for
   Uncertainty-aware Reinforcement Learning", arXiv:2408.02295 (v4),
   https://arxiv.org/abs/2408.02295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_02295.GeneralizedGaussian
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critic Objective, Risk-Averse Weighting, GGD Surrogate, and BIEV Stabilization

This module formalizes the critic training objective and numerical stabilization heuristics of
`arXiv:2408.02295v4` on canonical upstream carriers `Real.softplus`,
`ProbabilityTheory.sampleVariance`, `ProbabilityTheory.sampleExcessKurtosis`,
`ProbabilityTheory.normalizeWeights`, and `ProbabilityTheory.effectiveSampleSize`.

## Main declarations

* `betaHat`, `normalizeWeights_betaHat_le_iff`, `normalizeWeights_betaHat_lt_iff`,
  `normalizeWeights_inv_betaHat_lt_iff`: critic shape parameterization
  $\hat\beta_{t,k} = \mathrm{softplus}(Q^\beta_{t,k})$, monotone normalized risk-averse weights
  `ProbabilityTheory.normalizeWeights (betaHat (qBeta t))`, and order-reversing inverse-$\beta$
  negative control.
* `ggdSurrogateLoss`, `ggdSurrogateLoss_sub_ggdNLL`,
  `tendsto_abs_ggdSurrogateLoss_sub_ggdNLL`, `strictConvexOn_ggdSurrogateLoss_inv`:
  the implemented surrogate $\ell_{\mathrm{GGD\text{-}sur}}$, its exact and asymptotic separation
  from `ggdNLL 0 1`, and strict convexity in $r = 1 / \hat\beta$ on $(0, \infty)$.
* `biasCorrectedExcessKurtosis`, `bievMbbeDenom`, `bievCorrectedVar`:
  bias-corrected sample excess kurtosis $\hat\kappa_t$, unclipped MBBE denominator positivity for
  all $K \ge 4$ and non-constant $\delta$ (`0 < ProbabilityTheory.sampleVariance δ`), and
  $\epsilon$-floored corrected variance $\widetilde{s}_t^2$.
* `bievRawWeight`, `bivRawWeight`, `exists_stabilizer_eq_target`,
  `existsUnique_stabilizer_eq_target`: unnormalized BIEV/BIV weights, monotonicity and `atTop`
  limit $B$ of `ProbabilityTheory.effectiveSampleSize`, and intermediate-value existence and
  uniqueness of stabilizer $\xi \ge 0$.
* `ggdCriticSurrogateTerm`, `ggdCriticUnweightedTerm`, `ggdCriticInvTerm`, `bievRegTerm`,
  `criticTotalLoss`, `critic_pipeline_joint_nonvacuity`: complete critic objective $\mathcal{L}$,
  nonnegativity and scaling equivariance of BIEV regularization, and end-to-end joint instantiation.

## Source correspondence

* `main.tex` (`arXiv:2408.02295v4`):
  - Section 2.1 (`\label{eq:mai-loss}`): BIV weight `bivRawWeight`.
  - Section 3.1 (`\label{ssec:ggd}`) and Appendix D.1 (`\label{apdx:abl:raw}`): `betaHat`,
    risk-averse normalization `ProbabilityTheory.normalizeWeights (betaHat qBeta)`, and
    inverse-$\beta$ negative control.
  - Section 3.2 (`\label{ssec:biev}`, `\label{eq:biev-weight}`, `\label{eq:loss}`):
    `biasCorrectedExcessKurtosis`, `bievCorrectedVar`, `bievRawWeight`, `bievRegTerm`, and
    `criticTotalLoss`.
  - Section 3.3 (`\label{ssec:impl-stab}`): unclipped $\hat\kappa_t$ MBBE positivity for
    $K \ge 4$, $\epsilon$-floor positivity, and stabilizer existence.
  - Appendix C (`\label{apdx:impl}`, `\label{alg:ggtde}`): `ggdSurrogateLoss` and full batch
    update objective.
  - Appendix D.3 (`\label{apdx:abl:lambda}`): scaling behavior of `bievRegTerm`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2408_02295

/-! ### Softplus Parameterization and Risk-Averse Critic Weighting -/

/-- Realized critic shape parameter $\hat\beta_k = \mathrm{softplus}(Q^\beta_k)$. -/
@[expose] def betaHat {K : ℕ} (qBeta : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.softplus (qBeta k)

lemma betaHat_def {K : ℕ} (qBeta : Fin K → ℝ) :
    betaHat qBeta = fun k ↦ Real.softplus (qBeta k) := rfl

@[simp]
lemma betaHat_apply {K : ℕ} (qBeta : Fin K → ℝ) (k : Fin K) :
    betaHat qBeta k = Real.softplus (qBeta k) := rfl

/-- Every realized shape estimate $\hat\beta_k$ is strictly positive. -/
theorem betaHat_pos {K : ℕ} (qBeta : Fin K → ℝ) (k : Fin K) : 0 < betaHat qBeta k := by
  rw [betaHat_apply]
  exact Real.softplus_pos (qBeta k)

/-- Each coordinate map `qBeta ↦ betaHat qBeta k` is continuous. -/
theorem continuous_betaHat_coord {K : ℕ} (k : Fin K) :
    Continuous (fun qBeta : Fin K → ℝ ↦ betaHat qBeta k) := by
  rw [show (fun qBeta : Fin K → ℝ ↦ betaHat qBeta k) = Real.softplus ∘ fun qBeta ↦ qBeta k from
    funext fun _ ↦ rfl]
  exact Real.continuous_softplus.comp (continuous_apply k)

/-- Each coordinate map `qBeta ↦ betaHat qBeta k` is differentiable on `Fin K → ℝ`. -/
theorem differentiable_betaHat_coord {K : ℕ} (k : Fin K) :
    Differentiable ℝ (fun qBeta : Fin K → ℝ ↦ betaHat qBeta k) := by
  rw [show (fun qBeta : Fin K → ℝ ↦ betaHat qBeta k) = Real.softplus ∘ fun qBeta ↦ qBeta k from
    funext fun _ ↦ rfl]
  exact Real.differentiable_softplus.comp (differentiable_apply k)

lemma betaHat_le_iff {K : ℕ} (qBeta : Fin K → ℝ) (k j : Fin K) :
    betaHat qBeta k ≤ betaHat qBeta j ↔ qBeta k ≤ qBeta j :=
  Real.strictMono_softplus.le_iff_le

lemma betaHat_lt_iff {K : ℕ} (qBeta : Fin K → ℝ) (k j : Fin K) :
    betaHat qBeta k < betaHat qBeta j ↔ qBeta k < qBeta j :=
  Real.strictMono_softplus.lt_iff_lt

private lemma sum_pos_of_pos {K : ℕ} [NeZero K] {f : Fin K → ℝ} (hf : ∀ j, 0 < f j) :
    0 < ∑ j : Fin K, f j :=
  Finset.sum_pos (fun j _ ↦ hf j) Finset.univ_nonempty

/-- Monotone equivalence between raw critic shape outputs `qBeta` and normalized risk-averse
weights `ProbabilityTheory.normalizeWeights (betaHat qBeta)`. -/
theorem normalizeWeights_betaHat_le_iff {K : ℕ} [NeZero K] (qBeta : Fin K → ℝ) (k j : Fin K) :
    ProbabilityTheory.normalizeWeights (betaHat qBeta) k ≤
        ProbabilityTheory.normalizeWeights (betaHat qBeta) j ↔
      qBeta k ≤ qBeta j := by
  simp_rw [ProbabilityTheory.normalizeWeights_apply]
  rw [div_le_div_iff_of_pos_right (sum_pos_of_pos (betaHat_pos qBeta)), betaHat_le_iff]

/-- Strict monotone equivalence between raw critic shape outputs `qBeta` and normalized
risk-averse weights `ProbabilityTheory.normalizeWeights (betaHat qBeta)`. -/
theorem normalizeWeights_betaHat_lt_iff {K : ℕ} [NeZero K] (qBeta : Fin K → ℝ) (k j : Fin K) :
    ProbabilityTheory.normalizeWeights (betaHat qBeta) k <
        ProbabilityTheory.normalizeWeights (betaHat qBeta) j ↔
      qBeta k < qBeta j := by
  simp_rw [ProbabilityTheory.normalizeWeights_apply]
  rw [div_lt_div_iff_of_pos_right (sum_pos_of_pos (betaHat_pos qBeta)), betaHat_lt_iff]

/-- Order reversal of the inverse-$\beta$ negative control
`ProbabilityTheory.normalizeWeights (fun i ↦ (betaHat qBeta i)⁻¹)`. -/
theorem normalizeWeights_inv_betaHat_lt_iff {K : ℕ} [NeZero K] (qBeta : Fin K → ℝ) (k j : Fin K) :
    ProbabilityTheory.normalizeWeights (fun i ↦ (betaHat qBeta i)⁻¹) k <
        ProbabilityTheory.normalizeWeights (fun i ↦ (betaHat qBeta i)⁻¹) j ↔
      qBeta j < qBeta k := by
  simp_rw [ProbabilityTheory.normalizeWeights_apply]
  rw [div_lt_div_iff_of_pos_right (sum_pos_of_pos fun i ↦ inv_pos.mpr (betaHat_pos qBeta i)),
    inv_lt_inv₀ (betaHat_pos qBeta k) (betaHat_pos qBeta j), betaHat_lt_iff]

/-- Risk-averse weights and inverse-$\beta$ weights strictly reverse each other's ordering across
critics. -/
theorem normalizeWeights_betaHat_lt_iff_inv_gt {K : ℕ} [NeZero K] (qBeta : Fin K → ℝ)
    (k j : Fin K) :
    ProbabilityTheory.normalizeWeights (betaHat qBeta) k <
        ProbabilityTheory.normalizeWeights (betaHat qBeta) j ↔
      ProbabilityTheory.normalizeWeights (fun i ↦ (betaHat qBeta i)⁻¹) j <
        ProbabilityTheory.normalizeWeights (fun i ↦ (betaHat qBeta i)⁻¹) k :=
  (normalizeWeights_betaHat_lt_iff qBeta k j).trans
    (normalizeWeights_inv_betaHat_lt_iff qBeta j k).symm

/-! ### GGD Surrogate Loss, NLL Comparison, and Strict Convexity in `1 / β` -/

/-- Implemented online GGD surrogate loss
$\ell_{\mathrm{GGD\text{-}sur}}(\delta, \hat\beta) = |\delta|\hat\beta - \log\hat\beta +
\log\Gamma(1/\hat\beta)$. -/
@[expose] def ggdSurrogateLoss (δ bHat : ℝ) : ℝ :=
  |δ| * bHat - Real.log bHat + Real.log (Real.Gamma (1 / bHat))

lemma ggdSurrogateLoss_def (δ bHat : ℝ) :
    ggdSurrogateLoss δ bHat = |δ| * bHat - Real.log bHat + Real.log (Real.Gamma (1 / bHat)) :=
  rfl

@[simp]
lemma ggdSurrogateLoss_neg (δ bHat : ℝ) :
    ggdSurrogateLoss (-δ) bHat = ggdSurrogateLoss δ bHat := by
  simp only [ggdSurrogateLoss_def, abs_neg]

/-- Exact algebraic difference between `ggdSurrogateLoss δ bHat` and the unit-scale exact GGD
NLL (minus $\log 2$) for every `bHat > 0`. -/
theorem ggdSurrogateLoss_sub_ggdNLL (δ : ℝ) {bHat : ℝ} (hb : 0 < bHat) :
    ggdSurrogateLoss δ bHat - (ggdNLL 0 1 bHat δ - Real.log 2) = |δ| * bHat - |δ| ^ bHat := by
  rw [ggdSurrogateLoss_def, ggdNLL_zero_one hb δ]
  ring

/-- Equality holds at the Laplace shape parameter `bHat = 1` for every residual `δ`. -/
theorem ggdSurrogateLoss_eq_ggdNLL_of_one (δ : ℝ) :
    ggdSurrogateLoss δ 1 = ggdNLL 0 1 1 δ - Real.log 2 := by
  have h := ggdSurrogateLoss_sub_ggdNLL δ zero_lt_one
  simp only [mul_one, Real.rpow_one, sub_self] at h
  linarith

/-- Equality holds at zero residual `δ = 0` for every positive `bHat`. -/
theorem ggdSurrogateLoss_eq_ggdNLL_of_zero {bHat : ℝ} (hb : 0 < bHat) :
    ggdSurrogateLoss 0 bHat = ggdNLL 0 1 bHat 0 - Real.log 2 := by
  have h := ggdSurrogateLoss_sub_ggdNLL 0 hb
  simp only [abs_zero, zero_mul, Real.zero_rpow hb.ne', sub_self] at h
  linarith

/-- Whenever `|δ| = 1` and `bHat ≠ 1` (`0 < bHat`), `ggdSurrogateLoss` strictly differs from
`ggdNLL 0 1 bHat δ - Real.log 2`. -/
theorem ggdSurrogateLoss_ne_ggdNLL_of_abs_eq_one {δ bHat : ℝ} (hδ : |δ| = 1)
    (hb_pos : 0 < bHat) (hb_ne : bHat ≠ 1) :
    ggdSurrogateLoss δ bHat ≠ ggdNLL 0 1 bHat δ - Real.log 2 := by
  intro heq
  have hsub := ggdSurrogateLoss_sub_ggdNLL δ hb_pos
  rw [heq, sub_self, hδ, one_mul, Real.one_rpow] at hsub
  exact hb_ne (by linarith)

/-- Concrete non-equivalence at `(δ, bHat) = (2, 3)` and `(3, 2)`. -/
theorem ggdSurrogateLoss_ne_ggdNLL_witnesses :
    ggdSurrogateLoss 2 3 ≠ ggdNLL 0 1 3 2 - Real.log 2 ∧
      ggdSurrogateLoss 3 2 ≠ ggdNLL 0 1 2 3 - Real.log 2 := by
  constructor
  · intro heq
    have hsub := ggdSurrogateLoss_sub_ggdNLL 2 (by norm_num : (0 : ℝ) < 3)
    rw [heq, sub_self] at hsub
    norm_num at hsub
  · intro heq
    have hsub := ggdSurrogateLoss_sub_ggdNLL 3 (by norm_num : (0 : ℝ) < 2)
    rw [heq, sub_self] at hsub
    norm_num at hsub

/-- For every `bHat > 0` with `bHat ≠ 1`, the absolute discrepancy between `ggdSurrogateLoss` and
`ggdNLL 0 1 bHat δ - Real.log 2` diverges to `+∞` as `δ → +∞`. -/
theorem tendsto_abs_ggdSurrogateLoss_sub_ggdNLL {bHat : ℝ} (hb_pos : 0 < bHat)
    (hb_ne : bHat ≠ 1) :
    Tendsto (fun δ : ℝ ↦ |ggdSurrogateLoss δ bHat - (ggdNLL 0 1 bHat δ - Real.log 2)|)
      atTop atTop := by
  have hev : (fun δ : ℝ ↦ |ggdSurrogateLoss δ bHat - (ggdNLL 0 1 bHat δ - Real.log 2)|) =ᶠ[atTop]
      fun δ : ℝ ↦ |δ * bHat - δ ^ bHat| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    rw [ggdSurrogateLoss_sub_ggdNLL δ hb_pos, abs_of_pos hδ]
  refine Tendsto.congr' hev.symm ?_
  rcases lt_or_gt_of_ne hb_ne with hb_lt | hb_gt
  · have hlim : Tendsto (fun δ : ℝ ↦ bHat - δ ^ (bHat - 1)) atTop (𝓝 bHat) := by
      have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (bHat - 1)) atTop (𝓝 0) := by
        have hsub : bHat - 1 = -(1 - bHat) := by ring
        simp_rw [hsub]
        exact tendsto_rpow_neg_atTop (by linarith)
      simpa using tendsto_const_nhds.sub h0
    have hmul : Tendsto (fun δ : ℝ ↦ δ * (bHat - δ ^ (bHat - 1))) atTop atTop :=
      tendsto_id.atTop_mul_pos hb_pos hlim
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hmul.eventually (eventually_gt_atTop (0 : ℝ))] with δ hδ hpos
    have hpow : δ * δ ^ (bHat - 1) = δ ^ bHat := by
      rw [← Real.rpow_one_add' hδ.le (by linarith : 1 + (bHat - 1) ≠ 0)]
      ring_nf
    have hfact : δ * (bHat - δ ^ (bHat - 1)) = δ * bHat - δ ^ bHat := by
      rw [mul_sub, hpow]
    rw [hfact, abs_of_pos (hfact ▸ hpos)]
  · have hlim : Tendsto (fun δ : ℝ ↦ δ ^ (bHat - 1) - bHat) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (tendsto_rpow_atTop (by linarith : 0 < bHat - 1)).atTop_add
          (tendsto_const_nhds (x := -bHat))
    have hmul : Tendsto (fun δ : ℝ ↦ δ * (δ ^ (bHat - 1) - bHat)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ hlim
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hmul.eventually (eventually_gt_atTop (0 : ℝ))] with δ hδ hpos
    have hpow : δ * δ ^ (bHat - 1) = δ ^ bHat := by
      rw [← Real.rpow_one_add' hδ.le (by linarith : 1 + (bHat - 1) ≠ 0)]
      ring_nf
    have hfact : δ * (δ ^ (bHat - 1) - bHat) = δ ^ bHat - δ * bHat := by
      rw [mul_sub, hpow]
    rw [hfact, abs_sub_comm, abs_of_pos (hfact ▸ hpos)]

/-- On `(0, ∞)` in the inverse-shape parameter `r = 1 / bHat`, `ggdSurrogateLoss δ (1 / r)` equals
`|δ| * r⁻¹ + Real.log (Real.Gamma (r + 1))`. -/
theorem ggdSurrogateLoss_inv_eq (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    ggdSurrogateLoss δ (1 / r) = |δ| * r⁻¹ + Real.log (Real.Gamma (r + 1)) := by
  have hΓ : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  rw [ggdSurrogateLoss_def, one_div, one_div, inv_inv, Real.log_inv, sub_neg_eq_add,
    Real.Gamma_add_one hr.ne', Real.log_mul hr.ne' hΓ.ne']
  ring

private lemma add_one_ne_neg_nat {r : ℝ} (hr : 0 < r) (m : ℕ) : r + 1 ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_one_add_nat_ne_zero {r : ℝ} (hr : 0 < r) (k : ℕ) : r + 1 + k ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma gInv_continuousOn (δ : ℝ) :
    ContinuousOn (fun r : ℝ ↦ |δ| * r⁻¹ + (Real.log ∘ Real.Gamma) (r + 1)) (Ioi 0) := by
  intro r (hr : 0 < r)
  have h1 : ContinuousAt (fun x : ℝ ↦ |δ| * x⁻¹) r :=
    continuousAt_const.mul (continuousAt_inv₀ hr.ne')
  have h2 : ContinuousAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) (x + 1)) r := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1)))
        (Real.digamma (r + 1)) r := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat hr)).comp r
          ((hasDerivAt_id' r).add_const 1)
    exact hd.continuousAt
  exact (h1.add h2).continuousWithinAt

/-- Continuity of `r ↦ ggdSurrogateLoss δ (1 / r)` on `(0, ∞)`. -/
theorem continuousOn_ggdSurrogateLoss_inv (δ : ℝ) :
    ContinuousOn (fun r : ℝ ↦ ggdSurrogateLoss δ (1 / r)) (Ioi 0) := by
  refine (gInv_continuousOn δ).congr fun r (hr : 0 < r) ↦ ?_
  exact ggdSurrogateLoss_inv_eq δ hr

/-- Derivative of `r ↦ ggdSurrogateLoss δ (1 / r)` on `(0, ∞)`:
`-|δ| / r ^ 2 + Real.digamma (r + 1)`. -/
theorem hasDerivAt_ggdSurrogateLoss_inv (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ ggdSurrogateLoss δ (1 / x))
      (-|δ| / r ^ 2 + Real.digamma (r + 1)) r := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ |δ| * x⁻¹) (-|δ| / r ^ 2) r := by
    have hi := (hasDerivAt_inv hr.ne').const_mul |δ|
    refine hi.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1)))
      (Real.digamma (r + 1)) r := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat hr)).comp r
        ((hasDerivAt_id' r).add_const 1)
  refine (hd1.add hd2).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
  exact ggdSurrogateLoss_inv_eq δ hx

/-- Strict convexity of the surrogate loss `r ↦ ggdSurrogateLoss δ (1 / r)` on `(0, ∞)` in the
inverse-shape parameterization `r = 1 / bHat`. -/
theorem strictConvexOn_ggdSurrogateLoss_inv (δ : ℝ) :
    StrictConvexOn ℝ (Ioi 0) (fun r : ℝ ↦ ggdSurrogateLoss δ (1 / r)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) (continuousOn_ggdSurrogateLoss_inv δ)
    fun r (hr : 0 < r) ↦ ?_
  have hev_deriv : deriv (fun x : ℝ ↦ ggdSurrogateLoss δ (1 / x)) =ᶠ[𝓝 r]
      fun x : ℝ ↦ -|δ| / x ^ 2 + Real.digamma (x + 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_ggdSurrogateLoss_inv δ hx).deriv
  have hd_pow : HasDerivAt (fun x : ℝ ↦ -|δ| / x ^ 2) (2 * |δ| / r ^ 3) r := by
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).congr_deriv (by ring)
    have hmul := hinv.const_mul (-|δ|)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · field_simp [hr.ne']
  have hd_dig : HasDerivAt (fun x : ℝ ↦ Real.digamma (x + 1)) (Real.polygamma 1 (r + 1)) r := by
    have hd0 : HasDerivAt Real.digamma (Real.polygamma 1 (r + 1)) (r + 1) := by
      rw [Real.polygamma_one, ← funext Real.polygamma_zero]
      exact (Real.differentiableAt_polygamma 0 (add_one_add_nat_ne_zero hr)).hasDerivAt
    have hcomp := hd0.comp r ((hasDerivAt_id' r).add_const 1)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hd2 : HasDerivAt (deriv (fun x : ℝ ↦ ggdSurrogateLoss δ (1 / x)))
      (2 * |δ| / r ^ 3 + Real.polygamma 1 (r + 1)) r :=
    (hd_pow.add hd_dig).congr_of_eventuallyEq hev_deriv
  have hpoly : 0 < Real.polygamma 1 (r + 1) := by
    have h := Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl (by linarith : 0 < r + 1)
    simpa using h
  change 0 < deriv (deriv (fun x : ℝ ↦ ggdSurrogateLoss δ (1 / x))) r
  rw [hd2.deriv]
  have hterm : 0 ≤ 2 * |δ| / r ^ 3 := by positivity
  linarith

/-! ### Bias-Corrected Kurtosis, Unclipped MBBE Positivity, and Floored Variance -/

/-- Bias-corrected sample excess kurtosis
$G_2 = \frac{K - 1}{(K - 2)(K - 3)}((K + 1)\gamma_2 + 6)$
expressed via canonical `ProbabilityTheory.sampleExcessKurtosis`. -/
@[expose] def biasCorrectedExcessKurtosis {K : ℕ} (δ : Fin K → ℝ) : ℝ :=
  (((K : ℝ) - 1) / (((K : ℝ) - 2) * ((K : ℝ) - 3))) *
    (((K : ℝ) + 1) * ProbabilityTheory.sampleExcessKurtosis δ + 6)

lemma biasCorrectedExcessKurtosis_def {K : ℕ} (δ : Fin K → ℝ) :
    biasCorrectedExcessKurtosis δ =
      (((K : ℝ) - 1) / (((K : ℝ) - 2) * ((K : ℝ) - 3))) *
        (((K : ℝ) + 1) * ProbabilityTheory.sampleExcessKurtosis δ + 6) := rfl

@[simp]
lemma biasCorrectedExcessKurtosis_add_const {K : ℕ} (δ : Fin K → ℝ) (c : ℝ) :
    biasCorrectedExcessKurtosis (fun k ↦ δ k + c) = biasCorrectedExcessKurtosis δ := by
  simp only [biasCorrectedExcessKurtosis_def, ProbabilityTheory.sampleExcessKurtosis_add_const]

theorem biasCorrectedExcessKurtosis_const_mul {K : ℕ} {c : ℝ} (hc : c ≠ 0) (δ : Fin K → ℝ) :
    biasCorrectedExcessKurtosis (fun k ↦ c * δ k) = biasCorrectedExcessKurtosis δ := by
  simp only [biasCorrectedExcessKurtosis_def,
    ProbabilityTheory.sampleExcessKurtosis_const_mul hc]

/-- Unclipped MBBE multiplicative denominator $\hat\kappa_t / K + (K + 1) / (K - 1)$. -/
@[expose] def bievMbbeDenom {K : ℕ} (δ : Fin K → ℝ) : ℝ :=
  biasCorrectedExcessKurtosis δ / (K : ℝ) + ((K : ℝ) + 1) / ((K : ℝ) - 1)

lemma bievMbbeDenom_def {K : ℕ} (δ : Fin K → ℝ) :
    bievMbbeDenom δ =
      biasCorrectedExcessKurtosis δ / (K : ℝ) + ((K : ℝ) + 1) / ((K : ℝ) - 1) := rfl

/-- Universal lower bound on the bias-corrected sample excess kurtosis for all $K \ge 4$ and
non-constant TD-error ensembles (`0 < ProbabilityTheory.sampleVariance δ`). -/
theorem neg_two_mul_le_biasCorrectedExcessKurtosis {K : ℕ} (hK : 4 ≤ K) {δ : Fin K → ℝ}
    (hvar : 0 < ProbabilityTheory.sampleVariance δ) :
    -(2 * ((K : ℝ) - 1) / ((K : ℝ) - 3)) ≤ biasCorrectedExcessKurtosis δ := by
  have hk2 : -2 ≤ ProbabilityTheory.sampleExcessKurtosis δ :=
    ProbabilityTheory.neg_two_le_sampleExcessKurtosis hvar
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hK2 : (0 : ℝ) < (K : ℝ) - 2 := by linarith
  have hK3 : (0 : ℝ) < (K : ℝ) - 3 := by linarith
  have hpref : 0 ≤ ((K : ℝ) - 1) / (((K : ℝ) - 2) * ((K : ℝ) - 3)) := by positivity
  have hid : (((K : ℝ) - 1) / (((K : ℝ) - 2) * ((K : ℝ) - 3))) *
      (((K : ℝ) + 1) * (-2) + 6) = -(2 * ((K : ℝ) - 1) / ((K : ℝ) - 3)) := by
    field_simp [hK2.ne', hK3.ne']
    ring
  rw [← hid, biasCorrectedExcessKurtosis_def]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hpref

/-- Sharp rational lower bound on the unclipped MBBE denominator for all $K \ge 4$ and
non-constant $\delta$. -/
theorem bievMbbeDenom_lower_bound {K : ℕ} (hK : 4 ≤ K) {δ : Fin K → ℝ}
    (hvar : 0 < ProbabilityTheory.sampleVariance δ) :
    ((K : ℝ) ^ 3 - 4 * (K : ℝ) ^ 2 + (K : ℝ) - 2) /
        ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 3)) ≤
      bievMbbeDenom δ := by
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hlb := neg_two_mul_le_biasCorrectedExcessKurtosis hK hvar
  have hid : -(2 * ((K : ℝ) - 1) / ((K : ℝ) - 3)) / (K : ℝ) + ((K : ℝ) + 1) / ((K : ℝ) - 1) =
      ((K : ℝ) ^ 3 - 4 * (K : ℝ) ^ 2 + (K : ℝ) - 2) /
        ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 3)) := by
    have h0 : (K : ℝ) ≠ 0 := by linarith
    have h1 : (K : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (K : ℝ) - 3 ≠ 0 := by linarith
    field_simp [h0, h1, h3]
    ring
  rw [← hid, bievMbbeDenom_def]
  gcongr

/-- Explicit positive lower bound `2 / (K * (K - 1) * (K - 3)) ≤ bievMbbeDenom δ` for all
$K \ge 4$ and non-constant $\delta$. -/
theorem two_div_le_bievMbbeDenom {K : ℕ} (hK : 4 ≤ K) {δ : Fin K → ℝ}
    (hvar : 0 < ProbabilityTheory.sampleVariance δ) :
    2 / ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 3)) ≤ bievMbbeDenom δ := by
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hK3 : (0 : ℝ) < (K : ℝ) - 3 := by linarith
  have hnum : (2 : ℝ) ≤ (K : ℝ) ^ 3 - 4 * (K : ℝ) ^ 2 + (K : ℝ) - 2 := by
    have hfac : (K : ℝ) ^ 3 - 4 * (K : ℝ) ^ 2 + (K : ℝ) - 2 =
        ((K : ℝ) - 4) * (K : ℝ) ^ 2 + ((K : ℝ) - 2) := by ring
    rw [hfac]
    nlinarith [sq_nonneg (K : ℝ)]
  refine le_trans ?_ (bievMbbeDenom_lower_bound hK hvar)
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Unclipped MBBE denominator positivity (`ssec:impl-stab`): without clipping $\hat\kappa_t$,
$\hat\kappa_t / K + (K + 1)/(K - 1) > 0$ holds unconditionally for every $K \ge 4$ and every
non-constant TD-error ensemble $\delta$. -/
theorem bievMbbeDenom_pos {K : ℕ} (hK : 4 ≤ K) {δ : Fin K → ℝ}
    (hvar : 0 < ProbabilityTheory.sampleVariance δ) :
    0 < bievMbbeDenom δ := by
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hK3 : (0 : ℝ) < (K : ℝ) - 3 := by linarith
  have hpos : 0 < 2 / ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 3)) := by positivity
  exact hpos.trans_le (two_div_le_bievMbbeDenom hK hvar)

/-- Specialization to the paper's ensemble size $K = 5$: `7 / 10 ≤ bievMbbeDenom δ` for every
non-constant 5-critic TD-error ensemble. -/
theorem bievMbbeDenom_fin_five_ge {δ : Fin 5 → ℝ}
    (hvar : 0 < ProbabilityTheory.sampleVariance δ) :
    (7 : ℝ) / 10 ≤ bievMbbeDenom δ := by
  have h := bievMbbeDenom_lower_bound (K := 5) (by omega) hvar
  norm_num at h
  exact h

/-- Floored MBBE-inspired corrected variance $\widetilde{s}_t^2 = \max\{\epsilon,
(\hat\kappa_t / K + (K + 1)/(K - 1))^{-1} v_t\}$, using `ProbabilityTheory.sampleVariance δ`
for $v_t$. -/
@[expose] def bievCorrectedVar {K : ℕ} (ε : ℝ) (δ : Fin K → ℝ) : ℝ :=
  max ε ((bievMbbeDenom δ)⁻¹ * ProbabilityTheory.sampleVariance δ)

lemma bievCorrectedVar_def {K : ℕ} (ε : ℝ) (δ : Fin K → ℝ) :
    bievCorrectedVar ε δ =
      max ε ((bievMbbeDenom δ)⁻¹ * ProbabilityTheory.sampleVariance δ) := rfl

/-- The floor $\epsilon$ always bounds `bievCorrectedVar` from below. -/
theorem le_bievCorrectedVar {K : ℕ} (ε : ℝ) (δ : Fin K → ℝ) : ε ≤ bievCorrectedVar ε δ :=
  le_max_left _ _

/-- Strict positivity of `bievCorrectedVar` for every positive floor $\epsilon > 0$. -/
theorem bievCorrectedVar_pos {K : ℕ} {ε : ℝ} (hε : 0 < ε) (δ : Fin K → ℝ) :
    0 < bievCorrectedVar ε δ :=
  hε.trans_le (le_bievCorrectedVar ε δ)

/-- For constant TD-error ensembles (`ProbabilityTheory.sampleVariance δ = 0`) and nonnegative
floor $\epsilon \ge 0$, `bievCorrectedVar` reduces cleanly to the floor $\epsilon$. -/
theorem bievCorrectedVar_of_sampleVariance_eq_zero {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {δ : Fin K → ℝ}
    (h0 : ProbabilityTheory.sampleVariance δ = 0) : bievCorrectedVar ε δ = ε := by
  rw [bievCorrectedVar_def, h0, mul_zero, max_eq_left hε]

@[simp]
lemma bievCorrectedVar_add_const {K : ℕ} (ε : ℝ) (δ : Fin K → ℝ) (c : ℝ) :
    bievCorrectedVar ε (fun k ↦ δ k + c) = bievCorrectedVar ε δ := by
  simp only [bievCorrectedVar_def, bievMbbeDenom_def, biasCorrectedExcessKurtosis_add_const,
    ProbabilityTheory.sampleVariance_add_const]

/-- Quadratic scaling equivariance of `bievCorrectedVar` when the floor scales by $c^2$. -/
theorem bievCorrectedVar_const_mul {K : ℕ} (ε : ℝ) {c : ℝ} (hc : c ≠ 0) (δ : Fin K → ℝ) :
    bievCorrectedVar (c ^ 2 * ε) (fun k ↦ c * δ k) = c ^ 2 * bievCorrectedVar ε δ := by
  simp only [bievCorrectedVar_def, bievMbbeDenom_def, biasCorrectedExcessKurtosis_const_mul hc,
    ProbabilityTheory.sampleVariance_const_mul]
  rw [show (biasCorrectedExcessKurtosis δ / (K : ℝ) + ((K : ℝ) + 1) / ((K : ℝ) - 1))⁻¹ *
      (c ^ 2 * ProbabilityTheory.sampleVariance δ) =
      c ^ 2 * ((biasCorrectedExcessKurtosis δ / (K : ℝ) +
        ((K : ℝ) + 1) / ((K : ℝ) - 1))⁻¹ * ProbabilityTheory.sampleVariance δ) by ring,
    ← mul_max_of_nonneg _ _ (sq_nonneg c)]

/-- Constant-ensemble guard witness ($K = 4$, $\delta = 0$): totalized kurtosis makes the
unclipped denominator negative (`-41 / 24`), yet `bievCorrectedVar ε δ = ε > 0` by flooring. -/
theorem exists_fin_four_const_bievMbbeDenom_neg :
    let δ : Fin 4 → ℝ := 0
    ProbabilityTheory.sampleVariance δ = 0 ∧ bievMbbeDenom δ = -41 / 24 ∧
      ∀ {ε : ℝ}, 0 < ε → bievCorrectedVar ε δ = ε := by
  intro δ
  have hv : ProbabilityTheory.sampleVariance δ = 0 := ProbabilityTheory.sampleVariance_const 0
  have hk : ProbabilityTheory.sampleExcessKurtosis δ = -3 :=
    ProbabilityTheory.sampleExcessKurtosis_of_variance_eq_zero hv
  refine ⟨hv, ?_, fun hε ↦ bievCorrectedVar_of_sampleVariance_eq_zero hε.le hv⟩
  rw [bievMbbeDenom_def, biasCorrectedExcessKurtosis_def, hk]
  norm_num

/-- Sharp attainment witness at $K = 4$: $\delta = (-1, -1, 1, 1)$ attains exact lower bound
`bievMbbeDenom δ = 1 / 6`. -/
theorem bievMbbeDenom_fin_four_sharp :
    let δ : Fin 4 → ℝ := ![-1, -1, 1, 1]
    0 < ProbabilityTheory.sampleVariance δ ∧ bievMbbeDenom δ = 1 / 6 := by
  intro δ
  have hmean : ProbabilityTheory.sampleMean δ = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [δ]
  have hm2 : ProbabilityTheory.sampleVariance δ = 1 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hmean,
      Fin.sum_univ_four, Fintype.card_fin]
    norm_num [δ]
  have hm4 : ProbabilityTheory.sampleCentralMoment 4 δ = 1 := by
    rw [ProbabilityTheory.sampleCentralMoment_def, hmean, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [δ]
  have hpos : 0 < ProbabilityTheory.sampleVariance δ := by rw [hm2]; norm_num
  refine ⟨hpos, ?_⟩
  rw [bievMbbeDenom_def, biasCorrectedExcessKurtosis_def,
    ProbabilityTheory.sampleExcessKurtosis_def, hm4, hm2]
  norm_num

/-- Joint non-vacuity witness at the paper's ensemble size $K = 5$: `![-2, -1, 0, 1, 2]` has
positive variance and satisfies `7 / 10 ≤ bievMbbeDenom`. -/
theorem bievMbbeDenom_fin_five_witness :
    let δ : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
    0 < ProbabilityTheory.sampleVariance δ ∧ (7 : ℝ) / 10 ≤ bievMbbeDenom δ := by
  intro δ
  have hvar : 0 < ProbabilityTheory.sampleVariance δ :=
    (ProbabilityTheory.sampleVariance_pos_iff δ).mpr ⟨0, 1, by norm_num [δ]⟩
  exact ⟨hvar, bievMbbeDenom_fin_five_ge hvar⟩

/-! ### BIEV Weights, Effective Batch Size, Stabilizer Existence, and BIV Weight -/

/-- Unnormalized BIEV weight $u_t = (\widetilde{s}_t^2 + \xi)^{-1}$. -/
@[expose] def bievRawWeight (sSq ξ : ℝ) : ℝ :=
  (sSq + ξ)⁻¹

lemma bievRawWeight_def (sSq ξ : ℝ) : bievRawWeight sSq ξ = (sSq + ξ)⁻¹ := rfl

/-- Unnormalized BIV weight $\omega^{\mathrm{BIV}}_t = (\gamma^2 \mathbb{V}[Q^\mu_t] + \xi)^{-1}$
from Section 2.1 (`eq:mai-loss`). -/
@[expose] def bivRawWeight (γ vQ ξ : ℝ) : ℝ :=
  (γ ^ 2 * vQ + ξ)⁻¹

lemma bivRawWeight_def (γ vQ ξ : ℝ) : bivRawWeight γ vQ ξ = (γ ^ 2 * vQ + ξ)⁻¹ := rfl

theorem bivRawWeight_eq_bievRawWeight (γ vQ ξ : ℝ) :
    bivRawWeight γ vQ ξ = bievRawWeight (γ ^ 2 * vQ) ξ := rfl

theorem bievRawWeight_pos {sSq ξ : ℝ} (h : 0 < sSq + ξ) : 0 < bievRawWeight sSq ξ := by
  rw [bievRawWeight_def]
  exact inv_pos.mpr h

/-- Normalized BIEV weights `ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ)`
antitone-order transition variances: smaller $\widetilde{s}_t^2$ receives larger normalized weight.
-/
theorem normalizeWeights_bievRawWeight_le_iff {B : ℕ} [NeZero B] {sSq : Fin B → ℝ} {ξ : ℝ}
    (hs : ∀ τ, 0 < sSq τ + ξ) (t₁ t₂ : Fin B) :
    ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t₁ ≤
        ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t₂ ↔
      sSq t₂ ≤ sSq t₁ := by
  simp_rw [ProbabilityTheory.normalizeWeights_apply]
  rw [div_le_div_iff_of_pos_right (sum_pos_of_pos fun τ ↦ bievRawWeight_pos (hs τ)),
    bievRawWeight_def, bievRawWeight_def, inv_le_inv₀ (hs t₁) (hs t₂)]
  exact add_le_add_iff_right ξ

/-- Scale invariance of normalized BIEV weights under simultaneous scaling `(c^2 • sSq, c^2 * ξ)`
for `c ≠ 0`. -/
theorem normalizeWeights_bievRawWeight_const_mul_sq {B : ℕ} {c : ℝ} (hc : c ≠ 0)
    (sSq : Fin B → ℝ) (ξ : ℝ) (t : Fin B) :
    ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (c ^ 2 * sSq τ) (c ^ 2 * ξ)) t =
      ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hraw (τ : Fin B) :
      bievRawWeight (c ^ 2 * sSq τ) (c ^ 2 * ξ) = (c ^ 2)⁻¹ * bievRawWeight (sSq τ) ξ := by
    rw [bievRawWeight_def, bievRawWeight_def, ← mul_add, mul_inv]
  simp_rw [ProbabilityTheory.normalizeWeights_apply, hraw, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (inv_ne_zero hc2)]

/-- Quotient form of Kish's effective batch size `ProbabilityTheory.effectiveSampleSize`:
`effectiveSampleSize (normalizeWeights u) = (∑ t, u t) ^ 2 / ∑ t, u t ^ 2`. -/
theorem effectiveSampleSize_bievRawWeight_eq_sq_sum_div {B : ℕ} [NeZero B] {sSq : Fin B → ℝ} {ξ : ℝ}
    (hs : ∀ t, 0 < sSq t + ξ) :
    ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)) =
      (∑ t : Fin B, bievRawWeight (sSq t) ξ) ^ 2 /
        ∑ t : Fin B, bievRawWeight (sSq t) ξ ^ 2 := by
  set S : ℝ := ∑ τ : Fin B, bievRawWeight (sSq τ) ξ
  have hS : 0 < S := sum_pos_of_pos fun τ ↦ bievRawWeight_pos (hs τ)
  rw [ProbabilityTheory.effectiveSampleSize_apply]
  have hsum :
      ∑ t : Fin B,
          ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t ^ 2 =
        (∑ t : Fin B, bievRawWeight (sSq t) ξ ^ 2) / S ^ 2 := by
    simp_rw [ProbabilityTheory.normalizeWeights_apply, div_pow, ← Finset.sum_div]
    rfl
  rw [hsum, inv_div]

/-- Edge-case sharpness for `B = 2`: with positive variances, Kish's effective sample size is
strictly greater than `1 = B - 1`, so `n_eff(0) ≤ B - 1` requires `B ≥ 3`. -/
theorem one_lt_effectiveSampleSize_bievRawWeight_of_two {sSq : Fin 2 → ℝ} {ξ : ℝ}
    (hs : ∀ t, 0 < sSq t + ξ) :
    1 < ProbabilityTheory.effectiveSampleSize
      (ProbabilityTheory.normalizeWeights (fun t : Fin 2 ↦ bievRawWeight (sSq t) ξ)) := by
  let w := ProbabilityTheory.normalizeWeights (fun t : Fin 2 ↦ bievRawWeight (sSq t) ξ)
  have hsum_ne : ∑ t : Fin 2, bievRawWeight (sSq t) ξ ≠ 0 :=
    (sum_pos_of_pos fun t ↦ bievRawWeight_pos (hs t)).ne'
  have hsum : w 0 + w 1 = 1 := by
    simpa [w, Fin.sum_univ_two] using ProbabilityTheory.sum_normalizeWeights_eq_one hsum_ne
  have hw0 : 0 < w 0 := ProbabilityTheory.normalizeWeights_pos (fun t ↦ bievRawWeight_pos (hs t)) 0
  have hw1 : 0 < w 1 := ProbabilityTheory.normalizeWeights_pos (fun t ↦ bievRawWeight_pos (hs t)) 1
  have hsq : w 0 ^ 2 + w 1 ^ 2 < 1 := by nlinarith
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by positivity
  rw [ProbabilityTheory.effectiveSampleSize_apply, Fin.sum_univ_two]
  exact (one_lt_inv₀ hpos).mpr hsq

/-- Continuity of normalized BIEV weights in $\xi \ge 0$ when all transition variances are
positive. -/
theorem continuousOn_normalizeWeights_bievRawWeight_Ici {B : ℕ} [NeZero B] {sSq : Fin B → ℝ}
    (hs : ∀ t, 0 < sSq t) (t : Fin B) :
    ContinuousOn
      (fun ξ ↦ ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t)
      (Ici 0) := by
  simp_rw [ProbabilityTheory.normalizeWeights_apply, bievRawWeight_def]
  have hnum : ContinuousOn (fun ξ : ℝ ↦ (sSq t + ξ)⁻¹) (Ici 0) := by
    intro ξ (hξ : 0 ≤ ξ)
    exact ((continuous_const.add continuous_id).continuousAt.inv₀
      (by dsimp; linarith [hs t])).continuousWithinAt
  have hden : ContinuousOn (fun ξ : ℝ ↦ ∑ τ : Fin B, (sSq τ + ξ)⁻¹) (Ici 0) := by
    refine continuousOn_finsetSum Finset.univ fun τ _ ξ (hξ : 0 ≤ ξ) ↦ ?_
    exact ((continuous_const.add continuous_id).continuousAt.inv₀
      (by dsimp; linarith [hs τ])).continuousWithinAt
  refine hnum.div hden fun ξ (hξ : 0 ≤ ξ) ↦ ?_
  exact (sum_pos_of_pos fun τ ↦ bievRawWeight_pos (by linarith [hs τ])).ne'

/-- Continuity of `ξ ↦ effectiveSampleSize (normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ))`
on `[0, ∞)` when all transition variances are positive. -/
theorem continuousOn_effectiveSampleSize_bievRawWeight_Ici {B : ℕ} [NeZero B] {sSq : Fin B → ℝ}
    (hs : ∀ t, 0 < sSq t) :
    ContinuousOn
      (fun ξ ↦ ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)))
      (Ici 0) := by
  simp_rw [ProbabilityTheory.effectiveSampleSize_apply]
  have hsum :
      ContinuousOn
        (fun ξ ↦ ∑ t : Fin B,
          ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t ^ 2)
        (Ici 0) :=
    continuousOn_finsetSum Finset.univ fun t _ ↦
      (continuousOn_normalizeWeights_bievRawWeight_Ici hs t).pow 2
  refine hsum.inv₀ fun ξ (hξ : 0 ≤ ξ) ↦ ?_
  have hpos : ∀ t, 0 < sSq t + ξ := fun t ↦ by linarith [hs t]
  exact (sum_pos_of_pos fun t ↦
    sq_pos_of_pos (ProbabilityTheory.normalizeWeights_pos
      (fun τ ↦ bievRawWeight_pos (hpos τ)) t)).ne'

private lemma tendsto_mul_bievRawWeight_atTop (sSq_t : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ξ * bievRawWeight sSq_t ξ) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun ξ : ℝ ↦ 1 / (sSq_t / ξ + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun ξ : ℝ ↦ sSq_t / ξ + 1) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [one_div, inv_one] using h0.inv₀ one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (|sSq_t|)] with ξ hξ hbig
  have hadd : sSq_t + ξ ≠ 0 := by linarith [abs_nonneg sSq_t, neg_abs_le sSq_t]
  rw [bievRawWeight_def]
  field_simp [hξ.ne', hadd]

/-- As the stabilizer $\xi \to +\infty$, every normalized BIEV weight approaches the uniform
weight $B^{-1}$. -/
theorem tendsto_normalizeWeights_bievRawWeight_atTop {B : ℕ} [NeZero B] (sSq : Fin B → ℝ)
    (t : Fin B) :
    Tendsto
      (fun ξ ↦ ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t)
      atTop (𝓝 ((B : ℝ)⁻¹)) := by
  have hden : Tendsto (fun ξ : ℝ ↦ ∑ τ : Fin B, ξ * bievRawWeight (sSq τ) ξ) atTop
      (𝓝 (B : ℝ)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin B))
      fun τ _ ↦ tendsto_mul_bievRawWeight_atTop (sSq τ)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hq : Tendsto (fun ξ : ℝ ↦
      (ξ * bievRawWeight (sSq t) ξ) / ∑ τ : Fin B, ξ * bievRawWeight (sSq τ) ξ)
      atTop (𝓝 (1 / (B : ℝ))) :=
    (tendsto_mul_bievRawWeight_atTop (sSq t)).div hden hB
  rw [one_div] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  rw [← Finset.mul_sum, ProbabilityTheory.normalizeWeights_apply, mul_div_mul_left _ _ hξ.ne']

/-- As $\xi \to +\infty$, Kish's effective batch size converges to $B$. -/
theorem tendsto_effectiveSampleSize_bievRawWeight_atTop {B : ℕ} [NeZero B] (sSq : Fin B → ℝ) :
    Tendsto
      (fun ξ ↦ ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)))
      atTop (𝓝 (B : ℝ)) := by
  have hsum :
      Tendsto
        (fun ξ : ℝ ↦ ∑ t : Fin B,
          ProbabilityTheory.normalizeWeights (fun τ ↦ bievRawWeight (sSq τ) ξ) t ^ 2)
        atTop (𝓝 ((B : ℝ)⁻¹)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin B))
      fun t _ ↦ (tendsto_normalizeWeights_bievRawWeight_atTop sSq t).pow 2
    have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
    have hval : ∑ _t : Fin B, ((B : ℝ)⁻¹) ^ 2 = (B : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hB]
    rwa [hval] at h
  have hB_inv : (B : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne B))
  simp_rw [ProbabilityTheory.effectiveSampleSize_apply]
  simpa only [inv_inv] using hsum.inv₀ hB_inv

/-- **Existence of BIEV stabilizer (`alg:ggtde`)**: whenever $B \ge 2$, every corrected variance
$s_t^2 > 0$, and $n_{\mathrm{eff}}(0) \le \min\{B - 1, m\}$ (which implies $m \ge 1$), there
exists $\xi \ge 0$ achieving the exact target effective batch size $\min\{B - 1, m\}$. -/
theorem exists_stabilizer_eq_target {B : ℕ} (hB : 2 ≤ B) {m : ℝ}
    {sSq : Fin B → ℝ} (hs : ∀ t, 0 < sSq t)
    (h0 : ProbabilityTheory.effectiveSampleSize
      (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)) ≤
      min ((B : ℝ) - 1) m) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧
      ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)) =
        min ((B : ℝ) - 1) m := by
  have : NeZero B := ⟨by omega⟩
  set target : ℝ := min ((B : ℝ) - 1) m
  have hlt : target < (B : ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hev :=
    (tendsto_effectiveSampleSize_bievRawWeight_atTop sSq).eventually (eventually_gt_nhds hlt)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt : target <
      ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) M)) :=
    hM₀ M (le_max_right _ _)
  have hcont : ContinuousOn
      (fun ξ ↦ ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)))
      (Icc 0 M) :=
    (continuousOn_effectiveSampleSize_bievRawWeight_Ici hs).mono fun _ hx ↦ hx.1
  have hmem : target ∈ Icc
      (ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)))
      (ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) M))) :=
    ⟨h0, hM_gt.le⟩
  obtain ⟨ξ, hξ, hEq⟩ := intermediate_value_Icc hM_pos.le hcont hmem
  exact ⟨ξ, hξ.1, hEq⟩

private lemma biev_moment_cauchy_identity {B : ℕ} (u : Fin B → ℝ) :
    (∑ t : Fin B, u t) * (∑ t : Fin B, u t ^ 3) - (∑ t : Fin B, u t ^ 2) ^ 2 =
      (1 / 2 : ℝ) * ∑ t : Fin B, ∑ τ : Fin B, u t * u τ * (u t - u τ) ^ 2 := by
  have hexp (t τ : Fin B) :
      u t * u τ * (u t - u τ) ^ 2 =
        u t ^ 3 * u τ - 2 * (u t ^ 2 * u τ ^ 2) + u t * u τ ^ 3 := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

private lemma hasDerivAt_effectiveSampleSize_bievRawWeight {B : ℕ} [NeZero B] {sSq : Fin B → ℝ}
    {ξ : ℝ} (hs : ∀ t, 0 < sSq t + ξ) :
    HasDerivAt
      (fun x ↦ ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) x)))
      ((∑ t : Fin B, bievRawWeight (sSq t) ξ) *
        (∑ t : Fin B, ∑ τ : Fin B,
          bievRawWeight (sSq t) ξ * bievRawWeight (sSq τ) ξ *
            (bievRawWeight (sSq t) ξ - bievRawWeight (sSq τ) ξ) ^ 2) /
        (∑ t : Fin B, bievRawWeight (sSq t) ξ ^ 2) ^ 2) ξ := by
  let u : Fin B → ℝ → ℝ := fun t x ↦ bievRawWeight (sSq t) x
  have hu_deriv (t : Fin B) : HasDerivAt (u t) (-(u t ξ ^ 2)) ξ := by
    have hadd : HasDerivAt (fun x ↦ sSq t + x) 1 ξ := by
      simpa using (hasDerivAt_id' ξ).const_add (sSq t)
    have hinv := hadd.inv (hs t).ne'
    refine hinv.congr_deriv ?_
    simp [u, bievRawWeight_def]
    ring
  have hS1 : HasDerivAt (fun x ↦ ∑ t : Fin B, u t x)
      (-(∑ t : Fin B, u t ξ ^ 2)) ξ := by
    simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun t _ ↦ hu_deriv t
  have hS2 : HasDerivAt (fun x ↦ ∑ t : Fin B, u t x ^ 2)
      (-2 * ∑ t : Fin B, u t ξ ^ 3) ξ := by
    have hterm (t : Fin B) : HasDerivAt (fun x ↦ u t x ^ 2) (-2 * u t ξ ^ 3) ξ := by
      have hp := (hu_deriv t).pow 2
      refine hp.congr_deriv ?_
      ring
    simpa [Finset.mul_sum] using HasDerivAt.fun_sum fun t _ ↦ hterm t
  have hS2_pos : 0 < ∑ t : Fin B, u t ξ ^ 2 :=
    sum_pos_of_pos fun t ↦ sq_pos_of_pos (bievRawWeight_pos (hs t))
  have hquot : HasDerivAt (fun x ↦ (∑ t : Fin B, u t x) ^ 2 / ∑ t : Fin B, u t x ^ 2)
      ((2 * (∑ t : Fin B, u t ξ) * -(∑ t : Fin B, u t ξ ^ 2) *
          (∑ t : Fin B, u t ξ ^ 2) -
        (∑ t : Fin B, u t ξ) ^ 2 * (-2 * ∑ t : Fin B, u t ξ ^ 3)) /
        (∑ t : Fin B, u t ξ ^ 2) ^ 2) ξ := by
    refine ((hS1.pow 2).div hS2 hS2_pos.ne').congr_deriv ?_
    norm_num
  have hev :
      (fun x ↦ (∑ t : Fin B, u t x) ^ 2 / ∑ t : Fin B, u t x ^ 2) =ᶠ[𝓝 ξ]
        fun x ↦ ProbabilityTheory.effectiveSampleSize
          (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) x)) := by
    have hopen : IsOpen {x : ℝ | ∀ t : Fin B, 0 < sSq t + x} := by
      rw [show {x : ℝ | ∀ t : Fin B, 0 < sSq t + x} =
          ⋂ t : Fin B, {x : ℝ | 0 < sSq t + x} by ext x; simp]
      exact isOpen_iInter_of_finite fun t ↦
        isOpen_Ioi.preimage (continuous_const.add continuous_id)
    filter_upwards [hopen.mem_nhds hs] with x hx
    exact (effectiveSampleSize_bievRawWeight_eq_sq_sum_div hx).symm
  refine (hquot.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hid := biev_moment_cauchy_identity (fun t ↦ u t ξ)
  have hnum : 2 * (∑ t : Fin B, u t ξ) * -(∑ t : Fin B, u t ξ ^ 2) *
        (∑ t : Fin B, u t ξ ^ 2) -
      (∑ t : Fin B, u t ξ) ^ 2 * (-2 * ∑ t : Fin B, u t ξ ^ 3) =
      (∑ t : Fin B, u t ξ) *
        (∑ t : Fin B, ∑ τ : Fin B,
          u t ξ * u τ ξ * (u t ξ - u τ ξ) ^ 2) := by
    calc
      2 * (∑ t : Fin B, u t ξ) * -(∑ t : Fin B, u t ξ ^ 2) *
          (∑ t : Fin B, u t ξ ^ 2) -
          (∑ t : Fin B, u t ξ) ^ 2 * (-2 * ∑ t : Fin B, u t ξ ^ 3)
        = 2 * (∑ t : Fin B, u t ξ) *
            ((∑ t : Fin B, u t ξ) * (∑ t : Fin B, u t ξ ^ 3) -
              (∑ t : Fin B, u t ξ ^ 2) ^ 2) := by ring
      _ = (∑ t : Fin B, u t ξ) *
            (∑ t : Fin B, ∑ τ : Fin B,
              u t ξ * u τ ξ * (u t ξ - u τ ξ) ^ 2) := by rw [hid]; ring
  rw [hnum]

/-- Monotonicity of Kish's effective batch size with respect to the stabilizer $\xi \ge 0$. -/
theorem monotoneOn_effectiveSampleSize_bievRawWeight_Ici {B : ℕ} [NeZero B] {sSq : Fin B → ℝ}
    (hs : ∀ t, 0 < sSq t) :
    MonotoneOn
      (fun ξ ↦ ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)))
      (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuousOn_effectiveSampleSize_bievRawWeight_Ici hs)
    (fun ξ hξ ↦ ?_) fun ξ hξ ↦ ?_
  · have hξ_pos : 0 < ξ := by rwa [interior_Ici] at hξ
    exact (hasDerivAt_effectiveSampleSize_bievRawWeight fun t ↦
      by linarith [hs t]).differentiableAt.differentiableWithinAt
  · have hξ_pos : 0 < ξ := by rwa [interior_Ici] at hξ
    have hsξ : ∀ t, 0 < sSq t + ξ := fun t ↦ by linarith [hs t]
    rw [(hasDerivAt_effectiveSampleSize_bievRawWeight hsξ).deriv]
    refine div_nonneg (mul_nonneg (sum_pos_of_pos fun t ↦ bievRawWeight_pos (hsξ t)).le ?_)
      (sq_nonneg _)
    exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun τ _ ↦
      mul_nonneg (mul_nonneg (bievRawWeight_pos (hsξ t)).le (bievRawWeight_pos (hsξ τ)).le)
        (sq_nonneg _)

/-- Strict monotonicity of Kish's effective batch size on `[0, ∞)` whenever `sSq` takes at least
two distinct values. -/
theorem strictMonoOn_effectiveSampleSize_bievRawWeight_Ici_of_exists_ne {B : ℕ} [NeZero B]
    {sSq : Fin B → ℝ} (hs : ∀ t, 0 < sSq t) (hne : ∃ t₁ t₂ : Fin B, sSq t₁ ≠ sSq t₂) :
    StrictMonoOn
      (fun ξ ↦ ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)))
      (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_effectiveSampleSize_bievRawWeight_Ici hs)
    fun ξ hξ ↦ ?_
  have hξ_pos : 0 < ξ := by rwa [interior_Ici] at hξ
  have hsξ : ∀ t, 0 < sSq t + ξ := fun t ↦ by linarith [hs t]
  rw [(hasDerivAt_effectiveSampleSize_bievRawWeight hsξ).deriv]
  obtain ⟨t₁, t₂, ht⟩ := hne
  have hterm_pos : 0 < bievRawWeight (sSq t₁) ξ * bievRawWeight (sSq t₂) ξ *
      (bievRawWeight (sSq t₁) ξ - bievRawWeight (sSq t₂) ξ) ^ 2 := by
    have hdiff : bievRawWeight (sSq t₁) ξ - bievRawWeight (sSq t₂) ξ ≠ 0 := by
      intro heq
      have hinv := inv_injective (sub_eq_zero.mp heq)
      exact ht (by linarith)
    exact mul_pos (mul_pos (bievRawWeight_pos (hsξ t₁)) (bievRawWeight_pos (hsξ t₂)))
      (sq_pos_iff.mpr hdiff)
  have hsingle : bievRawWeight (sSq t₁) ξ * bievRawWeight (sSq t₂) ξ *
      (bievRawWeight (sSq t₁) ξ - bievRawWeight (sSq t₂) ξ) ^ 2 ≤
      ∑ τ : Fin B, bievRawWeight (sSq t₁) ξ * bievRawWeight (sSq τ) ξ *
        (bievRawWeight (sSq t₁) ξ - bievRawWeight (sSq τ) ξ) ^ 2 :=
    Finset.single_le_sum (f := fun τ ↦ bievRawWeight (sSq t₁) ξ * bievRawWeight (sSq τ) ξ *
      (bievRawWeight (sSq t₁) ξ - bievRawWeight (sSq τ) ξ) ^ 2)
      (fun τ _ ↦ mul_nonneg (mul_nonneg (bievRawWeight_pos (hsξ t₁)).le
        (bievRawWeight_pos (hsξ τ)).le) (sq_nonneg _)) (Finset.mem_univ t₂)
  have houter : ∑ τ : Fin B, bievRawWeight (sSq t₁) ξ * bievRawWeight (sSq τ) ξ *
      (bievRawWeight (sSq t₁) ξ - bievRawWeight (sSq τ) ξ) ^ 2 ≤
      ∑ t : Fin B, ∑ τ : Fin B, bievRawWeight (sSq t) ξ * bievRawWeight (sSq τ) ξ *
        (bievRawWeight (sSq t) ξ - bievRawWeight (sSq τ) ξ) ^ 2 :=
    Finset.single_le_sum (f := fun t ↦ ∑ τ : Fin B, bievRawWeight (sSq t) ξ *
      bievRawWeight (sSq τ) ξ * (bievRawWeight (sSq t) ξ - bievRawWeight (sSq τ) ξ) ^ 2)
      (fun t _ ↦ Finset.sum_nonneg fun τ _ ↦ mul_nonneg (mul_nonneg
        (bievRawWeight_pos (hsξ t)).le (bievRawWeight_pos (hsξ τ)).le) (sq_nonneg _))
      (Finset.mem_univ t₁)
  have hsum_pos : 0 < ∑ t : Fin B, ∑ τ : Fin B, bievRawWeight (sSq t) ξ *
      bievRawWeight (sSq τ) ξ * (bievRawWeight (sSq t) ξ - bievRawWeight (sSq τ) ξ) ^ 2 :=
    hterm_pos.trans_le (hsingle.trans houter)
  have hS1 : 0 < ∑ t : Fin B, bievRawWeight (sSq t) ξ :=
    sum_pos_of_pos fun t ↦ bievRawWeight_pos (hsξ t)
  have hS2 : 0 < ∑ t : Fin B, bievRawWeight (sSq t) ξ ^ 2 :=
    sum_pos_of_pos fun t ↦ sq_pos_of_pos (bievRawWeight_pos (hsξ t))
  exact div_pos (mul_pos hS1 hsum_pos) (sq_pos_of_pos hS2)

/-- Uniqueness and existence of the BIEV stabilizer $\xi \ge 0$ for any non-constant positive
batch of corrected variances. -/
theorem existsUnique_stabilizer_eq_target {B : ℕ} (hB : 2 ≤ B) {m : ℝ}
    {sSq : Fin B → ℝ} (hs : ∀ t, 0 < sSq t) (hne : ∃ t₁ t₂ : Fin B, sSq t₁ ≠ sSq t₂)
    (h0 : ProbabilityTheory.effectiveSampleSize
      (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)) ≤
      min ((B : ℝ) - 1) m) :
    ∃! ξ : ℝ, 0 ≤ ξ ∧
      ProbabilityTheory.effectiveSampleSize
        (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)) =
        min ((B : ℝ) - 1) m := by
  have : NeZero B := ⟨by omega⟩
  obtain ⟨ξ, hξ, hEq⟩ := exists_stabilizer_eq_target hB hs h0
  refine ⟨ξ, ⟨hξ, hEq⟩, fun ξ' ⟨hξ', hEq'⟩ ↦ ?_⟩
  have hmono := strictMonoOn_effectiveSampleSize_bievRawWeight_Ici_of_exists_ne hs hne
  rcases lt_trichotomy ξ' ξ with hlt | rfl | hgt
  · exact absurd (hEq'.trans hEq.symm) (hmono hξ' hξ hlt).ne
  · rfl
  · exact absurd (hEq.trans hEq'.symm) (hmono hξ hξ' hgt).ne

/-- Non-vacuous witness on `Fin 3 → ℝ` satisfying every stabilizer existence hypothesis with
$m = 16$: `sSq = ![1, 10, 10]` gives $n_{\mathrm{eff}}(0) = 24/17 \le 2 = \min\{3 - 1, 16\}$. -/
theorem exists_stabilizer_witness_fin_three :
    let sSq : Fin 3 → ℝ := ![1, 10, 10]
    (∀ t, 0 < sSq t) ∧ (∃ t₁ t₂ : Fin 3, sSq t₁ ≠ sSq t₂) ∧
      ProbabilityTheory.effectiveSampleSize
          (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)) = 24 / 17 ∧
      ProbabilityTheory.effectiveSampleSize
          (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)) ≤
        min ((3 : ℝ) - 1) 16 := by
  intro sSq
  have hs : ∀ t, 0 < sSq t := fun t ↦ by fin_cases t <;> norm_num [sSq]
  have hne : ∃ t₁ t₂ : Fin 3, sSq t₁ ≠ sSq t₂ := ⟨0, 1, by norm_num [sSq]⟩
  have heff :
      ProbabilityTheory.effectiveSampleSize
          (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)) = 24 / 17 := by
    rw [effectiveSampleSize_bievRawWeight_eq_sq_sum_div (fun t ↦ by simpa using hs t),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [bievRawWeight_def, add_zero]
    norm_num [sSq]
  exact ⟨hs, hne, heff, by rw [heff]; norm_num⟩

/-! ### Complete Critic Objective and Joint Pipeline Non-Vacuity -/

/-- Risk-averse GGD critic surrogate term
$\mathcal{L}_{\mathrm{GGD\text{-}sur}}^{\mathrm{RA}} =
|\mathcal{B}|^{-1} \sum_{t,k} \omega^{\mathrm{RA}}_{t,k}
\ell_{\mathrm{GGD\text{-}sur}}(\delta_{t,k}, \hat\beta_{t,k})$. -/
@[expose] def ggdCriticSurrogateTerm {B K : ℕ} (δ qBeta : Fin B → Fin K → ℝ) : ℝ :=
  (∑ t : Fin B, ∑ k : Fin K,
    ProbabilityTheory.normalizeWeights (betaHat (qBeta t)) k *
      ggdSurrogateLoss (δ t k) (betaHat (qBeta t) k)) / (B : ℝ)

lemma ggdCriticSurrogateTerm_def {B K : ℕ} (δ qBeta : Fin B → Fin K → ℝ) :
    ggdCriticSurrogateTerm δ qBeta =
      (∑ t : Fin B, ∑ k : Fin K,
        ProbabilityTheory.normalizeWeights (betaHat (qBeta t)) k *
          ggdSurrogateLoss (δ t k) (betaHat (qBeta t) k)) / (B : ℝ) := rfl

/-- Unweighted GGD critic surrogate baseline (`apdx:abl:raw`) using uniform critic weights
$K^{-1}$. -/
@[expose] def ggdCriticUnweightedTerm {B K : ℕ} (δ qBeta : Fin B → Fin K → ℝ) : ℝ :=
  (∑ t : Fin B, ∑ k : Fin K,
    (K : ℝ)⁻¹ * ggdSurrogateLoss (δ t k) (betaHat (qBeta t) k)) / (B : ℝ)

lemma ggdCriticUnweightedTerm_def {B K : ℕ} (δ qBeta : Fin B → Fin K → ℝ) :
    ggdCriticUnweightedTerm δ qBeta =
      (∑ t : Fin B, ∑ k : Fin K,
        (K : ℝ)⁻¹ * ggdSurrogateLoss (δ t k) (betaHat (qBeta t) k)) / (B : ℝ) := rfl

/-- Inverse-$\beta$ weighted GGD critic surrogate negative control (`apdx:abl:raw`). -/
@[expose] def ggdCriticInvTerm {B K : ℕ} (δ qBeta : Fin B → Fin K → ℝ) : ℝ :=
  (∑ t : Fin B, ∑ k : Fin K,
    ProbabilityTheory.normalizeWeights (fun j ↦ (betaHat (qBeta t) j)⁻¹) k *
      ggdSurrogateLoss (δ t k) (betaHat (qBeta t) k)) / (B : ℝ)

lemma ggdCriticInvTerm_def {B K : ℕ} (δ qBeta : Fin B → Fin K → ℝ) :
    ggdCriticInvTerm δ qBeta =
      (∑ t : Fin B, ∑ k : Fin K,
        ProbabilityTheory.normalizeWeights (fun j ↦ (betaHat (qBeta t) j)⁻¹) k *
          ggdSurrogateLoss (δ t k) (betaHat (qBeta t) k)) / (B : ℝ) := rfl

/-- BIEV regularization term
$\mathcal{L}_{\mathrm{BIEV}} = |\mathcal{B}|^{-1}\sum_{t \in \mathcal{B}}
\bar u_t \sum_{k=1}^K |\delta_{t,k}|$. -/
@[expose] def bievRegTerm {B K : ℕ} (ε ξ : ℝ) (δ : Fin B → Fin K → ℝ) : ℝ :=
  (∑ t : Fin B,
    ProbabilityTheory.normalizeWeights
        (fun τ ↦ bievRawWeight (bievCorrectedVar ε (δ τ)) ξ) t *
      ∑ k : Fin K, |δ t k|) / (B : ℝ)

lemma bievRegTerm_def {B K : ℕ} (ε ξ : ℝ) (δ : Fin B → Fin K → ℝ) :
    bievRegTerm ε ξ δ =
      (∑ t : Fin B,
        ProbabilityTheory.normalizeWeights
            (fun τ ↦ bievRawWeight (bievCorrectedVar ε (δ τ)) ξ) t *
          ∑ k : Fin K, |δ t k|) / (B : ℝ) := rfl

/-- Complete critic objective
$\mathcal{L} = \mathcal{L}_{\mathrm{GGD\text{-}sur}}^{\mathrm{RA}} +
\lambda \mathcal{L}_{\mathrm{BIEV}}$ from (`eq:loss`, `alg:ggtde`). -/
@[expose] def criticTotalLoss {B K : ℕ} (ε ξ lam : ℝ) (δ qBeta : Fin B → Fin K → ℝ) : ℝ :=
  ggdCriticSurrogateTerm δ qBeta + lam * bievRegTerm ε ξ δ

lemma criticTotalLoss_def {B K : ℕ} (ε ξ lam : ℝ) (δ qBeta : Fin B → Fin K → ℝ) :
    criticTotalLoss ε ξ lam δ qBeta =
      ggdCriticSurrogateTerm δ qBeta + lam * bievRegTerm ε ξ δ := rfl

/-- Nonnegativity of `bievRegTerm` for positive floor $\epsilon > 0$ and nonnegative stabilizer
$\xi \ge 0$. -/
theorem bievRegTerm_nonneg {B K : ℕ} {ε ξ : ℝ} (hε : 0 < ε) (hξ : 0 ≤ ξ)
    (δ : Fin B → Fin K → ℝ) : 0 ≤ bievRegTerm ε ξ δ := by
  rw [bievRegTerm_def]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  · have : NeZero B := ⟨hB⟩
    have hs : ∀ t : Fin B, 0 < bievCorrectedVar ε (δ t) + ξ :=
      fun t ↦ add_pos_of_pos_of_nonneg (bievCorrectedVar_pos hε (δ t)) hξ
    refine div_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (Nat.cast_nonneg B)
    exact mul_nonneg
      (ProbabilityTheory.normalizeWeights_pos (fun τ ↦ bievRawWeight_pos (hs τ)) t).le
      (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)

/-- Adding a per-transition constant shift `a t` across all critics leaves the normalized BIEV
weights invariant. -/
theorem normalizeWeights_bievCorrectedVar_add_const {B K : ℕ} (ε ξ : ℝ) (δ : Fin B → Fin K → ℝ)
    (a : Fin B → ℝ) (t : Fin B) :
    ProbabilityTheory.normalizeWeights
        (fun τ ↦ bievRawWeight (bievCorrectedVar ε (fun k ↦ δ τ k + a τ)) ξ) t =
      ProbabilityTheory.normalizeWeights
        (fun τ ↦ bievRawWeight (bievCorrectedVar ε (δ τ)) ξ) t := by
  simp_rw [bievCorrectedVar_add_const]

/-- Homogeneity of `bievRegTerm` under uniform TD-error scaling `c ≠ 0` paired with quadratic
`(c ^ 2 * ε, c ^ 2 * ξ)` stabilization scaling. -/
theorem bievRegTerm_const_mul {B K : ℕ} (ε ξ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (δ : Fin B → Fin K → ℝ) :
    bievRegTerm (c ^ 2 * ε) (c ^ 2 * ξ) (fun t k ↦ c * δ t k) = |c| * bievRegTerm ε ξ δ := by
  simp only [bievRegTerm_def, bievCorrectedVar_const_mul ε hc,
    normalizeWeights_bievRawWeight_const_mul_sq hc, abs_mul, ← Finset.mul_sum, mul_left_comm,
    mul_div_assoc]

/-- End-to-end joint instantiation of the full critic pipeline on a non-degenerate `B = 3, K = 5`
minibatch with positive floor $\epsilon = 10^{-6}$ and $m = 16$: positive unclipped MBBE
denominators, strictly positive floored corrected variances (`100/63` and `10000/63`), unique
stabilizer $\xi \ge 0$ achieving $n_{\mathrm{eff}}(\xi) = \min\{B - 1, 16\} = 2$, nonnegative
BIEV regularization at $\xi$, and zero-temperature reduction to `ggdCriticSurrogateTerm`. -/
theorem critic_pipeline_joint_nonvacuity :
    let B : ℕ := 3
    let K : ℕ := 5
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 6
    let δ : Fin B → Fin K → ℝ :=
      ![![-2, -1, 0, 1, 2], ![-20, -10, 0, 10, 20], ![-20, -10, 0, 10, 20]]
    let qBeta : Fin B → Fin K → ℝ := fun t k ↦ ((t.1 : ℝ) + (k.1 : ℝ)) / 2
    let sSq : Fin B → ℝ := fun t ↦ bievCorrectedVar ε (δ t)
    (∀ t : Fin B, 0 < ProbabilityTheory.sampleVariance (δ t) ∧
        (7 : ℝ) / 10 ≤ bievMbbeDenom (δ t) ∧ 0 < sSq t) ∧
      ∃! ξ : ℝ, 0 ≤ ξ ∧
        ProbabilityTheory.effectiveSampleSize
          (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) ξ)) =
          min ((B : ℝ) - 1) 16 ∧
        0 ≤ bievRegTerm ε ξ δ ∧
        criticTotalLoss ε ξ 0 δ qBeta = ggdCriticSurrogateTerm δ qBeta := by
  intro B K ε δ qBeta sSq
  have hε : 0 < ε := by positivity
  have hmean0 : ProbabilityTheory.sampleMean (δ 0) = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_five, Fintype.card_fin]
    norm_num [δ]
  have hv0 : ProbabilityTheory.sampleVariance (δ 0) = 2 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hmean0,
      Fin.sum_univ_five, Fintype.card_fin]
    norm_num [δ]
  have hm4_0 : ProbabilityTheory.sampleCentralMoment 4 (δ 0) = 34 / 5 := by
    rw [ProbabilityTheory.sampleCentralMoment_def, hmean0, Fin.sum_univ_five, Fintype.card_fin]
    norm_num [δ]
  have hdenom0 : bievMbbeDenom (δ 0) = 63 / 50 := by
    rw [bievMbbeDenom_def, biasCorrectedExcessKurtosis_def,
      ProbabilityTheory.sampleExcessKurtosis_def, hm4_0, hv0]
    norm_num
  have hsSq0 : sSq 0 = 100 / 63 := by
    dsimp [sSq]
    rw [bievCorrectedVar_def, hdenom0, hv0]
    norm_num [ε]
  have hδ1 : δ 1 = fun k ↦ (10 : ℝ) * δ 0 k := by
    ext k; fin_cases k <;> norm_num [δ]
  have hδ2 : δ 2 = fun k ↦ (10 : ℝ) * δ 0 k := by
    ext k; fin_cases k <;> norm_num [δ]
  have hsSq1 : sSq 1 = 10000 / 63 := by
    dsimp [sSq]
    rw [hδ1, bievCorrectedVar_def, bievMbbeDenom_def,
      biasCorrectedExcessKurtosis_const_mul (by norm_num : (10 : ℝ) ≠ 0),
      ← bievMbbeDenom_def, hdenom0, ProbabilityTheory.sampleVariance_const_mul, hv0]
    norm_num [ε]
  have hsSq2 : sSq 2 = 10000 / 63 := by
    dsimp [sSq]
    rw [hδ2, bievCorrectedVar_def, bievMbbeDenom_def,
      biasCorrectedExcessKurtosis_const_mul (by norm_num : (10 : ℝ) ≠ 0),
      ← bievMbbeDenom_def, hdenom0, ProbabilityTheory.sampleVariance_const_mul, hv0]
    norm_num [ε]
  have hv : ∀ t : Fin B, 0 < ProbabilityTheory.sampleVariance (δ t) := fun t ↦ by
    fin_cases t
    · change 0 < ProbabilityTheory.sampleVariance (δ 0); rw [hv0]; norm_num
    · change 0 < ProbabilityTheory.sampleVariance (δ 1)
      rw [hδ1, ProbabilityTheory.sampleVariance_const_mul, hv0]; norm_num
    · change 0 < ProbabilityTheory.sampleVariance (δ 2)
      rw [hδ2, ProbabilityTheory.sampleVariance_const_mul, hv0]; norm_num
  have hs_pos : ∀ t : Fin B, 0 < sSq t := fun t ↦ bievCorrectedVar_pos hε (δ t)
  have hne : ∃ t₁ t₂ : Fin B, sSq t₁ ≠ sSq t₂ := ⟨0, 1, by rw [hsSq0, hsSq1]; norm_num⟩
  have heff0 :
      ProbabilityTheory.effectiveSampleSize
          (ProbabilityTheory.normalizeWeights (fun t ↦ bievRawWeight (sSq t) 0)) ≤
        min ((B : ℝ) - 1) 16 := by
    rw [effectiveSampleSize_bievRawWeight_eq_sq_sum_div (fun t ↦ by simpa using hs_pos t),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [bievRawWeight_def, add_zero, hsSq0, hsSq1, hsSq2]
    norm_num [B]
  obtain ⟨ξ, ⟨hξ, hEq⟩, huniq⟩ :=
    existsUnique_stabilizer_eq_target (B := B) (by omega) (m := 16) hs_pos hne heff0
  refine ⟨fun t ↦ ⟨hv t, bievMbbeDenom_fin_five_ge (hv t), hs_pos t⟩,
    ⟨ξ, ⟨hξ, hEq, bievRegTerm_nonneg hε hξ δ, by simp [criticTotalLoss_def]⟩, ?_⟩⟩
  rintro ξ' ⟨hξ', hEq', _, _⟩
  exact huniq ξ' ⟨hξ', hEq'⟩

end Papers.arxiv_2408_02295
