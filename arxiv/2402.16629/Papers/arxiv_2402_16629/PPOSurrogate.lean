module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sepideh Javadi, Sajad Faramarzi, Farshad
   Zeinali, Hosein Zarini, Mohammad Robat Mili, Panagiotis D. Diamantoulakis, Eduard Jorswieck,
   George K. Karagiannidis, "SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting
   Multiple Access", arXiv:2402.16629 (v2), https://arxiv.org/abs/2402.16629v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proximal Policy Optimization Surrogate Objectives and Mini-Batch Updates

Formalization of the Proximal Policy Optimization (PPO) actor-critic components from Section III-B
of *SLIPT in Joint Dimming Multi-LED OWC Systems with Rate Splitting Multiple Access*
(`arXiv:2402.16629v2`), covering infinite-horizon discounted cumulative return, policy probability
ratios, temporal-difference (TD) advantages, interval clipping, unclipped and clipped PPO
surrogate integrands and measure-theoretic expectations, critic MSE targets, and mini-batch
stochastic gradient descent (SGD) parameter updates in Euclidean space.

## Main declarations

- **Discounted cumulative return**: `Papers.arxiv_2402_16629.discountedReturn`,
  `Papers.arxiv_2402_16629.discountedReturn_def`,
  `Papers.arxiv_2402_16629.discountedReturn_summable`,
  `Papers.arxiv_2402_16629.abs_discountedReturn_le`,
  `Papers.arxiv_2402_16629.discountedReturn_bellman`.
- **Policy ratio, TD advantage, and clipping integrands**:
  `Papers.arxiv_2402_16629.policyRatio`, `Papers.arxiv_2402_16629.policyRatio_def`,
  `Papers.arxiv_2402_16629.policyRatio_self`, `Papers.arxiv_2402_16629.policyRatio_nonneg`,
  `Papers.arxiv_2402_16629.tdAdvantage`, `Papers.arxiv_2402_16629.tdAdvantage_def`,
  `Papers.arxiv_2402_16629.clipInterval`, `Papers.arxiv_2402_16629.clipInterval_def`,
  `Papers.arxiv_2402_16629.clipInterval_eq_min_max`,
  `Papers.arxiv_2402_16629.clipInterval_eq_self`,
  `Papers.arxiv_2402_16629.clipInterval_mem_Icc`,
  `Papers.arxiv_2402_16629.ppoUnclippedIntegrand`,
  `Papers.arxiv_2402_16629.ppoUnclippedIntegrand_def`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_def`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_le_unclipped`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_eq_of_mem_Icc`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_pos_adv`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_neg_adv`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_one`,
  `Papers.arxiv_2402_16629.abs_ppoClipIntegrand_le`,
  `Papers.arxiv_2402_16629.ppoClipIntegrand_le_mul_abs`.
- **Measure-theoretic PPO surrogate expectations**:
  `Papers.arxiv_2402_16629.ppoSurrogateObj`,
  `Papers.arxiv_2402_16629.ppoSurrogateObj_def`,
  `Papers.arxiv_2402_16629.ppoClipSurrogateObj`,
  `Papers.arxiv_2402_16629.ppoClipSurrogateObj_def`,
  `Papers.arxiv_2402_16629.ppoClipSurrogateObj_le`,
  `Papers.arxiv_2402_16629.ppoClipSurrogateObj_integrable`,
  `Papers.arxiv_2402_16629.ppoClipSurrogateObj_integrable_of_unclipped`,
  `Papers.arxiv_2402_16629.ppoClipSurrogateObj_eq_of_ae_mem_Icc`.
- **Critic target and mini-batch SGD updates**:
  `Papers.arxiv_2402_16629.criticTarget`, `Papers.arxiv_2402_16629.criticTarget_def`,
  `Papers.arxiv_2402_16629.tdAdvantage_eq_criticTarget_sub`,
  `Papers.arxiv_2402_16629.criticBatchMSE`, `Papers.arxiv_2402_16629.criticBatchMSE_def`,
  `Papers.arxiv_2402_16629.criticBatchMSE_nonneg`,
  `Papers.arxiv_2402_16629.criticBatchMSE_eq_zero_iff`,
  `Papers.arxiv_2402_16629.sgdUpdateVec`, `Papers.arxiv_2402_16629.sgdUpdateVec_def`,
  `Papers.arxiv_2402_16629.sgdUpdateVec_apply`,
  `Papers.arxiv_2402_16629.sgdUpdateVec_zero_lr`,
  `Papers.arxiv_2402_16629.sgdUpdateVec_zero_grads`.

## Source correspondence

Anchored to `ICC2024.tex` (`arXiv:2402.16629v2`, Section III-B):

- Section III-B, line 243: discounted cumulative return `discountedReturn` and Bellman recursion
  `discountedReturn_bellman`.
- `\label{ggg}`: unclipped PPO surrogate expectation `ppoSurrogateObj`.
- `\label{fg}`: temporal-difference advantage `tdAdvantage`.
- Section III-B, Eq. (20): clipped PPO surrogate expectation `ppoClipSurrogateObj` and
  pessimistic bound `ppoClipSurrogateObj_le`.
- `\label{abc}`, `\label{target}`: critic target `criticTarget`,
  mini-batch MSE loss `criticBatchMSE`, and mini-batch SGD vector update `sgdUpdateVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_16629

section DiscountedReturn

/-- Infinite-horizon discounted cumulative reward $\sum_{t=0}^{\infty} \lambda^t r_t$ for
discount factor `lambda` and reward sequence `r`. -/
noncomputable def discountedReturn (lambda : ℝ) (r : ℕ → ℝ) : ℝ :=
  ∑' t : ℕ, lambda ^ t * r t

/-- Definitional expansion of `discountedReturn lambda r` as an infinite series. -/
theorem discountedReturn_def (lambda : ℝ) (r : ℕ → ℝ) :
    discountedReturn lambda r = ∑' t : ℕ, lambda ^ t * r t :=
  rfl

/-- Summability of the discounted reward series when `0 ≤ lambda < 1` and `r` is uniformly
bounded by `B`. -/
theorem discountedReturn_summable {lambda B : ℝ} {r : ℕ → ℝ}
    (h0 : 0 ≤ lambda) (h1 : lambda < 1) (hr : ∀ t, |r t| ≤ B) :
    Summable (fun t ↦ lambda ^ t * r t) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_right B) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
  exact mul_le_mul_of_nonneg_left (hr t) (pow_nonneg h0 t)

/-- Geometric upper bound `|discountedReturn lambda r| ≤ B / (1 - lambda)` when `0 ≤ lambda < 1`,
`0 ≤ B`, and `∀ t, |r t| ≤ B`. -/
theorem abs_discountedReturn_le {lambda B : ℝ} {r : ℕ → ℝ}
    (h0 : 0 ≤ lambda) (h1 : lambda < 1) (hB : 0 ≤ B) (hr : ∀ t, |r t| ≤ B) :
    |discountedReturn lambda r| ≤ B / (1 - lambda) := by
  have hs : Summable (fun t ↦ lambda ^ t * r t) := discountedReturn_summable h0 h1 hr
  have hg : Summable (fun t ↦ lambda ^ t * B) :=
    (summable_geometric_of_lt_one h0 h1).mul_right B
  have hB_abs : |B| = B := abs_of_nonneg hB
  calc |discountedReturn lambda r|
      = ‖∑' t : ℕ, lambda ^ t * r t‖ := by rw [discountedReturn_def, Real.norm_eq_abs]
    _ ≤ ∑' t : ℕ, ‖lambda ^ t * r t‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' t : ℕ, lambda ^ t * B := by
        refine hs.norm.tsum_le_tsum (fun t ↦ ?_) hg
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 t)]
        exact mul_le_mul_of_nonneg_left (hB_abs ▸ (hr t : |r t| ≤ B)) (pow_nonneg h0 t)
    _ = B / (1 - lambda) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_inv_mul, mul_comm]

/-- One-step Bellman recursion for `discountedReturn` whenever the discounted reward series is
summable. -/
theorem discountedReturn_bellman {lambda : ℝ} {r : ℕ → ℝ}
    (hs : Summable (fun t ↦ lambda ^ t * r t)) :
    discountedReturn lambda r = r 0 + lambda * discountedReturn lambda (fun t ↦ r (t + 1)) := by
  rw [discountedReturn_def, hs.tsum_eq_zero_add, pow_zero, one_mul, discountedReturn_def,
    ← tsum_mul_left]
  refine congr_arg _ (tsum_congr fun t ↦ ?_)
  rw [pow_succ', mul_assoc]

end DiscountedReturn

section SurrogateIntegrands

/-- Policy probability ratio $\pi_{\mathrm{new}}(a \mid s) / \pi_{\mathrm{old}}(a \mid s)$. -/
noncomputable def policyRatio (piNew piOld : ℝ) : ℝ :=
  piNew / piOld

/-- Definitional formula for `policyRatio piNew piOld`. -/
theorem policyRatio_def (piNew piOld : ℝ) :
    policyRatio piNew piOld = piNew / piOld :=
  rfl

/-- The probability ratio of a nonzero policy probability against itself equals `1`. -/
theorem policyRatio_self {pi : ℝ} (hpi : pi ≠ 0) : policyRatio pi pi = 1 :=
  div_self hpi

/-- Nonnegativity of `policyRatio piNew piOld` for nonnegative probabilities `piNew` and
`piOld`. -/
theorem policyRatio_nonneg {piNew piOld : ℝ} (hNew : 0 ≤ piNew) (hOld : 0 ≤ piOld) :
    0 ≤ policyRatio piNew piOld :=
  div_nonneg hNew hOld

/-- One-step temporal-difference (TD) advantage
$\Omega(s_t, a_t) = r_t + \lambda V_{\phi^{\mathrm{old}}}(s_{t+1}) -
V_{\phi^{\mathrm{old}}}(s_t)$. -/
def tdAdvantage (reward lambda vNext vCurr : ℝ) : ℝ :=
  reward + lambda * vNext - vCurr

/-- Definitional formula for `tdAdvantage reward lambda vNext vCurr`. -/
theorem tdAdvantage_def (reward lambda vNext vCurr : ℝ) :
    tdAdvantage reward lambda vNext vCurr = reward + lambda * vNext - vCurr :=
  rfl

/-- Interval clipping function $\mathrm{clip}(x, \mathrm{lo}, \mathrm{hi}) =
\max(\mathrm{lo}, \min(x, \mathrm{hi}))$. -/
def clipInterval (x lo hi : ℝ) : ℝ :=
  max lo (min x hi)

/-- Definitional formula for `clipInterval x lo hi`. -/
theorem clipInterval_def (x lo hi : ℝ) :
    clipInterval x lo hi = max lo (min x hi) :=
  rfl

/-- When `lo ≤ hi`, `clipInterval x lo hi` equals `min hi (max lo x)`. -/
theorem clipInterval_eq_min_max (x : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    clipInterval x lo hi = min hi (max lo x) := by
  rw [clipInterval_def, max_min_distrib_left, max_eq_right h, min_comm]

/-- When `lo ≤ x` and `x ≤ hi`, `clipInterval x lo hi` leaves `x` unchanged. -/
theorem clipInterval_eq_self {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clipInterval x lo hi = x := by
  rw [clipInterval_def, min_eq_left hhi, max_eq_right hlo]

/-- When `lo ≤ hi`, `clipInterval x lo hi` lies in the closed interval `[lo, hi]`. -/
theorem clipInterval_mem_Icc (x : ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    lo ≤ clipInterval x lo hi ∧ clipInterval x lo hi ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- Unclipped PPO surrogate integrand $\beta \cdot \Omega$. -/
def ppoUnclippedIntegrand (beta adv : ℝ) : ℝ :=
  beta * adv

/-- Definitional formula for `ppoUnclippedIntegrand beta adv`. -/
theorem ppoUnclippedIntegrand_def (beta adv : ℝ) :
    ppoUnclippedIntegrand beta adv = beta * adv :=
  rfl

/-- Clipped PPO surrogate integrand
$\min(\beta \Omega, \mathrm{clip}(\beta, 1 - \varepsilon, 1 + \varepsilon)\Omega)$. -/
def ppoClipIntegrand (beta adv eps : ℝ) : ℝ :=
  min (beta * adv) (clipInterval beta (1 - eps) (1 + eps) * adv)

/-- Definitional formula for `ppoClipIntegrand beta adv eps`. -/
theorem ppoClipIntegrand_def (beta adv eps : ℝ) :
    ppoClipIntegrand beta adv eps =
      min (beta * adv) (clipInterval beta (1 - eps) (1 + eps) * adv) :=
  rfl

/-- Pointwise pessimistic bound: the clipped PPO integrand never exceeds the unclipped
integrand. -/
theorem ppoClipIntegrand_le_unclipped (beta adv eps : ℝ) :
    ppoClipIntegrand beta adv eps ≤ ppoUnclippedIntegrand beta adv :=
  min_le_left _ _

/-- When `0 ≤ eps` and `beta ∈ [1 - eps, 1 + eps]`, the clipped PPO integrand equals the
unclipped integrand. -/
theorem ppoClipIntegrand_eq_of_mem_Icc (adv : ℝ) {beta eps : ℝ}
    (heps : 0 ≤ eps) (hlo : 1 - eps ≤ beta) (hhi : beta ≤ 1 + eps) :
    ppoClipIntegrand beta adv eps = ppoUnclippedIntegrand beta adv := by
  rw [ppoClipIntegrand_def, clipInterval_eq_min_max beta (by linarith),
    max_eq_right hlo, min_eq_right hhi, min_self, ppoUnclippedIntegrand_def]

/-- For nonnegative advantage `0 ≤ adv` and `0 ≤ eps`, `ppoClipIntegrand beta adv eps` simplifies
to `min beta (1 + eps) * adv`. -/
theorem ppoClipIntegrand_pos_adv (beta : ℝ) {adv eps : ℝ} (heps : 0 ≤ eps) (hadv : 0 ≤ adv) :
    ppoClipIntegrand beta adv eps = min beta (1 + eps) * adv := by
  rw [ppoClipIntegrand_def, ← min_mul_of_nonneg _ _ hadv,
    clipInterval_eq_min_max beta (by linarith), min_comm (1 + eps),
    ← min_assoc, min_eq_left (le_max_right _ _)]

/-- For nonpositive advantage `adv ≤ 0` and `0 ≤ eps`, `ppoClipIntegrand beta adv eps` simplifies
to `max beta (1 - eps) * adv`. -/
theorem ppoClipIntegrand_neg_adv (beta : ℝ) {adv eps : ℝ} (heps : 0 ≤ eps) (hadv : adv ≤ 0) :
    ppoClipIntegrand beta adv eps = max beta (1 - eps) * adv := by
  have hneg : ∀ a b : ℝ, min (a * adv) (b * adv) = max a b * adv := fun a b ↦ by
    rcases le_total a b with hab | hab
    · rw [min_eq_right (mul_le_mul_of_nonpos_right hab hadv), max_eq_right hab]
    · rw [min_eq_left (mul_le_mul_of_nonpos_right hab hadv), max_eq_left hab]
  rw [ppoClipIntegrand_def, hneg, clipInterval_eq_min_max beta (by linarith),
    min_comm (1 + eps), max_min_distrib_left, max_eq_right (le_max_right _ _),
    min_eq_left (max_le ((by linarith : 1 - eps ≤ 1 + eps).trans (le_max_right _ _))
      (le_max_left beta (1 + eps))),
    max_comm]

/-- When the policy ratio is `1` and `0 ≤ eps`, `ppoClipIntegrand 1 adv eps` equals `adv`. -/
theorem ppoClipIntegrand_one (adv : ℝ) {eps : ℝ} (heps : 0 ≤ eps) :
    ppoClipIntegrand 1 adv eps = adv := by
  rw [ppoClipIntegrand_eq_of_mem_Icc adv heps (by linarith) (by linarith),
    ppoUnclippedIntegrand_def, one_mul]

/-- Absolute-value bound `|ppoClipIntegrand beta adv eps| ≤ (1 + eps) * |adv|` when
`0 ≤ beta`, `beta ≤ 1 + eps`, `0 ≤ eps`, and `eps ≤ 1`. -/
theorem abs_ppoClipIntegrand_le (adv : ℝ) {beta eps : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1 + eps) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    |ppoClipIntegrand beta adv eps| ≤ (1 + eps) * |adv| := by
  have h1m : 0 ≤ 1 - eps := sub_nonneg.mpr heps1
  rcases le_total 0 adv with hadv | hadv
  · rw [ppoClipIntegrand_pos_adv beta heps0 hadv, abs_mul,
      abs_of_nonneg (le_min hbeta0 (by linarith)), abs_of_nonneg hadv]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hadv
  · rw [ppoClipIntegrand_neg_adv beta heps0 hadv, abs_mul,
      abs_of_nonneg (le_max_of_le_right h1m), abs_of_nonpos hadv]
    exact mul_le_mul_of_nonneg_right (max_le hbeta1 (by linarith)) (neg_nonneg.mpr hadv)

/-- One-sided upper bound `ppoClipIntegrand beta adv eps ≤ (1 + eps) * |adv|` when
`0 ≤ beta`, `0 ≤ eps`, and `eps ≤ 1` (without requiring `beta ≤ 1 + eps`). -/
theorem ppoClipIntegrand_le_mul_abs (adv : ℝ) {beta eps : ℝ}
    (hbeta0 : 0 ≤ beta) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) :
    ppoClipIntegrand beta adv eps ≤ (1 + eps) * |adv| := by
  have h1m : 0 ≤ 1 - eps := sub_nonneg.mpr heps1
  rcases le_total 0 adv with hadv | hadv
  · rw [ppoClipIntegrand_pos_adv beta heps0 hadv, abs_of_nonneg hadv]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hadv
  · rw [ppoClipIntegrand_neg_adv beta heps0 hadv, abs_of_nonpos hadv]
    have hnonpos : max beta (1 - eps) * adv ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_max_of_le_left hbeta0) hadv
    have hnonneg : 0 ≤ (1 + eps) * -adv :=
      mul_nonneg (by linarith [h1m]) (neg_nonneg.mpr hadv)
    exact hnonpos.trans hnonneg

private lemma ppoClipIntegrand_eq_div_mul (b a eps : ℝ) :
    ppoClipIntegrand b a eps = ppoClipIntegrand ((b * a) / a) a eps := by
  by_cases ha : a = 0
  · simp [ppoClipIntegrand_def, ha]
  · rw [mul_div_cancel_right₀ b ha]

end SurrogateIntegrands

section SurrogateExpectations

/-- Measure-theoretic unclipped PPO surrogate objective
$\mathbb{E}_{\mu}[\beta(\omega) \Omega(\omega)]$. -/
noncomputable def ppoSurrogateObj {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (beta adv : Ω → ℝ) : ℝ :=
  ∫ ω, ppoUnclippedIntegrand (beta ω) (adv ω) ∂μ

/-- Definitional integral representation of `ppoSurrogateObj μ beta adv`. -/
theorem ppoSurrogateObj_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (beta adv : Ω → ℝ) :
    ppoSurrogateObj μ beta adv = ∫ ω, ppoUnclippedIntegrand (beta ω) (adv ω) ∂μ :=
  rfl

/-- Measure-theoretic clipped PPO surrogate objective
$\mathbb{E}_{\mu}[\min(\beta(\omega)\Omega(\omega),
\mathrm{clip}(\beta(\omega), 1-\varepsilon, 1+\varepsilon)\Omega(\omega))]$. -/
noncomputable def ppoClipSurrogateObj {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (beta adv : Ω → ℝ) (eps : ℝ) : ℝ :=
  ∫ ω, ppoClipIntegrand (beta ω) (adv ω) eps ∂μ

/-- Definitional integral representation of `ppoClipSurrogateObj μ beta adv eps`. -/
theorem ppoClipSurrogateObj_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (beta adv : Ω → ℝ) (eps : ℝ) :
    ppoClipSurrogateObj μ beta adv eps = ∫ ω, ppoClipIntegrand (beta ω) (adv ω) eps ∂μ :=
  rfl

/-- Expectational pessimistic bound: when both surrogate integrands are `μ`-integrable,
`ppoClipSurrogateObj μ beta adv eps ≤ ppoSurrogateObj μ beta adv`. -/
theorem ppoClipSurrogateObj_le {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {beta adv : Ω → ℝ} {eps : ℝ}
    (hc : MeasureTheory.Integrable (fun ω ↦ ppoClipIntegrand (beta ω) (adv ω) eps) μ)
    (hu : MeasureTheory.Integrable (fun ω ↦ ppoUnclippedIntegrand (beta ω) (adv ω)) μ) :
    ppoClipSurrogateObj μ beta adv eps ≤ ppoSurrogateObj μ beta adv := by
  rw [ppoClipSurrogateObj_def, ppoSurrogateObj_def]
  exact MeasureTheory.integral_mono hc hu fun ω ↦
    ppoClipIntegrand_le_unclipped (beta ω) (adv ω) eps

/-- Integrability of the clipped PPO surrogate integrand when `0 ≤ eps ≤ 1`, `beta` is
`μ`-a.e. strongly measurable, `adv` is `μ`-integrable, and `beta ω ∈ [0, 1 + eps]` `μ`-a.e. -/
theorem ppoClipSurrogateObj_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {beta adv : Ω → ℝ} {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hbeta_meas : MeasureTheory.AEStronglyMeasurable beta μ)
    (hadv_int : MeasureTheory.Integrable adv μ)
    (hbeta_nonneg : ∀ᵐ ω ∂μ, 0 ≤ beta ω)
    (hbeta_le : ∀ᵐ ω ∂μ, beta ω ≤ 1 + eps) :
    MeasureTheory.Integrable (fun ω ↦ ppoClipIntegrand (beta ω) (adv ω) eps) μ := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ ppoClipIntegrand (beta ω) (adv ω) eps) μ := by
    simp only [ppoClipIntegrand_def, clipInterval_def]
    exact (hbeta_meas.mul hadv_int.aestronglyMeasurable).inf
      ((MeasureTheory.aestronglyMeasurable_const.sup
        (hbeta_meas.inf MeasureTheory.aestronglyMeasurable_const)).mul
        hadv_int.aestronglyMeasurable)
  refine (hadv_int.norm.const_mul (1 + eps)).mono' hmeas ?_
  filter_upwards [hbeta_nonneg, hbeta_le] with ω h0 h1
  simpa only [Real.norm_eq_abs] using abs_ppoClipIntegrand_le (adv ω) h0 h1 heps0 heps1

/-- Integrability of the clipped PPO surrogate integrand when `0 ≤ eps ≤ 1`, `0 ≤ beta` `μ`-a.e.,
and both the unclipped integrand `fun ω ↦ beta ω * adv ω` and `adv` are `μ`-integrable. -/
theorem ppoClipSurrogateObj_integrable_of_unclipped {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {beta adv : Ω → ℝ} {eps : ℝ}
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hbeta_nonneg : ∀ᵐ ω ∂μ, 0 ≤ beta ω)
    (hunclipped : MeasureTheory.Integrable (fun ω ↦ beta ω * adv ω) μ)
    (hadv_int : MeasureTheory.Integrable adv μ) :
    MeasureTheory.Integrable (fun ω ↦ ppoClipIntegrand (beta ω) (adv ω) eps) μ := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ ppoClipIntegrand (beta ω) (adv ω) eps) μ := by
    have heq : (fun ω ↦ ppoClipIntegrand (beta ω) (adv ω) eps) =
        fun ω ↦ ppoClipIntegrand ((beta ω * adv ω) / adv ω) (adv ω) eps :=
      funext fun ω ↦ ppoClipIntegrand_eq_div_mul (beta ω) (adv ω) eps
    rw [heq]
    simp only [ppoClipIntegrand_def, clipInterval_def]
    have hdiv : MeasureTheory.AEStronglyMeasurable (fun ω ↦ (beta ω * adv ω) / adv ω) μ :=
      (hunclipped.aemeasurable.div hadv_int.aemeasurable).aestronglyMeasurable
    exact (hdiv.mul hadv_int.aestronglyMeasurable).inf
      ((MeasureTheory.aestronglyMeasurable_const.sup
        (hdiv.inf MeasureTheory.aestronglyMeasurable_const)).mul
        hadv_int.aestronglyMeasurable)
  refine (hunclipped.norm.add (hadv_int.norm.const_mul (1 + eps))).mono' hmeas ?_
  filter_upwards [hbeta_nonneg] with ω hbeta0
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total 0 (adv ω) with hadv | hadv
  · rw [ppoClipIntegrand_pos_adv (beta ω) heps0 hadv, abs_mul,
      abs_of_nonneg (le_min hbeta0 (by linarith)), abs_of_nonneg hadv]
    have h1 : min (beta ω) (1 + eps) * adv ω ≤ (1 + eps) * adv ω :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hadv
    linarith [abs_nonneg (beta ω * adv ω)]
  · have h1m : 0 ≤ 1 - eps := sub_nonneg.mpr heps1
    rw [ppoClipIntegrand_neg_adv (beta ω) heps0 hadv, abs_mul,
      abs_of_nonneg (le_max_of_le_right h1m), abs_of_nonpos hadv]
    rcases le_total (beta ω) (1 - eps) with hle | hle
    · rw [max_eq_right hle]
      have h1 : (1 - eps) * -adv ω ≤ (1 + eps) * -adv ω :=
        mul_le_mul_of_nonneg_right (by linarith) (neg_nonneg.mpr hadv)
      linarith [abs_nonneg (beta ω * adv ω)]
    · have habs : beta ω * -adv ω = |beta ω * adv ω| := by
        rw [abs_mul, abs_of_nonneg hbeta0, abs_of_nonpos hadv]
      rw [max_eq_left hle, habs]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 + eps) (neg_nonneg.mpr hadv)]

/-- When `0 ≤ eps` and `beta ω ∈ Set.Icc (1 - eps) (1 + eps)` `μ`-a.e., the clipped and
unclipped PPO surrogate expectations coincide. -/
theorem ppoClipSurrogateObj_eq_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {beta : Ω → ℝ} (adv : Ω → ℝ) {eps : ℝ}
    (heps : 0 ≤ eps) (hae : ∀ᵐ ω ∂μ, beta ω ∈ Set.Icc (1 - eps) (1 + eps)) :
    ppoClipSurrogateObj μ beta adv eps = ppoSurrogateObj μ beta adv := by
  rw [ppoClipSurrogateObj_def, ppoSurrogateObj_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  exact ppoClipIntegrand_eq_of_mem_Icc (adv ω) heps hω.1 hω.2

end SurrogateExpectations

section CriticAndSGD

/-- One-step temporal-difference critic target $\hat{R}(s_t, a_t) = r_t + \lambda
V_{\phi^{\mathrm{old}}}(s_{t+1})$. -/
def criticTarget (reward lambda vNext : ℝ) : ℝ :=
  reward + lambda * vNext

/-- Definitional formula for `criticTarget reward lambda vNext`. -/
theorem criticTarget_def (reward lambda vNext : ℝ) :
    criticTarget reward lambda vNext = reward + lambda * vNext :=
  rfl

/-- Identity expressing `tdAdvantage` as `criticTarget` minus the current state value. -/
theorem tdAdvantage_eq_criticTarget_sub (reward lambda vNext vCurr : ℝ) :
    tdAdvantage reward lambda vNext vCurr = criticTarget reward lambda vNext - vCurr :=
  rfl

/-- Mini-batch mean squared error (MSE) critic loss over `Q` sampled transitions. -/
noncomputable def criticBatchMSE {Q : ℕ} (vPred target : Fin Q → ℝ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q : Fin Q, (vPred q - target q) ^ 2

/-- Definitional formula for `criticBatchMSE vPred target`. -/
theorem criticBatchMSE_def {Q : ℕ} (vPred target : Fin Q → ℝ) :
    criticBatchMSE vPred target = (1 / (Q : ℝ)) * ∑ q : Fin Q, (vPred q - target q) ^ 2 :=
  rfl

/-- Nonnegativity of the mini-batch critic MSE loss. -/
theorem criticBatchMSE_nonneg {Q : ℕ} (vPred target : Fin Q → ℝ) :
    0 ≤ criticBatchMSE vPred target :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg Q))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a nonempty mini-batch (`0 < Q`), `criticBatchMSE vPred target = 0` if and only if every
predicted value matches its target. -/
theorem criticBatchMSE_eq_zero_iff {Q : ℕ} (hQ : 0 < Q) (vPred target : Fin Q → ℝ) :
    criticBatchMSE vPred target = 0 ↔ ∀ q, vPred q = target q := by
  have hQ_ne : (1 / (Q : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hQ.ne')
  rw [criticBatchMSE_def, mul_eq_zero, or_iff_right hQ_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Mini-batch stochastic gradient descent (SGD) parameter update in `EuclideanSpace ℝ (Fin d)`
over `Q` sampled gradients with learning rate `lr`. -/
noncomputable def sgdUpdateVec {d : ℕ} (thetaOld : EuclideanSpace ℝ (Fin d)) (lr : ℝ) {Q : ℕ}
    (grads : Fin Q → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  thetaOld - (lr / (Q : ℝ)) • ∑ q : Fin Q, grads q

/-- Definitional formula for `sgdUpdateVec thetaOld lr grads`. -/
theorem sgdUpdateVec_def {d : ℕ} (thetaOld : EuclideanSpace ℝ (Fin d)) (lr : ℝ) {Q : ℕ}
    (grads : Fin Q → EuclideanSpace ℝ (Fin d)) :
    sgdUpdateVec thetaOld lr grads = thetaOld - (lr / (Q : ℝ)) • ∑ q : Fin Q, grads q :=
  rfl

/-- Coordinatewise evaluation of `sgdUpdateVec thetaOld lr grads` at index `i`. -/
@[simp, grind =]
theorem sgdUpdateVec_apply {d : ℕ} (thetaOld : EuclideanSpace ℝ (Fin d)) (lr : ℝ) {Q : ℕ}
    (grads : Fin Q → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sgdUpdateVec thetaOld lr grads i =
      thetaOld i - (lr / (Q : ℝ)) * ∑ q : Fin Q, grads q i := by
  rw [sgdUpdateVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  congr 2
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  change e (∑ q : Fin Q, grads q) i = ∑ q : Fin Q, e (grads q) i
  rw [map_sum, Finset.sum_apply]

/-- A mini-batch SGD update with zero learning rate leaves `thetaOld` unchanged. -/
@[simp]
theorem sgdUpdateVec_zero_lr {d : ℕ} (thetaOld : EuclideanSpace ℝ (Fin d)) {Q : ℕ}
    (grads : Fin Q → EuclideanSpace ℝ (Fin d)) :
    sgdUpdateVec thetaOld 0 grads = thetaOld := by
  simp [sgdUpdateVec_def]

/-- A mini-batch SGD update with identically zero sample gradients leaves `thetaOld`
unchanged. -/
@[simp]
theorem sgdUpdateVec_zero_grads {d : ℕ} (thetaOld : EuclideanSpace ℝ (Fin d)) (lr : ℝ)
    {Q : ℕ} :
    sgdUpdateVec thetaOld lr (fun _ : Fin Q ↦ (0 : EuclideanSpace ℝ (Fin d))) = thetaOld := by
  simp [sgdUpdateVec_def]

end CriticAndSGD

end Papers.arxiv_2402_16629
