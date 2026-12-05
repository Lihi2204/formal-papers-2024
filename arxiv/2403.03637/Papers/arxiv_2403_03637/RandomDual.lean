module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.PoincareExponential
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Random Dual Norms, Gaussian Positive-Part Second Moments, and WLLN Bounds

This module formalizes in Lean with standard axioms the analytic and probabilistic ingredients
supporting the random-duality evaluation of random linear programs:

1. **Gaussian positive-part second moment**: closed-form evaluation of
   $\mathbb{E}[\max(Z - t, 0)^2] = (t^2 + 1) Q(t) - t \phi(t)$ for $Z \sim \mathcal{N}(0, 1)$,
   its `erfc` representation, derivative, strict positivity, strict monotonicity, asymptotic limits,
   uniform quadratic growth, and $L^2(\mathcal{N}(0, 1))$ Lipschitz / perturbation estimates.
2. **Mills' ratio third-order asymptotic upper bound**: refined upper bound
   $R(t) < t^{-1} - t^{-3} + 3 t^{-5}$ for $t > 0$ and the consequent limit
   $t^2 (1 - t R(t)) \to 1$ as $t \to +\infty$.
3. **Expectations and Poincaré concentration of random dual norms**: second moments, mean-to-RMS
   variance gaps, and explicit sub-gamma tail bounds for `(Real.sqrt n)⁻¹ * ‖c + r_y • h‖`,
   `(Real.sqrt n)⁻¹ * ‖h‖`, `|(Real.sqrt n)⁻¹ * ⟪h, u⟫|`, and
   `(Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (r_x * g i - a i) 0)‖` under
   `ProbabilityTheory.stdGaussian`.
4. **$L^1$ truncation weak law of large numbers**: convergence in probability of normalized
   triangular sums `(n : ℝ)⁻¹ * ∑ i : Fin (m n), f (a i)` to `α * ∫ z, f z ∂ν` for i.i.d.
   variables with law `ν` and integrable `f`, assuming `(m n : ℝ) / n → α`.

## Main declarations

* `Papers.«arxiv-2403.03637».gaussianPosPartSqMean`,
  `Papers.«arxiv-2403.03637».gaussianPosPartSqMean_def`,
  `Papers.«arxiv-2403.03637».gaussianPosPartSqMean_eq_erfc`,
  `Papers.«arxiv-2403.03637».integral_max_sub_sq_gaussianReal`,
  `Papers.«arxiv-2403.03637».hasDerivAt_gaussianPosPartSqMean`,
  `Papers.«arxiv-2403.03637».gaussianPosPartSqMean_pos`,
  `Papers.«arxiv-2403.03637».strictAnti_gaussianPosPartSqMean`,
  `Papers.«arxiv-2403.03637».continuous_gaussianPosPartSqMean`,
  `Papers.«arxiv-2403.03637».gaussianPosPartSqMean_zero`,
  `Papers.«arxiv-2403.03637».tendsto_gaussianPosPartSqMean_atTop`,
  `Papers.«arxiv-2403.03637».tendsto_gaussianPosPartSqMean_atBot`,
  `Papers.«arxiv-2403.03637».abs_sqrt_gaussianPosPartSqMean_sub_le`,
  `Papers.«arxiv-2403.03637».abs_sqrt_mul_gaussianPosPartSqMean_sub_le`,
  `Papers.«arxiv-2403.03637».abs_gaussianPosPartSqMean_sub_half_le`,
  `Papers.«arxiv-2403.03637».gaussianPosPartSqMean_le_two_mul_one_add_sq`,
  `Papers.«arxiv-2403.03637».abs_sqrt_sq_mul_gaussianPosPartSqMean_sub_le`
* `Papers.«arxiv-2403.03637».millsRatio_lt_inv_sub_inv_cube_add`,
  `Papers.«arxiv-2403.03637».one_sub_three_div_sq_lt_sq_mul_one_sub_mul_millsRatio`,
  `Papers.«arxiv-2403.03637».sq_mul_one_sub_mul_millsRatio_lt_div_add_one`,
  `Papers.«arxiv-2403.03637».tendsto_sq_mul_one_sub_mul_millsRatio_atTop`
* `Papers.«arxiv-2403.03637».lipschitzWith_div_sqrt_norm_add_smul`,
  `Papers.«arxiv-2403.03637».integral_sq_div_sqrt_norm_add_smul`,
  `Papers.«arxiv-2403.03637».abs_integral_div_sqrt_norm_add_smul_sub_le`,
  `Papers.«arxiv-2403.03637».measureReal_abs_div_sqrt_norm_add_smul_sub_ge_le`,
  `Papers.«arxiv-2403.03637».lipschitzWith_div_sqrt_norm`,
  `Papers.«arxiv-2403.03637».integral_sq_div_sqrt_norm`,
  `Papers.«arxiv-2403.03637».abs_integral_div_sqrt_norm_sub_one_le`,
  `Papers.«arxiv-2403.03637».measureReal_abs_div_sqrt_norm_sub_one_ge_le`,
  `Papers.«arxiv-2403.03637».measureReal_abs_div_sqrt_inner_ge_le`,
  `Papers.«arxiv-2403.03637».lipschitzWith_div_sqrt_norm_posPart_sub`,
  `Papers.«arxiv-2403.03637».integral_sq_div_sqrt_norm_posPart_sub`,
  `Papers.«arxiv-2403.03637».integral_sq_div_sqrt_norm_posPart`,
  `Papers.«arxiv-2403.03637».abs_integral_div_sqrt_norm_posPart_sub_sub_le`,
  `Papers.«arxiv-2403.03637».measureReal_abs_div_sqrt_norm_posPart_sub_ge_le`
* `Papers.«arxiv-2403.03637».tendsto_measureReal_abs_div_sum_sub_integral_ge`

## Source correspondence

`randlppltwdth.tex`:
- Section 3 (`eq:ta18a2`, `eq:ta18a3`, `eq:ta18a4`, `eq:lemma2ta16a0`):
  `gaussianPosPartSqMean`, `integral_max_sub_sq_gaussianReal`,
  `integral_sq_div_sqrt_norm_add_smul`, `integral_sq_div_sqrt_norm_posPart_sub`, and the
  associated Poincaré concentration bounds and $L^1$ truncation WLLN for random `a`.
- Section 3.1 (`eq:alpjainf`): `millsRatio_lt_inv_sub_inv_cube_add` and
  `tendsto_sq_mul_one_sub_mul_millsRatio_atTop` support the $\alpha \to \infty$ asymptotics.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Real Set
open scoped ContDiff Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03637

/-! ### 1. Gaussian positive-part second moment function -/

section GaussianPosPartSqMean

/-- The Gaussian positive-part second moment function
$\mathbb{E}[\max(Z - t, 0)^2] = (t^2 + 1) Q(t) - t \phi(t)$ for $Z \sim \mathcal{N}(0, 1)$. -/
def gaussianPosPartSqMean (t : ℝ) : ℝ :=
  (t ^ 2 + 1) * ProbabilityTheory.gaussianQ t - t * ProbabilityTheory.gaussianPDFReal 0 1 t

/-- Definitional unfolding of `gaussianPosPartSqMean`. -/
theorem gaussianPosPartSqMean_def (t : ℝ) :
    gaussianPosPartSqMean t =
      (t ^ 2 + 1) * ProbabilityTheory.gaussianQ t - t * ProbabilityTheory.gaussianPDFReal 0 1 t :=
  rfl

/-- Closed-form complementary error function representation of `gaussianPosPartSqMean`. -/
theorem gaussianPosPartSqMean_eq_erfc (t : ℝ) :
    gaussianPosPartSqMean t =
      (1 / 2) * (t ^ 2 + 1) * TauCeti.Real.erfc (t / Real.sqrt 2) -
        t * Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rw [gaussianPosPartSqMean_def, ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  ring_nf

private lemma memLp_id_stdGaussianReal :
    MemLp (fun z : ℝ ↦ z) 2 (ProbabilityTheory.gaussianReal 0 1) :=
  memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top

private lemma integrable_sub_sq_gaussianReal (t : ℝ) :
    Integrable (fun z : ℝ ↦ (z - t) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  have h2 : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_id_stdGaussianReal.integrable_sq
  have h1 : Integrable (fun z : ℝ ↦ z) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_id_stdGaussianReal.integrable one_le_two
  have hfun : (fun z : ℝ ↦ (z - t) ^ 2) = fun z : ℝ ↦ z ^ 2 - 2 * t * z + t ^ 2 := by
    ext z; ring
  rw [hfun]
  exact (h2.sub (h1.const_mul (2 * t))).add (integrable_const (t ^ 2))

private lemma integrable_max_sub_sq_gaussianReal (t : ℝ) :
    Integrable (fun z : ℝ ↦ max (z - t) 0 ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  refine (integrable_sub_sq_gaussianReal t).mono'
    (by fun_prop : Continuous (fun z : ℝ ↦ max (z - t) 0 ^ 2)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg (max (z - t) 0)), ← sq_abs (z - t)]
  refine pow_le_pow_left₀ (le_max_right _ _) ?_ 2
  rcases le_total (z - t) 0 with h | h
  · rw [max_eq_right h]; exact abs_nonneg _
  · rw [max_eq_left h]; exact le_abs_self _

private lemma integrable_sub_sq_mul_gaussianPDFReal (t : ℝ) :
    Integrable (fun z : ℝ ↦ (z - t) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z) := by
  have hsq := integrable_sub_sq_gaussianReal t
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero] at hsq
  refine hsq.congr (.of_forall fun z ↦ ?_)
  simp [smul_eq_mul, mul_comm]

/-- Second moment of the truncated normal variable $\max(Z - t, 0)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_max_sub_sq_gaussianReal (t : ℝ) :
    ∫ z : ℝ, max (z - t) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) =
      gaussianPosPartSqMean t := by
  have h_eq1 : ∫ z : ℝ, max (z - t) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z * max (z - t) 0 ^ 2 := by
    simpa only [smul_eq_mul] using
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
        (f := fun z : ℝ ↦ max (z - t) 0 ^ 2) one_ne_zero
  have h_eq2 : ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z * max (z - t) 0 ^ 2 =
      ∫ z in Set.Ioi t, (z - t) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z := by
    have hzero : ∀ z ∉ Set.Ioi t,
        ProbabilityTheory.gaussianPDFReal 0 1 z * max (z - t) 0 ^ 2 = 0 := by
      intro z hz
      rw [Set.mem_Ioi, not_lt] at hz
      simp [max_eq_right (sub_nonpos.mpr hz)]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hz)), mul_comm]
  let G : ℝ → ℝ := fun z ↦
    -(z - 2 * t) * ProbabilityTheory.gaussianPDFReal 0 1 z -
      (t ^ 2 + 1) * ProbabilityTheory.gaussianQ z
  have hderiv : ∀ z ∈ Set.Ioi t,
      HasDerivAt G ((z - t) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z) z := by
    intro z _
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u - 2 * t)) (-1) z :=
      ((hasDerivAt_id' z).sub_const (2 * t)).neg
    have hpdf := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z
    simp only [sub_zero, NNReal.coe_one, div_one] at hpdf
    have hq := ProbabilityTheory.hasDerivAt_gaussianQ z
    refine ((hlin.fun_mul hpdf).fun_sub (hq.const_mul (t ^ 2 + 1))).congr_deriv ?_
    ring
  have hcont : ContinuousWithinAt G (Set.Ici t) t := by
    have hGc : Continuous G := by
      dsimp [G]
      exact (((continuous_id.sub continuous_const).neg).mul
        (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : ℕ∞)) 0 1).continuous).sub
        (continuous_const.mul ProbabilityTheory.continuous_gaussianQ)
    exact hGc.continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun z : ℝ ↦ (z - t) ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 z)
      (Set.Ioi t) :=
    (integrable_sub_sq_mul_gaussianPDFReal t).integrableOn
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hzphi : Filter.Tendsto (fun z : ℝ ↦ z * ProbabilityTheory.gaussianPDFReal 0 1 z)
        Filter.atTop (nhds 0) :=
      TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atTop_le_cocompact
    have hphi : Filter.Tendsto (fun z : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 z)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (.of_forall fun z ↦ gaussianPDFReal_nonneg 0 1 z) ?_ hzphi
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      exact le_mul_of_one_le_left (gaussianPDFReal_nonneg 0 1 z) hz
    have hlim : Filter.Tendsto G Filter.atTop
        (nhds (-0 + 2 * t * 0 - (t ^ 2 + 1) * 0)) := by
      have heq : G = fun z ↦
          -(z * ProbabilityTheory.gaussianPDFReal 0 1 z) +
            2 * t * ProbabilityTheory.gaussianPDFReal 0 1 z -
            (t ^ 2 + 1) * ProbabilityTheory.gaussianQ z := by
        ext z; dsimp [G]; ring
      rw [heq]
      exact ((hzphi.neg).add (hphi.const_mul (2 * t))).sub
        (ProbabilityTheory.tendsto_gaussianQ_atTop.const_mul (t ^ 2 + 1))
    simpa only [neg_zero, mul_zero, add_zero, sub_zero] using hlim
  rw [h_eq1, h_eq2, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
  dsimp [G, gaussianPosPartSqMean]
  ring

/-- Derivative of `gaussianPosPartSqMean` at any `t : ℝ`. -/
theorem hasDerivAt_gaussianPosPartSqMean (t : ℝ) :
    HasDerivAt gaussianPosPartSqMean
      (2 * (t * ProbabilityTheory.gaussianQ t - ProbabilityTheory.gaussianPDFReal 0 1 t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 1
  have h2 := ProbabilityTheory.hasDerivAt_gaussianQ t
  have h3 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
  simp only [sub_zero, NNReal.coe_one, div_one] at h3
  have hfun : gaussianPosPartSqMean = fun u : ℝ ↦
      (u ^ 2 + 1) * ProbabilityTheory.gaussianQ u - u * ProbabilityTheory.gaussianPDFReal 0 1 u :=
    rfl
  rw [hfun]
  refine ((h1.fun_mul h2).fun_sub ((hasDerivAt_id' t).fun_mul h3)).congr_deriv ?_
  ring

/-- `gaussianPosPartSqMean` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianPosPartSqMean : Continuous gaussianPosPartSqMean :=
  Differentiable.continuous fun t ↦ (hasDerivAt_gaussianPosPartSqMean t).differentiableAt

/-- `gaussianPosPartSqMean` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_gaussianPosPartSqMean : StrictAnti gaussianPosPartSqMean := by
  have hmono : StrictMono (fun t ↦ -gaussianPosPartSqMean t) := by
    refine strictMono_of_hasDerivAt_pos (fun t ↦ (hasDerivAt_gaussianPosPartSqMean t).fun_neg) ?_
    intro t
    have hlt := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal t
    linarith
  intro a b hab
  exact neg_lt_neg_iff.mp (hmono hab)

/-- `gaussianPosPartSqMean` is strictly positive everywhere on $\mathbb{R}$. -/
theorem gaussianPosPartSqMean_pos (t : ℝ) : 0 < gaussianPosPartSqMean t := by
  have hlt := ProbabilityTheory.div_add_one_lt_millsRatio t
  rw [ProbabilityTheory.millsRatio_def] at hlt
  have hφ : 0 < ProbabilityTheory.gaussianPDFReal 0 1 t :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
  have hden : 0 < t ^ 2 + 1 := by positivity
  rw [div_lt_div_iff₀ hden hφ] at hlt
  rw [gaussianPosPartSqMean_def]
  linarith

/-- `gaussianPosPartSqMean` is nonnegative everywhere on $\mathbb{R}$. -/
theorem gaussianPosPartSqMean_nonneg (t : ℝ) : 0 ≤ gaussianPosPartSqMean t :=
  (gaussianPosPartSqMean_pos t).le

/-- Evaluation of `gaussianPosPartSqMean` at the origin: $\mathbb{E}[\max(Z, 0)^2] = 1 / 2$. -/
@[simp, grind =]
theorem gaussianPosPartSqMean_zero : gaussianPosPartSqMean 0 = 1 / 2 := by
  simp [gaussianPosPartSqMean_def, ProbabilityTheory.gaussianQ_zero]

/-- Asymptotic decay `gaussianPosPartSqMean t → 0` as `t → +∞`. -/
theorem tendsto_gaussianPosPartSqMean_atTop :
    Filter.Tendsto gaussianPosPartSqMean Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ / t) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (.of_forall gaussianPosPartSqMean_nonneg) ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hmr := ProbabilityTheory.mul_millsRatio_lt_one t
  have hφ : 0 < ProbabilityTheory.gaussianPDFReal 0 1 t :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
  have hqt : ProbabilityTheory.gaussianQ t =
      ProbabilityTheory.millsRatio t * ProbabilityTheory.gaussianPDFReal 0 1 t :=
    ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal t
  have hmul : t * gaussianPosPartSqMean t < ProbabilityTheory.gaussianPDFReal 0 1 t := by
    rw [gaussianPosPartSqMean_def, hqt]
    have hexpr : t * ((t ^ 2 + 1) * (ProbabilityTheory.millsRatio t *
        ProbabilityTheory.gaussianPDFReal 0 1 t) -
        t * ProbabilityTheory.gaussianPDFReal 0 1 t) =
        ProbabilityTheory.gaussianPDFReal 0 1 t *
          (t ^ 2 * (t * ProbabilityTheory.millsRatio t - 1) +
            t * ProbabilityTheory.millsRatio t) := by ring
    rw [hexpr]
    have hbr : t ^ 2 * (t * ProbabilityTheory.millsRatio t - 1) +
        t * ProbabilityTheory.millsRatio t < 1 := by
      nlinarith [sq_nonneg t]
    nlinarith
  have hφ_le : ProbabilityTheory.gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    exact mul_le_of_le_one_right (by positivity) hexp
  exact ((lt_div_iff₀' ht).mpr hmul).le.trans (div_le_div_of_nonneg_right hφ_le ht.le)

/-- Divergence `gaussianPosPartSqMean t → +∞` as `t → -∞`. -/
theorem tendsto_gaussianPosPartSqMean_atBot :
    Filter.Tendsto gaussianPosPartSqMean Filter.atBot Filter.atTop := by
  refine tendsto_atTop_mono' Filter.atBot ?_ tendsto_neg_atBot_atTop
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have hq : 1 / 2 ≤ ProbabilityTheory.gaussianQ t := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.antitone_gaussianQ ht
  have hφ_nonneg : 0 ≤ -t * ProbabilityTheory.gaussianPDFReal 0 1 t :=
    mul_nonneg (neg_nonneg.mpr ht) (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)
  have h1 : (t ^ 2 + 1) / 2 ≤ (t ^ 2 + 1) * ProbabilityTheory.gaussianQ t := by
    nlinarith [sq_nonneg t]
  have h2 : -t ≤ (t ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (t + 1)]
  rw [gaussianPosPartSqMean_def]
  linarith

private lemma abs_sqrt_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v w : Ω → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hw0 : ∀ x, 0 ≤ w x)
    (huv : ∀ x, u x ≤ v x + w x) (hvu : ∀ x, v x ≤ u x + w x)
    (hum : AEStronglyMeasurable u μ) (hvm : AEStronglyMeasurable v μ)
    (hwm : AEStronglyMeasurable w μ)
    (hu_int : Integrable (fun x ↦ u x ^ 2) μ)
    (hv_int : Integrable (fun x ↦ v x ^ 2) μ)
    (hw_int : Integrable (fun x ↦ w x ^ 2) μ) :
    |Real.sqrt (∫ x, u x ^ 2 ∂μ) - Real.sqrt (∫ x, v x ^ 2 ∂μ)| ≤
      Real.sqrt (∫ x, w x ^ 2 ∂μ) := by
  have hcs : ∀ {a b : Ω → ℝ}, (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      AEStronglyMeasurable a μ → AEStronglyMeasurable b μ →
      Integrable (fun x ↦ a x ^ 2) μ → Integrable (fun x ↦ b x ^ 2) μ →
      Integrable (fun x ↦ a x * b x) μ ∧
        ∫ x, a x * b x ∂μ ≤
          Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
    intro a b ha0 hb0 ham hbm ha_int hb_int
    have hdom_ab : Integrable (fun x ↦ (a x ^ 2 + b x ^ 2) / 2) μ :=
      (ha_int.add hb_int).div_const 2
    have hab_int : Integrable (fun x ↦ a x * b x) μ := by
      refine hdom_ab.mono' (ham.mul hbm) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 x) (hb0 x))]
      nlinarith [sq_nonneg (a x - b x)]
    refine ⟨hab_int, ?_⟩
    set A : ℝ := Real.sqrt (∫ x, a x ^ 2 ∂μ)
    set B : ℝ := Real.sqrt (∫ x, b x ^ 2 ∂μ)
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have ha_nn : 0 ≤ ∫ x, a x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hb_nn : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    rcases eq_or_lt_of_le ha_nn with ha_zero | ha_pos
    · have ha_ae : (fun x ↦ a x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) ha_int).mp ha_zero.symm
      have hab_ae : (fun x ↦ a x * b x) =ᵐ[μ] 0 := by
        filter_upwards [ha_ae] with x hx
        have hax : a x = 0 := sq_eq_zero_iff.mp hx
        simp [hax]
      rw [integral_congr_ae hab_ae]
      simpa using mul_nonneg hA0 hB0
    · rcases eq_or_lt_of_le hb_nn with hb_zero | hb_pos
      · have hb_ae : (fun x ↦ b x ^ 2) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hb_int).mp hb_zero.symm
        have hab_ae : (fun x ↦ a x * b x) =ᵐ[μ] 0 := by
          filter_upwards [hb_ae] with x hx
          have hbx : b x = 0 := sq_eq_zero_iff.mp hx
          simp [hbx]
        rw [integral_congr_ae hab_ae]
        simpa using mul_nonneg hA0 hB0
      · have hA_pos : 0 < A := Real.sqrt_pos.mpr ha_pos
        have hB_pos : 0 < B := Real.sqrt_pos.mpr hb_pos
        have hpt (x : Ω) : 2 * A * B * (a x * b x) ≤ B ^ 2 * a x ^ 2 + A ^ 2 * b x ^ 2 := by
          nlinarith [sq_nonneg (B * a x - A * b x)]
        have hint_rhs : Integrable (fun x ↦ B ^ 2 * a x ^ 2 + A ^ 2 * b x ^ 2) μ :=
          (ha_int.const_mul (B ^ 2)).add (hb_int.const_mul (A ^ 2))
        have hint_le := integral_mono (hab_int.const_mul (2 * A * B)) hint_rhs hpt
        rw [integral_const_mul, integral_add (ha_int.const_mul _) (hb_int.const_mul _),
          integral_const_mul, integral_const_mul] at hint_le
        have hAsq : A ^ 2 = ∫ x, a x ^ 2 ∂μ := Real.sq_sqrt ha_nn
        have hBsq : B ^ 2 = ∫ x, b x ^ 2 ∂μ := Real.sq_sqrt hb_nn
        rw [← hAsq, ← hBsq] at hint_le
        exact le_of_mul_le_mul_left (hint_le.trans_eq (by ring)) (by positivity : 0 < 2 * A * B)
  have hstep : ∀ {a b : Ω → ℝ}, (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) →
      (∀ x, a x ≤ b x + w x) → AEStronglyMeasurable a μ → AEStronglyMeasurable b μ →
      Integrable (fun x ↦ a x ^ 2) μ → Integrable (fun x ↦ b x ^ 2) μ →
      Real.sqrt (∫ x, a x ^ 2 ∂μ) ≤
        Real.sqrt (∫ x, b x ^ 2 ∂μ) + Real.sqrt (∫ x, w x ^ 2 ∂μ) := by
    intro a b ha0 hb0 hab ham hbm ha_int hb_int
    obtain ⟨hbw_int, hbw_cs⟩ := hcs hb0 hw0 hbm hwm hb_int hw_int
    have hpt (x : Ω) : a x ^ 2 ≤ (b x ^ 2 + 2 * (b x * w x)) + w x ^ 2 := by
      have h1 : a x ^ 2 ≤ (b x + w x) ^ 2 :=
        pow_le_pow_left₀ (ha0 x) (hab x) 2
      linarith
    have h_b2bw : Integrable (fun x ↦ b x ^ 2 + 2 * (b x * w x)) μ :=
      hb_int.add (hbw_int.const_mul 2)
    have hint_rhs : Integrable (fun x ↦ (b x ^ 2 + 2 * (b x * w x)) + w x ^ 2) μ :=
      h_b2bw.add hw_int
    have hint_le := integral_mono ha_int hint_rhs hpt
    rw [integral_add h_b2bw hw_int, integral_add hb_int (hbw_int.const_mul 2),
      integral_const_mul] at hint_le
    have hb_sq : Real.sqrt (∫ x, b x ^ 2 ∂μ) ^ 2 = ∫ x, b x ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
    have hw_sq : Real.sqrt (∫ x, w x ^ 2 ∂μ) ^ 2 = ∫ x, w x ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
    have ha_sq : ∫ x, a x ^ 2 ∂μ ≤
        (Real.sqrt (∫ x, b x ^ 2 ∂μ) + Real.sqrt (∫ x, w x ^ 2 ∂μ)) ^ 2 := by
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, ha_sq⟩
  exact abs_sub_le_iff.mpr
    ⟨by linarith [hstep hu0 hv0 huv hum hvm hu_int hv_int],
     by linarith [hstep hv0 hu0 hvu hvm hum hv_int hu_int]⟩

/-- $L^2(\mathcal{N}(0,1))$ contraction: `t ↦ √(gaussianPosPartSqMean t)` is 1-Lipschitz. -/
theorem abs_sqrt_gaussianPosPartSqMean_sub_le (t s : ℝ) :
    |Real.sqrt (gaussianPosPartSqMean t) - Real.sqrt (gaussianPosPartSqMean s)| ≤ |t - s| := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let u : ℝ → ℝ := fun z ↦ max (z - t) 0
  let v : ℝ → ℝ := fun z ↦ max (z - s) 0
  let w : ℝ → ℝ := fun _ ↦ |t - s|
  have h1 := abs_sqrt_integral_sub_le (μ := γ) (u := u) (v := v) (w := w)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) (fun _ ↦ abs_nonneg _)
    (fun z ↦ max_le (by
      have := le_abs_self (s - t)
      rw [abs_sub_comm] at this
      linarith [le_max_left (z - s) 0]) (by positivity))
    (fun z ↦ max_le (by
      have := le_abs_self (t - s)
      linarith [le_max_left (z - t) 0]) (by positivity))
    (by fun_prop) (by fun_prop) aestronglyMeasurable_const
    (integrable_max_sub_sq_gaussianReal t) (integrable_max_sub_sq_gaussianReal s)
    (integrable_const (|t - s| ^ 2))
  simpa [γ, u, v, w, integral_max_sub_sq_gaussianReal, Real.sqrt_sq_eq_abs] using h1

/-- Scaled $L^2$ perturbation bound for `Real.sqrt (c * gaussianPosPartSqMean t)`. -/
theorem abs_sqrt_mul_gaussianPosPartSqMean_sub_le {c : ℝ} (hc : 0 ≤ c) (t s : ℝ) :
    |Real.sqrt (c * gaussianPosPartSqMean t) - Real.sqrt (c * gaussianPosPartSqMean s)| ≤
      Real.sqrt c * |t - s| := by
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg c)]
  exact mul_le_mul_of_nonneg_left (abs_sqrt_gaussianPosPartSqMean_sub_le t s) (Real.sqrt_nonneg c)

/-- Deviation bound for `gaussianPosPartSqMean t` around `gaussianPosPartSqMean 0 = 1 / 2`. -/
theorem abs_gaussianPosPartSqMean_sub_half_le (t : ℝ) :
    |gaussianPosPartSqMean t - 1 / 2| ≤ |t| * (Real.sqrt 2 + |t|) := by
  have hsqrt := abs_sqrt_gaussianPosPartSqMean_sub_le t 0
  rw [gaussianPosPartSqMean_zero, sub_zero] at hsqrt
  set a : ℝ := Real.sqrt (gaussianPosPartSqMean t)
  set b : ℝ := Real.sqrt (1 / 2 : ℝ)
  have ha_sq : a ^ 2 = gaussianPosPartSqMean t := Real.sq_sqrt (gaussianPosPartSqMean_nonneg t)
  have hb_sq : b ^ 2 = 1 / 2 := Real.sq_sqrt (by positivity)
  have h2b : 2 * b = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * b), mul_pow, hb_sq]
    norm_num
  have ha_le : a ≤ b + |t| := by linarith [(abs_le.mp hsqrt).2]
  have hab_le : a + b ≤ Real.sqrt 2 + |t| := by linarith
  have hab0 : 0 ≤ a + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc |gaussianPosPartSqMean t - 1 / 2|
      = |a ^ 2 - b ^ 2| := by rw [ha_sq, hb_sq]
    _ = |(a - b) * (a + b)| := by congr 1; ring
    _ = |a - b| * (a + b) := by rw [abs_mul, abs_of_nonneg hab0]
    _ ≤ |t| * (Real.sqrt 2 + |t|) := mul_le_mul hsqrt hab_le hab0 (abs_nonneg t)

/-- Uniform quadratic upper bound `gaussianPosPartSqMean t ≤ 2 * (1 + t ^ 2)`. -/
theorem gaussianPosPartSqMean_le_two_mul_one_add_sq (t : ℝ) :
    gaussianPosPartSqMean t ≤ 2 * (1 + t ^ 2) := by
  rw [← integral_max_sub_sq_gaussianReal t]
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_id_stdGaussianReal.integrable_sq
  have hdom : Integrable (fun z : ℝ ↦ 2 * (z ^ 2 + t ^ 2))
      (ProbabilityTheory.gaussianReal 0 1) :=
    (hz2.add (integrable_const _)).const_mul 2
  have hmono : ∫ z : ℝ, max (z - t) 0 ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) ≤
      ∫ z : ℝ, 2 * (z ^ 2 + t ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) := by
    refine integral_mono (integrable_max_sub_sq_gaussianReal t) hdom fun z ↦ ?_
    rcases le_total (z - t) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h]; nlinarith [sq_nonneg (z + t)]
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_add hz2 (integrable_const _),
    TauCeti.Probability.integral_sq_gaussianReal 0 1, integral_const]
  simp

/-- Scale-lipschitz bound for $x \mapsto x \sqrt{\mathrm{gaussianPosPartSqMean}(a / x)}$ on
$(0, \infty)$. -/
theorem abs_sqrt_sq_mul_gaussianPosPartSqMean_sub_le {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (a : ℝ) :
    |x * Real.sqrt (gaussianPosPartSqMean (a / x)) -
        x' * Real.sqrt (gaussianPosPartSqMean (a / x'))| ≤ |x - x'| := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  let u : ℝ → ℝ := fun z ↦ max (x * z - a) 0
  let v : ℝ → ℝ := fun z ↦ max (x' * z - a) 0
  let w : ℝ → ℝ := fun z ↦ |x - x'| * |z|
  have hmul_max (y : ℝ) (hy : 0 < y) (z : ℝ) :
      max (y * z - a) 0 = y * max (z - a / y) 0 := by
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero, mul_sub, mul_div_cancel₀ _ hy.ne']
  have hint_eq (y : ℝ) (hy : 0 < y) :
      Real.sqrt (∫ z : ℝ, max (y * z - a) 0 ^ 2 ∂γ) =
        y * Real.sqrt (gaussianPosPartSqMean (a / y)) := by
    have hfun : (fun z : ℝ ↦ max (y * z - a) 0 ^ 2) =
        fun z : ℝ ↦ y ^ 2 * max (z - a / y) 0 ^ 2 := by
      ext z; rw [hmul_max y hy z, mul_pow]
    rw [hfun, integral_const_mul, integral_max_sub_sq_gaussianReal,
      Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
  have hu_int : Integrable (fun z : ℝ ↦ u z ^ 2) γ := by
    have hfun : (fun z : ℝ ↦ u z ^ 2) = fun z : ℝ ↦ x ^ 2 * max (z - a / x) 0 ^ 2 := by
      ext z; simp only [u]; rw [hmul_max x hx z, mul_pow]
    rw [hfun]
    exact (integrable_max_sub_sq_gaussianReal (a / x)).const_mul _
  have hv_int : Integrable (fun z : ℝ ↦ v z ^ 2) γ := by
    have hfun : (fun z : ℝ ↦ v z ^ 2) = fun z : ℝ ↦ x' ^ 2 * max (z - a / x') 0 ^ 2 := by
      ext z; simp only [v]; rw [hmul_max x' hx' z, mul_pow]
    rw [hfun]
    exact (integrable_max_sub_sq_gaussianReal (a / x')).const_mul _
  have hw_int : Integrable (fun z : ℝ ↦ w z ^ 2) γ := by
    have hfun : (fun z : ℝ ↦ w z ^ 2) = fun z : ℝ ↦ |x - x'| ^ 2 * z ^ 2 := by
      ext z; simp only [w, mul_pow, sq_abs]
    rw [hfun]
    exact memLp_id_stdGaussianReal.integrable_sq.const_mul _
  have hw_eval : Real.sqrt (∫ z : ℝ, w z ^ 2 ∂γ) = |x - x'| := by
    have hfun : (fun z : ℝ ↦ w z ^ 2) = fun z : ℝ ↦ |x - x'| ^ 2 * z ^ 2 := by
      ext z; simp only [w, mul_pow, sq_abs]
    rw [hfun, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp only [NNReal.coe_one, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_one]
    exact Real.sqrt_sq (abs_nonneg _)
  have h1 := abs_sqrt_integral_sub_le (μ := γ) (u := u) (v := v) (w := w)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    (fun z ↦ mul_nonneg (abs_nonneg _) (abs_nonneg z))
    (fun z ↦ max_le (by
      have hmul : (x - x') * z ≤ |x - x'| * |z| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      linarith [le_max_left (x' * z - a) 0]) (by positivity))
    (fun z ↦ max_le (by
      have hmul : (x' - x) * z ≤ |x - x'| * |z| :=
        (le_abs_self _).trans (by rw [abs_mul, abs_sub_comm])
      linarith [le_max_left (x * z - a) 0]) (by positivity))
    (by fun_prop) (by fun_prop) (by fun_prop) hu_int hv_int hw_int
  rwa [hint_eq x hx, hint_eq x' hx', hw_eval] at h1

end GaussianPosPartSqMean

/-! ### 2. Mills' ratio third-order asymptotic upper bound -/

section MillsRatioAsymptotics

/-- Third-order asymptotic upper bound for Mills' ratio on `(0, ∞)`:
$R(t) < t^{-1} - t^{-3} + 3 t^{-5}$. -/
theorem millsRatio_lt_inv_sub_inv_cube_add {t : ℝ} (ht : 0 < t) :
    ProbabilityTheory.millsRatio t < t⁻¹ - t ^ (-3 : ℤ) + 3 * t ^ (-5 : ℤ) := by
  let F : ℝ → ℝ := fun u ↦
    -(u⁻¹ - (u ^ 3)⁻¹ + 3 * (u ^ 5)⁻¹) * Real.exp (-u ^ 2 / 2)
  let F' : ℝ → ℝ := fun u ↦ (1 + 15 / u ^ 6) * Real.exp (-u ^ 2 / 2)
  have hderiv : ∀ u ∈ Set.Ioi t, HasDerivAt F (F' u) u := by
    intro u hu
    have hu_pos : 0 < u := ht.trans hu
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_ne
    have h3 : HasDerivAt (fun x : ℝ ↦ (x ^ 3)⁻¹) (-(3 * u ^ 2) / (u ^ 3) ^ 2) u :=
      (hasDerivAt_pow 3 u).inv (pow_ne_zero 3 hu_ne)
    have h5 : HasDerivAt (fun x : ℝ ↦ (x ^ 5)⁻¹) (-(5 * u ^ 4) / (u ^ 5) ^ 2) u :=
      (hasDerivAt_pow 5 u).inv (pow_ne_zero 5 hu_ne)
    have hpre : HasDerivAt (fun x : ℝ ↦ -(x⁻¹ - (x ^ 3)⁻¹ + 3 * (x ^ 5)⁻¹))
        (-(-(u ^ 2)⁻¹ - (-(3 * u ^ 2) / (u ^ 3) ^ 2) + 3 * (-(5 * u ^ 4) / (u ^ 5) ^ 2))) u :=
      ((h1.sub h3).add (h5.const_mul 3)).neg
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (-u * Real.exp (-u ^ 2 / 2)) u := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-u) u := by
        simpa using (((hasDerivAt_pow 2 u).neg).div_const 2).congr_deriv (by ring)
      exact (harg.exp).congr_deriv (by ring)
    refine (hpre.fun_mul hexp).congr_deriv ?_
    dsimp [F']
    field_simp [hu_ne]
    ring
  have hcont : ContinuousWithinAt F (Set.Ici t) t := by
    have ht_ne : t ≠ 0 := ht.ne'
    have hc1 : ContinuousAt (fun x : ℝ ↦ -(x⁻¹ - (x ^ 3)⁻¹ + 3 * (x ^ 5)⁻¹)) t :=
      (((continuousAt_id.inv₀ ht_ne).sub ((continuousAt_id.pow 3).inv₀ (pow_ne_zero 3 ht_ne))).add
        (((continuousAt_id.pow 5).inv₀ (pow_ne_zero 5 ht_ne)).const_mul 3)).neg
    have hc2 : ContinuousAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) t := by fun_prop
    exact (hc1.mul hc2).continuousWithinAt
  have hexp_int : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by
    have hfun : (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) = fun u : ℝ ↦ Real.exp (-(1 / 2) * u ^ 2) := by
      ext u; congr 1; ring
    rw [hfun]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hint : IntegrableOn F' (Set.Ioi t) := by
    refine (hexp_int.const_mul (1 + 15 / t ^ 6)).integrableOn.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).continuousOn
      refine continuousOn_const.add (continuousOn_const.div (continuous_pow 6).continuousOn ?_)
      intro u hu
      exact pow_ne_zero 6 (ht.trans hu).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := ht.trans hu
      have hpow : t ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ ht.le (le_of_lt hu) 6
      have hdiv : 15 / u ^ 6 ≤ 15 / t ^ 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      have hF'_nn : 0 ≤ F' u := by dsimp [F']; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hF'_nn]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hpoly : Filter.Tendsto (fun u : ℝ ↦ -(u⁻¹ - (u ^ 3)⁻¹ + 3 * (u ^ 5)⁻¹))
        Filter.atTop (nhds (-(0 - 0 + 3 * 0))) := by
      have h1 : Filter.Tendsto (fun u : ℝ ↦ u⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
      have h3 : Filter.Tendsto (fun u : ℝ ↦ (u ^ 3)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
      have h5 : Filter.Tendsto (fun u : ℝ ↦ (u ^ 5)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
      exact ((h1.sub h3).add (h5.const_mul 3)).neg
    have hexp_lim : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun u ↦ (Real.exp_pos _).le) (fun u ↦ ?_)
        (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp 1))
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 1)])
    have hlim := hpoly.mul hexp_lim
    rwa [show -(0 - 0 + 3 * 0) * (0 : ℝ) = 0 by norm_num] at hlim
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hdiff_pos : 0 < ∫ u in Set.Ioi t, (15 / u ^ 6) * Real.exp (-u ^ 2 / 2) := by
    let c : ℝ := (15 / (t + 1) ^ 6) * Real.exp (-(t + 1) ^ 2 / 2)
    have hc_pos : 0 < c := by positivity
    have hint_diff : IntegrableOn (fun u : ℝ ↦ (15 / u ^ 6) * Real.exp (-u ^ 2 / 2))
        (Set.Ioi t) := by
      have heq : (fun u : ℝ ↦ (15 / u ^ 6) * Real.exp (-u ^ 2 / 2)) =
          fun u ↦ F' u - Real.exp (-u ^ 2 / 2) := by
        ext u; dsimp [F']; ring
      rw [heq]
      exact hint.sub hexp_int.integrableOn
    have hmono1 : c ≤ ∫ u in Set.Ioc t (t + 1), (15 / u ^ 6) * Real.exp (-u ^ 2 / 2) := by
      have hvol : c = ∫ _ in Set.Ioc t (t + 1), c := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
        simp
      rw [hvol]
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
        (hint_diff.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
      have hu_pos : 0 < u := ht.trans hu.1
      have hpow : u ^ 6 ≤ (t + 1) ^ 6 := pow_le_pow_left₀ hu_pos.le hu.2 6
      have hexp_le : Real.exp (-(t + 1) ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, ht])
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
        hexp_le (by positivity) (by positivity)
    have hmono2 : ∫ u in Set.Ioc t (t + 1), (15 / u ^ 6) * Real.exp (-u ^ 2 / 2) ≤
        ∫ u in Set.Ioi t, (15 / u ^ 6) * Real.exp (-u ^ 2 / 2) := by
      refine MeasureTheory.setIntegral_mono_set hint_diff
        (.of_forall fun u ↦ by positivity) Set.Ioc_subset_Ioi_self.eventuallySubset
    linarith
  have hsplit : ∫ u in Set.Ioi t, F' u =
      (∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2)) +
        ∫ u in Set.Ioi t, (15 / u ^ 6) * Real.exp (-u ^ 2 / 2) := by
    have hint_diff : IntegrableOn (fun u : ℝ ↦ (15 / u ^ 6) * Real.exp (-u ^ 2 / 2))
        (Set.Ioi t) := by
      have heq : (fun u : ℝ ↦ (15 / u ^ 6) * Real.exp (-u ^ 2 / 2)) =
          fun u ↦ F' u - Real.exp (-u ^ 2 / 2) := by
        ext u; dsimp [F']; ring
      rw [heq]
      exact hint.sub hexp_int.integrableOn
    rw [← MeasureTheory.integral_add hexp_int.integrableOn hint_diff]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [F']
    ring
  have hlt_int : ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2) <
      (t⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹) * Real.exp (-t ^ 2 / 2) := by
    have hval : 0 - F t = (t⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹) * Real.exp (-t ^ 2 / 2) := by
      dsimp [F]; ring
    linarith
  rw [ProbabilityTheory.millsRatio_eq_exp_mul_integral]
  have hmul := mul_lt_mul_of_pos_left hlt_int (Real.exp_pos (t ^ 2 / 2))
  have hexp_cancel : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  have hpow3 : (t ^ 3)⁻¹ = t ^ (-3 : ℤ) := by rw [zpow_neg]; norm_cast
  have hpow5 : (t ^ 5)⁻¹ = t ^ (-5 : ℤ) := by rw [zpow_neg]; norm_cast
  rw [← hpow3, ← hpow5]
  calc Real.exp (t ^ 2 / 2) * ∫ u in Set.Ioi t, Real.exp (-u ^ 2 / 2)
      < Real.exp (t ^ 2 / 2) * ((t⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹) * Real.exp (-t ^ 2 / 2)) :=
        hmul
    _ = (t⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹) * (Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) := by
        ring
    _ = t⁻¹ - (t ^ 3)⁻¹ + 3 * (t ^ 5)⁻¹ := by rw [hexp_cancel, mul_one]

/-- Second-order lower bound `1 - 3 / t ^ 2 < t ^ 2 * (1 - t * millsRatio t)` for `t > 0`. -/
theorem one_sub_three_div_sq_lt_sq_mul_one_sub_mul_millsRatio {t : ℝ} (ht : 0 < t) :
    1 - 3 / t ^ 2 < t ^ 2 * (1 - t * ProbabilityTheory.millsRatio t) := by
  have hlt := millsRatio_lt_inv_sub_inv_cube_add ht
  have hmul : t * ProbabilityTheory.millsRatio t < 1 - 1 / t ^ 2 + 3 / t ^ 4 := by
    have h1 := mul_lt_mul_of_pos_left hlt ht
    have hz3 : t ^ (-3 : ℤ) = (t ^ 3)⁻¹ := by rw [zpow_neg]; norm_cast
    have hz5 : t ^ (-5 : ℤ) = (t ^ 5)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz3, hz5] at h1
    refine h1.trans_eq ?_
    field_simp [ht.ne']
  have hdiff : 1 / t ^ 2 - 3 / t ^ 4 < 1 - t * ProbabilityTheory.millsRatio t := by linarith
  have hmul2 := mul_lt_mul_of_pos_left hdiff (sq_pos_of_pos ht)
  refine hmul2.trans_eq' ?_
  field_simp [ht.ne']

/-- Upper bound `t ^ 2 * (1 - t * millsRatio t) < t ^ 2 / (t ^ 2 + 1)` for `t > 0`. -/
theorem sq_mul_one_sub_mul_millsRatio_lt_div_add_one {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (1 - t * ProbabilityTheory.millsRatio t) < t ^ 2 / (t ^ 2 + 1) := by
  have hlt := ProbabilityTheory.div_add_one_lt_millsRatio t
  have hmul : t ^ 2 / (t ^ 2 + 1) < t * ProbabilityTheory.millsRatio t := by
    have h1 := mul_lt_mul_of_pos_left hlt ht
    rwa [← mul_div_assoc, ← sq] at h1
  have hdiff : 1 - t * ProbabilityTheory.millsRatio t < 1 / (t ^ 2 + 1) := by
    have hx1 : t ^ 2 + 1 ≠ 0 := by positivity
    have h1 : 1 - t ^ 2 / (t ^ 2 + 1) = 1 / (t ^ 2 + 1) := by
      field_simp [hx1]; ring
    linarith
  have hmul2 := mul_lt_mul_of_pos_left hdiff (sq_pos_of_pos ht)
  rwa [← mul_div_assoc, mul_one] at hmul2

/-- Asymptotic limit `t ^ 2 * (1 - t * millsRatio t) → 1` as `t → +∞`. -/
theorem tendsto_sq_mul_one_sub_mul_millsRatio_atTop :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 * (1 - t * ProbabilityTheory.millsRatio t))
      Filter.atTop (nhds 1) := by
  have hden : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop (by norm_num)
  have hlow : Filter.Tendsto (fun t : ℝ ↦ 1 - 3 / t ^ 2) Filter.atTop (nhds 1) := by
    have hzero : Filter.Tendsto (fun t : ℝ ↦ 3 / t ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.sub hzero
  have hup : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + 1)) Filter.atTop (nhds 1) := by
    have hzero : Filter.Tendsto (fun t : ℝ ↦ 1 / (t ^ 2 + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun t ↦ by linarith) hden)
    have heq : (fun t : ℝ ↦ t ^ 2 / (t ^ 2 + 1)) = fun t : ℝ ↦ 1 - 1 / (t ^ 2 + 1) := by
      ext t; have : t ^ 2 + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [heq]
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (one_sub_three_div_sq_lt_sq_mul_one_sub_mul_millsRatio ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (sq_mul_one_sub_mul_millsRatio_lt_div_add_one ht).le

end MillsRatioAsymptotics

/-! ### 3. Expectations and Poincaré concentration of random dual norms -/

section RandomDualNorms

private lemma integral_sq_coord_stdGaussian {m : ℕ} (i : Fin m) :
    ∫ g : EuclideanSpace ℝ (Fin m), (g i) ^ 2 ∂(ProbabilityTheory.stdGaussian _) = 1 := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) i
  have hint : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    memLp_id_stdGaussianReal.integrable_sq
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  have h_eval :
      ∫ x : Fin m → ℝ, (x i) ^ 2
          ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) =
        ∫ z : ℝ, z ^ 2
          ∂((Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1).map
            (Function.eval i)) :=
    (MeasureTheory.integral_map hmp.aemeasurable
      (hmp.map_eq.symm ▸ hint.aestronglyMeasurable)).symm
  change ∫ x : Fin m → ℝ, (x i) ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) = _
  rw [h_eval, hmp.map_eq, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  norm_num

private lemma abs_integral_sub_sqrt_integral_sq_le_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (hf0 : ∀ x, 0 ≤ f x) :
    |∫ x, f x ∂(ProbabilityTheory.stdGaussian E) -
        Real.sqrt (∫ x, f x ^ 2 ∂(ProbabilityTheory.stdGaussian E))| ≤ K := by
  set μ : Measure E := ProbabilityTheory.stdGaussian E
  have hP : μ.PoincareInequality (1 : ℝ≥0) := TauCeti.Probability.poincareInequality_stdGaussian E
  have hL2 : MemLp f 2 μ := hP.memLp_of_lipschitzWith hf 2
  have hvar_le : ProbabilityTheory.variance f μ ≤ (K : ℝ) ^ 2 := by
    simpa using hP.variance_le_of_lipschitzWith zero_le_one hf hL2
  have hvar_eq : ProbabilityTheory.variance f μ =
      (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 :=
    ProbabilityTheory.variance_eq_sub hL2
  set m : ℝ := ∫ x, f x ∂μ
  set s : ℝ := Real.sqrt (∫ x, f x ^ 2 ∂μ)
  have hm0 : 0 ≤ m := integral_nonneg hf0
  have hsq_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hs_sq : s ^ 2 = ∫ x, f x ^ 2 ∂μ := Real.sq_sqrt hsq_nn
  have hvar_nn : 0 ≤ ProbabilityTheory.variance f μ := ProbabilityTheory.variance_nonneg f μ
  have hm_le_s : m ≤ s := by
    have hm2 : m ^ 2 ≤ s ^ 2 := by linarith
    exact (sq_le_sq₀ hm0 (Real.sqrt_nonneg _)).mp hm2
  have hsm_sq : (s - m) ^ 2 ≤ (K : ℝ) ^ 2 := by
    have h1 : (s - m) ^ 2 ≤ (s - m) * (s + m) := by nlinarith
    have h2 : (s - m) * (s + m) = ProbabilityTheory.variance f μ := by linarith
    linarith
  have hsm_le : s - m ≤ K := (sq_le_sq₀ (sub_nonneg.mpr hm_le_s) K.coe_nonneg).mp hsm_sq
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm_le_s)]
  exact hsm_le

private lemma measureReal_stdGaussian_abs_sub_ge_le_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) {s t : ℝ}
    (hs : |∫ x, f x ∂(ProbabilityTheory.stdGaussian E) - s| ≤ K) (ht : (K : ℝ) ≤ t) :
    (ProbabilityTheory.stdGaussian E).real {x | t ≤ |f x - s|} ≤
      2 * Real.exp (-(t - K) ^ 2 / ((K : ℝ) ^ 2 + (K : ℝ) * t)) := by
  set μ : Measure E := ProbabilityTheory.stdGaussian E
  set m : ℝ := ∫ x, f x ∂μ
  have hsub : {x | t ≤ |f x - s|} ⊆ {x | t - K ≤ |f x - m|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have htri : |f x - s| ≤ |f x - m| + |m - s| := abs_sub_le _ _ _
    linarith
  have hP : μ.PoincareInequality (1 : ℝ≥0) := TauCeti.Probability.poincareInequality_stdGaussian E
  have htail := hP.measureReal_abs_sub_integral_ge_le_of_lipschitzWith hf (sub_nonneg.mpr ht)
  simp only [NNReal.coe_one, mul_one, one_mul, Real.sqrt_one] at htail
  have hden : 2 * (K : ℝ) ^ 2 + (K : ℝ) * (t - K) = (K : ℝ) ^ 2 + (K : ℝ) * t := by ring
  rw [hden] at htail
  exact (measureReal_mono hsub).trans htail

/-- Lipschitz continuity of $h \mapsto n^{-1/2} \|c + r_y h\|_2$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_div_sqrt_norm_add_smul {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r_y : ℝ) :
    LipschitzWith (|r_y| / Real.sqrt n).toNNReal
      (fun h : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt n)⁻¹ * ‖c + r_y • h‖) := by
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  have hnorm : |‖c + r_y • h₁‖ - ‖c + r_y • h₂‖| ≤ |r_y| * dist h₁ h₂ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (c + r_y • h₁) - (c + r_y • h₂) = r_y • (h₁ - h₂) by module,
      norm_smul, Real.norm_eq_abs, dist_eq_norm]
  calc (Real.sqrt n)⁻¹ * |‖c + r_y • h₁‖ - ‖c + r_y • h₂‖|
      ≤ (Real.sqrt n)⁻¹ * (|r_y| * dist h₁ h₂) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (Real.sqrt_nonneg n))
    _ = |r_y| / Real.sqrt n * dist h₁ h₂ := by ring

/-- Second moment $\mathbb{E}[(n^{-1/2} \|c + r_y h\|_2)^2] = 1 + r_y^2$ when
$\|c\|_2 = \sqrt{n}$. -/
theorem integral_sq_div_sqrt_norm_add_smul {n : ℕ} (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt n) (r_y : ℝ) :
    ∫ h : EuclideanSpace ℝ (Fin n),
        ((Real.sqrt n)⁻¹ * ‖c + r_y • h‖) ^ 2 ∂(ProbabilityTheory.stdGaussian _) =
      1 + r_y ^ 2 := by
  set μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  have hfun : (fun h : EuclideanSpace ℝ (Fin n) ↦ ((Real.sqrt n)⁻¹ * ‖c + r_y • h‖) ^ 2) =
      fun h ↦ (n : ℝ)⁻¹ * (‖c‖ ^ 2 + 2 * r_y * ⟪c, h⟫ + r_y ^ 2 * ∑ i : Fin n, (h i) ^ 2) := by
    ext h
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      EuclideanSpace.real_norm_sq_eq h]
    ring
  have h_inn_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪c, h⟫) μ :=
    (IsGaussian.memLp_dual μ (innerSL ℝ c) 2 (by simp)).integrable one_le_two
  have h_inn_zero : ∫ h : EuclideanSpace ℝ (Fin n), ⟪c, h⟫ ∂μ = 0 := by
    simpa only [innerSL_apply_apply] using ProbabilityTheory.integral_strongDual_stdGaussian
      (E := EuclideanSpace ℝ (Fin n)) (innerSL ℝ c)
  have h_coord_int (i : Fin n) : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ (h i) ^ 2) μ := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hint : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      memLp_id_stdGaussianReal.integrable_sq
    have hpi : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2)
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) :=
      hmp.integrable_comp_of_integrable hint
    dsimp [μ]
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hpi
  have h_sum_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (h i) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ h_coord_int i
  have h_sum_eq : ∫ h : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, (h i) ^ 2) ∂μ = n := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ h_coord_int i]
    dsimp [μ]
    simp [integral_sq_coord_stdGaussian]
  have h_int1 : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖c‖ ^ 2 + 2 * r_y * ⟪c, h⟫) μ := by
    have h2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ 2 * r_y * ⟪c, h⟫) μ :=
      h_inn_int.const_mul (2 * r_y)
    exact (integrable_const (‖c‖ ^ 2)).add h2
  have h_int2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦
      r_y ^ 2 * ∑ i : Fin n, (h i) ^ 2) μ :=
    h_sum_int.const_mul (r_y ^ 2)
  rw [hfun, integral_const_mul, integral_add h_int1 h_int2,
    integral_add (integrable_const _) (h_inn_int.const_mul (2 * r_y)),
    integral_const, integral_const_mul, integral_const_mul, h_inn_zero, h_sum_eq, hc,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  field_simp [hn_ne]

/-- Mean-to-RMS gap bound $| \mathbb{E}[n^{-1/2} \|c + r_y h\|_2] - \sqrt{1 + r_y^2} | \le
|r_y| / \sqrt{n}$. -/
theorem abs_integral_div_sqrt_norm_add_smul_sub_le {n : ℕ} (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt n) (r_y : ℝ) :
    |∫ h : EuclideanSpace ℝ (Fin n),
        (Real.sqrt n)⁻¹ * ‖c + r_y • h‖ ∂(ProbabilityTheory.stdGaussian _) -
        Real.sqrt (1 + r_y ^ 2)| ≤ |r_y| / Real.sqrt n := by
  have h := abs_integral_sub_sqrt_integral_sq_le_of_lipschitzWith
    (lipschitzWith_div_sqrt_norm_add_smul c r_y)
    (fun h ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg _))
  rw [integral_sq_div_sqrt_norm_add_smul hn hc r_y, Real.coe_toNNReal _ (by positivity)] at h
  exact h

/-- Poincaré concentration bound for $n^{-1/2} \|c + r_y h\|_2$ around $\sqrt{1 + r_y^2}$. -/
theorem measureReal_abs_div_sqrt_norm_add_smul_sub_ge_le {n : ℕ} (hn : 0 < n)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ = Real.sqrt n) (r_y : ℝ)
    {t : ℝ} (ht : |r_y| / Real.sqrt n ≤ t) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {h | t ≤ |(Real.sqrt n)⁻¹ * ‖c + r_y • h‖ - Real.sqrt (1 + r_y ^ 2)|} ≤
      2 * Real.exp (-(t - |r_y| / Real.sqrt n) ^ 2 /
        ((|r_y| / Real.sqrt n) ^ 2 + (|r_y| / Real.sqrt n) * t)) := by
  have h := measureReal_stdGaussian_abs_sub_ge_le_of_lipschitzWith
    (lipschitzWith_div_sqrt_norm_add_smul c r_y)
    (s := Real.sqrt (1 + r_y ^ 2)) (t := t)
    (by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact abs_integral_div_sqrt_norm_add_smul_sub_le hn hc r_y)
    (by rw [Real.coe_toNNReal _ (by positivity)]; exact ht)
  rw [Real.coe_toNNReal (|r_y| / Real.sqrt n) (by positivity)] at h
  exact h

/-- Lipschitz continuity of $h \mapsto n^{-1/2} \|h\|_2$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_div_sqrt_norm (n : ℕ) :
    LipschitzWith ⟨(Real.sqrt n)⁻¹, by positivity⟩
      (fun h : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt n)⁻¹ * ‖h‖) := by
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)),
    dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le h₁ h₂) (inv_nonneg.mpr (Real.sqrt_nonneg n))

/-- Second moment $\mathbb{E}[(n^{-1/2} \|h\|_2)^2] = 1$ for standard Gaussian $h$. -/
theorem integral_sq_div_sqrt_norm {n : ℕ} (hn : 0 < n) :
    ∫ h : EuclideanSpace ℝ (Fin n),
        ((Real.sqrt n)⁻¹ * ‖h‖) ^ 2 ∂(ProbabilityTheory.stdGaussian _) = 1 := by
  have hfun : (fun h : EuclideanSpace ℝ (Fin n) ↦ ((Real.sqrt n)⁻¹ * ‖h‖) ^ 2) =
      fun h ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (h i) ^ 2 := by
    ext h
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.real_norm_sq_eq]
  have h_coord_int (i : Fin n) : Integrable (fun h : EuclideanSpace ℝ (Fin n) ↦ (h i) ^ 2)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hpi : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2)
        (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1) :=
      hmp.integrable_comp_of_integrable memLp_id_stdGaussianReal.integrable_sq
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hpi
  rw [hfun, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h_coord_int i]
  simp only [integral_sq_coord_stdGaussian, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

/-- Mean-to-one gap bound $|\mathbb{E}[n^{-1/2} \|h\|_2] - 1| \le n^{-1/2}$. -/
theorem abs_integral_div_sqrt_norm_sub_one_le {n : ℕ} (hn : 0 < n) :
    |∫ h : EuclideanSpace ℝ (Fin n), (Real.sqrt n)⁻¹ * ‖h‖ ∂(ProbabilityTheory.stdGaussian _) -
        1| ≤ (Real.sqrt n)⁻¹ := by
  have h := abs_integral_sub_sqrt_integral_sq_le_of_lipschitzWith
    (lipschitzWith_div_sqrt_norm n)
    (fun h ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg _))
  rw [integral_sq_div_sqrt_norm hn, Real.sqrt_one] at h
  exact h

/-- Poincaré concentration bound for $n^{-1/2} \|h\|_2$ around $1$. -/
theorem measureReal_abs_div_sqrt_norm_sub_one_ge_le {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : (Real.sqrt n)⁻¹ ≤ t) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {h | t ≤ |(Real.sqrt n)⁻¹ * ‖h‖ - 1|} ≤
      2 * Real.exp (-(t - (Real.sqrt n)⁻¹) ^ 2 / ((Real.sqrt n)⁻¹ ^ 2 + (Real.sqrt n)⁻¹ * t)) :=
  measureReal_stdGaussian_abs_sub_ge_le_of_lipschitzWith
    (lipschitzWith_div_sqrt_norm n) (abs_integral_div_sqrt_norm_sub_one_le hn) ht

/-- Poincaré concentration bound for $|n^{-1/2} \langle h, u \rangle|$ when $\|u\|_2 = 1$. -/
theorem measureReal_abs_div_sqrt_inner_ge_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {h | t ≤ |(Real.sqrt n)⁻¹ * ⟪h, u⟫|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (Real.sqrt n)⁻¹ ^ 2 + (Real.sqrt n)⁻¹ * t)) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦ (Real.sqrt n)⁻¹ * ⟪h, u⟫
  have hLip : LipschitzWith ⟨(Real.sqrt n)⁻¹, by positivity⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)),
      ← inner_sub_left]
    have hcs := (abs_real_inner_le_norm (h₁ - h₂) u).trans_eq (by rw [hu, mul_one])
    exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Real.sqrt_nonneg n))).trans_eq
      (by rw [dist_eq_norm]; rfl)
  have hmean : ∫ h : EuclideanSpace ℝ (Fin n), f h ∂(ProbabilityTheory.stdGaussian _) = 0 := by
    have hfeq : f = fun h ↦ (Real.sqrt n)⁻¹ * (innerSL ℝ u h) := by
      ext h; simp [f, real_inner_comm]
    rw [hfeq, integral_const_mul, ProbabilityTheory.integral_strongDual_stdGaussian, mul_zero]
  have hP : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).PoincareInequality
      (1 : ℝ≥0) := TauCeti.Probability.poincareInequality_stdGaussian _
  have htail := hP.measureReal_abs_sub_integral_ge_le_of_lipschitzWith hLip ht
  dsimp only [f] at htail
  rw [hmean] at htail
  simp only [sub_zero, NNReal.coe_one, one_mul, mul_one, Real.sqrt_one] at htail
  exact htail

/-- Lipschitz continuity of $g \mapsto n^{-1/2} \|\max(r_x g - a, 0)\|_2$ for $r_x \ge 0$. -/
theorem lipschitzWith_div_sqrt_norm_posPart_sub (n : ℕ) {m : ℕ} {r_x : ℝ} (hrx : 0 ≤ r_x)
    (a : Fin m → ℝ) :
    LipschitzWith ⟨r_x / Real.sqrt n, by positivity⟩
      (fun g : EuclideanSpace ℝ (Fin m) ↦
        (Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (r_x * g i - a i) 0)‖) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
  have hnorm_sq :
      ‖WithLp.toLp 2 (fun i ↦ max (r_x * g₁ i - a i) 0) -
          WithLp.toLp 2 (fun i ↦ max (r_x * g₂ i - a i) 0)‖ ^ 2 ≤
        (r_x * dist g₁ g₂) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi : (WithLp.toLp 2 (fun j ↦ max (r_x * g₁ j - a j) 0) -
        WithLp.toLp 2 (fun j ↦ max (r_x * g₂ j - a j) 0)) i =
        max (r_x * g₁ i - a i) 0 - max (r_x * g₂ i - a i) 0 := rfl
    rw [hpi, PiLp.sub_apply]
    have h1 : max (r_x * g₁ i - a i) 0 - max (r_x * g₂ i - a i) 0 ≤ r_x * |g₁ i - g₂ i| := by
      have hmul : r_x * (g₁ i - g₂ i) ≤ r_x * |g₁ i - g₂ i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hrx
      exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (r_x * g₂ i - a i) 0])
        (by positivity))
    have h2 : max (r_x * g₂ i - a i) 0 - max (r_x * g₁ i - a i) 0 ≤ r_x * |g₁ i - g₂ i| := by
      have hmul : r_x * (g₂ i - g₁ i) ≤ r_x * |g₁ i - g₂ i| :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hrx
      exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (r_x * g₁ i - a i) 0])
        (by positivity))
    have habs : |max (r_x * g₁ i - a i) 0 - max (r_x * g₂ i - a i) 0| ≤
        r_x * |g₁ i - g₂ i| :=
      abs_le.mpr ⟨by linarith, h1⟩
    calc (max (r_x * g₁ i - a i) 0 - max (r_x * g₂ i - a i) 0) ^ 2
        = |max (r_x * g₁ i - a i) 0 - max (r_x * g₂ i - a i) 0| ^ 2 := (sq_abs _).symm
      _ ≤ (r_x * |g₁ i - g₂ i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = r_x ^ 2 * (g₁ i - g₂ i) ^ 2 := by rw [mul_pow, sq_abs]
  have hnorm_le :
      |‖WithLp.toLp 2 (fun i ↦ max (r_x * g₁ i - a i) 0)‖ -
          ‖WithLp.toLp 2 (fun i ↦ max (r_x * g₂ i - a i) 0)‖| ≤ r_x * dist g₁ g₂ :=
    (abs_norm_sub_norm_le _ _).trans
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrx dist_nonneg)).mp hnorm_sq)
  refine (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (Real.sqrt_nonneg n))).trans_eq ?_
  change (Real.sqrt n)⁻¹ * (r_x * dist g₁ g₂) = (r_x / Real.sqrt n) * dist g₁ g₂
  ring

/-- Second moment $\mathbb{E}[(n^{-1/2} \|\max(r_x g - a, 0)\|_2)^2] =
n^{-1} \sum_{i=1}^m r_x^2 \, \mathbb{E}[\max(Z - a_i / r_x, 0)^2]$. -/
theorem integral_sq_div_sqrt_norm_posPart_sub {n m : ℕ} {r_x : ℝ} (hrx : 0 < r_x)
    (a : Fin m → ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin m),
        ((Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (r_x * g i - a i) 0)‖) ^ 2
          ∂(ProbabilityTheory.stdGaussian _) =
      (n : ℝ)⁻¹ * ∑ i : Fin m, r_x ^ 2 * gaussianPosPartSqMean (a i / r_x) := by
  have hfun : (fun g : EuclideanSpace ℝ (Fin m) ↦
      ((Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (r_x * g i - a i) 0)‖) ^ 2) =
      fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin m, max (r_x * g i - a i) 0 ^ 2 := by
    ext g
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.real_norm_sq_eq]
  rw [hfun, integral_const_mul, ← ProbabilityTheory.map_pi_eq_stdGaussian,
    MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  have hcoord_eq (i : Fin m) :
      (fun z : ℝ ↦ max (r_x * z - a i) 0 ^ 2) =
        fun z : ℝ ↦ r_x ^ 2 * max (z - a i / r_x) 0 ^ 2 := by
    ext z
    rw [← mul_pow, mul_max_of_nonneg _ _ hrx.le, mul_zero, mul_sub, mul_div_cancel₀ _ hrx.ne']
  have hcoord_int (i : Fin m) :
      Integrable (fun x : Fin m → ℝ ↦ max (r_x * x i - a i) 0 ^ 2)
        (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) := by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) i
    have hint : Integrable (fun z : ℝ ↦ max (r_x * z - a i) 0 ^ 2)
        (ProbabilityTheory.gaussianReal 0 1) :=
      ((integrable_max_sub_sq_gaussianReal (a i / r_x)).const_mul (r_x ^ 2)).congr
        (.of_forall fun z ↦ (congrFun (hcoord_eq i) z).symm)
    exact hmp.integrable_comp_of_integrable hint
  congr 1
  change ∫ x : Fin m → ℝ, ∑ i : Fin m, max (r_x * x i - a i) 0 ^ 2
      ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) = _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) i
  have h_asm :
      AEStronglyMeasurable (fun z : ℝ ↦ max (r_x * z - a i) 0 ^ 2)
        ((Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1).map
          (Function.eval i)) :=
    hmp.map_eq.symm ▸ (by fun_prop : Continuous fun z : ℝ ↦
      max (r_x * z - a i) 0 ^ 2).aestronglyMeasurable
  have h_eval :
      ∫ x : Fin m → ℝ, max (r_x * x i - a i) 0 ^ 2
          ∂(Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1) =
        ∫ z : ℝ, max (r_x * z - a i) 0 ^ 2
          ∂((Measure.pi fun _ : Fin m ↦ ProbabilityTheory.gaussianReal 0 1).map
            (Function.eval i)) :=
    (MeasureTheory.integral_map hmp.aemeasurable h_asm).symm
  rw [h_eval, hmp.map_eq, hcoord_eq i, integral_const_mul, integral_max_sub_sq_gaussianReal]

/-- Specialization of `integral_sq_div_sqrt_norm_posPart_sub` to `r_x = 1` and `a = 0`, yielding
$m / (2n)$. -/
theorem integral_sq_div_sqrt_norm_posPart {n : ℕ} (m : ℕ) :
    ∫ g : EuclideanSpace ℝ (Fin m),
        ((Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (g i) 0)‖) ^ 2
          ∂(ProbabilityTheory.stdGaussian _) =
      (m : ℝ) / (2 * n) := by
  have h := integral_sq_div_sqrt_norm_posPart_sub (n := n) (m := m) (r_x := 1) one_pos (fun _ ↦ 0)
  simp only [one_mul, sub_zero, zero_div, one_pow, gaussianPosPartSqMean_zero, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at h
  rw [h]
  ring

/-- Mean-to-RMS gap bound for $n^{-1/2} \|\max(r_x g - a, 0)\|_2$. -/
theorem abs_integral_div_sqrt_norm_posPart_sub_sub_le {n m : ℕ}
    {r_x : ℝ} (hrx : 0 < r_x) (a : Fin m → ℝ) :
    |∫ g : EuclideanSpace ℝ (Fin m),
        (Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (r_x * g i - a i) 0)‖
          ∂(ProbabilityTheory.stdGaussian _) -
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, r_x ^ 2 * gaussianPosPartSqMean (a i / r_x))| ≤
      r_x / Real.sqrt n := by
  have h := abs_integral_sub_sqrt_integral_sq_le_of_lipschitzWith
    (lipschitzWith_div_sqrt_norm_posPart_sub n hrx.le a)
    (fun g ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg _))
  rw [integral_sq_div_sqrt_norm_posPart_sub hrx a] at h
  exact h

/-- Poincaré concentration bound for $n^{-1/2} \|\max(r_x g - a, 0)\|_2$ around its RMS value. -/
theorem measureReal_abs_div_sqrt_norm_posPart_sub_ge_le {n m : ℕ}
    {r_x : ℝ} (hrx : 0 < r_x) (a : Fin m → ℝ) {t : ℝ} (ht : r_x / Real.sqrt n ≤ t) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).real
        {g | t ≤ |(Real.sqrt n)⁻¹ * ‖WithLp.toLp 2 (fun i ↦ max (r_x * g i - a i) 0)‖ -
          Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin m, r_x ^ 2 * gaussianPosPartSqMean (a i / r_x))|} ≤
      2 * Real.exp (-(t - r_x / Real.sqrt n) ^ 2 /
        ((r_x / Real.sqrt n) ^ 2 + (r_x / Real.sqrt n) * t)) :=
  measureReal_stdGaussian_abs_sub_ge_le_of_lipschitzWith
    (lipschitzWith_div_sqrt_norm_posPart_sub n hrx.le a)
    (abs_integral_div_sqrt_norm_posPart_sub_sub_le hrx a) ht

end RandomDualNorms

/-! ### 4. L^1 truncation WLLN for i.i.d. triangular arrays -/

section L1TruncationWLLN

/-- Weak law of large numbers via $L^1$ truncation for normalized triangular arrays
$(1/n) \sum_{i=1}^{m(n)} f(a_i)$ under i.i.d. product laws `Measure.pi (fun _ : Fin (m n) ↦ ν)`
when $f \in L^1(\nu)$ and $m(n)/n \to \alpha$. -/
theorem tendsto_measureReal_abs_div_sum_sub_integral_ge
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {m : ℕ → ℕ} {f : Ω → ℝ} (hf : Integrable f ν)
    {α : ℝ} (hm : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds α))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {a : Fin (m n) → Ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin (m n), f (a i) - α * ∫ z, f z ∂ν|})
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_α : ℝ := |α| + 1
  have hM_α : 0 < M_α := by dsimp [M_α]; positivity
  let trunc : ℕ → Ω → ℝ := fun k z ↦ max (-(k : ℝ)) (min (k : ℝ) (f z))
  let rem : ℕ → Ω → ℝ := fun k z ↦ f z - trunc k z
  have htrunc_bdd (k : ℕ) (z : Ω) : |trunc k z| ≤ (k : ℝ) := by
    dsimp [trunc]
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htrunc_asm (k : ℕ) : AEStronglyMeasurable (trunc k) ν := by
    have hcont : Continuous (fun y : ℝ ↦ max (-(k : ℝ)) (min (k : ℝ) y)) := by fun_prop
    exact hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have htrunc_memLp (k : ℕ) : MemLp (trunc k) 2 ν :=
    MemLp.of_bound (htrunc_asm k) (k : ℝ) (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; exact htrunc_bdd k z)
  have htrunc_int (k : ℕ) : Integrable (trunc k) ν := (htrunc_memLp k).integrable one_le_two
  have hrem_int (k : ℕ) : Integrable (rem k) ν := hf.sub (htrunc_int k)
  have hrem_le (k : ℕ) (z : Ω) : |rem k z| ≤ |f z| := by
    dsimp [rem, trunc]
    rcases le_or_gt (f z) (-(k : ℝ)) with h1 | h1
    · have hmin : min (k : ℝ) (f z) = f z := min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [hmin, max_eq_left (by linarith)]
      rw [abs_le]; constructor <;> linarith [neg_le_abs (f z), le_abs_self (f z)]
    · rcases le_or_gt (f z) (k : ℝ) with h2 | h2
      · have hmin : min (k : ℝ) (f z) = f z := min_eq_right h2
        rw [hmin, max_eq_right (by linarith), sub_self, abs_zero]
        exact abs_nonneg _
      · have hmin : min (k : ℝ) (f z) = (k : ℝ) := min_eq_left h2.le
        rw [hmin, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        rw [abs_le]; constructor <;> linarith [le_abs_self (f z), Nat.cast_nonneg (α := ℝ) k]
  have hrem_tend : Filter.Tendsto (fun k : ℕ ↦ ∫ z, |rem k z| ∂ν) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ∫ z, |rem k z| ∂ν)
        Filter.atTop (nhds (∫ _ : Ω, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ |f z|)
        (fun k ↦ (hrem_int k).abs.aestronglyMeasurable) hf.norm
        (fun k ↦ .of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hrem_le k z)
        (.of_forall fun z ↦ ?_)
      obtain ⟨K, hK⟩ := exists_nat_ge |f z|
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hkz : |f z| ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
      have h1 : -(k : ℝ) ≤ f z := (abs_le.mp hkz).1
      have h2 : f z ≤ (k : ℝ) := (abs_le.mp hkz).2
      simp [rem, trunc, min_eq_right h2, max_eq_right h1]
    simpa using hlim
  have hη : 0 < min (δ / (4 * M_α)) (δ * ε / (8 * M_α)) := by positivity
  obtain ⟨K, hK⟩ := (hrem_tend.eventually (gt_mem_nhds hη)).exists
  have hK1 : M_α * ∫ z, |rem K z| ∂ν < δ / 4 := by
    have hlt := hK.trans_le (min_le_left _ _)
    calc M_α * ∫ z, |rem K z| ∂ν < M_α * (δ / (4 * M_α)) :=
          mul_lt_mul_of_pos_left hlt hM_α
      _ = δ / 4 := by field_simp [hM_α.ne']
  have hK2 : (M_α * ∫ z, |rem K z| ∂ν) / (δ / 4) < ε / 2 := by
    have hlt := hK.trans_le (min_le_right _ _)
    have hlt2 : M_α * ∫ z, |rem K z| ∂ν < δ * ε / 8 := by
      calc M_α * ∫ z, |rem K z| ∂ν < M_α * (δ * ε / (8 * M_α)) :=
            mul_lt_mul_of_pos_left hlt hM_α
        _ = δ * ε / 8 := by field_simp [hM_α.ne']
    rw [div_lt_iff₀ (by positivity : 0 < δ / 4)]
    linarith
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := eventually_ge_atTop 1
  have hev_ratio : ∀ᶠ n : ℕ in Filter.atTop, (m n : ℝ) / (n : ℝ) ≤ M_α := by
    have hlt : α < M_α := by dsimp [M_α]; linarith [le_abs_self α]
    exact (hm.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hev_t4 : ∀ᶠ n : ℕ in Filter.atTop,
      |((m n : ℝ) / (n : ℝ) - α) * ∫ z, f z ∂ν| < δ / 4 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ |((m n : ℝ) / (n : ℝ) - α) * ∫ z, f z ∂ν|)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ) - α) * ∫ z, f z ∂ν)
          Filter.atTop (nhds 0) := by
        simpa using (hm.sub (tendsto_const_nhds (x := α))).mul_const (∫ z, f z ∂ν)
      simpa using h0.abs
    exact htend.eventually (gt_mem_nhds (by positivity))
  have hev_t1 : ∀ᶠ n : ℕ in Filter.atTop,
      M_α * (K : ℝ) ^ 2 / ((δ / 4) ^ 2 * (n : ℝ)) < ε / 2 := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ M_α * (K : ℝ) ^ 2 / ((δ / 4) ^ 2 * (n : ℝ)))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := (hev_n.and (hev_ratio.and (hev_t4.and hev_t1))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hrat, ht4, ht1⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set μn : Measure (Fin (m n) → Ω) := Measure.pi fun _ : Fin (m n) ↦ ν
  set X1 : (Fin (m n) → Ω) → ℝ := fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin (m n), trunc K (a i)
  set X2 : (Fin (m n) → Ω) → ℝ := fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin (m n), |rem K (a i)|
  have hmp (i : Fin (m n)) := MeasureTheory.measurePreserving_eval
    (fun _ : Fin (m n) ↦ ν) i
  have hX1_memLp : MemLp X1 2 μn := by
    have hsum_fn : (fun a : Fin (m n) → Ω ↦ ∑ i : Fin (m n), trunc K (a i)) =
        ∑ i : Fin (m n), fun a : Fin (m n) → Ω ↦ trunc K (a i) := by
      ext a; simp
    have hsum : MemLp (fun a : Fin (m n) → Ω ↦ ∑ i : Fin (m n), trunc K (a i)) 2 μn := by
      rw [hsum_fn]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ (htrunc_memLp K).comp_measurePreserving (hmp i)
    exact hsum.const_mul (n : ℝ)⁻¹
  have hX1_mean : ∫ a, X1 a ∂μn = ((m n : ℝ) / (n : ℝ)) * ∫ z, trunc K z ∂ν := by
    have hti (i : Fin (m n)) : Integrable (fun a : Fin (m n) → Ω ↦ trunc K (a i)) μn :=
      (hmp i).integrable_comp_of_integrable (htrunc_int K)
    have h_eval (i : Fin (m n)) : ∫ a, trunc K (a i) ∂μn = ∫ z, trunc K z ∂ν := by
      have hm1 :
          ∫ a : Fin (m n) → Ω, trunc K (a i) ∂μn =
            ∫ z : Ω, trunc K z ∂(μn.map (Function.eval i)) :=
        (MeasureTheory.integral_map (hmp i).aemeasurable
          ((hmp i).map_eq.symm ▸ htrunc_asm K)).symm
      rw [hm1, show μn.map (Function.eval i) = ν from (hmp i).map_eq]
    rw [show X1 = fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin (m n), trunc K (a i) from rfl,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hti i]
    simp only [h_eval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hX1_var : ProbabilityTheory.variance X1 μn ≤ M_α * (K : ℝ) ^ 2 / (n : ℝ) := by
    have hsum_fn : (fun a : Fin (m n) → Ω ↦ ∑ i : Fin (m n), trunc K (a i)) =
        ∑ i : Fin (m n), fun a : Fin (m n) → Ω ↦ trunc K (a i) := by
      ext a; simp
    have hvar_sum : ProbabilityTheory.variance (fun a : Fin (m n) → Ω ↦
        ∑ i : Fin (m n), trunc K (a i)) μn =
        ∑ _i : Fin (m n), ProbabilityTheory.variance (trunc K) ν := by
      rw [hsum_fn]
      simpa using ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin (m n) ↦ ν)
        (X := fun _ ↦ trunc K) fun _ ↦ htrunc_memLp K
    have hvar_single : ProbabilityTheory.variance (trunc K) ν ≤ (K : ℝ) ^ 2 := by
      refine (ProbabilityTheory.variance_le_expectation_sq (htrunc_asm K)).trans ?_
      have hsq_int : Integrable (fun z ↦ trunc K z ^ 2) ν := (htrunc_memLp K).integrable_sq
      calc ∫ z, trunc K z ^ 2 ∂ν ≤ ∫ _ : Ω, (K : ℝ) ^ 2 ∂ν := by
            refine integral_mono hsq_int (integrable_const _) fun z ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (htrunc_bdd K z) 2
        _ = (K : ℝ) ^ 2 := by simp
    rw [show X1 = fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin (m n), trunc K (a i) from rfl,
      ProbabilityTheory.variance_const_mul, hvar_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    calc (n : ℝ)⁻¹ ^ 2 * ((m n : ℝ) * ProbabilityTheory.variance (trunc K) ν)
        ≤ (n : ℝ)⁻¹ ^ 2 * ((m n : ℝ) * (K : ℝ) ^ 2) := by
          gcongr
      _ = ((m n : ℝ) / (n : ℝ)) * (K : ℝ) ^ 2 / (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ ≤ M_α * (K : ℝ) ^ 2 / (n : ℝ) := by
          gcongr
  have htail1 : μn.real {a | δ / 4 ≤ |X1 a - ∫ b, X1 b ∂μn|} < ε / 2 := by
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX1_memLp (by positivity : 0 < δ / 4)
    have hreal : μn.real {a | δ / 4 ≤ |X1 a - ∫ b, X1 b ∂μn|} ≤
        ProbabilityTheory.variance X1 μn / (δ / 4) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)) hcheb
    refine hreal.trans_lt ?_
    have hle : ProbabilityTheory.variance X1 μn / (δ / 4) ^ 2 ≤
        M_α * (K : ℝ) ^ 2 / ((δ / 4) ^ 2 * (n : ℝ)) := by
      calc ProbabilityTheory.variance X1 μn / (δ / 4) ^ 2
          ≤ (M_α * (K : ℝ) ^ 2 / (n : ℝ)) / (δ / 4) ^ 2 :=
            div_le_div_of_nonneg_right hX1_var (by positivity)
        _ = M_α * (K : ℝ) ^ 2 / ((δ / 4) ^ 2 * (n : ℝ)) := by ring
    exact hle.trans_lt ht1
  have hX2_int : Integrable X2 μn := by
    have hri (i : Fin (m n)) : Integrable (fun a : Fin (m n) → Ω ↦ |rem K (a i)|) μn :=
      (hmp i).integrable_comp_of_integrable (hrem_int K).abs
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hri i).const_mul (n : ℝ)⁻¹
  have hX2_mean : ∫ a, X2 a ∂μn ≤ M_α * ∫ z, |rem K z| ∂ν := by
    have hri (i : Fin (m n)) : Integrable (fun a : Fin (m n) → Ω ↦ |rem K (a i)|) μn :=
      (hmp i).integrable_comp_of_integrable (hrem_int K).abs
    have h_eval (i : Fin (m n)) : ∫ a, |rem K (a i)| ∂μn = ∫ z, |rem K z| ∂ν := by
      have hm1 :
          ∫ a : Fin (m n) → Ω, |rem K (a i)| ∂μn =
            ∫ z : Ω, |rem K z| ∂(μn.map (Function.eval i)) :=
        (MeasureTheory.integral_map (hmp i).aemeasurable
          ((hmp i).map_eq.symm ▸ (hrem_int K).abs.aestronglyMeasurable)).symm
      rw [hm1, show μn.map (Function.eval i) = ν from (hmp i).map_eq]
    rw [show X2 = fun a ↦ (n : ℝ)⁻¹ * ∑ i : Fin (m n), |rem K (a i)| from rfl,
      integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hri i]
    simp only [h_eval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show (n : ℝ)⁻¹ * ((m n : ℝ) * ∫ z, |rem K z| ∂ν) =
        ((m n : ℝ) / (n : ℝ)) * ∫ z, |rem K z| ∂ν by ring]
    exact mul_le_mul_of_nonneg_right hrat (integral_nonneg fun _ ↦ abs_nonneg _)
  have htail2 : μn.real {a | δ / 4 ≤ X2 a} < ε / 2 := by
    have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun a ↦ mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      hX2_int (δ / 4)
    have hle : μn.real {a | δ / 4 ≤ X2 a} ≤ (M_α * ∫ z, |rem K z| ∂ν) / (δ / 4) := by
      rw [le_div_iff₀' (by positivity : 0 < δ / 4)]
      exact hmark.trans hX2_mean
    exact hle.trans_lt hK2
  have ht3 : |((m n : ℝ) / (n : ℝ)) * ∫ z, rem K z ∂ν| < δ / 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((m n : ℝ) / (n : ℝ)) * |∫ z, rem K z ∂ν|
        ≤ M_α * |∫ z, rem K z ∂ν| :=
          mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
      _ ≤ M_α * ∫ z, |rem K z| ∂ν :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hM_α.le
      _ < δ / 4 := hK1
  have hsub : {a : Fin (m n) → Ω |
      δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin (m n), f (a i) - α * ∫ z, f z ∂ν|} ⊆
      {a | δ / 4 ≤ |X1 a - ∫ b, X1 b ∂μn|} ∪ {a | δ / 4 ≤ X2 a} := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Set.mem_union] at ha ⊢
    have hrem_sum : |(n : ℝ)⁻¹ * ∑ i : Fin (m n), rem K (a i)| ≤ X2 a := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hdecomp : (n : ℝ)⁻¹ * ∑ i : Fin (m n), f (a i) - α * ∫ z, f z ∂ν =
        (X1 a - ∫ b, X1 b ∂μn) + ((n : ℝ)⁻¹ * ∑ i : Fin (m n), rem K (a i)) -
          ((m n : ℝ) / (n : ℝ)) * ∫ z, rem K z ∂ν +
          ((m n : ℝ) / (n : ℝ) - α) * ∫ z, f z ∂ν := by
      rw [hX1_mean]
      have hf_eq : ∑ i : Fin (m n), f (a i) =
          ∑ i : Fin (m n), trunc K (a i) + ∑ i : Fin (m n), rem K (a i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [rem]; ring
      have hint_eq : ∫ z, f z ∂ν = ∫ z, trunc K z ∂ν + ∫ z, rem K z ∂ν := by
        rw [← integral_add (htrunc_int K) (hrem_int K)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp [rem]; ring
      rw [hf_eq, hint_eq]
      dsimp [X1]
      ring
    have htri : δ ≤ |X1 a - ∫ b, X1 b ∂μn| + X2 a +
        |((m n : ℝ) / (n : ℝ)) * ∫ z, rem K z ∂ν| +
        |((m n : ℝ) / (n : ℝ) - α) * ∫ z, f z ∂ν| := by
      refine ha.trans ?_
      rw [hdecomp]
      have h1 := abs_add_le
        ((X1 a - ∫ b, X1 b ∂μn) + ((n : ℝ)⁻¹ * ∑ i : Fin (m n), rem K (a i)) -
          ((m n : ℝ) / (n : ℝ)) * ∫ z, rem K z ∂ν)
        (((m n : ℝ) / (n : ℝ) - α) * ∫ z, f z ∂ν)
      have h2 := abs_sub
        ((X1 a - ∫ b, X1 b ∂μn) + ((n : ℝ)⁻¹ * ∑ i : Fin (m n), rem K (a i)))
        (((m n : ℝ) / (n : ℝ)) * ∫ z, rem K z ∂ν)
      have h3 := abs_add_le (X1 a - ∫ b, X1 b ∂μn) ((n : ℝ)⁻¹ * ∑ i : Fin (m n), rem K (a i))
      linarith
    by_contra hnot
    push Not at hnot
    linarith
  have hprob : μn.real {a : Fin (m n) → Ω |
      δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin (m n), f (a i) - α * ∫ z, f z ∂ν|} < ε :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hprob

end L1TruncationWLLN

end Papers.arxiv_2403_03637

end
