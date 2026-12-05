module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryan Martin,
"Which statistical hypotheses are afflicted with false confidence?",
arXiv:2404.16228 (v1), https://arxiv.org/abs/2404.16228.
Original paper copyright (c) 2024 Ryan Martin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2404_16228/README.md.
-/

public import PaperLib.Statistics.InferentialModel.FalseConfidence
public import Papers.arxiv_2404_16228.Defs
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

/-!
# Bounded Normal Mean Model: Truncated-Normal Bayes Posterior vs. Consonant Relative Likelihood

This module formalizes Section 4, Example 2 (`imfc.tex:309-314`) of
Ryan Martin, *Which statistical hypotheses are afflicted with false confidence?*
(arXiv:2404.16228v1, https://arxiv.org/abs/2404.16228), studying Fraser's bounded normal mean model
$X \sim \mathsf{N}(\Theta, 1)$ on the constrained parameter space $\mathbb{T} = [0, \infty)$ with
the false upper-ray hypothesis $H = (\Theta, \infty)$:

1. **Constrained parameter space, sampling model, and bounded-complement hypothesis**:
   `boundedNormalSampling` models $X \sim \mathsf{N}(\Theta, 1)$ indexed by `Set.Ici (0 : ℝ)`, and
   `upperRayHyp Θ` defines the false upper ray $\{\theta \in [0, \infty) \mid \Theta < \theta\}$,
   whose ambient complement $[0, \Theta]$ is bounded (`isBounded_image_val_compl_upperRayHyp`).
2. **Flat-prior Bayesian posterior on $[0, \infty)$**:
   `boundedBayesPosterior` models the flat-prior posterior via
   `TauCeti.Probability.truncatedNormalMeasure x 1 (Set.Ici 0)`, bridged unconditionally to
   `bayesPosteriorMeasure` under `volume.restrict (Set.Ici 0)` and the Gaussian likelihood kernel
   (`boundedBayesPosterior_eq_bayesPosteriorMeasure`), with exact closed form
   $\Pi_x(H) = \Phi(x - \Theta) / \Phi(x)$ (`boundedBayesPosterior_upperRayHyp_eq`).
3. **Strict stochastic dominance over $\mathrm{Unif}(0, 1)$ and false confidence**:
   for every $\Theta \in [0, \infty)$, $\Phi(x - \Theta) < \Pi_x(H)$ pointwise, the sampling
   cumulative distribution function satisfies $\mathrm{cdf}(\Pi_X(H))(t) < t$ for every
   $t \in (0, 1)$, the pushforward law strictly first-order stochastically dominates
   `TauCeti.Probability.uniformMeasure 0 1`, and `upperRayHyp Θ` suffers from false confidence at
   $\Theta$ (`hasFalseConfidenceAt_boundedBayesPosterior_upperRayHyp`).
4. **Probability-$1$ assignment vs. $50\%$ median lower bound**:
   at $\Theta = 0$, $\Pi_x(H) = 1$ identically so $\mathsf{P}_0(\Pi_X(H) = 1) = 1$; for
   $\Theta > 0$, $\Pi_x(H) < 1$ for every $x \in \mathbb{R}$ so
   $\mathsf{P}_\Theta(\Pi_X(H) = 1) = 0$ (hence never $1 / 2$); meanwhile, on the $50\%$-probability
   event $\{x \mid \Theta \le x\}$, $\Pi_x(H) \ge (2 \Phi(\Theta))^{-1}$, which converges to $1$ as
   $\Theta \to 0$.
5. **Valid relative-likelihood consonant inferential model comparison**:
   `boundedRelLikContour` defines the constrained relative-likelihood contour on $[0, \infty)$,
   whose induced `contourBelief` is frequentist-calibrated and universally immune to false
   confidence (`isCalibratedLowerProbIM_contourBelief_boundedRelLikContour`,
   `not_hasFalseConfidence_contourBelief_boundedRelLikContour`), assigning exact belief
   $\max(0, 2 \Phi(x - \Theta) - 1)$ to `upperRayHyp Θ` — equal to $0$ with probability $1 / 2$
   and strictly below any $\varepsilon > 0$ with probability strictly exceeding $1 / 2$.

## Main declarations

All declarations below lie in the `Papers.arxiv_2404_16228` namespace:

- `boundedNormalSampling`, `isProbabilityMeasure_boundedNormalSampling`, `upperRayHyp`,
  `notMem_upperRayHyp_self`, `image_val_upperRayHyp`, `image_val_compl_upperRayHyp`,
  `isBounded_image_val_compl_upperRayHyp`
- `boundedBayesPosterior`, `truncatedNormalMeasure_Ici_zero_eq_bayesPosteriorMeasure`,
  `boundedBayesPosterior_eq_bayesPosteriorMeasure`, `boundedBayesPosterior_upperRayHyp_eq`,
  `continuous_boundedBayesPosterior_upperRayHyp`
- `cdf_lt_boundedBayesPosterior_upperRayHyp`, `cdf_boundedBayesPosterior_upperRayHyp_lt`,
  `strictStochasticallyLt_uniform_boundedBayesPosterior_upperRayHyp`,
  `alpha_lt_measureReal_boundedBayesPosterior_upperRayHyp_ge`,
  `hasFalseConfidenceAt_boundedBayesPosterior_upperRayHyp`,
  `hasFalseConfidence_boundedBayesPosterior_upperRayHyp`
- `boundedBayesPosterior_upperRayHyp_zero`,
  `measureReal_boundedBayesPosterior_upperRayHyp_zero_eq_one`,
  `boundedBayesPosterior_upperRayHyp_lt_one_of_pos`,
  `measureReal_boundedBayesPosterior_upperRayHyp_eq_one_of_pos`,
  `measureReal_boundedBayesPosterior_upperRayHyp_eq_one_ne_half`,
  `measureReal_ge_param_boundedNormalSampling`,
  `monotoneOn_boundedBayesPosterior_upperRayHyp_Ici`,
  `inv_two_mul_cdf_le_boundedBayesPosterior_of_le`,
  `half_le_measureReal_inv_two_mul_cdf_le_boundedBayesPosterior`,
  `tendsto_inv_two_mul_cdf_zero`
- `boundedRelLikContour`, `sub_sq_max_nonneg`, `boundedRelLikContour_pos`,
  `boundedRelLikContour_nonneg`, `boundedRelLikContour_le_one`, `boundedRelLikContour_mode`,
  `two_mul_one_sub_cdf_abs_le_boundedRelLikContour`,
  `isCalibratedLowerProbIM_contourBelief_boundedRelLikContour`,
  `not_hasFalseConfidence_contourBelief_boundedRelLikContour`,
  `contourBelief_boundedRelLikContour_upperRayHyp_eq`,
  `contourBelief_boundedRelLikContour_upperRayHyp_eq_zero_of_le`,
  `measureReal_contourBelief_boundedRelLikContour_eq_zero`,
  `half_le_measureReal_contourBelief_boundedRelLikContour_eq_zero`,
  `cdf_contourBelief_boundedRelLikContour_upperRayHyp`,
  `half_lt_measureReal_contourBelief_boundedRelLikContour_lt_of_pos`

## Source correspondence

- Example 2 (`imfc.tex:309-314`) and Equation (1) (`imfc.tex:208-211`) —
  `boundedNormalSampling`, `upperRayHyp`, `isBounded_image_val_compl_upperRayHyp`,
  `boundedBayesPosterior`, `boundedBayesPosterior_eq_bayesPosteriorMeasure`,
  `boundedBayesPosterior_upperRayHyp_eq`,
  `strictStochasticallyLt_uniform_boundedBayesPosterior_upperRayHyp`,
  `hasFalseConfidenceAt_boundedBayesPosterior_upperRayHyp`,
  `measureReal_ge_param_boundedNormalSampling`,
  `half_le_measureReal_inv_two_mul_cdf_le_boundedBayesPosterior`,
  `tendsto_inv_two_mul_cdf_zero`, `boundedRelLikContour`,
  `isCalibratedLowerProbIM_contourBelief_boundedRelLikContour`,
  `not_hasFalseConfidence_contourBelief_boundedRelLikContour`,
  `contourBelief_boundedRelLikContour_upperRayHyp_eq_zero_of_le`,
  `half_le_measureReal_contourBelief_boundedRelLikContour_eq_zero`,
  `half_lt_measureReal_contourBelief_boundedRelLikContour_lt_of_pos`
  (see `README.md` for boundary notes on the probability-$1$ remark)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_16228

/-! ### Constrained parameter space, sampling model, and bounded-complement false hypothesis -/

section ModelAndHypothesis

/-- Fraser's bounded normal mean sampling model $X \sim \mathsf{N}(\theta, 1)$ indexed by the
nonnegative parameter space $\mathbb{T} = [0, \infty)$. -/
noncomputable def boundedNormalSampling (θ : Set.Ici (0 : ℝ)) : Measure ℝ :=
  gaussianReal θ.1 1

lemma boundedNormalSampling_def (θ : Set.Ici (0 : ℝ)) :
    boundedNormalSampling θ = gaussianReal θ.1 1 := rfl

@[simp, grind =]
lemma boundedNormalSampling_apply (θ : Set.Ici (0 : ℝ)) (s : Set ℝ) :
    boundedNormalSampling θ s = gaussianReal θ.1 1 s := rfl

@[simp, grind =]
lemma boundedNormalSampling_real (θ : Set.Ici (0 : ℝ)) (s : Set ℝ) :
    (boundedNormalSampling θ).real s = (gaussianReal θ.1 1).real s := rfl

/-- For every $\theta \in [0, \infty)$, `boundedNormalSampling θ` is a probability measure. -/
instance isProbabilityMeasure_boundedNormalSampling (θ : Set.Ici (0 : ℝ)) :
    IsProbabilityMeasure (boundedNormalSampling θ) := by
  rw [boundedNormalSampling_def]
  infer_instance

/-- The false upper-ray hypothesis $H = \{\theta \in [0, \infty) \mid \Theta < \theta\}$ at a true
parameter $\Theta \in [0, \infty)$. -/
def upperRayHyp (Θ : Set.Ici (0 : ℝ)) : Set (Set.Ici (0 : ℝ)) :=
  {θ : Set.Ici (0 : ℝ) | Θ < θ}

lemma upperRayHyp_def (Θ : Set.Ici (0 : ℝ)) :
    upperRayHyp Θ = {θ : Set.Ici (0 : ℝ) | Θ < θ} := rfl

@[simp, grind =]
lemma mem_upperRayHyp_iff {Θ θ : Set.Ici (0 : ℝ)} :
    θ ∈ upperRayHyp Θ ↔ Θ < θ := Iff.rfl

/-- The true parameter $\Theta$ never belongs to `upperRayHyp Θ`. -/
@[grind .]
theorem notMem_upperRayHyp_self (Θ : Set.Ici (0 : ℝ)) :
    Θ ∉ upperRayHyp Θ := by
  simp

/-- Embedded in $\mathbb{R}$, `upperRayHyp Θ` is the open ray $(\Theta, \infty)$. -/
theorem image_val_upperRayHyp (Θ : Set.Ici (0 : ℝ)) :
    Subtype.val '' upperRayHyp Θ = Set.Ioi Θ.1 := by
  ext y
  simp only [Set.mem_image, mem_upperRayHyp_iff, Subtype.exists, Set.mem_Ici, Set.mem_Ioi,
    ← Subtype.coe_lt_coe]
  exact ⟨fun ⟨a, _, hlt, heq⟩ ↦ heq ▸ hlt, fun hy ↦ ⟨y, Θ.2.trans hy.le, hy, rfl⟩⟩

/-- Embedded in $\mathbb{R}$, the complement `(upperRayHyp Θ)ᶜ` in $[0, \infty)$ is the compact
interval $[0, \Theta]$. -/
theorem image_val_compl_upperRayHyp (Θ : Set.Ici (0 : ℝ)) :
    Subtype.val '' (upperRayHyp Θ)ᶜ = Set.Icc 0 Θ.1 := by
  ext y
  simp only [Set.mem_image, Set.mem_compl_iff, mem_upperRayHyp_iff, not_lt, Subtype.exists,
    Set.mem_Ici, Set.mem_Icc, ← Subtype.coe_le_coe]
  exact ⟨fun ⟨a, ha0, haΘ, heq⟩ ↦ heq ▸ ⟨ha0, haΘ⟩, fun ⟨hy0, hyΘ⟩ ↦ ⟨y, hy0, hyΘ, rfl⟩⟩

/-- Because the parameter space is constrained below by $0$, the ambient image of
`(upperRayHyp Θ)ᶜ` is bounded in $\mathbb{R}$. -/
theorem isBounded_image_val_compl_upperRayHyp (Θ : Set.Ici (0 : ℝ)) :
    Bornology.IsBounded (Subtype.val '' (upperRayHyp Θ)ᶜ) := by
  rw [image_val_compl_upperRayHyp]
  exact Metric.isBounded_Icc 0 Θ.1

end ModelAndHypothesis

/-! ### Flat-prior Bayesian posterior on `[0, ∞)` and closed-form evaluation -/

section BoundedBayesPosterior

/-- The flat-prior Bayesian posterior probability on $\mathbb{T} = [0, \infty)$ for the
unit-variance normal mean model, given by evaluating the truncated normal distribution
`TauCeti.Probability.truncatedNormalMeasure x 1 (Set.Ici 0)` on `Subtype.val '' H`. -/
noncomputable def boundedBayesPosterior (x : ℝ) (H : Set (Set.Ici (0 : ℝ))) : ℝ :=
  (TauCeti.Probability.truncatedNormalMeasure x 1 (Set.Ici (0 : ℝ))).real (Subtype.val '' H)

lemma boundedBayesPosterior_def (x : ℝ) (H : Set (Set.Ici (0 : ℝ))) :
    boundedBayesPosterior x H =
      (TauCeti.Probability.truncatedNormalMeasure x 1 (Set.Ici (0 : ℝ))).real
        (Subtype.val '' H) := rfl

private lemma gaussianReal_Ici_zero_ne_zero (x : ℝ) :
    gaussianReal x 1 (Set.Ici (0 : ℝ)) ≠ 0 := by
  have hpos := TauCeti.Probability.gaussianReal_preimage_Ioo_pos x (v := 1) one_ne_zero
    (l := (0 : ℝ)) (r := ⊤) (EReal.coe_lt_top 0)
  refine (hpos.trans_le (measure_mono fun y hy ↦ ?_)).ne'
  have hy0 : ((0 : ℝ) : EReal) < (y : EReal) := hy.1
  exact (EReal.coe_lt_coe_iff.mp hy0).le

/-- Updating `volume.restrict (Set.Ici 0)` by the unit-variance Gaussian likelihood kernel
`θ ↦ exp (-(x - θ)^2 / 2)` via `bayesPosteriorMeasure` coincides as a measure with
`TauCeti.Probability.truncatedNormalMeasure x 1 (Set.Ici 0)`. -/
theorem truncatedNormalMeasure_Ici_zero_eq_bayesPosteriorMeasure (x : ℝ) :
    TauCeti.Probability.truncatedNormalMeasure x 1 (Set.Ici (0 : ℝ)) =
      bayesPosteriorMeasure (volume.restrict (Set.Ici (0 : ℝ)))
        (fun y θ ↦ ENNReal.ofReal (Real.exp (-(y - θ) ^ 2 / 2))) x := by
  let s : Set ℝ := Set.Ici (0 : ℝ)
  have hs : MeasurableSet s := measurableSet_Ici
  let c : ℝ := (√(2 * Real.pi))⁻¹
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  let c₀ : ℝ≥0∞ := ENNReal.ofReal c
  have hc₀_ne_zero : c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc₀_ne_top : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  let K : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (Real.exp (-(x - θ) ^ 2 / 2))
  have hpdf : gaussianPDF x 1 = fun θ ↦ c₀ * K θ := by
    ext θ
    rw [gaussianPDF_def, gaussianPDFReal_def]
    dsimp only [NNReal.coe_one, c₀, K, c]
    rw [mul_one, mul_one, show -(θ - x) ^ 2 = -(x - θ) ^ 2 by ring, ← ENNReal.ofReal_mul hc_pos.le]
  have hwd : gaussianReal x 1 = c₀ • volume.withDensity K := by
    rw [gaussianReal_of_var_ne_zero x one_ne_zero, hpdf]
    exact withDensity_smul' (μ := volume) c₀ K hc₀_ne_top
  let μs : Measure ℝ := (volume.restrict s).withDensity K
  have hrest : (gaussianReal x 1).restrict s = c₀ • μs := by
    rw [hwd, Measure.restrict_smul]
    exact congrArg (c₀ • ·) (restrict_withDensity hs K)
  have hmass : gaussianReal x 1 s = c₀ * μs Set.univ := by
    rw [← Measure.restrict_apply_univ, hrest, smul_apply, smul_eq_mul]
  have hcancel : (c₀ * μs Set.univ)⁻¹ * c₀ = (μs Set.univ)⁻¹ := by
    rw [ENNReal.mul_inv (.inl hc₀_ne_zero) (.inl hc₀_ne_top), mul_comm c₀⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel hc₀_ne_zero hc₀_ne_top, mul_one]
  rw [TauCeti.Probability.truncatedNormalMeasure_def, ProbabilityTheory.cond,
    bayesPosteriorMeasure_def]
  change (gaussianReal x 1 s)⁻¹ • (gaussianReal x 1).restrict s = (μs Set.univ)⁻¹ • μs
  rw [hmass, hrest, smul_smul, hcancel]

/-- Unconditional formal-Bayes bridge: for every observation $x \in \mathbb{R}$ and every assertion
$H \subseteq [0, \infty)$, `boundedBayesPosterior x H` coincides with the real mass assigned to
`Subtype.val '' H` by `bayesPosteriorMeasure` under the flat prior `volume.restrict (Set.Ici 0)` and
likelihood `(y, θ) ↦ ENNReal.ofReal (exp (-(y - θ)^2 / 2))`. -/
theorem boundedBayesPosterior_eq_bayesPosteriorMeasure (x : ℝ) (H : Set (Set.Ici (0 : ℝ))) :
    boundedBayesPosterior x H =
      (bayesPosteriorMeasure (volume.restrict (Set.Ici (0 : ℝ)))
        (fun y θ ↦ ENNReal.ofReal (Real.exp (-(y - θ) ^ 2 / 2))) x).real
        (Subtype.val '' H) := by
  rw [boundedBayesPosterior_def, truncatedNormalMeasure_Ici_zero_eq_bayesPosteriorMeasure]

/-- Closed-form flat-prior posterior probability of the upper-ray hypothesis $H = (\Theta, \infty)$:
$\Pi_x(H) = \Phi(x - \Theta) / \Phi(x)$, where $\Phi$ is the standard Gaussian cumulative
distribution function `cdf (gaussianReal 0 1)`. -/
theorem boundedBayesPosterior_upperRayHyp_eq (Θ : Set.Ici (0 : ℝ)) (x : ℝ) :
    boundedBayesPosterior x (upperRayHyp Θ) =
      cdf (gaussianReal 0 1) (x - Θ.1) / cdf (gaussianReal 0 1) x := by
  have : NullSingletonClass (gaussianReal x 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [boundedBayesPosterior_def, image_val_upperRayHyp,
    TauCeti.Probability.truncatedNormalMeasure_def,
    cond_real_of_subset measurableSet_Ioi (fun y hy ↦ Θ.2.trans hy.le),
    measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal x 1) (a := (0 : ℝ))).symm,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf x one_ne_zero Θ.1,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf x one_ne_zero 0]
  simp

/-- For every $\Theta \in [0, \infty)$, the posterior probability map
$x \mapsto \Pi_x((\Theta, \infty))$ is globally continuous on $\mathbb{R}$. -/
theorem continuous_boundedBayesPosterior_upperRayHyp (Θ : Set.Ici (0 : ℝ)) :
    Continuous (fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have heq : (fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)) =
      fun x ↦ cdf (gaussianReal 0 1) (x - Θ.1) / cdf (gaussianReal 0 1) x :=
    funext (boundedBayesPosterior_upperRayHyp_eq Θ)
  rw [heq]
  exact (hcdf_cont.comp (continuous_id.sub continuous_const)).div hcdf_cont
    fun x ↦ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).ne'

end BoundedBayesPosterior

/-! ### Strict stochastic dominance over `Unif(0, 1)` and false confidence -/

section FalseConfidenceAffliction

/-- Because $0 < \Phi(x - \Theta)$ and $0 < \Phi(x) < 1$ for every $x \in \mathbb{R}$, the
constrained flat-prior posterior $\Pi_x((\Theta, \infty)) = \Phi(x - \Theta) / \Phi(x)$ strictly
exceeds the unconstrained linear-half-space posterior $\Phi(x - \Theta)$ everywhere. -/
theorem cdf_lt_boundedBayesPosterior_upperRayHyp (Θ : Set.Ici (0 : ℝ)) (x : ℝ) :
    cdf (gaussianReal 0 1) (x - Θ.1) < boundedBayesPosterior x (upperRayHyp Θ) := by
  rw [boundedBayesPosterior_upperRayHyp_eq,
    lt_div_iff₀ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)]
  exact mul_lt_of_lt_one_right
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (x - Θ.1))
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x)

/-- For every $\Theta \in [0, \infty)$ and every interior threshold $t \in (0, 1)$, the cumulative
distribution function of $\Pi_X((\Theta, \infty))$ under $X \sim \mathsf{N}(\Theta, 1)$ satisfies
$\mathrm{cdf}(\Pi_X((\Theta, \infty)))(t) < t$. -/
theorem cdf_boundedBayesPosterior_upperRayHyp_lt (Θ : Set.Ici (0 : ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    cdf ((boundedNormalSampling Θ).map
      fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)) t < t := by
  let μ : Measure ℝ := gaussianReal Θ.1 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  let U : ℝ → ℝ := cdf μ
  let Y : ℝ → ℝ := fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)
  have hU_eq : ∀ x : ℝ, U x = cdf (gaussianReal 0 1) (x - Θ.1) := fun x ↦ by
    simpa [U] using TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one Θ.1 one_ne_zero x
  have hUY_lt : ∀ x : ℝ, U x < Y x := fun x ↦ by
    rw [hU_eq x]
    exact cdf_lt_boundedBayesPosterior_upperRayHyp Θ x
  have hY_cont : Continuous Y := continuous_boundedBayesPosterior_upperRayHyp Θ
  rw [boundedNormalSampling_def, Measure.cdf_map μ Y hY_cont.measurable.aemeasurable t]
  have hsub : Y ⁻¹' Set.Iic t ⊆ U ⁻¹' Set.Iic t :=
    fun x hx ↦ (hUY_lt x).le.trans hx
  have hmeasY : MeasurableSet (Y ⁻¹' Set.Iic t) :=
    measurableSet_Iic.preimage hY_cont.measurable
  have hU_mass : μ.real (U ⁻¹' Set.Iic t) = t := by
    have hm : μ {x : ℝ | cdf μ x ≤ t} = ENNReal.ofReal t :=
      Measure.cdf_sublevel_measure μ t ht.2
    change (μ {x : ℝ | cdf μ x ≤ t}).toReal = t
    rw [hm, ENNReal.toReal_ofReal ht.1.le]
  let x₀ : ℝ := μ.quantile t
  have hx₀ : U x₀ = t := Measure.cdf_quantile_of_noAtoms μ ht.1 ht.2
  have hopen : IsOpen {x : ℝ | t < Y x} := isOpen_lt continuous_const hY_cont
  have hmem : x₀ ∈ {x : ℝ | t < Y x} := by
    change t < Y x₀
    rw [← hx₀]
    exact hUY_lt x₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  have hIoo_sub : Set.Ioo (x₀ - δ) x₀ ⊆ (U ⁻¹' Set.Iic t) \ (Y ⁻¹' Set.Iic t) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change U x ≤ t
      rw [← hx₀]
      exact monotone_cdf μ hx.2.le
    · change ¬ Y x ≤ t
      rw [not_le]
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      linarith [hx.1]
  have hIoo_pos : 0 < μ.real (Set.Ioo (x₀ - δ) x₀) :=
    TauCeti.Probability.measureReal_gaussianReal_pos Θ.1 one_ne_zero
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self x₀ hδ))
      (by rw [EReal.preimage_coe_Ioo])
  have hdiff : μ.real (Set.Ioo (x₀ - δ) x₀) ≤ t - μ.real (Y ⁻¹' Set.Iic t) := by
    calc
      μ.real (Set.Ioo (x₀ - δ) x₀)
          ≤ μ.real ((U ⁻¹' Set.Iic t) \ (Y ⁻¹' Set.Iic t)) := measureReal_mono hIoo_sub
      _ = μ.real (U ⁻¹' Set.Iic t) - μ.real (Y ⁻¹' Set.Iic t) := measureReal_sdiff hsub hmeasY
      _ = t - μ.real (Y ⁻¹' Set.Iic t) := by rw [hU_mass]
  linarith

/-- For every $\Theta \in [0, \infty)$, the sampling distribution of the flat-prior Bayes posterior
$\Pi_X((\Theta, \infty))$ under $X \sim \mathsf{N}(\Theta, 1)$ strictly first-order stochastically
dominates $\mathrm{Unif}(0, 1)$. -/
theorem strictStochasticallyLt_uniform_boundedBayesPosterior_upperRayHyp
    (Θ : Set.Ici (0 : ℝ)) :
    StrictStochasticallyLt (TauCeti.Probability.uniformMeasure 0 1)
      ((boundedNormalSampling Θ).map fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)) := by
  let Y : ℝ → ℝ := fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)
  let ν : Measure ℝ := (boundedNormalSampling Θ).map Y
  have hmeas : Measurable Y := (continuous_boundedBayesPosterior_upperRayHyp Θ).measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [strictStochasticallyLt_iff_stochasticallyLe_and_exists_cdf_lt, stochasticallyLe_iff_cdf_le]
  refine ⟨fun z ↦ ?_, 1 / 2, ?_⟩
  · rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one z]
    split_ifs with hz0 hz1
    · rw [Measure.cdf_map _ Y hmeas.aemeasurable z]
      have hemp : Y ⁻¹' Set.Iic z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
        have hpos : 0 < Y x :=
          (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (x - Θ.1)).trans
            (cdf_lt_boundedBayesPosterior_upperRayHyp Θ x)
        exact not_lt_of_ge (hx.trans hz0) hpos
      rw [hemp, measureReal_empty]
    · exact cdf_le_one ν z
    · simp only [sub_zero, div_one]
      exact (cdf_boundedBayesPosterior_upperRayHyp_lt Θ
        ⟨lt_of_not_ge hz0, lt_of_not_ge hz1⟩).le
  · rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 2)]
    norm_num
    exact cdf_boundedBayesPosterior_upperRayHyp_lt Θ ⟨by norm_num, by norm_num⟩

/-- At every significance level $\alpha \in (0, 1)$ and every parameter $\Theta \in [0, \infty)$,
the sampling probability under $X \sim \mathsf{N}(\Theta, 1)$ that
$\Pi_X((\Theta, \infty)) \ge 1 - \alpha$ strictly exceeds $\alpha$. -/
theorem alpha_lt_measureReal_boundedBayesPosterior_upperRayHyp_ge
    (Θ : Set.Ici (0 : ℝ)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < (boundedNormalSampling Θ).real
      {x : ℝ | 1 - α ≤ boundedBayesPosterior x (upperRayHyp Θ)} :=
  alpha_lt_measureReal_ge_of_cdf_lt
    (continuous_boundedBayesPosterior_upperRayHyp Θ).measurable.aemeasurable
    (cdf_boundedBayesPosterior_upperRayHyp_lt Θ ⟨by linarith [hα.2], by linarith [hα.1]⟩)

/-- For every $\Theta \in [0, \infty)$, the false upper-ray hypothesis `upperRayHyp Θ` is afflicted
with false confidence at $\Theta$ under `boundedNormalSampling` and `boundedBayesPosterior`. -/
theorem hasFalseConfidenceAt_boundedBayesPosterior_upperRayHyp (Θ : Set.Ici (0 : ℝ)) :
    HasFalseConfidenceAt boundedNormalSampling boundedBayesPosterior (upperRayHyp Θ) Θ :=
  hasFalseConfidenceAt_of_strictStochasticallyLt_uniform
    (notMem_upperRayHyp_self Θ)
    (continuous_boundedBayesPosterior_upperRayHyp Θ).measurable.aemeasurable
    (strictStochasticallyLt_uniform_boundedBayesPosterior_upperRayHyp Θ)

/-- For every $\Theta \in [0, \infty)$, `upperRayHyp Θ` suffers from unqualified false confidence
under `boundedNormalSampling` and `boundedBayesPosterior`. -/
theorem hasFalseConfidence_boundedBayesPosterior_upperRayHyp (Θ : Set.Ici (0 : ℝ)) :
    HasFalseConfidence boundedNormalSampling boundedBayesPosterior (upperRayHyp Θ) :=
  (hasFalseConfidenceAt_boundedBayesPosterior_upperRayHyp Θ).hasFalseConfidence

end FalseConfidenceAffliction

/-! ### Exact analysis of probability-1 assignment and 50% median behavior -/

section MedianAndBoundaryAnalysis

/-- At the boundary parameter $\Theta = 0$, the flat-prior Bayes posterior assigns probability $1$
to the false hypothesis $(0, \infty)$ for every observation $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem boundedBayesPosterior_upperRayHyp_zero (x : ℝ) :
    boundedBayesPosterior x (upperRayHyp ⟨0, le_rfl⟩) = 1 := by
  rw [boundedBayesPosterior_upperRayHyp_eq]
  change cdf (gaussianReal 0 1) (x - 0) / cdf (gaussianReal 0 1) x = 1
  rw [sub_zero, div_self (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).ne']

/-- At $\Theta = 0$, the sampling probability that $\Pi_X((0, \infty)) = 1$ equals $1$. -/
theorem measureReal_boundedBayesPosterior_upperRayHyp_zero_eq_one :
    (boundedNormalSampling ⟨0, le_rfl⟩).real
      {x : ℝ | boundedBayesPosterior x (upperRayHyp ⟨0, le_rfl⟩) = 1} = 1 := by
  simp

/-- Whenever $\Theta > 0$, $\Pi_x((\Theta, \infty)) < 1$ for every $x \in \mathbb{R}$. -/
theorem boundedBayesPosterior_upperRayHyp_lt_one_of_pos {Θ : Set.Ici (0 : ℝ)}
    (hΘ : 0 < Θ.1) (x : ℝ) :
    boundedBayesPosterior x (upperRayHyp Θ) < 1 := by
  rw [boundedBayesPosterior_upperRayHyp_eq,
    div_lt_one (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_self x hΘ)

/-- Whenever $\Theta > 0$, the sampling probability that $\Pi_X((\Theta, \infty)) = 1$ is $0$. -/
theorem measureReal_boundedBayesPosterior_upperRayHyp_eq_one_of_pos {Θ : Set.Ici (0 : ℝ)}
    (hΘ : 0 < Θ.1) :
    (boundedNormalSampling Θ).real
      {x : ℝ | boundedBayesPosterior x (upperRayHyp Θ) = 1} = 0 := by
  have hemp : {x : ℝ | boundedBayesPosterior x (upperRayHyp Θ) = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦
      (boundedBayesPosterior_upperRayHyp_lt_one_of_pos hΘ x).ne hx
  rw [hemp, measureReal_empty]

/-- For every $\Theta \in [0, \infty)$, the sampling probability that
$\Pi_X((\Theta, \infty)) = 1$ is never $1 / 2$ (it is $1$ at $\Theta = 0$ and $0$ for
$\Theta > 0$). -/
theorem measureReal_boundedBayesPosterior_upperRayHyp_eq_one_ne_half (Θ : Set.Ici (0 : ℝ)) :
    (boundedNormalSampling Θ).real
      {x : ℝ | boundedBayesPosterior x (upperRayHyp Θ) = 1} ≠ 1 / 2 := by
  rcases Θ.2.eq_or_lt with h0 | hpos
  · have hΘ0 : Θ = ⟨0, le_rfl⟩ := Subtype.ext h0.symm
    rw [hΘ0, measureReal_boundedBayesPosterior_upperRayHyp_zero_eq_one]
    norm_num
  · rw [measureReal_boundedBayesPosterior_upperRayHyp_eq_one_of_pos hpos]
    norm_num

/-- Under $X \sim \mathsf{N}(\Theta, 1)$, the upper half-line $\{x \mid \Theta \le x\}$ has exact
probability $1 / 2$. -/
theorem measureReal_ge_param_boundedNormalSampling (Θ : Set.Ici (0 : ℝ)) :
    (boundedNormalSampling Θ).real {x : ℝ | Θ.1 ≤ x} = 1 / 2 := by
  have : NullSingletonClass (gaussianReal Θ.1 1) := nullSingletonClass_gaussianReal one_ne_zero
  change (gaussianReal Θ.1 1).real (Set.Ici Θ.1) = 1 / 2
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal Θ.1 1) (a := Θ.1)).symm,
    Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_self Θ.1 one_ne_zero]
  norm_num

/-- On $[\Theta, \infty)$, the posterior probability $x \mapsto \Pi_x((\Theta, \infty))$ is
monotone nondecreasing. -/
theorem monotoneOn_boundedBayesPosterior_upperRayHyp_Ici (Θ : Set.Ici (0 : ℝ)) :
    MonotoneOn (fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)) (Set.Ici Θ.1) := by
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  let f : ℝ → ℝ := fun x ↦ Φ (x - Θ.1) / Φ x
  let f' : ℝ → ℝ := fun x ↦ (φ (x - Θ.1) * Φ x - Φ (x - Θ.1) * φ x) / (Φ x) ^ 2
  have hf_eq : (fun x ↦ boundedBayesPosterior x (upperRayHyp Θ)) = f :=
    funext (boundedBayesPosterior_upperRayHyp_eq Θ)
  rw [hf_eq]
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y ↦ Φ (y - Θ.1)) (φ (x - Θ.1)) x :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (x - Θ.1)).comp_sub_const
        x Θ.1
    have hd2 : HasDerivAt Φ (φ x) x :=
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    exact hd1.div hd2 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).ne'
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici Θ.1)
    (hf_eq ▸ (continuous_boundedBayesPosterior_upperRayHyp Θ).continuousOn)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
  have hxΘ : Θ.1 ≤ x := interior_subset hx
  have hsub_nonneg : 0 ≤ x - Θ.1 := sub_nonneg.mpr hxΘ
  have hsub_le : x - Θ.1 ≤ x := sub_le_self x Θ.2
  have hφ_anti : φ x ≤ φ (x - Θ.1) :=
    TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hsub_nonneg (Θ.2.trans hxΘ) hsub_le
  have hΦ_mono : Φ (x - Θ.1) ≤ Φ x := monotone_cdf (gaussianReal 0 1) hsub_le
  have hφ_nonneg : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x
  have hΦ_pos : 0 < Φ x := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  have hnum : 0 ≤ φ (x - Θ.1) * Φ x - Φ (x - Θ.1) * φ x := by
    have hmul : Φ (x - Θ.1) * φ x ≤ Φ x * φ (x - Θ.1) :=
      mul_le_mul hΦ_mono hφ_anti hφ_nonneg hΦ_pos.le
    linarith
  exact div_nonneg hnum (sq_nonneg (Φ x))

/-- Whenever $\Theta \le x$, $\Pi_x((\Theta, \infty))$ is bounded below by its median value
$(2 \Phi(\Theta))^{-1}$. -/
theorem inv_two_mul_cdf_le_boundedBayesPosterior_of_le {Θ : Set.Ici (0 : ℝ)} {x : ℝ}
    (hx : Θ.1 ≤ x) :
    (2 * cdf (gaussianReal 0 1) Θ.1)⁻¹ ≤ boundedBayesPosterior x (upperRayHyp Θ) := by
  have hmono : boundedBayesPosterior Θ.1 (upperRayHyp Θ) ≤
      boundedBayesPosterior x (upperRayHyp Θ) :=
    monotoneOn_boundedBayesPosterior_upperRayHyp_Ici Θ self_mem_Ici hx hx
  have hval : boundedBayesPosterior Θ.1 (upperRayHyp Θ) =
      (2 * cdf (gaussianReal 0 1) Θ.1)⁻¹ := by
    rw [boundedBayesPosterior_upperRayHyp_eq, sub_self,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    ring
  rwa [hval] at hmono

/-- With sampling probability at least $1 / 2$ under $X \sim \mathsf{N}(\Theta, 1)$, the flat-prior
Bayes posterior assigns at least $(2 \Phi(\Theta))^{-1}$ to the false hypothesis
`upperRayHyp Θ`. -/
theorem half_le_measureReal_inv_two_mul_cdf_le_boundedBayesPosterior (Θ : Set.Ici (0 : ℝ)) :
    (1 / 2 : ℝ) ≤ (boundedNormalSampling Θ).real
      {x : ℝ | (2 * cdf (gaussianReal 0 1) Θ.1)⁻¹ ≤ boundedBayesPosterior x (upperRayHyp Θ)} := by
  rw [← measureReal_ge_param_boundedNormalSampling Θ]
  exact measureReal_mono fun x hx ↦ inv_two_mul_cdf_le_boundedBayesPosterior_of_le hx

/-- As $\theta \to 0$, the median posterior probability level $(2 \Phi(\theta))^{-1}$ tends to
$1$. -/
theorem tendsto_inv_two_mul_cdf_zero :
    Filter.Tendsto (fun θ : ℝ ↦ (2 * cdf (gaussianReal 0 1) θ)⁻¹) (𝓝 0) (𝓝 1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : ContinuousAt (cdf (gaussianReal 0 1)) 0 :=
    (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)).continuousAt
  have hlim : Filter.Tendsto (fun θ : ℝ ↦ 2 * cdf (gaussianReal 0 1) θ) (𝓝 0) (𝓝 1) := by
    simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul hcont.tendsto
  simpa using hlim.inv₀ one_ne_zero

end MedianAndBoundaryAnalysis

/-! ### Valid relative-likelihood consonant inferential model on `[0, ∞)` -/

section ConsonantRelativeLikelihoodIM

/-- The constrained relative-likelihood plausibility contour on $\mathbb{T} = [0, \infty)$ for
$X \sim \mathsf{N}(\Theta, 1)$, calibrated from the log-likelihood ratio against the constrained
maximum likelihood estimator $\hat{\theta}(x) = \max(0, x)$:
$\pi_x(\theta) = 2\bigl(1 - \Phi(\sqrt{(x - \theta)^2 - (x - \max(0, x))^2})\bigr)$. -/
noncomputable def boundedRelLikContour (x : ℝ) (θ : Set.Ici (0 : ℝ)) : ℝ :=
  2 * (1 - cdf (gaussianReal 0 1) √((x - θ.1) ^ 2 - (x - max 0 x) ^ 2))

lemma boundedRelLikContour_def (x : ℝ) (θ : Set.Ici (0 : ℝ)) :
    boundedRelLikContour x θ =
      2 * (1 - cdf (gaussianReal 0 1) √((x - θ.1) ^ 2 - (x - max 0 x) ^ 2)) := rfl

/-- Because $\hat{\theta}(x) = \max(0, x)$ minimizes $(x - \theta)^2$ over $\theta \in [0, \infty)$,
the radicand $(x - \theta)^2 - (x - \max(0, x))^2$ in `boundedRelLikContour` is everywhere
nonnegative. -/
theorem sub_sq_max_nonneg (x : ℝ) (θ : Set.Ici (0 : ℝ)) :
    0 ≤ (x - θ.1) ^ 2 - (x - max 0 x) ^ 2 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_right hx, sub_self, zero_pow two_ne_zero, sub_zero]
    exact sq_nonneg (x - θ.1)
  · rw [max_eq_left hx.le, sub_zero]
    have hθ : 0 ≤ θ.1 := θ.2
    nlinarith

/-- The constrained relative-likelihood contour `boundedRelLikContour` is everywhere strictly
positive. -/
theorem boundedRelLikContour_pos (x : ℝ) (θ : Set.Ici (0 : ℝ)) :
    0 < boundedRelLikContour x θ := by
  rw [boundedRelLikContour_def]
  have hlt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
    √((x - θ.1) ^ 2 - (x - max 0 x) ^ 2)
  linarith

/-- The constrained relative-likelihood contour `boundedRelLikContour` is everywhere nonnegative. -/
theorem boundedRelLikContour_nonneg (x : ℝ) (θ : Set.Ici (0 : ℝ)) :
    0 ≤ boundedRelLikContour x θ :=
  (boundedRelLikContour_pos x θ).le

/-- The constrained relative-likelihood contour `boundedRelLikContour` never exceeds $1$. -/
theorem boundedRelLikContour_le_one (x : ℝ) (θ : Set.Ici (0 : ℝ)) :
    boundedRelLikContour x θ ≤ 1 := by
  rw [boundedRelLikContour_def]
  have hge : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) √((x - θ.1) ^ 2 - (x - max 0 x) ^ 2) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact monotone_cdf (gaussianReal 0 1) (Real.sqrt_nonneg _)
  linarith

/-- At the constrained maximum likelihood estimator $\hat{\theta}(x) = \max(0, x) \in [0, \infty)$,
`boundedRelLikContour` attains the peak plausibility $1$. -/
@[simp, grind =]
theorem boundedRelLikContour_mode (x : ℝ) :
    boundedRelLikContour x ⟨max 0 x, le_max_left 0 x⟩ = 1 := by
  rw [boundedRelLikContour_def]
  simp only [sub_self, Real.sqrt_zero, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- Pointwise dominance over the unconstrained two-sided Gaussian pivot: for every
$x \in \mathbb{R}$ and $\theta \in [0, \infty)$,
$2(1 - \Phi(|x - \theta|)) \le \pi_x(\theta)$. -/
theorem two_mul_one_sub_cdf_abs_le_boundedRelLikContour (x : ℝ) (θ : Set.Ici (0 : ℝ)) :
    2 * (1 - cdf (gaussianReal 0 1) |x - θ.1|) ≤ boundedRelLikContour x θ := by
  rw [boundedRelLikContour_def]
  have hsqrt : √((x - θ.1) ^ 2 - (x - max 0 x) ^ 2) ≤ |x - θ.1| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
  have hcdf := monotone_cdf (gaussianReal 0 1) hsqrt
  linarith

private lemma measureReal_two_mul_one_sub_cdf_abs_le (θ : Set.Ici (0 : ℝ)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal θ.1 1).real {x : ℝ | 2 * (1 - cdf (gaussianReal 0 1) |x - θ.1|) ≤ α} = α := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let u : ℝ := 1 - α / 2
  have hu0 : 0 < u := by dsimp [u]; linarith [hα.2]
  have hu1 : u < 1 := by dsimp [u]; linarith [hα.1]
  let q : ℝ := (gaussianReal 0 1).quantile u
  have hcdf_q : cdf (gaussianReal 0 1) q = u :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu0 hu1
  have hq_pos : 0 < q := by
    rw [Measure.lt_quantile_iff (gaussianReal 0 1) hu0 hu1,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    dsimp [u]
    linarith [hα.2]
  have hstrict := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hset : {x : ℝ | 2 * (1 - cdf (gaussianReal 0 1) |x - θ.1|) ≤ α} =
      (Set.Ioo (θ.1 - q) (θ.1 + q))ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo]
    have hiff1 : 2 * (1 - cdf (gaussianReal 0 1) |x - θ.1|) ≤ α ↔
        u ≤ cdf (gaussianReal 0 1) |x - θ.1| := by
      dsimp [u]
      constructor <;> intro h <;> linarith
    rw [hiff1, ← hcdf_q, hstrict.le_iff_le]
    have habs : |x - θ.1| < q ↔ θ.1 - q < x ∧ x < θ.1 + q := by
      rw [abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← not_lt, habs]
  rw [hset, probReal_compl_eq_one_sub measurableSet_Ioo,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one θ.1 one_ne_zero
      (by linarith [hq_pos] : θ.1 - q ≤ θ.1 + q) Subset.rfl Ioo_subset_Icc_self]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, add_sub_cancel_left,
    show θ.1 - q - θ.1 = -q by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_q]
  dsimp [u]
  ring

/-- Frequentist validity of the constrained relative-likelihood consonant inferential model:
`contourBelief boundedRelLikContour` is calibrated (`IsCalibratedLowerProbIM`) under
`boundedNormalSampling`. -/
theorem isCalibratedLowerProbIM_contourBelief_boundedRelLikContour :
    IsCalibratedLowerProbIM boundedNormalSampling (contourBelief boundedRelLikContour) := by
  refine isCalibratedLowerProbIM_contourBelief boundedRelLikContour_le_one fun θ α hα ↦ ?_
  rw [boundedNormalSampling_real]
  exact (measureReal_mono fun x hx ↦
    (two_mul_one_sub_cdf_abs_le_boundedRelLikContour x θ).trans hx).trans_eq
    (measureReal_two_mul_one_sub_cdf_abs_le θ hα)

/-- Universal immunity to false confidence: no assertion $H \subseteq [0, \infty)$ is afflicted with
false confidence under `boundedNormalSampling` and `contourBelief boundedRelLikContour`. -/
theorem not_hasFalseConfidence_contourBelief_boundedRelLikContour
    (H : Set (Set.Ici (0 : ℝ))) :
    ¬ HasFalseConfidence boundedNormalSampling (contourBelief boundedRelLikContour) H :=
  isCalibratedLowerProbIM_contourBelief_boundedRelLikContour.not_hasFalseConfidence H

/-- Exact closed-form belief assigned by the relative-likelihood consonant inferential model to the
false upper-ray hypothesis `upperRayHyp Θ`:
$\underline{\Pi}_x((\Theta, \infty)) = \max(0, 2 \Phi(x - \Theta) - 1)$. -/
theorem contourBelief_boundedRelLikContour_upperRayHyp_eq (Θ : Set.Ici (0 : ℝ)) (x : ℝ) :
    contourBelief boundedRelLikContour x (upperRayHyp Θ) =
      max 0 (2 * cdf (gaussianReal 0 1) (x - Θ.1) - 1) := by
  have hbdd : BddAbove (boundedRelLikContour x '' (upperRayHyp Θ)ᶜ) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact boundedRelLikContour_le_one x θ⟩
  rcases le_or_gt x Θ.1 with hx | hx
  · have hmode_mem : (⟨max 0 x, le_max_left 0 x⟩ : Set.Ici (0 : ℝ)) ∈ (upperRayHyp Θ)ᶜ := by
      simp only [Set.mem_compl_iff, mem_upperRayHyp_iff, not_lt, ← Subtype.coe_le_coe]
      exact max_le Θ.2 hx
    have hpl_ge : 1 ≤ contourPlausibility boundedRelLikContour x (upperRayHyp Θ)ᶜ := by
      simpa using le_contourPlausibility hmode_mem hbdd
    have hpl_le : contourPlausibility boundedRelLikContour x (upperRayHyp Θ)ᶜ ≤ 1 :=
      contourPlausibility_le_of_forall_le zero_le_one fun θ _ ↦ boundedRelLikContour_le_one x θ
    have hpl : contourPlausibility boundedRelLikContour x (upperRayHyp Θ)ᶜ = 1 :=
      le_antisymm hpl_le hpl_ge
    have hcdf_le : cdf (gaussianReal 0 1) (x - Θ.1) ≤ 1 / 2 := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact monotone_cdf (gaussianReal 0 1) (sub_nonpos.mpr hx)
    rw [contourBelief_def, hpl, sub_self, max_eq_left (by linarith)]
  · have hx0 : 0 ≤ x := Θ.2.trans hx.le
    have hΘ_mem : Θ ∈ (upperRayHyp Θ)ᶜ := notMem_upperRayHyp_self Θ
    have hΘ_val : boundedRelLikContour x Θ = 2 * (1 - cdf (gaussianReal 0 1) (x - Θ.1)) := by
      rw [boundedRelLikContour_def, max_eq_right hx0, sub_self, zero_pow two_ne_zero, sub_zero,
        Real.sqrt_sq (sub_pos.mpr hx).le]
    have hpl_le : contourPlausibility boundedRelLikContour x (upperRayHyp Θ)ᶜ ≤
        boundedRelLikContour x Θ := by
      refine contourPlausibility_le_of_forall_le (boundedRelLikContour_nonneg x Θ) fun θ hθ ↦ ?_
      have hθΘ : θ.1 ≤ Θ.1 := by
        simpa [Set.mem_compl_iff, mem_upperRayHyp_iff, not_lt, ← Subtype.coe_le_coe] using hθ
      have hθx : 0 ≤ x - θ.1 := sub_nonneg.mpr (hθΘ.trans hx.le)
      have hθ_val : boundedRelLikContour x θ = 2 * (1 - cdf (gaussianReal 0 1) (x - θ.1)) := by
        rw [boundedRelLikContour_def, max_eq_right hx0, sub_self, zero_pow two_ne_zero, sub_zero,
          Real.sqrt_sq hθx]
      rw [hθ_val, hΘ_val]
      have hcdf_mono := monotone_cdf (gaussianReal 0 1) (sub_le_sub_left hθΘ x)
      linarith
    have hpl_ge : boundedRelLikContour x Θ ≤
        contourPlausibility boundedRelLikContour x (upperRayHyp Θ)ᶜ :=
      le_contourPlausibility hΘ_mem hbdd
    have hpl : contourPlausibility boundedRelLikContour x (upperRayHyp Θ)ᶜ =
        2 * (1 - cdf (gaussianReal 0 1) (x - Θ.1)) :=
      (le_antisymm hpl_le hpl_ge).trans hΘ_val
    have hcdf_gt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) (x - Θ.1) := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_pos.mpr hx)
    rw [contourBelief_def, hpl, max_eq_right (by linarith)]
    ring

/-- Whenever $x \le \Theta$, the constrained maximum likelihood estimator $\max(0, x)$ lies in
`(upperRayHyp Θ)ᶜ`, so `contourBelief boundedRelLikContour` assigns $0$ support to the false
hypothesis `upperRayHyp Θ`. -/
theorem contourBelief_boundedRelLikContour_upperRayHyp_eq_zero_of_le {Θ : Set.Ici (0 : ℝ)} {x : ℝ}
    (hx : x ≤ Θ.1) :
    contourBelief boundedRelLikContour x (upperRayHyp Θ) = 0 := by
  rw [contourBelief_boundedRelLikContour_upperRayHyp_eq]
  have hcdf_le : cdf (gaussianReal 0 1) (x - Θ.1) ≤ 1 / 2 := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact monotone_cdf (gaussianReal 0 1) (sub_nonpos.mpr hx)
  exact max_eq_left (by linarith)

/-- Exact zero-support probability: under $X \sim \mathsf{N}(\Theta, 1)$, the valid consonant
inferential model assigns exact belief $0$ to the false hypothesis `upperRayHyp Θ` with probability
$1 / 2$. -/
theorem measureReal_contourBelief_boundedRelLikContour_eq_zero (Θ : Set.Ici (0 : ℝ)) :
    (boundedNormalSampling Θ).real
      {x : ℝ | contourBelief boundedRelLikContour x (upperRayHyp Θ) = 0} = 1 / 2 := by
  have hset : {x : ℝ | contourBelief boundedRelLikContour x (upperRayHyp Θ) = 0} = Set.Iic Θ.1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, contourBelief_boundedRelLikContour_upperRayHyp_eq]
    refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hgt
      have hx : Θ.1 < x := not_le.mp hgt
      have hcdf_gt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) (x - Θ.1) := by
        rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_pos.mpr hx)
      have hpos : 0 < max 0 (2 * cdf (gaussianReal 0 1) (x - Θ.1) - 1) :=
        lt_max_of_lt_right (by linarith)
      exact hpos.ne' h0
    · have hcdf_le : cdf (gaussianReal 0 1) (x - Θ.1) ≤ 1 / 2 := by
        rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact monotone_cdf (gaussianReal 0 1) (sub_nonpos.mpr hx)
      exact max_eq_left (by linarith)
  rw [hset, boundedNormalSampling_real, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_self Θ.1 one_ne_zero]

/-- At least $50\%$ of the time under $X \sim \mathsf{N}(\Theta, 1)$,
`contourBelief boundedRelLikContour` assigns $0$ support to the false hypothesis `upperRayHyp Θ`. -/
theorem half_le_measureReal_contourBelief_boundedRelLikContour_eq_zero (Θ : Set.Ici (0 : ℝ)) :
    (1 / 2 : ℝ) ≤ (boundedNormalSampling Θ).real
      {x : ℝ | contourBelief boundedRelLikContour x (upperRayHyp Θ) = 0} :=
  (measureReal_contourBelief_boundedRelLikContour_eq_zero Θ).ge

/-- Exact parameter-free cumulative distribution function of the consonant belief
$\underline{\Pi}_X((\Theta, \infty))$ under $X \sim \mathsf{N}(\Theta, 1)$: $0$ for $t < 0$,
$(1 + t) / 2$ for $t \in [0, 1)$, and $1$ for $t \ge 1$. -/
theorem cdf_contourBelief_boundedRelLikContour_upperRayHyp (Θ : Set.Ici (0 : ℝ)) (t : ℝ) :
    cdf ((boundedNormalSampling Θ).map
      fun x ↦ contourBelief boundedRelLikContour x (upperRayHyp Θ)) t =
      if t < 0 then 0 else if 1 ≤ t then 1 else (1 + t) / 2 := by
  let μ : Measure ℝ := gaussianReal Θ.1 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let g : ℝ → ℝ := fun x ↦ contourBelief boundedRelLikContour x (upperRayHyp Θ)
  have hg_eq : g = fun x ↦ max 0 (2 * cdf (gaussianReal 0 1) (x - Θ.1) - 1) :=
    funext (contourBelief_boundedRelLikContour_upperRayHyp_eq Θ)
  have hg_cont : Continuous g := by
    rw [hg_eq]
    have hcdf_cont := Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    fun_prop
  rw [boundedNormalSampling_def, Measure.cdf_map μ g hg_cont.measurable.aemeasurable t]
  split_ifs with ht0 ht1
  · have hemp : g ⁻¹' Set.Iic t = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h0 : 0 ≤ g x := by rw [hg_eq]; exact le_max_left 0 _
      exact not_lt_of_ge (h0.trans hx) ht0
    rw [hemp, measureReal_empty]
  · have huniv : g ⁻¹' Set.Iic t = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      change g x ≤ t
      rw [hg_eq]
      have h1 : cdf (gaussianReal 0 1) (x - Θ.1) ≤ 1 := cdf_le_one (gaussianReal 0 1) (x - Θ.1)
      exact max_le (zero_le_one.trans ht1) (by linarith)
    rw [huniv, probReal_univ]
  · have ht_nonneg : 0 ≤ t := not_lt.mp ht0
    have ht_lt1 : t < 1 := not_le.mp ht1
    have hpre : g ⁻¹' Set.Iic t = {x : ℝ | cdf μ x ≤ (1 + t) / 2} := by
      ext x
      have hcdf_shift : cdf μ x = cdf (gaussianReal 0 1) (x - Θ.1) := by
        simpa [μ] using TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one Θ.1 one_ne_zero x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hg_eq, max_le_iff,
        ht_nonneg, true_and, hcdf_shift]
      constructor <;> intro h <;> linarith
    rw [hpre]
    have hm : μ {x : ℝ | cdf μ x ≤ (1 + t) / 2} = ENNReal.ofReal ((1 + t) / 2) :=
      Measure.cdf_sublevel_measure μ ((1 + t) / 2) (by linarith)
    change (μ {x : ℝ | cdf μ x ≤ (1 + t) / 2}).toReal = (1 + t) / 2
    rw [hm, ENNReal.toReal_ofReal (by positivity)]

/-- For every $\Theta \in [0, \infty)$ and every positive threshold $\varepsilon > 0$, the valid
consonant inferential model assigns belief strictly below $\varepsilon$ to the false hypothesis
`upperRayHyp Θ` strictly more than $50\%$ of the time. -/
theorem half_lt_measureReal_contourBelief_boundedRelLikContour_lt_of_pos (Θ : Set.Ici (0 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) < (boundedNormalSampling Θ).real
      {x : ℝ | contourBelief boundedRelLikContour x (upperRayHyp Θ) < ε} := by
  let g : ℝ → ℝ := fun x ↦ contourBelief boundedRelLikContour x (upperRayHyp Θ)
  have hg_cont : Continuous g := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hcdf_cont := Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    have hg_eq : g = fun x ↦ max 0 (2 * cdf (gaussianReal 0 1) (x - Θ.1) - 1) :=
      funext (contourBelief_boundedRelLikContour_upperRayHyp_eq Θ)
    rw [hg_eq]
    fun_prop
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_mem : δ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (min_le_left (1 / 2) (ε / 2)).trans_lt (by norm_num)⟩
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_lt_ε : δ < ε := (min_le_right (1 / 2) (ε / 2)).trans_lt (half_lt_self hε)
  have hcdf_δ : (boundedNormalSampling Θ).real (g ⁻¹' Set.Iic δ) = (1 + δ) / 2 := by
    have h := cdf_contourBelief_boundedRelLikContour_upperRayHyp Θ δ
    rw [Measure.cdf_map _ g hg_cont.measurable.aemeasurable δ,
      ite_eq_right (not_lt.mpr hδ_mem.1), ite_eq_right (not_le.mpr hδ_mem.2)] at h
    exact h
  have hsub : g ⁻¹' Set.Iic δ ⊆ {x : ℝ | g x < ε} :=
    fun x hx ↦ lt_of_le_of_lt hx hδ_lt_ε
  have hle : (1 + δ) / 2 ≤ (boundedNormalSampling Θ).real {x : ℝ | g x < ε} := by
    rw [← hcdf_δ]
    exact measureReal_mono hsub
  linarith

end ConsonantRelativeLikelihoodIM

end Papers.arxiv_2404_16228
