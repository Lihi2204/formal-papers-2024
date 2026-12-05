module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2407_00650.KernelScoringRules

/-!
# Gaussian Kernel Scoring Rule Series and Threshold-Weighted Kernel Scores

This module formalizes the Gaussian kernel scoring rule series expansion, the source-errata
counterexamples for kernel scoring rules, and threshold-weighted kernel scores from Pic, Dombry,
Naveau, and Taillardat, *Proper Scoring Rules for Multivariate Probabilistic Forecasts based on
Aggregation and Transformation* (`arXiv:2407.00650v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.gaussianScoringKernel`,
  `Papers.arxiv_2407_00650.gaussianKernelTransform`, and
  `Papers.arxiv_2407_00650.gaussianKernelFeatureMap`: the Gaussian scoring kernel
  $\rho(x_1, x_2) = \exp(-(x_1 - x_2)^2/2)$, its $\ell^2(\mathbb{N})$ RKHS feature map
  $T_l(x) = \frac{1}{\sqrt{l!}} x^l \mathrm{e}^{-x^2/2}$, its propriety on
  $\mathcal{P}(\mathbb{R})$, its `HasSum` and `tsum` series representations
  (`hasSum_gaussianScoringKernel_transform_univariateSE`,
  `kernelScoringRule_gaussianScoringKernel_eq_tsum`), and the counterexamples witnessing the
  printed sign and missing-prefactor discrepancies
  (`exists_literalPrintedKernelScore_not_proper_gaussianKernel`,
  `exists_line365_missing_half_counterexample`).
* `Papers.arxiv_2407_00650.thresholdWeightedKernelScore`: threshold-weighted kernel scores
  $\mathrm{twS}_\rho(F, y; v) = \mathrm{S}_\rho(v(F), v(y))$ and preservation of propriety and
  strict propriety (`isProperScoringRule_thresholdWeightedKernelScore`,
  `isStrictlyProperScoringRule_thresholdWeightedKernelScore`).

## Source correspondence

* Section 3 (lines 364–380) and Appendix C.3 (`\label{appendix:proof-kernel-examples}`, lines
  1101–1119): `gaussianScoringKernel`, `gaussianKernelTransform`,
  `hasSum_gaussianKernelTransform_mul`, `gaussianKernelFeatureMap`,
  `isScoringKernel_gaussianScoringKernel`, `kernelAdmissibleClass_gaussianScoringKernel`,
  `isProperScoringRule_gaussianScoringKernel`,
  `exists_literalPrintedKernelScore_not_proper_gaussianKernel`,
  `hasSum_gaussianScoringKernel_transform_univariateSE`,
  `kernelScoringRule_gaussianScoringKernel_eq_tsum`, `exists_line365_missing_half_counterexample`.
* Section 4.3 (lines 487–492): `thresholdWeightedKernelScore`,
  `thresholdWeightedKernelScore_eq_transformScoringRule`,
  `isProperScoringRule_thresholdWeightedKernelScore`,
  `isStrictlyProperScoringRule_thresholdWeightedKernelScore`.

## Formalization Notes

* With the literal printed sign in Section 3, Eq. (15) (`\label{eq:def-S_k}`, line 343), the
  Gaussian kernel score satisfies $\mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(F, Y)] <
  \mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(G, Y)]$ at $F = \delta_1$ and $G = \delta_0$,
  violating negative-oriented propriety
  (`exists_literalPrintedKernelScore_not_proper_gaussianKernel`).
* In Section 3, line 365, the displayed equation $\mathrm{S}_\rho(F, \bm{y}) = \sum_{l \ge 1}
  (\mathbb{E}_F[T_l(\bm{X})] - T_l(\bm{y}))^2$ omits the prefactor $\frac{1}{2}$ from Proposition 3
  (line 357) and Appendix C.2–C.3 (`exists_line365_missing_half_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology lp

namespace Papers.arxiv_2407_00650

/-!
### Section 3 (Lines 364–380) & Appendix C.3 (Lines 1101–1119): Gaussian Kernel Scoring Rule Series
-/

section GaussianKernelSeries

/-- The univariate Gaussian scoring kernel
$\rho(x_1, x_2) = \exp(-(x_1 - x_2)^2 / 2)$ on $\mathbb{R}$. -/
noncomputable def gaussianScoringKernel (x₁ x₂ : ℝ) : ℝ :=
  Real.exp (-(x₁ - x₂) ^ 2 / 2)

/-- Unfolding lemma for `gaussianScoringKernel`. -/
theorem gaussianScoringKernel_def (x₁ x₂ : ℝ) :
    gaussianScoringKernel x₁ x₂ = Real.exp (-(x₁ - x₂) ^ 2 / 2) := by rfl

/-- On the diagonal, the Gaussian scoring kernel equals $1$. -/
@[simp, grind =]
theorem gaussianScoringKernel_self (x : ℝ) : gaussianScoringKernel x x = 1 := by
  simp [gaussianScoringKernel]

/-- The $l$-th Gaussian kernel coordinate transformation
$T_l(x) = \frac{1}{\sqrt{l!}}\,x^l\,\mathrm{e}^{-x^2/2}$. -/
noncomputable def gaussianKernelTransform (l : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (l.factorial : ℝ))⁻¹ * x ^ l * Real.exp (-x ^ 2 / 2)

/-- Unfolding lemma for `gaussianKernelTransform`. -/
theorem gaussianKernelTransform_def (l : ℕ) (x : ℝ) :
    gaussianKernelTransform l x =
      (Real.sqrt (l.factorial : ℝ))⁻¹ * x ^ l * Real.exp (-x ^ 2 / 2) := by rfl

/-- Each Gaussian kernel coordinate transformation `gaussianKernelTransform l` is continuous. -/
theorem continuous_gaussianKernelTransform (l : ℕ) :
    Continuous (gaussianKernelTransform l) := by
  unfold gaussianKernelTransform; fun_prop

/-- Each Gaussian kernel coordinate transformation `gaussianKernelTransform l` is measurable. -/
theorem measurable_gaussianKernelTransform (l : ℕ) :
    Measurable (gaussianKernelTransform l) :=
  (continuous_gaussianKernelTransform l).measurable

/-- **Pointwise Series Expansion of the Gaussian Kernel**:
$\sum_{l=0}^\infty T_l(x_1) T_l(x_2) = \exp(-(x_1 - x_2)^2 / 2)$. -/
theorem hasSum_gaussianKernelTransform_mul (x₁ x₂ : ℝ) :
    HasSum (fun l : ℕ ↦ gaussianKernelTransform l x₁ * gaussianKernelTransform l x₂)
      (gaussianScoringKernel x₁ x₂) := by
  have hexp : HasSum (fun l : ℕ ↦ (x₁ * x₂) ^ l / (l.factorial : ℝ)) (Real.exp (x₁ * x₂)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (x₁ * x₂)
  have hmul := hexp.mul_left (Real.exp (-x₁ ^ 2 / 2) * Real.exp (-x₂ ^ 2 / 2))
  have hval : Real.exp (-x₁ ^ 2 / 2) * Real.exp (-x₂ ^ 2 / 2) * Real.exp (x₁ * x₂) =
      gaussianScoringKernel x₁ x₂ := by
    rw [gaussianScoringKernel_def, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hval] at hmul
  refine hmul.congr_fun (fun l ↦ ?_)
  have hinv : (Real.sqrt (l.factorial : ℝ))⁻¹ * (Real.sqrt (l.factorial : ℝ))⁻¹ =
      ((l.factorial : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg l.factorial)]
  rw [gaussianKernelTransform_def, gaussianKernelTransform_def, mul_pow,
    div_eq_mul_inv (x₁ ^ l * x₂ ^ l), ← hinv]
  ring

/-- Closed-form `tsum` identity $\sum_{l=0}^\infty T_l(x_1) T_l(x_2) = \rho(x_1, x_2)$ for the
Gaussian scoring kernel. -/
theorem tsum_gaussianKernelTransform_mul (x₁ x₂ : ℝ) :
    (∑' l : ℕ, gaussianKernelTransform l x₁ * gaussianKernelTransform l x₂) =
      gaussianScoringKernel x₁ x₂ :=
  (hasSum_gaussianKernelTransform_mul x₁ x₂).tsum_eq

/-- For every $x \in \mathbb{R}$, the sequence $(T_l(x))_{l \in \mathbb{N}}$ belongs to
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem memℓp_gaussianKernelTransform (x : ℝ) :
    Memℓp (fun l : ℕ ↦ gaussianKernelTransform l x) 2 := by
  refine memℓp_gen ?_
  convert (hasSum_gaussianKernelTransform_mul x x).summable using 1
  ext l; rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]

/-- The $\ell^2(\mathbb{N}, \mathbb{R})$ RKHS feature map
$\Phi(x) = (T_l(x))_{l \in \mathbb{N}}$ realizing the Gaussian scoring kernel. -/
noncomputable def gaussianKernelFeatureMap (x : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun l ↦ gaussianKernelTransform l x, memℓp_gaussianKernelTransform x⟩

/-- Coordinate evaluation of `gaussianKernelFeatureMap`. -/
@[simp, grind =]
theorem gaussianKernelFeatureMap_apply (x : ℝ) (l : ℕ) :
    gaussianKernelFeatureMap x l = gaussianKernelTransform l x := by rfl

/-- Reproducing inner-product identity for `gaussianKernelFeatureMap` in
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem inner_gaussianKernelFeatureMap (x₁ x₂ : ℝ) :
    ⟪gaussianKernelFeatureMap x₁, gaussianKernelFeatureMap x₂⟫ =
      gaussianScoringKernel x₁ x₂ := by
  rw [lp.inner_eq_tsum]
  simpa [real_inner_self_eq_norm_mul_norm, mul_comm] using tsum_gaussianKernelTransform_mul x₁ x₂

/-- Exact squared distance formula for `gaussianKernelFeatureMap`:
$\|\Phi(x_1) - \Phi(x_2)\|_{\ell^2}^2 = 2 - 2\exp(-(x_1 - x_2)^2/2)$. -/
theorem norm_gaussianKernelFeatureMap_sub_sq (x₁ x₂ : ℝ) :
    ‖gaussianKernelFeatureMap x₁ - gaussianKernelFeatureMap x₂‖ ^ 2 =
      2 - 2 * gaussianScoringKernel x₁ x₂ := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_gaussianKernelFeatureMap, inner_gaussianKernelFeatureMap,
    inner_gaussianKernelFeatureMap, gaussianScoringKernel_self, gaussianScoringKernel_self]
  ring

/-- The feature map `gaussianKernelFeatureMap : ℝ → ℓ²(ℕ, ℝ)` is continuous. -/
theorem continuous_gaussianKernelFeatureMap : Continuous gaussianKernelFeatureMap := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun x ↦ ‖gaussianKernelFeatureMap x - gaussianKernelFeatureMap x₀‖ ^ 2)
      (𝓝 x₀) (𝓝 0) := by
    simp_rw [norm_gaussianKernelFeatureMap_sub_sq]
    have hcont : Continuous (fun x : ℝ ↦ 2 - 2 * Real.exp (-(x - x₀) ^ 2 / 2)) := by fun_prop
    have hval : (2 : ℝ) - 2 * Real.exp (-(x₀ - x₀) ^ 2 / 2) = 0 := by simp
    simpa [gaussianScoringKernel, hval] using hcont.tendsto x₀
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- The feature map `gaussianKernelFeatureMap` is strongly measurable. -/
theorem stronglyMeasurable_gaussianKernelFeatureMap :
    StronglyMeasurable gaussianKernelFeatureMap :=
  continuous_gaussianKernelFeatureMap.stronglyMeasurable

/-- The Gaussian kernel `gaussianScoringKernel` is a positive semidefinite scoring kernel. -/
theorem isScoringKernel_gaussianScoringKernel : IsScoringKernel gaussianScoringKernel := by
  have hcont : Continuous (Function.uncurry gaussianScoringKernel) := by
    change Continuous (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) ^ 2 / 2)); fun_prop
  exact isScoringKernel_of_inner gaussianKernelFeatureMap hcont.measurable
    inner_gaussianKernelFeatureMap

/-- Because $\rho(x, x) = 1$ everywhere for the Gaussian scoring kernel, its admissible predictive
class $\mathcal{P}_\rho$ coincides with the class $\mathcal{P}(\mathbb{R})$ of all Borel
probability measures on $\mathbb{R}$. -/
@[simp, grind =]
theorem kernelAdmissibleClass_gaussianScoringKernel :
    kernelAdmissibleClass gaussianScoringKernel = probClass ℝ := by
  ext F
  simp only [mem_kernelAdmissibleClass_iff, mem_probClass_iff, gaussianScoringKernel_self,
    Real.sqrt_one, and_iff_left_iff_imp]
  intro _; exact integrable_const 1

/-- The Gaussian kernel scoring rule is proper on the class $\mathcal{P}(\mathbb{R})$ of all
Borel probability measures on $\mathbb{R}$. -/
theorem isProperScoringRule_gaussianScoringKernel :
    IsProperScoringRule (kernelScoringRule gaussianScoringKernel) (probClass ℝ) := by
  rw [← kernelAdmissibleClass_gaussianScoringKernel]
  exact isProperScoringRule_kernelScoringRule_of_diag_bdd_of_isScoringKernel
    isScoringKernel_gaussianScoringKernel (C := 1) (fun x ↦ by simp)

/-- **Counterexample to Propriety of the Literal Printed Kernel Score Sign**
(`literalPrintedKernelScore`):
For the Gaussian scoring kernel $\rho(x_1, x_2) = \exp(-(x_1 - x_2)^2/2)$, the Dirac forecasts
$F = \delta_1 \in \mathcal{P}_\rho$ and $G = \delta_0 \in \mathcal{P}_\rho$ satisfy
$\mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(F, Y)] = \mathrm{e}^{-1/2} - 1 < 0 =
\mathbb{E}_G[\mathrm{S}_\rho^{\mathrm{lit}}(G, Y)]$, violating negative-oriented propriety. -/
theorem exists_literalPrintedKernelScore_not_proper_gaussianKernel :
    ∃ F ∈ kernelAdmissibleClass gaussianScoringKernel,
      ∃ G ∈ kernelAdmissibleClass gaussianScoringKernel,
        expectedScore (literalPrintedKernelScore gaussianScoringKernel) F G <
          expectedScore (literalPrintedKernelScore gaussianScoringKernel) G G ∧
        ¬ IsProperScoringRule (literalPrintedKernelScore gaussianScoringKernel)
            (kernelAdmissibleClass gaussianScoringKernel) := by
  have hF := dirac_mem_kernelAdmissibleClass isScoringKernel_gaussianScoringKernel 1
  have hG := dirac_mem_kernelAdmissibleClass isScoringKernel_gaussianScoringKernel 0
  have hmeas_ρ := isScoringKernel_gaussianScoringKernel.measurable
  have hFG : expectedScore (literalPrintedKernelScore gaussianScoringKernel)
      (Measure.dirac 1) (Measure.dirac 0) = Real.exp (-1 / 2) - 1 := by
    rw [expectedScore_def, integral_dirac, literalPrintedKernelScore_eq_neg_kernelScoringRule,
      kernelScoringRule_dirac hmeas_ρ 1 0, gaussianScoringKernel_self,
      gaussianScoringKernel_self, gaussianScoringKernel_def]; ring_nf
  have hGG : expectedScore (literalPrintedKernelScore gaussianScoringKernel)
      (Measure.dirac 0) (Measure.dirac 0) = 0 := by
    rw [expectedScore_def, integral_dirac, literalPrintedKernelScore_eq_neg_kernelScoringRule,
      kernelScoringRule_dirac hmeas_ρ 0 0, gaussianScoringKernel_self]; ring
  have hlt : expectedScore (literalPrintedKernelScore gaussianScoringKernel)
      (Measure.dirac 1) (Measure.dirac 0) <
      expectedScore (literalPrintedKernelScore gaussianScoringKernel)
        (Measure.dirac 0) (Measure.dirac 0) := by
    rw [hFG, hGG, sub_lt_iff_lt_add, zero_add, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
  exact ⟨_, hF, _, hG, hlt, fun hprop ↦ not_le_of_gt hlt (hprop.expectedScore_self_le hF hG)⟩

private theorem gaussianKernel_series_core (F : Measure ℝ) [IsProbabilityMeasure F] (y : ℝ) :
    Summable (fun l : ℕ ↦ transformScoringRule univariateSE (gaussianKernelTransform l) F y) ∧
      kernelScoringRule gaussianScoringKernel F y =
        (1 / 2) * ∑' l : ℕ, transformScoringRule univariateSE (gaussianKernelTransform l) F y ∧
      kernelScoringRule gaussianScoringKernel F y =
        (1 / 2) * ∑' l : ℕ,
          ((∫ x, gaussianKernelTransform l x ∂F) - gaussianKernelTransform l y) ^ 2 := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hb : ∀ (l : ℕ) (x : ℝ), ⟪gaussianKernelFeatureMap x, b l⟫ = gaussianKernelTransform l x :=
    fun l x ↦ by rw [real_inner_comm, ← b.repr_apply_apply]; rfl
  have hF_adm : F ∈ kernelAdmissibleClass gaussianScoringKernel := by
    rw [kernelAdmissibleClass_gaussianScoringKernel, mem_probClass_iff]; infer_instance
  obtain ⟨hsum, hse, hint⟩ := kernelScoringRule_eq_half_tsum_transform_univariateSE
    stronglyMeasurable_gaussianKernelFeatureMap inner_gaussianKernelFeatureMap b hF_adm y
  simp_rw [hb] at hsum hse hint; exact ⟨hsum, hse, hint⟩

private theorem gaussianKernelTransform_se_eq_factorial_term
    (F : Measure ℝ) (y : ℝ) (l : ℕ) :
    transformScoringRule univariateSE (gaussianKernelTransform l) F y =
      (1 / (l.factorial : ℝ)) *
        ((∫ x, x ^ l * Real.exp (-x ^ 2 / 2) ∂F) - y ^ l * Real.exp (-y ^ 2 / 2)) ^ 2 := by
  have hmap : ∫ u, u ∂(F.map (gaussianKernelTransform l)) =
      ∫ x, gaussianKernelTransform l x ∂F :=
    integral_map (measurable_gaussianKernelTransform l).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun u : ℝ ↦ u) _)
  have hsq : ((Real.sqrt (l.factorial : ℝ))⁻¹) ^ 2 = 1 / (l.factorial : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg l.factorial), one_div]
  rw [transformScoringRule_apply, univariateSE_apply, mean1D_def, hmap]
  simp_rw [gaussianKernelTransform_def, mul_assoc]
  rw [integral_const_mul, ← mul_sub, mul_pow, hsq]

/-- **`HasSum` Series Representation of the Gaussian Kernel Scoring Rule**:
For every probability measure $F \in \mathcal{P}(\mathbb{R})$ and observation $y \in \mathbb{R}$,
both $\sum_{l=0}^\infty \frac{1}{2}\,\mathrm{SE}(T_l(F), T_l(y))$ and
$\sum_{l=0}^\infty \frac{1}{2\,l!} (\int x^l \mathrm{e}^{-x^2/2}\,F(\mathrm{d}x) -
y^l \mathrm{e}^{-y^2/2})^2$ converge to $\mathrm{S}_\rho(F, y)$. -/
theorem hasSum_gaussianScoringKernel_transform_univariateSE
    (F : Measure ℝ) [IsProbabilityMeasure F] (y : ℝ) :
    HasSum (fun l : ℕ ↦
        (1 / 2) * transformScoringRule univariateSE (gaussianKernelTransform l) F y)
      (kernelScoringRule gaussianScoringKernel F y) ∧
    HasSum (fun l : ℕ ↦ (1 / 2) * ((1 / (l.factorial : ℝ)) *
        ((∫ x, x ^ l * Real.exp (-x ^ 2 / 2) ∂F) - y ^ l * Real.exp (-y ^ 2 / 2)) ^ 2))
      (kernelScoringRule gaussianScoringKernel F y) := by
  obtain ⟨hsum, hse, _⟩ := gaussianKernel_series_core F y
  have hhas1 : HasSum (fun l : ℕ ↦
      (1 / 2) * transformScoringRule univariateSE (gaussianKernelTransform l) F y)
      (kernelScoringRule gaussianScoringKernel F y) := hse ▸ hsum.hasSum.mul_left (1 / 2)
  exact ⟨hhas1, hhas1.congr_fun (fun l ↦ by rw [gaussianKernelTransform_se_eq_factorial_term])⟩

/-- **Gaussian Kernel Scoring Rule Series Representation**:
For every probability measure $F \in \mathcal{P}(\mathbb{R})$ and observation $y \in \mathbb{R}$,
$\mathrm{S}_\rho(F, y) = \frac{1}{2} \sum_{l=0}^\infty \mathrm{SE}(T_l(F), T_l(y)) =
\frac{1}{2} \sum_{l=0}^\infty \frac{1}{l!}
\left(\int x^l \mathrm{e}^{-x^2/2}\,F(\mathrm{d}x) - y^l \mathrm{e}^{-y^2/2}\right)^2$. -/
theorem kernelScoringRule_gaussianScoringKernel_eq_tsum
    (F : Measure ℝ) [IsProbabilityMeasure F] (y : ℝ) :
    Summable (fun l : ℕ ↦ transformScoringRule univariateSE (gaussianKernelTransform l) F y) ∧
      kernelScoringRule gaussianScoringKernel F y =
        (1 / 2) * ∑' l : ℕ, transformScoringRule univariateSE (gaussianKernelTransform l) F y ∧
      kernelScoringRule gaussianScoringKernel F y =
        (1 / 2) * ∑' l : ℕ, (1 / (l.factorial : ℝ)) *
          ((∫ x, x ^ l * Real.exp (-x ^ 2 / 2) ∂F) - y ^ l * Real.exp (-y ^ 2 / 2)) ^ 2 := by
  obtain ⟨hsum, hse, _⟩ := gaussianKernel_series_core F y
  refine ⟨hsum, hse, ?_⟩
  rw [hse]; congr 1; exact tsum_congr (gaussianKernelTransform_se_eq_factorial_term F y)

/-- **Counterexample to the Omitted $1/2$ Prefactor**:
For the Gaussian scoring kernel $\rho$ and its orthonormal RKHS basis transforms
`gaussianKernelTransform`, at $F = \delta_0 \in \mathcal{P}_\rho$ and $y = 1$ we have
$\mathrm{S}_\rho(\delta_0, 1) = 1 - \mathrm{e}^{-1/2} > 0$,
$\mathrm{S}_\rho(\delta_0, 1) = \frac{1}{2}\sum_{l=0}^\infty (\int T_l(x)\,F(\mathrm{d}x) -
T_l(y))^2$, and $\mathrm{S}_\rho(\delta_0, 1) \ne \sum_{l=0}^\infty (\int T_l(x)\,F(\mathrm{d}x) -
T_l(y))^2$, witnessing the omitted $\frac{1}{2}$ prefactor. -/
theorem exists_line365_missing_half_counterexample :
    let F : Measure ℝ := Measure.dirac 0
    let y : ℝ := 1
    F ∈ kernelAdmissibleClass gaussianScoringKernel ∧
      Summable (fun l : ℕ ↦
        ((∫ x, gaussianKernelTransform l x ∂F) - gaussianKernelTransform l y) ^ 2) ∧
      kernelScoringRule gaussianScoringKernel F y = (1 / 2) * ∑' l : ℕ,
        ((∫ x, gaussianKernelTransform l x ∂F) - gaussianKernelTransform l y) ^ 2 ∧
      kernelScoringRule gaussianScoringKernel F y ≠ ∑' l : ℕ,
        ((∫ x, gaussianKernelTransform l x ∂F) - gaussianKernelTransform l y) ^ 2 := by
  dsimp only
  have hF := dirac_mem_kernelAdmissibleClass isScoringKernel_gaussianScoringKernel 0
  obtain ⟨hsum_se, _, hint⟩ := gaussianKernel_series_core (Measure.dirac (0 : ℝ)) 1
  have hterm_eq : (fun l : ℕ ↦ ((∫ x, gaussianKernelTransform l x ∂Measure.dirac (0 : ℝ)) -
      gaussianKernelTransform l 1) ^ 2) = fun l : ℕ ↦
        transformScoringRule univariateSE (gaussianKernelTransform l) (Measure.dirac 0) 1 := by
    ext l
    have hmap : ∫ u, u ∂((Measure.dirac (0 : ℝ)).map (gaussianKernelTransform l)) =
        ∫ x, gaussianKernelTransform l x ∂Measure.dirac (0 : ℝ) :=
      integral_map (measurable_gaussianKernelTransform l).aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (fun u : ℝ ↦ u) _)
    rw [transformScoringRule_apply, univariateSE_apply, mean1D_def, hmap]
  have hpos : 0 < kernelScoringRule gaussianScoringKernel (Measure.dirac 0) 1 := by
    rw [kernelScoringRule_dirac isScoringKernel_gaussianScoringKernel.measurable 0 1,
      gaussianScoringKernel_self, gaussianScoringKernel_self, gaussianScoringKernel_def]
    have hexp : Real.exp (-(0 - 1 : ℝ) ^ 2 / 2) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num
    linarith
  exact ⟨hF, hterm_eq.symm ▸ hsum_se, hint, fun heq ↦ by linarith⟩

end GaussianKernelSeries

/-!
### Section 4.3 (Lines 487–492): Threshold-Weighted Kernel Scores
-/

section ThresholdWeightedKernelScores

/-- The threshold-weighted kernel score $\mathrm{twS}_\rho(F, y; v) =
\frac{1}{2}\int \rho(v(x_1), v(x_2))\,(F \otimes F)(\mathrm{d}x_1,\mathrm{d}x_2) +
\frac{1}{2}\rho(v(y), v(y)) - \int \rho(v(x), v(y))\,F(\mathrm{d}x)$ associated with a kernel
$\rho$ on $E'$ and a chaining function $v : E \to E'$. -/
noncomputable def thresholdWeightedKernelScore {E E' : Type*} [MeasurableSpace E]
    (ρ : E' → E' → ℝ) (v : E → E') (F : Measure E) (y : E) : ℝ :=
  (1 / 2) * (∫ p, ρ (v p.1) (v p.2) ∂(F.prod F)) + (1 / 2) * ρ (v y) (v y) -
    ∫ x, ρ (v x) (v y) ∂F

/-- Unfolding lemma for `thresholdWeightedKernelScore`. -/
theorem thresholdWeightedKernelScore_def {E E' : Type*} [MeasurableSpace E]
    (ρ : E' → E' → ℝ) (v : E → E') (F : Measure E) (y : E) :
    thresholdWeightedKernelScore ρ v F y =
      (1 / 2) * (∫ p, ρ (v p.1) (v p.2) ∂(F.prod F)) + (1 / 2) * ρ (v y) (v y) -
        ∫ x, ρ (v x) (v y) ∂F := by rfl

variable {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']

/-- **Transformation Identity for Threshold-Weighted Kernel Scores**:
For any measurable kernel $\rho$, measurable chaining function $v : E \to E'$, and s-finite
measure $F$ on $E$, $\mathrm{twS}_\rho(F, y; v) = \mathrm{S}_\rho(v(F), v(y))$. -/
theorem thresholdWeightedKernelScore_eq_transformScoringRule
    {ρ : E' → E' → ℝ} (hρ : Measurable (Function.uncurry ρ))
    {v : E → E'} (hv : Measurable v) (F : Measure E) [SFinite F] (y : E) :
    thresholdWeightedKernelScore ρ v F y =
      transformScoringRule (kernelScoringRule ρ) v F y := by
  rw [thresholdWeightedKernelScore_def, transformScoringRule_apply, kernelScoringRule_def]
  have hsingle : ∫ x', ρ x' (v y) ∂(F.map v) = ∫ x, ρ (v x) (v y) ∂F :=
    integral_map hv.aemeasurable
      (hρ.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hdouble : ∫ p, ρ p.1 p.2 ∂((F.map v).prod (F.map v)) =
      ∫ p, ρ (v p.1) (v p.2) ∂(F.prod F) := by
    rw [Measure.map_prod_map F F hv hv]
    exact integral_map (hv.prodMap hv).aemeasurable hρ.aestronglyMeasurable
  rw [hsingle, hdouble]

/-- **Propriety of Threshold-Weighted Kernel Scores**:
If $v : E \to E'$ is measurable, $\mathcal{F} \subseteq \mathcal{P}(E)$, and `kernelScoringRule ρ`
is proper relative to `pushforwardClass v ℱ`, then `thresholdWeightedKernelScore ρ v` is proper
relative to $\mathcal{F}$. -/
theorem isProperScoringRule_thresholdWeightedKernelScore
    {ρ : E' → E' → ℝ} (hρ : Measurable (Function.uncurry ρ))
    {v : E → E'} (hv : Measurable v) {ℱ : Set (Measure E)} (hℱ : ℱ ⊆ probClass E)
    (hS : IsProperScoringRule (kernelScoringRule ρ) (pushforwardClass v ℱ)) :
    IsProperScoringRule (thresholdWeightedKernelScore ρ v) ℱ := by
  have htrans := isProperScoringRule_transformScoringRule hv hS
  refine ⟨fun F hF G hG ↦ ?_, fun F hF G hG ↦ ?_⟩
  · have : IsProbabilityMeasure F := hℱ hF
    rw [funext (thresholdWeightedKernelScore_eq_transformScoringRule hρ hv F)]
    exact htrans.integrable hF hG
  · have : IsProbabilityMeasure F := hℱ hF
    have : IsProbabilityMeasure G := hℱ hG
    rw [expectedScore_def, expectedScore_def,
      funext (thresholdWeightedKernelScore_eq_transformScoringRule hρ hv F),
      funext (thresholdWeightedKernelScore_eq_transformScoringRule hρ hv G),
      ← expectedScore_def, ← expectedScore_def]
    exact htrans.expectedScore_self_le hF hG

/-- **Strict Propriety of Threshold-Weighted Kernel Scores**:
If $E, E'$ are standard Borel spaces, $v : E \to E'$ is an injective measurable chaining function,
$\mathcal{F} \subseteq \mathcal{P}(E)$, and `kernelScoringRule ρ` is strictly proper relative to
`pushforwardClass v ℱ`, then `thresholdWeightedKernelScore ρ v` is strictly proper relative to
$\mathcal{F}$. -/
theorem isStrictlyProperScoringRule_thresholdWeightedKernelScore
    [StandardBorelSpace E] [StandardBorelSpace E']
    {ρ : E' → E' → ℝ} (hρ : Measurable (Function.uncurry ρ))
    {v : E → E'} (hv_meas : Measurable v) (hv_inj : Function.Injective v)
    {ℱ : Set (Measure E)} (hℱ : ℱ ⊆ probClass E)
    (hS : IsStrictlyProperScoringRule (kernelScoringRule ρ) (pushforwardClass v ℱ)) :
    IsStrictlyProperScoringRule (thresholdWeightedKernelScore ρ v) ℱ := by
  have htrans := isStrictlyProperScoringRule_transformScoringRule hv_meas hv_inj hS
  refine ⟨isProperScoringRule_thresholdWeightedKernelScore hρ hv_meas hℱ hS.1,
    fun F hF G hG ↦ ?_⟩
  have : IsProbabilityMeasure F := hℱ hF
  have : IsProbabilityMeasure G := hℱ hG
  rw [expectedScore_def, expectedScore_def,
    funext (thresholdWeightedKernelScore_eq_transformScoringRule hρ hv_meas F),
    funext (thresholdWeightedKernelScore_eq_transformScoringRule hρ hv_meas G),
    ← expectedScore_def, ← expectedScore_def]
  exact htrans.expectedScore_eq_iff hF hG

end ThresholdWeightedKernelScores

end Papers.arxiv_2407_00650
