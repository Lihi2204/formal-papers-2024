module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2408_06615.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Mixture Taylor Approximation Error Bounds for Expectation and CVaR

Combined approximation error analysis for Gaussian mixture Taylor estimators of the expectation
and conditional value-at-risk (CVaR / expected shortfall) from D. Luo, J. Chen, P. Chen, and
O. Ghattas, *Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
Gaussian random field inputs* (`arXiv:2408.06615v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.06615».abs_integral_sub_le_two_mul_sqrt_second_moment_probTvDist`:
  Law–Stuart–Zygalakis $L^2$–TV expectation difference inequality.
* `Papers.«arxiv-2408.06615».abs_integral_sub_mixtureTaylorMean_le`,
  `Papers.«arxiv-2408.06615».abs_integral_hilbertGaussian_sub_linearTaylorMean_le`,
  `Papers.«arxiv-2408.06615».abs_integral_hilbertGaussian_sub_quadTaylorMean_le`,
  `Papers.«arxiv-2408.06615».abs_integral_multivariateGaussian_sub_linearTaylorMean_le`,
  `Papers.«arxiv-2408.06615».abs_integral_multivariateGaussian_sub_quadTaylorMean_le`:
  mixture Taylor expectation error bound and Hilbert/Euclidean specializations.
* `Papers.«arxiv-2408.06615».abs_integral_sub_mixtureTaylorMean_le_trace_three_halves`,
  `Papers.«arxiv-2408.06615».one_sub_sq_rpow_three_halves_le`,
  `Papers.«arxiv-2408.06615».one_sub_sq_mul_rpow_three_halves_le_sub`,
  `Papers.«arxiv-2408.06615».quadMixtureTaylor_error_bound_reduction_ge`:
  uniform component quadratic Taylor bound and power-$3/2$ trace-reduction inequalities.
* `Papers.«arxiv-2408.06615».abs_integral_max_sub_zero_sub_le`,
  `Papers.«arxiv-2408.06615».isLeast_range_mixtureTaylorCVaRObj`,
  `Papers.«arxiv-2408.06615».mixtureTaylorCVaR_eq_expectedShortfall`,
  `Papers.«arxiv-2408.06615».abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le` (together with
  Euclidean `..._multivariateGaussian_sub_{linear,quad}TaylorCVaR_le` and Hilbert-space
  `..._hilbertGaussian_sub_{linear,quad}TaylorCVaR_le` specializations):
  call-option $L^2$–TV bound, variational attainment, and mixture Taylor CVaR error bounds.
* `Papers.«arxiv-2408.06615».nonvacuity_twoDim_quadMixtureTaylor_bounds`:
  non-degenerate 2D correlated Gaussian mixture witness for both error bounds.

## Source correspondence

* `taylorgm_main.tex` Section 5.2 (lines 779–915): Proposition 5.6 (`\label{eq:mean_mix_bound}`),
  Law–Stuart–Zygalakis Lemma 1.30 (lines 803–806), trace-reduction bounds (lines 810–838), and
  Proposition 5.7 (`\label{eq:lipschitz}`, `\label{eq:cvar_mix_bound}`) of `arXiv:2408.06615v1`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Law–Stuart–Zygalakis $L^2$–TV moment bound and Gaussian Taylor integrability -/

section SecondMomentTV

private lemma integral_abs_le_sqrt_integral_sq_mul_sqrt_measureReal_univ
    {E : Type*} [MeasurableSpace E] (τ : Measure E) [IsFiniteMeasure τ]
    {Q : E → ℝ} (hQ₁ : Integrable (fun m ↦ |Q m|) τ) (hQ₂ : Integrable (fun m ↦ Q m ^ 2) τ) :
    ∫ m, |Q m| ∂τ ≤ √(∫ m, Q m ^ 2 ∂τ) * √(τ.real Set.univ) := by
  set A : ℝ := ∫ m, Q m ^ 2 ∂τ; set B : ℝ := τ.real Set.univ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _; have hB : 0 ≤ B := measureReal_nonneg
  have hamgm : ∀ r : ℝ, 0 < r → ∫ m, |Q m| ∂τ ≤ (2 * r)⁻¹ * A + (r / 2) * B := fun r hr ↦ by
    have hpt : ∀ m, |Q m| ≤ (2 * r)⁻¹ * Q m ^ 2 + r / 2 := fun m ↦ by
      have hmul : 2 * r * |Q m| ≤ Q m ^ 2 + r ^ 2 := by
        nlinarith [sq_nonneg (|Q m| - r), sq_abs (Q m)]
      calc |Q m| = (2 * r)⁻¹ * (2 * r * |Q m|) := by field_simp [hr.ne']
        _ ≤ (2 * r)⁻¹ * (Q m ^ 2 + r ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by positivity))
        _ = (2 * r)⁻¹ * Q m ^ 2 + r / 2 := by field_simp [hr.ne']
    refine (integral_mono hQ₁ ((hQ₂.const_mul _).add (integrable_const _)) hpt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hQ₂.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, mul_comm B]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have htr : (τ Set.univ).toReal = 0 := by simpa [B, measureReal_def] using hB0.symm
    have hτ0 : τ = 0 := Measure.measure_univ_eq_zero.mp
      (((ENNReal.toReal_eq_zero_iff (τ Set.univ)).mp htr).resolve_right (measure_ne_top τ _))
    simp [hτ0, ← hB0]
  · rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hle0 : ∫ m, |Q m| ∂τ ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
        refine (hamgm _ (div_pos hδ hBpos)).trans ?_
        have hEq : δ / B / 2 * B = δ / 2 := by field_simp [hBpos.ne']
        rw [← hA0, mul_zero, zero_add]; linarith
      simpa [← hA0] using hle0
    · set c : ℝ := √(A / B)
      have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hApos hBpos)
      have hA_eq : A = c ^ 2 * B := by
        rw [Real.sq_sqrt (div_nonneg hA hB), div_mul_cancel₀ _ hBpos.ne']
      have hsqrtB : 0 < √B := Real.sqrt_pos.mpr hBpos
      calc ∫ m, |Q m| ∂τ ≤ (2 * c)⁻¹ * A + (c / 2) * B := hamgm c hc
        _ = c * B := by rw [hA_eq]; field_simp [hc.ne']; ring
        _ = √A * √B := by
            dsimp [c]; rw [Real.sqrt_div hA, div_mul_eq_mul_div, div_eq_iff hsqrtB.ne', mul_assoc,
              Real.mul_self_sqrt hB]

/-- Second-moment and total-variation bound on the expectation difference of a square-integrable
quantity of interest $Q$ under two probability measures $\nu$ and $\mu$:
$|\mathbb{E}_\nu[Q] - \mathbb{E}_\mu[Q]| \le
2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_\mu[Q^2])^{1/2}\,\mathrm{TV}(\nu, \mu)^{1/2}$. -/
theorem abs_integral_sub_le_two_mul_sqrt_second_moment_probTvDist
    {E : Type*} [MeasurableSpace E] (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {Q : E → ℝ} (hQν : MemLp Q 2 ν) (hQμ : MemLp Q 2 μ) :
    |∫ m, Q m ∂ν - ∫ m, Q m ∂μ| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν) + ∫ m, Q m ^ 2 ∂μ) * √(probTvDist ν μ) := by
  set ρ₁ : Measure E := ν - (ν ⊓ μ); set ρ₂ : Measure E := μ - (ν ⊓ μ)
  set τ : Measure E := ρ₁ + ρ₂
  have hle₁ : ρ₁ ≤ ν := Measure.sub_le; have hle₂ : ρ₂ ≤ μ := Measure.sub_le
  have : IsFiniteMeasure (ν ⊓ μ) := isFiniteMeasure_of_le ν inf_le_left
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le ν hle₁
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le μ hle₂
  have : IsFiniteMeasure τ := by dsimp [τ]; infer_instance
  have hQν_int : Integrable Q ν := hQν.integrable one_le_two
  have hQμ_int : Integrable Q μ := hQμ.integrable one_le_two
  have hsplit {μ' : Measure E} [IsFiniteMeasure μ'] (hle : ν ⊓ μ ≤ μ') (hI : Integrable Q μ') :
      ∫ m, Q m ∂μ' = ∫ m, Q m ∂(ν ⊓ μ) + ∫ m, Q m ∂(μ' - (ν ⊓ μ)) := by
    conv_lhs => rw [show μ' = (ν ⊓ μ) + (μ' - (ν ⊓ μ)) by
      rw [add_comm, Measure.sub_add_cancel_of_le hle]]
    exact integral_add_measure (hI.mono_measure hle) (hI.mono_measure Measure.sub_le)
  have hdiff : ∫ m, Q m ∂ν - ∫ m, Q m ∂μ = ∫ m, Q m ∂ρ₁ - ∫ m, Q m ∂ρ₂ := by
    linarith [hsplit inf_le_left hQν_int, hsplit inf_le_right hQμ_int]
  have h_abs_int : |∫ m, Q m ∂ν - ∫ m, Q m ∂μ| ≤ ∫ m, |Q m| ∂τ := by
    rw [hdiff]
    exact (abs_sub _ _).trans ((add_le_add abs_integral_le_integral_abs
      abs_integral_le_integral_abs).trans_eq (integral_add_measure (hQν_int.norm.mono_measure hle₁)
        (hQμ_int.norm.mono_measure hle₂)).symm)
  have hτ_abs : Integrable (fun m ↦ |Q m|) τ :=
    (hQν_int.norm.mono_measure hle₁).add_measure (hQμ_int.norm.mono_measure hle₂)
  have hτ_sq : Integrable (fun m ↦ Q m ^ 2) τ :=
    (hQν.integrable_sq.mono_measure hle₁).add_measure (hQμ.integrable_sq.mono_measure hle₂)
  have hτ_sq_le : ∫ m, Q m ^ 2 ∂τ ≤ (∫ m, Q m ^ 2 ∂ν) + ∫ m, Q m ^ 2 ∂μ := by
    rw [integral_add_measure (hQν.integrable_sq.mono_measure hle₁)
      (hQμ.integrable_sq.mono_measure hle₂)]
    exact add_le_add (integral_mono_measure hle₁ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hQν.integrable_sq)
      (integral_mono_measure hle₂ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hQμ.integrable_sq)
  have hτ_univ : τ.real Set.univ = 2 * probTvDist ν μ := by
    rw [show τ.real Set.univ = ρ₁.real Set.univ + ρ₂.real Set.univ from measureReal_add_apply,
      ← ProbabilityTheory.tvDist_eq_sub_inf_real_univ_add, probTvDist_def]; ring
  have hsqrt2 : √2 ≤ (2 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  calc |∫ m, Q m ∂ν - ∫ m, Q m ∂μ|
      ≤ √(∫ m, Q m ^ 2 ∂τ) * √(τ.real Set.univ) :=
        h_abs_int.trans (integral_abs_le_sqrt_integral_sq_mul_sqrt_measureReal_univ τ hτ_abs hτ_sq)
    _ = √2 * √(∫ m, Q m ^ 2 ∂τ) * √(probTvDist ν μ) := by
        rw [hτ_univ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]; ring
    _ ≤ 2 * √((∫ m, Q m ^ 2 ∂ν) + ∫ m, Q m ^ 2 ∂μ) * √(probTvDist ν μ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hsqrt2 (Real.sqrt_le_sqrt hτ_sq_le) (Real.sqrt_nonneg _) (by positivity))
          (Real.sqrt_nonneg _)

/-- Every first-order Hilbert-space Taylor approximation belongs to $L^p(\mu)$ for all finite $p$
under any Gaussian measure $\mu$. -/
theorem memLp_linearTaylorApprox_of_isGaussian
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsGaussian μ] (Q : M → ℝ) (mBar g : M) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (linearTaylorApprox Q mBar g) p μ := by
  have heq : linearTaylorApprox Q mBar g = fun m ↦ (Q mBar - ⟪g, mBar⟫) + (innerSL ℝ g) m := by
    ext m; simp [linearTaylorApprox_apply, inner_sub_right]; ring
  rw [heq]; exact (memLp_const _).add (IsGaussian.memLp_dual μ (innerSL ℝ g) p hp)

/-- Every first-order Hilbert-space Taylor approximation is integrable under any Gaussian $\mu$. -/
theorem integrable_linearTaylorApprox_of_isGaussian
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsGaussian μ] (Q : M → ℝ) (mBar g : M) :
    Integrable (linearTaylorApprox Q mBar g) μ :=
  (memLp_linearTaylorApprox_of_isGaussian μ Q mBar g (p := 2) (by simp)).integrable one_le_two

/-- Every second-order Hilbert-space Taylor approximation belongs to $L^2(\mu)$ under any Gaussian
measure $\mu$ on a separable Hilbert space. -/
theorem memLp_quadTaylorApprox_of_isGaussian {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsGaussian μ] (Q : M → ℝ) (mBar g : M) (H2 : M →L[ℝ] M) :
    MemLp (quadTaylorApprox Q mBar g H2) 2 μ := by
  have hcont : Continuous (fun m : M ↦ (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫) :=
    continuous_const.mul ((H2.continuous.comp (continuous_id.sub continuous_const)).inner
      (continuous_id.sub continuous_const))
  have hquad : MemLp (fun m ↦ (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫) 2 μ := by
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have hnorm4 : Integrable (fun m : M ↦ ‖m - mBar‖ ^ 4) μ := by
      simpa using ((IsGaussian.memLp_id μ 4 (by simp)).sub (memLp_const mBar)).integrable_norm_pow
        (by norm_num : (4 : ℕ) ≠ 0)
    refine (hnorm4.const_mul (((1 / 2 : ℝ) * ‖H2‖) ^ 2)).mono'
      (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hinner : |⟪H2 (m - mBar), m - mBar⟫| ≤ ‖H2‖ * ‖m - mBar‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (H2.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
    have hprod : |(1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫| ≤
        ((1 / 2 : ℝ) * ‖H2‖) * ‖m - mBar‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left hinner (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) hprod 2).trans_eq (by ring)
  have heq : quadTaylorApprox Q mBar g H2 =
      fun m ↦ linearTaylorApprox Q mBar g m + (1 / 2 : ℝ) * ⟪H2 (m - mBar), m - mBar⟫ := by
    ext m; simp [quadTaylorApprox_apply, linearTaylorApprox_apply]
  rw [heq]; exact (memLp_linearTaylorApprox_of_isGaussian μ Q mBar g (by simp)).add hquad

/-- Every second-order Hilbert-space Taylor approximation is integrable under any Gaussian measure
$\mu$ on a separable Hilbert space. -/
theorem integrable_quadTaylorApprox_of_isGaussian {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsGaussian μ] (Q : M → ℝ) (mBar g : M) (H2 : M →L[ℝ] M) :
    Integrable (quadTaylorApprox Q mBar g H2) μ :=
  (memLp_quadTaylorApprox_of_isGaussian μ Q mBar g H2).integrable one_le_two

private lemma multivariateGaussianMixture_eq_finiteMixture
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → EuclideanSpace ℝ ι) (C_i : κ → Matrix ι ι ℝ) :
    multivariateGaussianMixtureMeasure w mBar_i C_i =
      finiteMixtureMeasure w (fun i ↦ multivariateGaussian (mBar_i i) (C_i i)) := by
  rw [multivariateGaussianMixtureMeasure_def, finiteMixtureMeasure_def]

end SecondMomentTV

/-! ### Mixture Taylor expectation error bound and quadratic trace reduction -/

section ExpectationErrorBound

variable {κ E ι : Type*} [Fintype κ] [MeasurableSpace E] [Fintype ι] [DecidableEq ι]

/-- Triangle-inequality decomposition of the mixture Taylor expectation error into the mixture
discrepancy and the weighted component Taylor errors. -/
theorem abs_integral_sub_mixtureTaylorMean_le_abs_integral_sub_add_sum
    (ν₀ : Measure E) (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    {Q : E → ℝ} {Qs : κ → E → ℝ} (hQ : ∀ i, Integrable Q (ν i))
    (hQs : ∀ i, Integrable (Qs i) (ν i)) :
    |∫ m, Q m ∂ν₀ - mixtureTaylorMean w ν Qs| ≤
      |∫ m, Q m ∂ν₀ - ∫ m, Q m ∂finiteMixtureMeasure w ν| +
        ∑ i : κ, (w.weights i : ℝ) * |∫ m, (Q m - Qs i m) ∂ν i| := by
  have hmix_int : ∫ m, Q m ∂finiteMixtureMeasure w ν =
      ∑ i : κ, (w.weights i : ℝ) * ∫ m, Q m ∂ν i := by
    simpa [smul_eq_mul] using
      integral_finiteMixtureMeasure (integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦ hQ i)
  have hdecomp : ∫ m, Q m ∂ν₀ - mixtureTaylorMean w ν Qs =
      (∫ m, Q m ∂ν₀ - ∫ m, Q m ∂finiteMixtureMeasure w ν) +
        ∑ i : κ, (w.weights i : ℝ) * ∫ m, (Q m - Qs i m) ∂ν i := by
    have hsum : ∑ i : κ, (w.weights i : ℝ) * ∫ m, (Q m - Qs i m) ∂ν i =
        (∑ i : κ, (w.weights i : ℝ) * ∫ m, Q m ∂ν i) -
          ∑ i : κ, (w.weights i : ℝ) * ∫ m, Qs i m ∂ν i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_sub (hQ i) (hQs i), mul_sub]
    rw [mixtureTaylorMean_def, hmix_int]; linarith
  rw [hdecomp]
  refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _)
  exact Finset.sum_le_sum fun i _ ↦ by rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]

/-- Combined mixture and Taylor approximation error bound for the expectation estimator
$\widehat{Q}_{s,\mathrm{GM}} = \sum_i w_i \mathbb{E}_{\nu_i}[Q_{s,i}]$. -/
theorem abs_integral_sub_mixtureTaylorMean_le
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] {Q : E → ℝ} {Qs : κ → E → ℝ}
    (hQ₀ : MemLp Q 2 ν₀) (hQ : ∀ i, MemLp Q 2 (ν i)) (hQs : ∀ i, Integrable (Qs i) (ν i)) :
    |∫ m, Q m ∂ν₀ - mixtureTaylorMean w ν Qs| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂TauCeti.Probability.finiteMixtureMeasure w ν) *
        √(probTvDist ν₀ (TauCeti.Probability.finiteMixtureMeasure w ν)) +
        ∑ i : κ, (w.weights i : ℝ) * |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| := by
  have htv := abs_integral_sub_le_two_mul_sqrt_second_moment_probTvDist ν₀
    (finiteMixtureMeasure w ν) hQ₀ (memLp_finiteMixtureMeasure fun i _ ↦ hQ i)
  have hdec := abs_integral_sub_mixtureTaylorMean_le_abs_integral_sub_add_sum ν₀ w ν
    (fun i ↦ (hQ i).integrable one_le_two) hQs
  have hsum : ∑ i : κ, (w.weights i : ℝ) * |∫ m, (Q m - Qs i m) ∂ν i| =
      ∑ i : κ, (w.weights i : ℝ) * |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [integral_sub ((hQ i).integrable one_le_two) (hQs i)]
  linarith

/-- Multivariate Gaussian mixture expectation error bound for first-order Taylor approximations. -/
theorem abs_integral_multivariateGaussian_sub_linearTaylorMean_le
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (w : StdSimplex ℝ≥0 κ)
    (mBar_i : κ → EuclideanSpace ℝ ι) (C_i : κ → Matrix ι ι ℝ) (g : κ → EuclideanSpace ℝ ι)
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (mBar_i i) (C_i i))) :
    |∫ m, Q m ∂multivariateGaussian mBar C -
        mixtureTaylorMean w (fun i ↦ multivariateGaussian (mBar_i i) (C_i i))
          (fun i ↦ linearTaylorApprox Q (mBar_i i) (g i))| ≤
      2 * √((∫ m, Q m ^ 2 ∂multivariateGaussian mBar C) +
          ∫ m, Q m ^ 2 ∂multivariateGaussianMixtureMeasure w mBar_i C_i) *
        √(probTvDist (multivariateGaussian mBar C)
          (multivariateGaussianMixtureMeasure w mBar_i C_i)) +
        ∑ i : κ, (w.weights i : ℝ) * |∫ m, Q m ∂multivariateGaussian (mBar_i i) (C_i i) -
          ∫ m, linearTaylorApprox Q (mBar_i i) (g i) m
            ∂multivariateGaussian (mBar_i i) (C_i i)| := by
  rw [multivariateGaussianMixture_eq_finiteMixture]
  exact abs_integral_sub_mixtureTaylorMean_le (multivariateGaussian mBar C) w _ hQ₀ hQ
    (fun i ↦ integrable_linearTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i))

/-- Multivariate Gaussian mixture expectation error bound for second-order Taylor approximations. -/
theorem abs_integral_multivariateGaussian_sub_quadTaylorMean_le
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (w : StdSimplex ℝ≥0 κ)
    (mBar_i : κ → EuclideanSpace ℝ ι) (C_i : κ → Matrix ι ι ℝ)
    (g : κ → EuclideanSpace ℝ ι) (H2 : κ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (mBar_i i) (C_i i))) :
    |∫ m, Q m ∂multivariateGaussian mBar C -
        mixtureTaylorMean w (fun i ↦ multivariateGaussian (mBar_i i) (C_i i))
          (fun i ↦ quadTaylorApprox Q (mBar_i i) (g i) (H2 i))| ≤
      2 * √((∫ m, Q m ^ 2 ∂multivariateGaussian mBar C) +
          ∫ m, Q m ^ 2 ∂multivariateGaussianMixtureMeasure w mBar_i C_i) *
        √(probTvDist (multivariateGaussian mBar C)
          (multivariateGaussianMixtureMeasure w mBar_i C_i)) +
        ∑ i : κ, (w.weights i : ℝ) * |∫ m, Q m ∂multivariateGaussian (mBar_i i) (C_i i) -
          ∫ m, quadTaylorApprox Q (mBar_i i) (g i) (H2 i) m
            ∂multivariateGaussian (mBar_i i) (C_i i)| := by
  rw [multivariateGaussianMixture_eq_finiteMixture]
  exact abs_integral_sub_mixtureTaylorMean_le (multivariateGaussian mBar C) w _ hQ₀ hQ
    (fun i ↦ integrable_quadTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i) (H2 i))

/-- Hilbert-space Gaussian mixture expectation error bound for first-order Taylor approximations.
-/
theorem abs_integral_hilbertGaussian_sub_linearTaylorMean_le
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (mBar : M) (C : M →L[ℝ] M) (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → M)
    (C_i : κ → M →L[ℝ] M) (g : κ → M) {Q : M → ℝ} (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (mBar_i i) (C_i i))) :
    let ν₀ := hilbertGaussian mBar C
    let ν := fun i ↦ hilbertGaussian (mBar_i i) (C_i i)
    let νMix := finiteMixtureMeasure w ν
    |∫ m, Q m ∂ν₀ -
        mixtureTaylorMean w ν (fun i ↦ linearTaylorApprox Q (mBar_i i) (g i))| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) * √(probTvDist ν₀ νMix) +
        ∑ i : κ, (w.weights i : ℝ) *
          |∫ m, Q m ∂ν i - ∫ m, linearTaylorApprox Q (mBar_i i) (g i) m ∂ν i| :=
  abs_integral_sub_mixtureTaylorMean_le (hilbertGaussian mBar C) w _ hQ₀ hQ
    (fun i ↦ integrable_linearTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i))

/-- Hilbert-space Gaussian mixture expectation error bound for second-order Taylor approximations.
-/
theorem abs_integral_hilbertGaussian_sub_quadTaylorMean_le
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (mBar : M) (C : M →L[ℝ] M) (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → M)
    (C_i : κ → M →L[ℝ] M) (g : κ → M) (H2 : κ → M →L[ℝ] M) {Q : M → ℝ}
    (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (mBar_i i) (C_i i))) :
    let ν₀ := hilbertGaussian mBar C
    let ν := fun i ↦ hilbertGaussian (mBar_i i) (C_i i)
    let νMix := finiteMixtureMeasure w ν
    |∫ m, Q m ∂ν₀ -
        mixtureTaylorMean w ν (fun i ↦ quadTaylorApprox Q (mBar_i i) (g i) (H2 i))| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) * √(probTvDist ν₀ νMix) +
        ∑ i : κ, (w.weights i : ℝ) *
          |∫ m, Q m ∂ν i - ∫ m, quadTaylorApprox Q (mBar_i i) (g i) (H2 i) m ∂ν i| :=
  abs_integral_sub_mixtureTaylorMean_le (hilbertGaussian mBar C) w _ hQ₀ hQ
    (fun i ↦ integrable_quadTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i) (H2 i))

private lemma sum_coe_weights_eq_one (w : StdSimplex ℝ≥0 κ) : ∑ i : κ, (w.weights i : ℝ) = 1 := by
  simpa [smul_eq_mul] using (integral_finiteMixtureMeasure (p := w)
    (K := fun _ : κ ↦ Measure.dirac ()) (f := fun _ : Unit ↦ (1 : ℝ)) (integrable_const 1)).symm

/-- Uniform component quadratic Taylor error bound when every mixture component satisfies
$|\mathbb{E}_{\nu_i}[Q] - \mathbb{E}_{\nu_i}[Q_{\mathrm{quad},i}]| \le \sqrt{3}\,K\,
\mathrm{tr}(\mathcal{C}_{\mathrm{mix}})^{3/2}$. -/
theorem abs_integral_sub_mixtureTaylorMean_le_trace_three_halves
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] {Q : E → ℝ} {Qs : κ → E → ℝ} {K trC_mix : ℝ}
    (hQ₀ : MemLp Q 2 ν₀) (hQ : ∀ i, MemLp Q 2 (ν i)) (hQs : ∀ i, Integrable (Qs i) (ν i))
    (hcomp : ∀ i, |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| ≤ √3 * K * trC_mix ^ ((3 : ℝ) / 2)) :
    |∫ m, Q m ∂ν₀ - mixtureTaylorMean w ν Qs| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂finiteMixtureMeasure w ν) *
        √(probTvDist ν₀ (finiteMixtureMeasure w ν)) + √3 * K * trC_mix ^ ((3 : ℝ) / 2) := by
  refine (abs_integral_sub_mixtureTaylorMean_le ν₀ w ν hQ₀ hQ hQs).trans (add_le_add_right ?_ _)
  refine (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hcomp i) (NNReal.coe_nonneg _)).trans_eq ?_
  rw [← Finset.sum_mul, sum_coe_weights_eq_one, one_mul]

private lemma rpow_three_halves_eq_mul_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) = u * √u := by
  rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num,
    Real.rpow_add' hu (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- For $x \ge 0$ and $\sigma \in [0, 1]$, $1 - \sigma^2 \le (1 + x)^{3/2} -
(\sigma^2 + x)^{3/2}$. -/
theorem one_sub_sq_le_add_rpow_three_halves_sub
    {x σ : ℝ} (hx : 0 ≤ x) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    1 - σ ^ 2 ≤ (1 + x) ^ ((3 : ℝ) / 2) - (σ ^ 2 + x) ^ ((3 : ℝ) / 2) := by
  have h1x : 0 ≤ 1 + x := by linarith
  have hσx : 0 ≤ σ ^ 2 + x := by positivity
  rw [rpow_three_halves_eq_mul_sqrt h1x, rpow_three_halves_eq_mul_sqrt hσx]
  set a : ℝ := √(1 + x); set b : ℝ := √(σ ^ 2 + x)
  have ha_sq : a ^ 2 = 1 + x := Real.sq_sqrt h1x
  have hb_sq : b ^ 2 = σ ^ 2 + x := Real.sq_sqrt hσx
  have ha_ge : 1 ≤ a := by rw [Real.le_sqrt (by positivity) h1x]; linarith
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _; have hσ2_le : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
  have hsub : 1 - σ ^ 2 = a ^ 2 - b ^ 2 := by linarith
  have hmul : (a + b) * (1 - σ ^ 2) ≤ (a + b) * ((1 + x) * a - (σ ^ 2 + x) * b) :=
    calc (a + b) * (1 - σ ^ 2) = (1 - σ ^ 2) * (a + b) := mul_comm _ _
      _ ≤ (1 - σ ^ 2) * (a ^ 2 + a * b + b ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ = (a + b) * ((1 + x) * a - (σ ^ 2 + x) * b) := by rw [hsub, ← ha_sq, ← hb_sq]; ring
  exact le_of_mul_le_mul_left hmul (by linarith)

/-- For $x \ge 0$ and $\sigma \in [0, 1]$, $(1 - \sigma^2)^{3/2} \le (1 + x)^{3/2} -
(\sigma^2 + x)^{3/2}$. -/
theorem one_sub_sq_rpow_three_halves_le
    {x σ : ℝ} (hx : 0 ≤ x) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - σ ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + x) ^ ((3 : ℝ) / 2) - (σ ^ 2 + x) ^ ((3 : ℝ) / 2) := by
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hsqrt : √(1 - σ ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg σ]⟩
  calc (1 - σ ^ 2) ^ ((3 : ℝ) / 2)
      = (1 - σ ^ 2) * √(1 - σ ^ 2) := rpow_three_halves_eq_mul_sqrt h1σ
    _ ≤ 1 - σ ^ 2 := by simpa using mul_le_mul_of_nonneg_left hsqrt h1σ
    _ ≤ (1 + x) ^ ((3 : ℝ) / 2) - (σ ^ 2 + x) ^ ((3 : ℝ) / 2) :=
        one_sub_sq_le_add_rpow_three_halves_sub hx hσ

/-- Dominant Karhunen–Loève trace-reduction lower bound: for $\lambda_1 \ge 0$, residual trace
$\mathrm{rem} \ge 0$, and $\sigma \in [0, 1]$, $(1 - \sigma^2)\lambda_1^{3/2} \le
(\lambda_1 + \mathrm{rem})^{3/2} - (\sigma^2 \lambda_1 + \mathrm{rem})^{3/2}$. -/
theorem one_sub_sq_mul_rpow_three_halves_le_sub
    {lam₁ rem σ : ℝ} (hlam : 0 ≤ lam₁) (hrem : 0 ≤ rem) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - σ ^ 2) * lam₁ ^ ((3 : ℝ) / 2) ≤
      (lam₁ + rem) ^ ((3 : ℝ) / 2) - (σ ^ 2 * lam₁ + rem) ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  · set x : ℝ := rem / lam₁
    have h1 : lam₁ + rem = lam₁ * (1 + x) := by dsimp [x]; field_simp [hlam_pos.ne']
    have h2 : σ ^ 2 * lam₁ + rem = lam₁ * (σ ^ 2 + x) := by dsimp [x]; field_simp [hlam_pos.ne']
    rw [h1, h2, Real.mul_rpow hlam_pos.le (by positivity),
      Real.mul_rpow hlam_pos.le (by positivity), ← mul_sub, mul_comm (1 - σ ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (one_sub_sq_le_add_rpow_three_halves_sub (div_nonneg hrem hlam_pos.le) hσ)
      (Real.rpow_nonneg hlam_pos.le _)

/-- Error-bound reduction along a dominant Karhunen–Loève mode comparing the single-Gaussian
quadratic Taylor upper bound $\sqrt{3}\,K\,(\lambda_1 + \mathrm{rem})^{3/2}$ against the mixture
quadratic Taylor error bound. -/
theorem quadMixtureTaylor_error_bound_reduction_ge
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] {Q : E → ℝ} {Qs : κ → E → ℝ} {K lam₁ rem σ : ℝ}
    (hK : 0 ≤ K) (hlam : 0 ≤ lam₁) (hrem : 0 ≤ rem) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hQ₀ : MemLp Q 2 ν₀) (hQ : ∀ i, MemLp Q 2 (ν i)) (hQs : ∀ i, Integrable (Qs i) (ν i))
    (hcomp : ∀ i, |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| ≤
      √3 * K * (σ ^ 2 * lam₁ + rem) ^ ((3 : ℝ) / 2)) :
    (1 - σ ^ 2) * √3 * K * lam₁ ^ ((3 : ℝ) / 2) -
        2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂finiteMixtureMeasure w ν) *
          √(probTvDist ν₀ (finiteMixtureMeasure w ν)) ≤
      √3 * K * (lam₁ + rem) ^ ((3 : ℝ) / 2) - |∫ m, Q m ∂ν₀ - mixtureTaylorMean w ν Qs| := by
  have hmix_bd := abs_integral_sub_mixtureTaylorMean_le_trace_three_halves ν₀ w ν hQ₀ hQ hQs hcomp
  have htr_red := mul_le_mul_of_nonneg_left (one_sub_sq_mul_rpow_three_halves_le_sub hlam hrem hσ)
    (mul_nonneg (Real.sqrt_nonneg 3) hK)
  linarith

end ExpectationErrorBound

/-! ### Mixture Taylor CVaR error bound and Rockafellar–Uryasev attainment -/

section CVaRErrorBound

variable {κ E ι : Type*} [Fintype κ] [MeasurableSpace E] [Fintype ι] [DecidableEq ι]

/-- Pointwise $1$-Lipschitz inequality $|(q - t)^+ - (q' - t)^+| \le |q - q'|$ for all
$q, q', t \in \mathbb{R}$. -/
theorem abs_max_sub_zero_sub_max_sub_zero_le (q q' t : ℝ) :
    |max (q - t) 0 - max (q' - t) 0| ≤ |q - q'| := by
  rw [abs_le]
  rcases le_total (q - t) 0 with hq | hq <;> rcases le_total (q' - t) 0 with hq' | hq'
  · simp [max_eq_right hq, max_eq_right hq']
  · simp only [max_eq_right hq, max_eq_left hq', zero_sub]
    have hqq : q' - q ≤ |q - q'| := by rw [abs_sub_comm]; exact le_abs_self _
    exact ⟨by linarith, by linarith [abs_nonneg (q - q')]⟩
  · simp only [max_eq_left hq, max_eq_right hq', sub_zero]
    exact ⟨by linarith [abs_nonneg (q - q')], by linarith [le_abs_self (q - q')]⟩
  · simp only [max_eq_left hq, max_eq_left hq']
    exact ⟨by linarith [neg_abs_le (q - q')], by linarith [le_abs_self (q - q')]⟩

/-- For any nonnegative threshold $t \ge 0$ and $q \in \mathbb{R}$, $|(q - t)^+| \le |q|$. -/
theorem abs_max_sub_zero_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (q : ℝ) : |max (q - t) 0| ≤ |q| := by
  rcases le_total (q - t) 0 with hq | hq
  · simp [max_eq_right hq]
  · rw [max_eq_left hq, abs_of_nonneg hq, abs_of_nonneg (by linarith)]; linarith

/-- For any negative threshold $t < 0$ and $q \in \mathbb{R}$, $|(q - t)^+ + t| \le |q|$. -/
theorem abs_max_sub_zero_add_le_of_neg {t : ℝ} (ht : t < 0) (q : ℝ) :
    |max (q - t) 0 + t| ≤ |q| := by
  rcases le_total (q - t) 0 with hq | hq
  · rw [max_eq_right hq, zero_add, abs_of_neg ht, abs_of_neg (by linarith)]; linarith
  · rw [max_eq_left hq, sub_add_cancel]

private lemma abs_integral_sub_le_of_abs_le (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {Q g : E → ℝ}
    (hQν : MemLp Q 2 ν) (hQμ : MemLp Q 2 μ) (hgν : AEStronglyMeasurable g ν)
    (hgμ : AEStronglyMeasurable g μ) (hle : ∀ m, |g m| ≤ |Q m|) :
    |∫ m, g m ∂ν - ∫ m, g m ∂μ| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν) + ∫ m, Q m ^ 2 ∂μ) * √(probTvDist ν μ) := by
  have hMν : MemLp g 2 ν := hQν.mono hgν
    (Filter.Eventually.of_forall fun m ↦ by simpa [Real.norm_eq_abs] using hle m)
  have hMμ : MemLp g 2 μ := hQμ.mono hgμ
    (Filter.Eventually.of_forall fun m ↦ by simpa [Real.norm_eq_abs] using hle m)
  have hsq : ∀ m, g m ^ 2 ≤ Q m ^ 2 := fun m ↦ sq_le_sq.mpr (hle m)
  refine (abs_integral_sub_le_two_mul_sqrt_second_moment_probTvDist ν μ hMν hMμ).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add (integral_mono hMν.integrable_sq hQν.integrable_sq hsq)
      (integral_mono hMμ.integrable_sq hQμ.integrable_sq hsq))) (by positivity))
    (Real.sqrt_nonneg _)

/-- Uniform-in-threshold $L^2$–TV bound on the expected excess loss $(Q - t)^+$ under two
probability measures $\nu$ and $\mu$ for every $t \in \mathbb{R}$. -/
theorem abs_integral_max_sub_zero_sub_le (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {Q : E → ℝ} (hQν : MemLp Q 2 ν) (hQμ : MemLp Q 2 μ) (t : ℝ) :
    |∫ m, max (Q m - t) 0 ∂ν - ∫ m, max (Q m - t) 0 ∂μ| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν) + ∫ m, Q m ^ 2 ∂μ) * √(probTvDist ν μ) := by
  have haesm {μ' : Measure E} (hQ' : MemLp Q 2 μ') :
      AEStronglyMeasurable (fun m ↦ max (Q m - t) 0) μ' :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hQ'.aestronglyMeasurable
  rcases le_or_gt 0 t with ht | ht
  · exact abs_integral_sub_le_of_abs_le ν μ hQν hQμ (haesm hQν) (haesm hQμ)
      (fun m ↦ abs_max_sub_zero_le_of_nonneg ht (Q m))
  · have hmax {μ' : Measure E} (hQ' : MemLp Q 2 μ') [IsProbabilityMeasure μ'] :
        ∫ m, (max (Q m - t) 0 + t) ∂μ' = (∫ m, max (Q m - t) 0 ∂μ') + t := by
      have hint : Integrable (fun m ↦ max (Q m - t) 0) μ' :=
        ((hQ'.integrable one_le_two).sub (integrable_const t)).sup (integrable_const 0)
      rw [integral_add hint (integrable_const t)]; simp
    rw [show ∫ m, max (Q m - t) 0 ∂ν - ∫ m, max (Q m - t) 0 ∂μ =
        ∫ m, (max (Q m - t) 0 + t) ∂ν - ∫ m, (max (Q m - t) 0 + t) ∂μ by
      linarith [hmax hQν, hmax hQμ]]
    exact abs_integral_sub_le_of_abs_le ν μ hQν hQμ ((haesm hQν).add aestronglyMeasurable_const)
      ((haesm hQμ).add aestronglyMeasurable_const)
      (fun m ↦ abs_max_sub_zero_add_le_of_neg ht (Q m))

/-- For any integrable random variable $Q$ on $(E, \nu_0)$ and $\alpha \in (0, 1)$, the
Rockafellar–Uryasev functional attains its global minimum at `rvExpectedShortfall ν₀ α Q`. -/
theorem isLeast_range_rvRockafellarUryasevObj
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Q : E → ℝ} (hQ : Integrable Q ν₀) :
    IsLeast (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ m, max (Q m - t) 0 ∂ν₀)
      (rvExpectedShortfall ν₀ α Q) := by
  have : IsProbabilityMeasure (ν₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  have hfun : (fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ m, max (Q m - t) 0 ∂ν₀) =
      rockafellarUryasevObj (ν₀.map Q) α := by
    ext t; rw [rockafellarUryasevObj_apply]; congr 2
    exact (integral_map hQ.aemeasurable
      (((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable)).symm
  rw [hfun, rvExpectedShortfall_apply]
  exact isLeast_range_rockafellarUryasevObj
    ((integrable_map_measure aestronglyMeasurable_id hQ.aemeasurable).mpr hQ) hα

/-- Variational representation of `rvExpectedShortfall ν₀ α Q` over $t \in \mathbb{R}$. -/
theorem rvExpectedShortfall_eq_sInf
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Q : E → ℝ} (hQ : Integrable Q ν₀) :
    rvExpectedShortfall ν₀ α Q =
      sInf (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ m, max (Q m - t) 0 ∂ν₀) :=
  (isLeast_range_rvRockafellarUryasevObj ν₀ hα hQ).csInf_eq.symm

/-- When each component approximation $Q_{s,i}$ is integrable under $\nu_i$, the mixture Taylor
CVaR variational objective coincides with the Rockafellar–Uryasev objective of the pushforward
mixture $\widehat{\mu} = \sum_i w_i (Q_{s,i})_\# \nu_i$. -/
theorem mixtureTaylorCVaRObj_eq_rockafellarUryasevObj
    (α : ℝ) (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    {Qs : κ → E → ℝ} (hQs : ∀ i, Integrable (Qs i) (ν i)) (t : ℝ) :
    mixtureTaylorCVaRObj α w ν Qs t =
      rockafellarUryasevObj (finiteMixtureMeasure w (fun i ↦ (ν i).map (Qs i))) α t := by
  have hc_cont : Continuous (fun x : ℝ ↦ max (x - t) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hmix_int : Integrable (fun x : ℝ ↦ max (x - t) 0)
      (finiteMixtureMeasure w (fun i ↦ (ν i).map (Qs i))) :=
    integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦
      (integrable_map_measure hc_cont.aestronglyMeasurable (hQs i).aemeasurable).mpr
        (((hQs i).sub (integrable_const t)).sup (integrable_const 0))
  rw [mixtureTaylorCVaRObj_apply, rockafellarUryasevObj_apply,
    integral_finiteMixtureMeasure hmix_int]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, integral_map (hQs i).aemeasurable hc_cont.aestronglyMeasurable]

private lemma isLeast_range_mixtureTaylorCVaRObj_expectedShortfall
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] {Qs : κ → E → ℝ} (hQs : ∀ i, Integrable (Qs i) (ν i)) :
    IsLeast (Set.range (mixtureTaylorCVaRObj α w ν Qs))
      (expectedShortfall (finiteMixtureMeasure w (fun i ↦ (ν i).map (Qs i))) α) := by
  set μhat : Measure ℝ := finiteMixtureMeasure w (fun i ↦ (ν i).map (Qs i))
  have : IsProbabilityMeasure μhat := isProbabilityMeasure_finiteMixtureMeasure
    (hK := fun i ↦ (Measure.isProbabilityMeasure_map_iff (hQs i).aemeasurable).mpr inferInstance)
  have hμhat_int : Integrable id μhat := integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦
    (integrable_map_measure aestronglyMeasurable_id (hQs i).aemeasurable).mpr (hQs i)
  rw [funext (mixtureTaylorCVaRObj_eq_rockafellarUryasevObj α w ν hQs)]
  exact isLeast_range_rockafellarUryasevObj hμhat_int hα

/-- Bridge identifying `mixtureTaylorCVaR α w ν Qs` with the expected shortfall of the
pushforward mixture $\sum_i w_i (Q_{s,i})_\# \nu_i$ for $\alpha \in (0, 1)$. -/
theorem mixtureTaylorCVaR_eq_expectedShortfall
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] {Qs : κ → E → ℝ} (hQs : ∀ i, Integrable (Qs i) (ν i)) :
    mixtureTaylorCVaR α w ν Qs =
      expectedShortfall (finiteMixtureMeasure w (fun i ↦ (ν i).map (Qs i))) α := by
  rw [mixtureTaylorCVaR_def]
  exact (isLeast_range_mixtureTaylorCVaRObj_expectedShortfall hα w ν hQs).csInf_eq

/-- For $\alpha \in (0, 1)$ and integrable component approximations $Q_{s,i}$, the variational
minimum defining `mixtureTaylorCVaR α w ν Qs` is attained on $\mathbb{R}$. -/
theorem isLeast_range_mixtureTaylorCVaRObj
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] {Qs : κ → E → ℝ} (hQs : ∀ i, Integrable (Qs i) (ν i)) :
    IsLeast (Set.range (mixtureTaylorCVaRObj α w ν Qs)) (mixtureTaylorCVaR α w ν Qs) := by
  rw [mixtureTaylorCVaR_eq_expectedShortfall hα w ν hQs]
  exact isLeast_range_mixtureTaylorCVaRObj_expectedShortfall hα w ν hQs

/-- Uniform-in-$t$ error bound between the exact Rockafellar–Uryasev objective and
`mixtureTaylorCVaRObj α w ν Qs t` for $\alpha \in (0, 1)$. -/
theorem abs_rvRockafellarUryasevObj_sub_mixtureTaylorCVaRObj_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    {Q : E → ℝ} {Qs : κ → E → ℝ} (hQ₀ : MemLp Q 2 ν₀) (hQ : ∀ i, MemLp Q 2 (ν i))
    (hQs : ∀ i, Integrable (Qs i) (ν i)) (t : ℝ) :
    |(t + (1 - α)⁻¹ * ∫ m, max (Q m - t) 0 ∂ν₀) - mixtureTaylorCVaRObj α w ν Qs t| ≤
      (1 - α)⁻¹ * (2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂finiteMixtureMeasure w ν) *
        √(probTvDist ν₀ (finiteMixtureMeasure w ν)) +
        ∑ i : κ, (w.weights i : ℝ) * ∫ m, |Q m - Qs i m| ∂ν i) := by
  set νMix := finiteMixtureMeasure w ν
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmax_i : ∀ i, Integrable (fun m ↦ max (Q m - t) 0) (ν i) := fun i ↦
    (((hQ i).integrable one_le_two).sub (integrable_const t)).sup (integrable_const 0)
  have hmax_s : ∀ i, Integrable (fun m ↦ max (Qs i m - t) 0) (ν i) := fun i ↦
    ((hQs i).sub (integrable_const t)).sup (integrable_const 0)
  have hmix_eq : ∫ m, max (Q m - t) 0 ∂νMix =
      ∑ i : κ, (w.weights i : ℝ) * ∫ m, max (Q m - t) 0 ∂ν i := by
    simpa [smul_eq_mul] using integral_finiteMixtureMeasure
      (integrable_finiteMixtureMeasure_iff.mpr fun i _ ↦ hmax_i i)
  have hsum : ∑ i : κ, (w.weights i : ℝ) *
        (∫ m, max (Q m - t) 0 ∂ν i - ∫ m, max (Qs i m - t) 0 ∂ν i) =
      (∑ i : κ, (w.weights i : ℝ) * ∫ m, max (Q m - t) 0 ∂ν i) -
        ∑ i : κ, (w.weights i : ℝ) * ∫ m, max (Qs i m - t) 0 ∂ν i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
  have hdiff : (t + (1 - α)⁻¹ * ∫ m, max (Q m - t) 0 ∂ν₀) - mixtureTaylorCVaRObj α w ν Qs t =
      (1 - α)⁻¹ * ((∫ m, max (Q m - t) 0 ∂ν₀ - ∫ m, max (Q m - t) 0 ∂νMix) +
        ∑ i : κ, (w.weights i : ℝ) *
          (∫ m, max (Q m - t) 0 ∂ν i - ∫ m, max (Qs i m - t) 0 ∂ν i)) := by
    rw [mixtureTaylorCVaRObj_apply, hmix_eq, hsum]; ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr h1α)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    (abs_integral_max_sub_zero_sub_le ν₀ νMix hQ₀ (memLp_finiteMixtureMeasure fun i _ ↦ hQ i) t)
    ?_)) (inv_nonneg.mpr h1α.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), ← integral_sub (hmax_i i) (hmax_s i)]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (integral_mono
    ((hmax_i i).sub (hmax_s i)).norm (((hQ i).integrable one_le_two).sub (hQs i)).norm
    (fun m ↦ abs_max_sub_zero_sub_max_sub_zero_le (Q m) (Qs i m) t))) (NNReal.coe_nonneg _)

/-- Combined mixture and Taylor approximation error bound for the conditional value-at-risk
estimator $(\widehat{C}_\alpha)_{s,\mathrm{GM}}$ at confidence level $\alpha \in (0, 1)$. -/
theorem abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    {Q : E → ℝ} {Qs : κ → E → ℝ}
    (hQ₀ : MemLp Q 2 ν₀) (hQ : ∀ i, MemLp Q 2 (ν i)) (hQs : ∀ i, Integrable (Qs i) (ν i)) :
    |rvExpectedShortfall ν₀ α Q - mixtureTaylorCVaR α w ν Qs| ≤
      (1 - α)⁻¹ * (2 * √((∫ m, Q m ^ 2 ∂ν₀) +
          ∫ m, Q m ^ 2 ∂TauCeti.Probability.finiteMixtureMeasure w ν) *
        √(probTvDist ν₀ (TauCeti.Probability.finiteMixtureMeasure w ν)) +
        ∑ i : κ, (w.weights i : ℝ) * ∫ m, |Q m - Qs i m| ∂ν i) := by
  obtain ⟨t₁, ht₁⟩ := (isLeast_range_rvRockafellarUryasevObj ν₀ hα (hQ₀.integrable one_le_two)).1
  obtain ⟨t₂, ht₂⟩ := (isLeast_range_mixtureTaylorCVaRObj hα w ν hQs).1
  have hbd₁ := abs_rvRockafellarUryasevObj_sub_mixtureTaylorCVaRObj_le hα ν₀ w ν hQ₀ hQ hQs t₁
  have hbd₂ := abs_rvRockafellarUryasevObj_sub_mixtureTaylorCVaRObj_le hα ν₀ w ν hQ₀ hQ hQs t₂
  have hg_le := (isLeast_range_mixtureTaylorCVaRObj hα w ν hQs).2 ⟨t₁, rfl⟩
  have hf_le := (isLeast_range_rvRockafellarUryasevObj ν₀ hα (hQ₀.integrable one_le_two)).2
    ⟨t₂, rfl⟩
  exact abs_le.mpr ⟨by linarith [neg_abs_le ((t₁ + (1 - α)⁻¹ * ∫ m, max (Q m - t₁) 0 ∂ν₀) -
      mixtureTaylorCVaRObj α w ν Qs t₁)],
    by linarith [le_abs_self ((t₂ + (1 - α)⁻¹ * ∫ m, max (Q m - t₂) 0 ∂ν₀) -
      mixtureTaylorCVaRObj α w ν Qs t₂)]⟩

/-- Multivariate Gaussian mixture CVaR error bound for first-order Taylor approximations. -/
theorem abs_rvExpectedShortfall_multivariateGaussian_sub_linearTaylorCVaR_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → EuclideanSpace ℝ ι) (C_i : κ → Matrix ι ι ℝ)
    (g : κ → EuclideanSpace ℝ ι) {Q : EuclideanSpace ℝ ι → ℝ}
    (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (mBar_i i) (C_i i))) :
    |rvExpectedShortfall (multivariateGaussian mBar C) α Q -
        mixtureTaylorCVaR α w (fun i ↦ multivariateGaussian (mBar_i i) (C_i i))
          (fun i ↦ linearTaylorApprox Q (mBar_i i) (g i))| ≤
      (1 - α)⁻¹ * (2 * √((∫ m, Q m ^ 2 ∂multivariateGaussian mBar C) +
          ∫ m, Q m ^ 2 ∂multivariateGaussianMixtureMeasure w mBar_i C_i) *
        √(probTvDist (multivariateGaussian mBar C)
          (multivariateGaussianMixtureMeasure w mBar_i C_i)) +
        ∑ i : κ, (w.weights i : ℝ) * ∫ m, |Q m - linearTaylorApprox Q (mBar_i i) (g i) m|
          ∂multivariateGaussian (mBar_i i) (C_i i)) := by
  rw [multivariateGaussianMixture_eq_finiteMixture]
  exact abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le hα (multivariateGaussian mBar C) w _
    hQ₀ hQ (fun i ↦ integrable_linearTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i))

/-- Multivariate Gaussian mixture CVaR error bound for second-order Taylor approximations. -/
theorem abs_rvExpectedShortfall_multivariateGaussian_sub_quadTaylorCVaR_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → EuclideanSpace ℝ ι) (C_i : κ → Matrix ι ι ℝ)
    (g : κ → EuclideanSpace ℝ ι) (H2 : κ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (mBar_i i) (C_i i))) :
    |rvExpectedShortfall (multivariateGaussian mBar C) α Q -
        mixtureTaylorCVaR α w (fun i ↦ multivariateGaussian (mBar_i i) (C_i i))
          (fun i ↦ quadTaylorApprox Q (mBar_i i) (g i) (H2 i))| ≤
      (1 - α)⁻¹ * (2 * √((∫ m, Q m ^ 2 ∂multivariateGaussian mBar C) +
          ∫ m, Q m ^ 2 ∂multivariateGaussianMixtureMeasure w mBar_i C_i) *
        √(probTvDist (multivariateGaussian mBar C)
          (multivariateGaussianMixtureMeasure w mBar_i C_i)) +
        ∑ i : κ, (w.weights i : ℝ) * ∫ m, |Q m - quadTaylorApprox Q (mBar_i i) (g i) (H2 i) m|
          ∂multivariateGaussian (mBar_i i) (C_i i)) := by
  rw [multivariateGaussianMixture_eq_finiteMixture]
  exact abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le hα (multivariateGaussian mBar C) w _
    hQ₀ hQ (fun i ↦ integrable_quadTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i) (H2 i))

/-- Hilbert-space Gaussian mixture CVaR error bound for first-order Taylor approximations. -/
theorem abs_rvExpectedShortfall_hilbertGaussian_sub_linearTaylorCVaR_le
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (mBar : M) (C : M →L[ℝ] M)
    (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → M) (C_i : κ → M →L[ℝ] M) (g : κ → M)
    {Q : M → ℝ} (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (mBar_i i) (C_i i))) :
    let ν₀ := hilbertGaussian mBar C
    let ν := fun i ↦ hilbertGaussian (mBar_i i) (C_i i)
    let νMix := finiteMixtureMeasure w ν
    |rvExpectedShortfall ν₀ α Q -
        mixtureTaylorCVaR α w ν (fun i ↦ linearTaylorApprox Q (mBar_i i) (g i))| ≤
      (1 - α)⁻¹ * (2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) * √(probTvDist ν₀ νMix) +
        ∑ i : κ, (w.weights i : ℝ) *
          ∫ m, |Q m - linearTaylorApprox Q (mBar_i i) (g i) m| ∂ν i) :=
  abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le hα (hilbertGaussian mBar C) w _ hQ₀ hQ
    (fun i ↦ integrable_linearTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i))

/-- Hilbert-space Gaussian mixture CVaR error bound for second-order Taylor approximations. -/
theorem abs_rvExpectedShortfall_hilbertGaussian_sub_quadTaylorCVaR_le
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (mBar : M) (C : M →L[ℝ] M)
    (w : StdSimplex ℝ≥0 κ) (mBar_i : κ → M) (C_i : κ → M →L[ℝ] M) (g : κ → M)
    (H2 : κ → M →L[ℝ] M) {Q : M → ℝ} (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (mBar_i i) (C_i i))) :
    let ν₀ := hilbertGaussian mBar C
    let ν := fun i ↦ hilbertGaussian (mBar_i i) (C_i i)
    let νMix := finiteMixtureMeasure w ν
    |rvExpectedShortfall ν₀ α Q -
        mixtureTaylorCVaR α w ν (fun i ↦ quadTaylorApprox Q (mBar_i i) (g i) (H2 i))| ≤
      (1 - α)⁻¹ * (2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) * √(probTvDist ν₀ νMix) +
        ∑ i : κ, (w.weights i : ℝ) *
          ∫ m, |Q m - quadTaylorApprox Q (mBar_i i) (g i) (H2 i) m| ∂ν i) :=
  abs_rvExpectedShortfall_sub_mixtureTaylorCVaR_le hα (hilbertGaussian mBar C) w _ hQ₀ hQ
    (fun i ↦ integrable_quadTaylorApprox_of_isGaussian _ Q (mBar_i i) (g i) (H2 i))

end CVaRErrorBound

/-! ### Non-degenerate two-dimensional Gaussian mixture intended-domain witness -/

section NonVacuityTwoDim

private def twoDimEqualWeights : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
  nonneg := fun _ ↦ zero_le
  total := by rw [Finsupp.equivFunOnFinite_symm_sum, Fin.sum_univ_two]; ext; norm_num

private lemma posDef_two_by_two_corr (a b : ℝ) (hab : |b| < a) :
    (Matrix.of ![![a, b], ![b, a]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 :=
    hne.elim (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  have hexp : star x ⬝ᵥ (Matrix.of ![![a, b], ![b, a]] *ᵥ x) =
      ((a - b) / 2) * (x 0 - x 1) ^ 2 + ((a + b) / 2) * (x 0 + x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]; have habs := abs_lt.mp hab
  have hsum_sq : (x 0 - x 1) ^ 2 + (x 0 + x 1) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
  rcases eq_or_lt_of_le (sq_nonneg (x 0 - x 1)) with hsub0 | hsub_pos
  · linarith [mul_pos (by linarith : 0 < (a + b) / 2) (by linarith : 0 < (x 0 + x 1) ^ 2),
      mul_nonneg (by linarith : 0 ≤ (a - b) / 2) (sq_nonneg (x 0 - x 1))]
  · linarith [mul_pos (by linarith : 0 < (a - b) / 2) hsub_pos,
      mul_nonneg (by linarith : 0 ≤ (a + b) / 2) (sq_nonneg (x 0 + x 1))]

private lemma memLp_two_cos_add_quad_of_isGaussian
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian μ] :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (x 0) + x 0 + (x 0) ^ 2 + (x 1) ^ 2) 2 μ := by
  have hcos : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0)) 2 μ :=
    MemLp.of_bound
      (Real.continuous_cos.comp (EuclideanSpace.proj 0).continuous).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (x 0))
  have hquad := memLp_quadTaylorApprox_of_isGaussian μ (fun _ ↦ 0) 0 (WithLp.toLp 2 ![1, 0])
    (Matrix.toEuclideanLin (Matrix.diagonal ![(2 : ℝ), 2])).toContinuousLinearMap
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x 0) + x 0 + (x 0) ^ 2 + (x 1) ^ 2) =
      fun x ↦ Real.cos (x 0) + quadTaylorApprox (fun _ ↦ 0) 0 (WithLp.toLp 2 ![1, 0])
        (Matrix.toEuclideanLin (Matrix.diagonal ![(2 : ℝ), 2])).toContinuousLinearMap x := by
    ext x; simp [quadTaylorApprox_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toEuclideanLin, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; ring
  rw [heq]; exact hcos.add hquad

/-- Concrete non-degenerate two-dimensional synthesis on $\mathbb{R}^2$: a non-zero target mean,
a correlated positive-definite $2 \times 2$ covariance matrix, a two-component Gaussian mixture
with positive weights, distinct means, and positive-definite component covariances, and a smooth
$C^3$ non-polynomial quantity of interest $Q(x) = \cos(x_0) + x_0 + x_0^2 + x_1^2$ with true
component gradients $g_i = \nabla Q(\bar{m}_i)$ and Hessians $H_{2,i} = D^2 Q(\bar{m}_i)$ whose
quadratic Taylor approximations are non-exact and jointly satisfy both the expectation and $95\%$
CVaR mixture Taylor error bounds. -/
theorem nonvacuity_twoDim_quadMixtureTaylor_bounds :
    ∃ (mBar : EuclideanSpace ℝ (Fin 2)) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (w : StdSimplex ℝ≥0 (Fin 2)) (mBar_i : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (C_i : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (H2 : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Q : EuclideanSpace ℝ (Fin 2) → ℝ),
      let ν₀ := multivariateGaussian mBar C
      let ν := fun i ↦ multivariateGaussian (mBar_i i) (C_i i)
      let νMix := multivariateGaussianMixtureMeasure w mBar_i C_i
      let Qs := fun i ↦ quadTaylorApprox Q (mBar_i i) (g i) (H2 i)
      mBar ≠ 0 ∧ C.PosDef ∧ (∀ i, 0 < w.weights i) ∧ mBar_i 0 ≠ mBar_i 1 ∧
      (∀ i, (C_i i).PosDef) ∧ ContDiff ℝ 3 Q ∧
      (∀ i, g i = gradient Q (mBar_i i)) ∧
      (∀ i, H2 i = TauCeti.hessianOperator Q (mBar_i i)) ∧
      (∃ x, Q x ≠ Qs 0 x) ∧
      |∫ m, Q m ∂ν₀ - mixtureTaylorMean w ν Qs| ≤
        2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) * √(probTvDist ν₀ νMix) +
          ∑ i : Fin 2, (w.weights i : ℝ) * |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| ∧
      |rvExpectedShortfall ν₀ (19 / 20) Q - mixtureTaylorCVaR (19 / 20) w ν Qs| ≤
        (1 - (19 / 20 : ℝ))⁻¹ *
          (2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) * √(probTvDist ν₀ νMix) +
            ∑ i : Fin 2, (w.weights i : ℝ) * ∫ m, |Q m - Qs i m| ∂ν i) := by
  let mBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let w : StdSimplex ℝ≥0 (Fin 2) := twoDimEqualWeights
  let mBar_i : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then WithLp.toLp 2 ![0, -1] else WithLp.toLp 2 ![2, -1]
  let C_i : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of ![![(3 : ℝ) / 2, 1 / 2], ![1 / 2, (3 : ℝ) / 2]]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (x 0) + x 0 + (x 0) ^ 2 + (x 1) ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ gradient Q (mBar_i i)
  let H2 : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ TauCeti.hessianOperator Q (mBar_i i)
  have hQ_eq : Q = fun x ↦ (Real.cos ∘ p₀) x + p₀ x + p₀ x ^ 2 + p₁ x ^ 2 := by
    ext x; simp [Q, p₀, p₁]
  have hQ_cd : ContDiff ℝ 3 Q := by
    rw [hQ_eq]
    exact (((Real.contDiff_cos.comp p₀.contDiff).add p₀.contDiff).add
      (p₀.contDiff.pow 2)).add (p₁.contDiff.pow 2)
  have hQ_fd (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ Q x = (-Real.sin (p₀ x) + 1 + 2 * p₀ x) • p₀ + (2 * p₁ x) • p₁ := by
    have hcos : HasFDerivAt (Real.cos ∘ p₀) (-Real.sin (p₀ x) • p₀) x :=
      (Real.hasDerivAt_cos (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have htot := ((hcos.add p₀.hasFDerivAt).add (p₀.hasFDerivAt.mul p₀.hasFDerivAt)).add
      (p₁.hasFDerivAt.mul p₁.hasFDerivAt)
    have hQ_pi : Q = ((Real.cos ∘ ⇑p₀ + ⇑p₀) + ⇑p₀ * ⇑p₀) + ⇑p₁ * ⇑p₁ := by
      ext y; simp [Q, p₀, p₁, sq]
    rw [hQ_pi, htot.fderiv]; ext v; simp; ring
  have hQ_fd2 (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fderiv ℝ Q) x =
        ((-Real.cos (p₀ x) + 2) • p₀).smulRight p₀ + ((2 : ℝ) • p₁).smulRight p₁ := by
    have hc0 : HasFDerivAt (fun y ↦ -Real.sin (p₀ y) + 1 + 2 * p₀ y)
        ((-(Real.cos (p₀ x) • p₀) + 0) + (2 : ℝ) • p₀) x :=
      ((((Real.hasDerivAt_sin (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt).neg).add
        (hasFDerivAt_const 1 x)).add (p₀.hasFDerivAt.const_mul 2)
    have hc1 : HasFDerivAt (fun y ↦ 2 * p₁ y) ((2 : ℝ) • p₁) x :=
      p₁.hasFDerivAt.const_mul 2
    have htot := (hc0.smul_const p₀).add (hc1.smul_const p₁)
    have hfn : fderiv ℝ Q =
        ((fun y ↦ (-Real.sin (p₀ y) + 1 + 2 * p₀ y) • p₀) + fun y ↦ (2 * p₁ y) • p₁) := by
      ext y v; simp [hQ_fd]
    rw [hfn, htot.fderiv]; ext u v; simp [add_mul]
  refine ⟨mBar, C, w, mBar_i, C_i, g, H2, Q, ?_, posDef_two_by_two_corr 2 1 (by norm_num),
    fun _ ↦ by simp [w, twoDimEqualWeights], ?_,
    fun _ ↦ posDef_two_by_two_corr ((3 : ℝ) / 2) (1 / 2) (by norm_num),
    hQ_cd, fun _ ↦ rfl, fun _ ↦ rfl, ?_,
    abs_integral_multivariateGaussian_sub_quadTaylorMean_le mBar C w mBar_i C_i g H2
      (memLp_two_cos_add_quad_of_isGaussian _) (fun _ ↦ memLp_two_cos_add_quad_of_isGaussian _),
    abs_rvExpectedShortfall_multivariateGaussian_sub_quadTaylorCVaR_le (by norm_num)
      mBar C w mBar_i C_i g H2
      (memLp_two_cos_add_quad_of_isGaussian _) (fun _ ↦ memLp_two_cos_add_quad_of_isGaussian _)⟩
  · intro hm; have h0 : mBar 0 = 0 := by simp [hm]
    norm_num [mBar] at h0
  · intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num [mBar_i] at h0
  · refine ⟨WithLp.toLp 2 ![Real.pi, -1], fun heq ↦ ?_⟩; dsimp only at heq
    have hval : Q (WithLp.toLp 2 ![Real.pi, -1]) = Real.pi + Real.pi ^ 2 := by simp [Q]; ring
    have hquad : quadTaylorApprox Q (mBar_i 0) (g 0) (H2 0) (WithLp.toLp 2 ![Real.pi, -1]) =
        2 + Real.pi + (1 / 2 : ℝ) * Real.pi ^ 2 := by
      rw [quadTaylorApprox_apply]
      dsimp only [g, H2]
      rw [inner_gradient_left, TauCeti.inner_hessianOperator_left, hQ_fd, hQ_fd2]
      simp [Q, mBar_i, p₀, p₁]; ring
    rw [hval, hquad] at heq; nlinarith [Real.pi_gt_three]

end NonVacuityTwoDim

end Papers.arxiv_2408_06615
