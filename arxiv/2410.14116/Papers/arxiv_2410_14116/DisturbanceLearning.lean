module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v1), https://arxiv.org/abs/2410.14116v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.DisturbanceKernels
public import Papers.arxiv_2410_14116.ModelRobustness
public import Papers.arxiv_2410_14116.OptimalityEquations
public import Papers.arxiv_2410_14116.VanishingDiscount
public import Papers.arxiv_2410_14116.WassersteinCorollaries
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinRateExt
import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.Polish

/-!
# Disturbance-Driven Robustness, Empirical $W_1$ Sample Complexity, and Parametric Rates

Formalization of robustness bounds for disturbance-driven MDPs $X_{t+1} = f(X_t, U_t, W_t)$
with respect to both test-function discrepancies and the $1$-Wasserstein distance between
disturbance laws, nonparametric empirical sample-complexity rates via the Fournier–Guillin
theorem, and parametric $O(n^{-1/2})$ average-cost robustness rates for Wasserstein-Lipschitz
and smooth density families from Sections 4.1, 4.2.1, and 4.2.2 of `arXiv:2410.14116v1`.

## Main declarations

- `Papers.arxiv_2410_14116.thrm_driving_noise_funDist_discounted`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_funDist_average`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_funDist_average_exists`:
  Theorem 4.1, discounted and average-cost robustness
  bounds in terms of disturbance expectation discrepancies $\Delta_1, \Delta_2, \Delta_3$.
- `Papers.arxiv_2410_14116.thrm_driving_noise_wasserstein_discounted`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_wasserstein_discounted_ennreal`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_wasserstein_average`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_wasserstein_average_ennreal`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_wasserstein_average_exists`,
  `Papers.arxiv_2410_14116.thrm_driving_noise_wasserstein_average_exists_ennreal`:
  Theorem 4.2, discounted and average-cost robustness bounds
  in terms of $W_1(\mu, \nu)$ (real-valued and unconditional `ℝ≥0∞` forms).
- `Papers.arxiv_2410_14116.wassersteinEDist_one_empirical_ne_top`,
  `Papers.arxiv_2410_14116.integrable_wassersteinEDist_one_empirical_iid`,
  `Papers.arxiv_2410_14116.thrm_empirical_driving_noise_rates_discounted`,
  `Papers.arxiv_2410_14116.thrm_empirical_driving_noise_rates_average`:
  Theorem 4.3, nonparametric sample-complexity
  rates under empirical disturbance estimation via Fournier–Guillin.
- `Papers.arxiv_2410_14116.parametric_disturbance_average_rate`,
  `Papers.arxiv_2410_14116.parametric_density_disturbance_average_rate`,
  `Papers.arxiv_2410_14116.parametric_density_disturbance_average_rate_of_hasGradientAt`:
  Parametric Disturbance Models Remark (Section 4.2.2, lines 1974–2034), $O(n^{-1/2})$
  average-cost rates for Wasserstein-Lipschitz parametric families and smooth Lebesgue densities.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v1`),
under standard Lean axioms:
- Section 4.1 (`\label{cor:drivingnoisemainresult1}`, lines 1754–1779):
  `thrm_driving_noise_funDist_discounted`, `thrm_driving_noise_funDist_average`,
  `thrm_driving_noise_funDist_average_exists`.
- Section 4.1 (`\label{drivingnoisemainresult}`, lines 1803–1821):
  `thrm_driving_noise_wasserstein_discounted`, `thrm_driving_noise_wasserstein_discounted_ennreal`,
  `thrm_driving_noise_wasserstein_average`, `thrm_driving_noise_wasserstein_average_ennreal`,
  `thrm_driving_noise_wasserstein_average_exists`,
  `thrm_driving_noise_wasserstein_average_exists_ennreal`.
- Section 4.2.1 (`\label{thrm:empirical_driving_noise_rates}`, lines 1838–1875):
  `thrm_empirical_driving_noise_rates_discounted`, `thrm_empirical_driving_noise_rates_average`.
- Section 4.2.2 (Parametric disturbance models remark, lines 1974–2034):
  `parametric_disturbance_average_rate`, `parametric_density_disturbance_average_rate`,
  `parametric_density_disturbance_average_rate_of_hasGradientAt`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

section Helpers

private lemma avgWassReg_compact {X U W : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [MeasurableSpace U] [MeasurableSpace W]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) (μ : Measure W) [IsProbabilityMeasure μ] :
    AverageWassersteinRegular c (disturbanceKernel f hf_meas μ) Lc Lfx :=
  averageWassersteinRegular_disturbanceKernel hc_nonneg
    (by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc_cont.continuousOn
      exact ⟨M, fun a ↦ by simpa only [Real.norm_eq_abs] using hM a (Set.mem_univ a)⟩)
    hc_cont hc_lip_x hcontr hf_meas hf_cont hf_lip_x μ

private lemma hasFiniteMoment_one_of_ofReal {W : Type*} [MeasurableSpace W]
    [PseudoEMetricSpace W] {q : ℝ} (hq : 1 ≤ q) {μ : Measure W} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) : TauCeti.HasFiniteMoment 1 μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ ⊢
  obtain ⟨w₀, hw₀⟩ := hμ
  exact ⟨w₀, hw₀.mono_exponent
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)⟩

private lemma empiricalMeasure_toMeasure_eq_empiricalMeasureOfFintype {W : Type*}
    [MeasurableSpace W] (w : ℕ → W) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure w n : Measure W) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ w i.val) :
        Measure W) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun t ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (w t)))]

private lemma ofReal_le_ofReal_mul_ennreal {a K : ℝ} (hK : 0 ≤ K) {w : ℝ≥0∞}
    (h_top : w = ∞ → K = 0 → a ≤ 0) (h_fin : w ≠ ∞ → a ≤ K * w.toReal) :
    ENNReal.ofReal a ≤ ENNReal.ofReal K * w := by
  by_cases hw : w = ∞
  · rcases hK.eq_or_lt with hK0 | hKpos
    · rw [ENNReal.ofReal_eq_zero.mpr (h_top hw hK0.symm)]; exact bot_le
    · rw [hw, ENNReal.mul_top (ENNReal.ofReal_pos.2 hKpos).ne']; exact le_top
  · calc ENNReal.ofReal a ≤ ENNReal.ofReal (K * w.toReal) := ENNReal.ofReal_le_ofReal (h_fin hw)
      _ = ENNReal.ofReal K * w := by rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hw]

end Helpers

/-! ### 1. Disturbance-Driven Test-Function Robustness (Theorem 4.1) -/

section Theorem41

/-- **Theorem 4.1 (`\label{cor:drivingnoisemainresult1}`, discounted cost)**: for a
disturbance-driven MDP $X_{t+1} = f(X_t, U_t, W_t)$ with nonnegative bounded continuous cost $c$
and dynamics $f$ continuous in $(x, u)$, any optimal measurable stationary policy
$\gamma^*_{\nu,\beta}$ for the misspecified law $\nu$ incurs discounted performance loss under
$\mu$ bounded by `(2 * β / (1 - β) ^ 2) * Δ₁`, where `Δ₁` is the supremum over `(x, u)` of the
discrepancy between the $\mu$- and $\nu$-expectations of `J_β^*(c, T_μ) (f (x, u, ·))`. -/
theorem thrm_driving_noise_funDist_discounted {X U W : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace U]
    [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] [FirstCountableTopology (X × U)] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {γ_ν : X → U} (hγ_ν : Measurable γ_ν)
    (hopt : ∀ x, discountedValue c (disturbanceKernel f hf_meas ν) β (stationaryPolicy γ_ν hγ_ν) x =
      optDiscountedValue c (disturbanceKernel f hf_meas ν) β x) :
    supNorm (fun x ↦ discountedValue c (disturbanceKernel f hf_meas μ) β
          (stationaryPolicy γ_ν hγ_ν) x -
        optDiscountedValue c (disturbanceKernel f hf_meas μ) β x) ≤
      (2 * β / (1 - β) ^ 2) * sSup (Set.range fun p : X × U ↦
        |∫ w, optDiscountedValue c (disturbanceKernel f hf_meas μ) β (f (p.1, p.2, w)) ∂μ -
          ∫ w, optDiscountedValue c (disturbanceKernel f hf_meas μ) β (f (p.1, p.2, w)) ∂ν|) := by
  have hreg_μ := basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf_meas hf_cont μ
  have hreg_ν := basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf_meas hf_cont ν
  have hrob := (thrm_discounted_robust hreg_μ hreg_ν hβ0 hβ1 hγ_ν hopt).1
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  obtain ⟨hJ_cont, -, -⟩ := dcoe_basicRegularity hreg_μ hβ0 hβ1
  rwa [hsub0, mul_zero, zero_add,
    kernelFunDist_disturbanceKernel f hf_meas μ ν hJ_cont.measurable] at hrob

/-- **Theorem 4.1 (`\label{cor:drivingnoisemainresult1}`, average cost, explicit common-subsequence
form)**: along any common vanishing-discount sequence `β k → 1` yielding canonical triplets
`(g_μ, h_μ, γ_μ)` for `(c, T_μ)` and `(g_ν, h_ν, γ_ν)` for `(c, T_ν)`, evaluating `γ_ν` on
`(c, T_μ)` incurs average-cost performance loss at most `Δ₂ + Δ₃`. -/
theorem thrm_driving_noise_funDist_average {X U W : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace U]
    [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (X × U)] [FirstCountableTopology (X × U)] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {β : ℕ → ℝ} (hβ_mem : ∀ k, 0 < β k ∧ β k < 1) (hβ_lim : Tendsto β atTop (𝓝 1))
    {z : X} {g_μ : ℝ} {h_μ : X → ℝ} {γ_μ : X → U} {g_ν : ℝ} {h_ν : X → ℝ} {γ_ν : X → U}
    (htrip_μ : IsCanonicalTriplet c (disturbanceKernel f hf_meas μ) g_μ h_μ γ_μ)
    (htrip_ν : IsCanonicalTriplet c (disturbanceKernel f hf_meas ν) g_ν h_ν γ_ν)
    (hg_μ_lim : Tendsto (fun k ↦ (1 - β k) *
      optDiscountedValue c (disturbanceKernel f hf_meas μ) (β k) z) atTop (𝓝 g_μ))
    (hg_ν_lim : Tendsto (fun k ↦ (1 - β k) *
      optDiscountedValue c (disturbanceKernel f hf_meas ν) (β k) z) atTop (𝓝 g_ν))
    (hh_μ_unif : TendstoUniformly
      (fun k ↦ shiftedDiscountedValue c (disturbanceKernel f hf_meas μ) (β k) z) h_μ atTop) :
    supNorm (fun x ↦ averageValue c (disturbanceKernel f hf_meas μ)
          (stationaryPolicy γ_ν htrip_ν.γ_meas) x -
        optAverageValue c (disturbanceKernel f hf_meas μ) x) ≤
      (sSup (Set.range fun p : X × U ↦
        |∫ w, h_μ (f (p.1, p.2, w)) ∂μ - ∫ w, h_μ (f (p.1, p.2, w)) ∂ν|)) +
      (sSup (Set.range fun p : X × U ↦
        |∫ w, h_ν (f (p.1, p.2, w)) ∂μ - ∫ w, h_ν (f (p.1, p.2, w)) ∂ν|)) := by
  have hreg_μ := basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf_meas hf_cont μ
  have hreg_ν := basicRegularity_disturbanceKernel hc_nonneg hc_bdd hc_cont hf_meas hf_cont ν
  have hrob := vanishing_robust_funDist hreg_μ hreg_ν hβ_mem hβ_lim htrip_μ htrip_ν
    hg_μ_lim hg_ν_lim hh_μ_unif
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  rwa [hsub0, mul_zero, zero_add,
    kernelFunDist_disturbanceKernel f hf_meas μ ν htrip_μ.h_meas,
    kernelFunDist_disturbanceKernel f hf_meas μ ν htrip_ν.h_meas] at hrob

/-- **Theorem 4.1 (`\label{cor:drivingnoisemainresult1}`, average cost, existential form)**: on a
compact metric state space $X$ and compact Polish action space $U$, when $c$ is nonnegative,
continuous, and $L_c$-Lipschitz in $x$, and $f$ is measurable, continuous in $(x, u)$, and
$L_{f,x}$-Lipschitz in $x$ with $L_{f,x} < 1$, there exist canonical vanishing-discount triplets
`(g_μ, h_μ, γ_μ)` for `(c, T_μ)` and `(g_ν, h_ν, γ_ν)` for `(c, T_ν)` with continuous
`(Lc / (1 - Lfx))`-Lipschitz relative value functions satisfying the `Δ₂ + Δ₃` robustness bound.
(Joint `(x, u)`-Lipschitz continuity of $f$ is not required because `thrm_vanishing_robust` only
needs `BasicRegularity` and `EquicontinuousAssump`.) -/
theorem thrm_driving_noise_funDist_average_exists {X U W : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) :
    ∃ (g_μ : ℝ) (h_μ : X → ℝ) (γ_μ : X → U) (g_ν : ℝ) (h_ν : X → ℝ) (γ_ν : X → U)
      (_ : IsCanonicalTriplet c (disturbanceKernel f hf_meas μ) g_μ h_μ γ_μ)
      (htrip_ν : IsCanonicalTriplet c (disturbanceKernel f hf_meas ν) g_ν h_ν γ_ν),
      Continuous h_μ ∧
      LipschitzWith
        (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0) h_μ ∧
      Continuous h_ν ∧
      LipschitzWith
        (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0) h_ν ∧
      supNorm (fun x ↦ averageValue c (disturbanceKernel f hf_meas μ)
            (stationaryPolicy γ_ν htrip_ν.γ_meas) x -
          optAverageValue c (disturbanceKernel f hf_meas μ) x) ≤
        (sSup (Set.range fun p : X × U ↦
          |∫ w, h_μ (f (p.1, p.2, w)) ∂μ - ∫ w, h_μ (f (p.1, p.2, w)) ∂ν|)) +
        (sSup (Set.range fun p : X × U ↦
          |∫ w, h_ν (f (p.1, p.2, w)) ∂μ - ∫ w, h_ν (f (p.1, p.2, w)) ∂ν|)) := by
  have hAW_μ := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr μ
  have hAW_ν := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr ν
  obtain ⟨g_μ, h_μ, γ_μ, g_ν, h_ν, γ_ν, htrip_μ, htrip_ν, hcont_μ, hlip_μ, hcont_ν, hlip_ν,
    -, hfun⟩ := thrm_vanishing_robust hAW_μ.toBasicRegularity hAW_ν.toBasicRegularity
      hAW_μ.toEquicontinuousAssump hAW_ν.toEquicontinuousAssump
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  rw [hsub0, mul_zero, zero_add,
    kernelFunDist_disturbanceKernel f hf_meas μ ν htrip_μ.h_meas,
    kernelFunDist_disturbanceKernel f hf_meas μ ν htrip_ν.h_meas] at hfun
  exact ⟨g_μ, h_μ, γ_μ, g_ν, h_ν, γ_ν, htrip_μ, htrip_ν, hcont_μ, hlip_μ, hcont_ν, hlip_ν, hfun⟩

end Theorem41

/-! ### 2. Disturbance-Driven Wasserstein-1 Robustness (Theorem 4.2) -/

section Theorem42

/-- **Theorem 4.2 (`\label{drivingnoisemainresult}`, Part (i), real-valued form)**: under
statewise `Lc`-Lipschitz cost, `Lfx`-Lipschitz dynamics in `x` with `β * Lfx < 1`, and
`Lfw`-Lipschitz dynamics in `w`, if `W_1(μ, ν) < ∞` then any discounted-optimal stationary policy
`γ_ν` for `(c, T_ν)` satisfies
`‖J_β(c, T_μ, γ_ν) - J_β^*(c, T_μ)‖_∞ ≤ (2 * β * Lc * Lfw / ((1 - β) * (1 - β * Lfx))) * W_1(μ, ν)`.
-/
theorem thrm_driving_noise_wasserstein_discounted {X U W : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lfx : ℝ) < 1)
    (hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) {γ_ν : X → U} (hγ_ν : Measurable γ_ν)
    (hopt : ∀ x, discountedValue c (disturbanceKernel f hf_meas ν) β (stationaryPolicy γ_ν hγ_ν) x =
      optDiscountedValue c (disturbanceKernel f hf_meas ν) β x) :
    supNorm (fun x ↦ discountedValue c (disturbanceKernel f hf_meas μ) β
          (stationaryPolicy γ_ν hγ_ν) x -
        optDiscountedValue c (disturbanceKernel f hf_meas μ) β x) ≤
      (2 * β * (Lc : ℝ) * (Lfw : ℝ) / ((1 - β) * (1 - β * (Lfx : ℝ)))) *
        (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hW_μ := wassersteinRegular_disturbanceKernel hc_nonneg hc_bdd hc_cont hc_lip_x hβ0 hβ1
    hcontr hf_meas hf_cont hf_lip_x μ
  have hW_ν := wassersteinRegular_disturbanceKernel hc_nonneg hc_bdd hc_cont hc_lip_x hβ0 hβ1
    hcontr hf_meas hf_cont hf_lip_x ν
  have hK_le := kernelWassersteinEDist_disturbanceKernel_le hf_meas hf_lip_w μ ν
  have hmul_ne_top : (Lfw : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hW_ne_top
  have hK_real : (kernelWassersteinEDist (disturbanceKernel f hf_meas μ)
      (disturbanceKernel f hf_meas ν)).toReal ≤
      (Lfw : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h1 := ENNReal.toReal_mono hmul_ne_top hK_le
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h1
  have hrob := cor_discounted_both_wasserstein_regular hW_μ hW_ν
    (ne_top_of_le_ne_top hmul_ne_top hK_le) hγ_ν hopt
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  rw [hsub0, mul_zero, zero_add] at hrob
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have h1βL : 0 < 1 - β * (Lfx : ℝ) := sub_pos.2 hcontr
  refine (hrob.trans (mul_le_mul_of_nonneg_left hK_real (by positivity))).trans_eq ?_
  field_simp [h1β.ne', h1βL.ne']; ring

/-- **Theorem 4.2 (`\label{drivingnoisemainresult}`, Part (i), unconditional `ℝ≥0∞` form)**:
holds without requiring `TauCeti.wassersteinEDist 1 μ ν ≠ ∞`, including degenerate cases
`Lc = 0` or `Lfw = 0`. -/
theorem thrm_driving_noise_wasserstein_discounted_ennreal {X U W : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lfx : ℝ) < 1)
    {γ_ν : X → U} (hγ_ν : Measurable γ_ν)
    (hopt : ∀ x, discountedValue c (disturbanceKernel f hf_meas ν) β (stationaryPolicy γ_ν hγ_ν) x =
      optDiscountedValue c (disturbanceKernel f hf_meas ν) β x) :
    ENNReal.ofReal (supNorm (fun x ↦ discountedValue c (disturbanceKernel f hf_meas μ) β
          (stationaryPolicy γ_ν hγ_ν) x -
        optDiscountedValue c (disturbanceKernel f hf_meas μ) β x)) ≤
      ENNReal.ofReal (2 * β * (Lc : ℝ) * (Lfw : ℝ) / ((1 - β) * (1 - β * (Lfx : ℝ)))) *
        TauCeti.wassersteinEDist 1 μ ν := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have h1βL : 0 < 1 - β * (Lfx : ℝ) := sub_pos.2 hcontr
  refine ofReal_le_ofReal_mul_ennreal (by positivity) (fun _ hK0 ↦ ?_) (fun hW ↦
    thrm_driving_noise_wasserstein_discounted hc_nonneg hc_bdd hc_cont hc_lip_x hf_meas hf_cont
      hf_lip_x hf_lip_w hβ0 hβ1 hcontr hW hγ_ν hopt)
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  have hW_μ := wassersteinRegular_disturbanceKernel hc_nonneg hc_bdd hc_cont hc_lip_x hβ0 hβ1
    hcontr hf_meas hf_cont hf_lip_x μ
  have hW_ν := wassersteinRegular_disturbanceKernel hc_nonneg hc_bdd hc_cont hc_lip_x hβ0 hβ1
    hcontr hf_meas hf_cont hf_lip_x ν
  have hzero : Lc = 0 ∨ Lfw = 0 := by
    have hnum : 2 * β * (Lc : ℝ) * (Lfw : ℝ) = 0 :=
      (div_eq_zero_iff.mp hK0).resolve_right (mul_pos h1β h1βL).ne'
    rcases mul_eq_zero.mp hnum with h1 | h2
    · exact Or.inl (NNReal.coe_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by positivity)))
    · exact Or.inr (NNReal.coe_eq_zero.mp h2)
  rcases hzero with rfl | rfl
  · obtain ⟨hJ_cont, ⟨M, hM⟩, -⟩ := dcoe_basicRegularity hW_μ.toBasicRegularity hβ0.le hβ1
    have hJ_int : ∀ (τ : Measure X) [IsProbabilityMeasure τ],
        Integrable (optDiscountedValue c (disturbanceKernel f hf_meas μ) β) τ := fun _ _ ↦
      Integrable.of_bound hJ_cont.measurable.aestronglyMeasurable M
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
    have hJ_lip0 : LipschitzWith 0 (optDiscountedValue c (disturbanceKernel f hf_meas μ) β) :=
      (lipschitzWith_optDiscountedValue hW_μ).weaken
        (show (0 : ℝ) / (1 - β * (Lfx : ℝ)) ≤ 0 by rw [zero_div])
    have hK_le := kernelFunDist_ofReal_le_mul_wassersteinEDist hJ_lip0
      (T := disturbanceKernel f hf_meas μ) (S := disturbanceKernel f hf_meas ν)
      (fun _ ↦ hJ_int _) (fun _ ↦ hJ_int _)
    simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hK_le
    have hrob := (thrm_discounted_robust hW_μ.toBasicRegularity hW_ν.toBasicRegularity
      hβ0.le hβ1 hγ_ν hopt).1
    rw [hsub0, le_antisymm hK_le (kernelFunDist_nonneg _ _ _), mul_zero, mul_zero, add_zero] at hrob
    exact hrob
  · have hK_zero : kernelWassersteinEDist (disturbanceKernel f hf_meas μ)
        (disturbanceKernel f hf_meas ν) = 0 := by
      simpa only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] using
        kernelWassersteinEDist_disturbanceKernel_le hf_meas hf_lip_w μ ν
    have hrob := cor_discounted_both_wasserstein_regular hW_μ hW_ν
      (by rw [hK_zero]; exact ENNReal.zero_ne_top) hγ_ν hopt
    rwa [hsub0, hK_zero, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at hrob

/-- **Theorem 4.2 (`\label{drivingnoisemainresult}`, Part (ii), real-valued form)**: on a compact
metric state space $X$ and compact Polish action space $U$, under `Lc`-Lipschitz cost,
`Lfx`-Lipschitz dynamics in `x` with `Lfx < 1`, and `Lfw`-Lipschitz dynamics in `w`, if
`W_1(μ, ν) < ∞` then any canonical triplet `(g_ν, h_ν, γ_ν)` of `(c, T_ν)` with
`(Lc / (1 - Lfx))`-Lipschitz relative value function `h_ν` satisfies
`‖J_∞(c, T_μ, γ_ν) - J_∞^*(c, T_μ)‖_∞ ≤ (2 * Lc * Lfw / (1 - Lfx)) * W_1(μ, ν)`. -/
theorem thrm_driving_noise_wasserstein_average {X U W : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) (hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞)
    {g_ν : ℝ} {h_ν : X → ℝ} {γ_ν : X → U}
    (htrip_ν : IsCanonicalTriplet c (disturbanceKernel f hf_meas ν) g_ν h_ν γ_ν)
    (hLip_ν : LipschitzWith
      (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0) h_ν) :
    supNorm (fun x ↦ averageValue c (disturbanceKernel f hf_meas μ)
          (stationaryPolicy γ_ν htrip_ν.γ_meas) x -
        optAverageValue c (disturbanceKernel f hf_meas μ) x) ≤
      (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) *
        (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hAW_μ := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr μ
  have hAW_ν := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr ν
  have hK_le := kernelWassersteinEDist_disturbanceKernel_le hf_meas hf_lip_w μ ν
  have hK_real : (kernelWassersteinEDist (disturbanceKernel f hf_meas μ)
      (disturbanceKernel f hf_meas ν)).toReal ≤
      (Lfw : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hW_ne_top) hK_le
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h1
  have hrob := (cor_average_cost_vanishing hAW_μ hAW_ν htrip_ν hLip_ν).2
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  rw [hsub0, mul_zero, zero_add] at hrob
  have h1L : 0 < 1 - (Lfx : ℝ) := sub_pos.2 hcontr
  refine (hrob.trans (mul_le_mul_of_nonneg_left hK_real (by positivity))).trans_eq ?_
  field_simp [h1L.ne']; ring

/-- **Theorem 4.2 (`\label{drivingnoisemainresult}`, Part (ii), unconditional `ℝ≥0∞` form)**:
holds without requiring `TauCeti.wassersteinEDist 1 μ ν ≠ ∞`, including degenerate cases
`Lc = 0` or `Lfw = 0`. -/
theorem thrm_driving_noise_wasserstein_average_ennreal {X U W : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) {g_ν : ℝ} {h_ν : X → ℝ} {γ_ν : X → U}
    (htrip_ν : IsCanonicalTriplet c (disturbanceKernel f hf_meas ν) g_ν h_ν γ_ν)
    (hLip_ν : LipschitzWith
      (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0) h_ν) :
    ENNReal.ofReal (supNorm (fun x ↦ averageValue c (disturbanceKernel f hf_meas μ)
          (stationaryPolicy γ_ν htrip_ν.γ_meas) x -
        optAverageValue c (disturbanceKernel f hf_meas μ) x)) ≤
      ENNReal.ofReal (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) *
        TauCeti.wassersteinEDist 1 μ ν := by
  have h1L : 0 < 1 - (Lfx : ℝ) := sub_pos.2 hcontr
  refine ofReal_le_ofReal_mul_ennreal (by positivity) (fun _ hK0 ↦ ?_) (fun hW ↦
    thrm_driving_noise_wasserstein_average hc_nonneg hc_cont hc_lip_x hf_meas hf_cont
      hf_lip_x hf_lip_w hcontr hW htrip_ν hLip_ν)
  have hAW_μ := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr μ
  have hAW_ν := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr ν
  have hrob := (cor_average_cost_vanishing hAW_μ hAW_ν htrip_ν hLip_ν).2
  have hsub0 : supNorm (fun p : X × U ↦ c p - c p) = 0 := by simp only [sub_self, supNorm_zero]
  rw [hsub0, mul_zero, zero_add] at hrob
  have hzero : Lc = 0 ∨ Lfw = 0 := by
    have hnum : 2 * (Lc : ℝ) * (Lfw : ℝ) = 0 := (div_eq_zero_iff.mp hK0).resolve_right h1L.ne'
    rcases mul_eq_zero.mp hnum with h1 | h2
    · exact Or.inl (NNReal.coe_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left two_ne_zero))
    · exact Or.inr (NNReal.coe_eq_zero.mp h2)
  rcases hzero with rfl | rfl
  · simpa only [NNReal.coe_zero, zero_div, add_zero, zero_mul] using hrob
  · have hK_zero : kernelWassersteinEDist (disturbanceKernel f hf_meas μ)
        (disturbanceKernel f hf_meas ν) = 0 := by
      simpa only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] using
        kernelWassersteinEDist_disturbanceKernel_le hf_meas hf_lip_w μ ν
    rwa [hK_zero, ENNReal.toReal_zero, mul_zero] at hrob

/-- **Theorem 4.2 (`\label{drivingnoisemainresult}`, Part (ii), existential real-valued form)**:
guarantees the existence of a canonical triplet `(g_ν, h_ν, γ_ν)` of `(c, T_ν)` with continuous
`(Lc / (1 - Lfx))`-Lipschitz `h_ν` achieving the Theorem 4.2(ii) Wasserstein-1 bound when
`W_1(μ, ν) < ∞`. -/
theorem thrm_driving_noise_wasserstein_average_exists {X U W : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) (hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    ∃ (g_ν : ℝ) (h_ν : X → ℝ) (γ_ν : X → U)
      (htrip_ν : IsCanonicalTriplet c (disturbanceKernel f hf_meas ν) g_ν h_ν γ_ν),
      Continuous h_ν ∧
      LipschitzWith
        (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0) h_ν ∧
      supNorm (fun x ↦ averageValue c (disturbanceKernel f hf_meas μ)
            (stationaryPolicy γ_ν htrip_ν.γ_meas) x -
          optAverageValue c (disturbanceKernel f hf_meas μ) x) ≤
        (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) *
          (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨z⟩ := ‹Nonempty X›
  have hAW_ν := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr ν
  obtain ⟨-, g_ν, h_ν, γ_ν, -, -, -, htrip_ν, hcont_ν, hlip_ν, -⟩ :=
    thrm_vanish_main hAW_ν.toBasicRegularity hAW_ν.toEquicontinuousAssump z
  exact ⟨g_ν, h_ν, γ_ν, htrip_ν, hcont_ν, hlip_ν,
    thrm_driving_noise_wasserstein_average hc_nonneg hc_cont hc_lip_x hf_meas hf_cont
      hf_lip_x hf_lip_w hcontr hW_ne_top htrip_ν hlip_ν⟩

/-- **Theorem 4.2 (`\label{drivingnoisemainresult}`, Part (ii), existential `ℝ≥0∞` form)**:
guarantees the existence of a canonical triplet `(g_ν, h_ν, γ_ν)` of `(c, T_ν)` with continuous
`(Lc / (1 - Lfx))`-Lipschitz `h_ν` achieving the unconditional `ℝ≥0∞` Theorem 4.2(ii) bound. -/
theorem thrm_driving_noise_wasserstein_average_exists_ennreal {X U W : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) :
    ∃ (g_ν : ℝ) (h_ν : X → ℝ) (γ_ν : X → U)
      (htrip_ν : IsCanonicalTriplet c (disturbanceKernel f hf_meas ν) g_ν h_ν γ_ν),
      Continuous h_ν ∧
      LipschitzWith
        (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0) h_ν ∧
      ENNReal.ofReal (supNorm (fun x ↦ averageValue c (disturbanceKernel f hf_meas μ)
            (stationaryPolicy γ_ν htrip_ν.γ_meas) x -
          optAverageValue c (disturbanceKernel f hf_meas μ) x)) ≤
        ENNReal.ofReal (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) *
          TauCeti.wassersteinEDist 1 μ ν := by
  obtain ⟨z⟩ := ‹Nonempty X›
  have hAW_ν := avgWassReg_compact hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hcontr ν
  obtain ⟨-, g_ν, h_ν, γ_ν, -, -, -, htrip_ν, hcont_ν, hlip_ν, -⟩ :=
    thrm_vanish_main hAW_ν.toBasicRegularity hAW_ν.toEquicontinuousAssump z
  exact ⟨g_ν, h_ν, γ_ν, htrip_ν, hcont_ν, hlip_ν,
    thrm_driving_noise_wasserstein_average_ennreal hc_nonneg hc_cont hc_lip_x hf_meas hf_cont
      hf_lip_x hf_lip_w hcontr htrip_ν hlip_ν⟩

end Theorem42

/-! ### 3. Empirical Disturbance Sample Complexity Rates (Theorem 4.3) -/

section Theorem43

/-- Any probability measure `μ` with finite `q`-th moment (`1 ≤ q`) has finite `1`-Wasserstein
distance to every empirical measure `TauCeti.Probability.empiricalMeasure w n`. -/
theorem wassersteinEDist_one_empirical_ne_top {W : Type*}
    [PseudoMetricSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    [SecondCountableTopology W] [MeasurableSingletonClass W] [Nonempty W]
    {μ : Measure W} [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) (w : ℕ → W) (n : ℕ) :
    TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasure w n : Measure W) ≠ ∞ := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hμ1 : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_ofReal hq hμ_mom
  obtain ⟨s, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasure w n
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ1).1 (TauCeti.hasFiniteMoment_of_ae_mem_finset w₀ hs)

/-- Integrability of `ω ↦ (W_1(μ, μ_n(ω))).toReal` for identically distributed random variables
`Wseq` in `EuclideanSpace ℝ (Fin d)` whose common law `μ` has finite `q`-th moment (`1 ≤ q`). -/
theorem integrable_wassersteinEDist_one_empirical_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ)
    {Wseq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW_meas : ∀ t, Measurable (Wseq t))
    (hW_law : ∀ t, P.map (Wseq t) = μ) (n : ℕ) :
    Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal) P := by
  have hμ1 : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_ofReal hq hμ_mom
  have hdir0 :
      TauCeti.wassersteinEDist 1 μ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hmem : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ edist y 0) 1 μ := by
      simpa only [edist_comm] using
        hμ1.memLp (x := 0) (measurable_const.edist measurable_id).aestronglyMeasurable
    exact hmem.eLpNorm_ne_top
  let φ : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun ω i ↦ Wseq i.val ω
  have hmeas_fun : Measurable (fun ω ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal) := by
    have heq : (fun ω ↦ (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal) =
        (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal) ∘ φ :=
      funext fun ω ↦ by
        simp only [Function.comp_apply, φ, empiricalMeasure_toMeasure_eq_empiricalMeasureOfFintype]
    rw [heq]
    exact (MeasureTheory.measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ).comp
      (.of_eval fun i ↦ hW_meas i.val)
  let C0 : ℝ := (TauCeti.wassersteinEDist 1 μ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))).toReal
  have hpt : ∀ ω : Ω, (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
      C0 + (∑ i : Fin (n + 1), ‖Wseq i.val ω‖) / (n + 1 : ℕ) := fun ω ↦ by
    rw [empiricalMeasure_toMeasure_eq_empiricalMeasureOfFintype]
    have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin d))
      measurable_edist le_rfl μ (Measure.dirac 0)
      (TauCeti.Probability.empiricalMeasureOfFintype (φ ω) : Measure (EuclideanSpace ℝ (Fin d)))
    have hemp0 : (TauCeti.Probability.empiricalMeasureOfFintype
        (fun _ : Fin (n + 1) ↦ (0 : EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac 0 := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ← Finset.sum_smul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
          (ENNReal.natCast_ne_top (n + 1)), one_smul]
    have hb2 : TauCeti.wassersteinEDist 1 (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
        (TauCeti.Probability.empiricalMeasureOfFintype (φ ω) :
          Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal ((∑ i : Fin (n + 1), ‖Wseq i.val ω‖) / (n + 1 : ℕ)) := by
      rw [← hemp0]
      simpa only [φ, zero_sub, norm_neg] using
        MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype_fin_le (n + 1)
          (fun _ : Fin (n + 1) ↦ (0 : EuclideanSpace ℝ (Fin d))) (φ ω)
    have hc0 : 0 ≤ (∑ i : Fin (n + 1), ‖Wseq i.val ω‖) / (n + 1 : ℕ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hc0) (htri.trans ?_)
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc0]
    exact add_le_add (by rw [ENNReal.ofReal_toReal hdir0]) hb2
  have hnorm_int_μ : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) μ := by
    simpa only [Real.rpow_one] using
      MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment hμ1 zero_le_one (by simp)
  have hnorm_int_P : ∀ t : ℕ, Integrable (fun ω ↦ ‖Wseq t ω‖) P := fun t ↦
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      (hW_meas t).aemeasurable).mp (by rwa [hW_law t])
  have hrhs_int : Integrable (fun ω ↦
      C0 + (∑ i : Fin (n + 1), ‖Wseq i.val ω‖) / (n + 1 : ℕ)) P :=
    (integrable_const C0).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hnorm_int_P i.val).div_const _)
  exact hrhs_int.mono' hmeas_fun.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt ω)

private lemma integrable_and_integral_le_fournierGuillin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ)
    {Wseq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW_meas : ∀ t, Measurable (Wseq t))
    (hW_law : ∀ t, P.map (Wseq t) = μ) {K C_FG : ℝ} (hK : 0 ≤ K) (hCFG : 0 < C_FG) {n : ℕ}
    (hFG : ∫ ω, (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P ≤
      C_FG * MeasureTheory.fournierGuillinRate d q n)
    {loss : Ω → ℝ} (hloss_nn : ∀ ω, 0 ≤ loss ω) (hloss_meas : AEStronglyMeasurable loss P)
    (hpt : ∀ᵐ ω ∂P, loss ω ≤ K * (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal) :
    Integrable loss P ∧
      ∫ ω, loss ω ∂P ≤ max 1 K * C_FG * MeasureTheory.fournierGuillinRate d q n := by
  have hW_int := integrable_wassersteinEDist_one_empirical_iid hq hμ_mom hW_meas hW_law n
  have hloss_int : Integrable loss P :=
    (hW_int.const_mul K).mono' hloss_meas
      (hpt.mono fun ω hω ↦ (Real.norm_of_nonneg (hloss_nn ω)).trans_le hω)
  refine ⟨hloss_int, ?_⟩
  calc ∫ ω, loss ω ∂P
      ≤ ∫ ω, K * (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P :=
        integral_mono_ae hloss_int (hW_int.const_mul K) hpt
    _ = K * ∫ ω, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P := integral_const_mul _ _
    _ ≤ K * (C_FG * MeasureTheory.fournierGuillinRate d q n) :=
        mul_le_mul_of_nonneg_left hFG hK
    _ ≤ max 1 K * (C_FG * MeasureTheory.fournierGuillinRate d q n) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 K)
          (mul_nonneg hCFG.le (MeasureTheory.fournierGuillinRate_nonneg d q n))
    _ = max 1 K * C_FG * MeasureTheory.fournierGuillinRate d q n := by ring

/-- **Theorem 4.3 (`\label{thrm:empirical_driving_noise_rates}`, Part (i), discounted cost)**:
under the regularity hypotheses of Theorem 4.2(i) with Euclidean disturbance space
`W = EuclideanSpace ℝ (Fin d)` and i.i.d. observations `Wseq` drawn from `μ` having finite `q`-th
moment (`FournierGuillinExponentCond d q`), there exists `C > 0` (independent of `n` and the
empirical optimal policy family `γn`) such that for all `n ≥ 1`, the expected discounted
robustness loss is integrable and at most `C * MeasureTheory.fournierGuillinRate d q n`. -/
theorem thrm_empirical_driving_noise_rates_discounted {X U Ω : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {q : ℝ} (hq : MeasureTheory.FournierGuillinExponentCond d q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ)
    {Wseq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW_meas : ∀ t, Measurable (Wseq t))
    (hW_indep : iIndepFun Wseq P) (hW_law : ∀ t, P.map (Wseq t) = μ)
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_cont : Continuous c) {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × EuclideanSpace ℝ (Fin d) → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : EuclideanSpace ℝ (Fin d)),
      LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcontr : β * (Lfx : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (γn : Ω → X → U) (hγ_meas : ∀ ω, Measurable (γn ω)),
        (∀ᵐ ω ∂P, ∀ x : X,
          discountedValue c (disturbanceKernel f hf_meas
            (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
              Measure (EuclideanSpace ℝ (Fin d))))
            β (stationaryPolicy (γn ω) (hγ_meas ω)) x =
          optDiscountedValue c (disturbanceKernel f hf_meas
            (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
              Measure (EuclideanSpace ℝ (Fin d)))) β x) →
        AEStronglyMeasurable (fun ω ↦ supNorm (fun x : X ↦ discountedValue c
            (disturbanceKernel f hf_meas μ) β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
          optDiscountedValue c (disturbanceKernel f hf_meas μ) β x)) P →
        Integrable (fun ω ↦ supNorm (fun x : X ↦ discountedValue c
            (disturbanceKernel f hf_meas μ) β (stationaryPolicy (γn ω) (hγ_meas ω)) x -
          optDiscountedValue c (disturbanceKernel f hf_meas μ) β x)) P ∧
        ∫ ω, supNorm (fun x : X ↦ discountedValue c (disturbanceKernel f hf_meas μ) β
            (stationaryPolicy (γn ω) (hγ_meas ω)) x -
          optDiscountedValue c (disturbanceKernel f hf_meas μ) β x) ∂P ≤
          C * MeasureTheory.fournierGuillinRate d q n := by
  have hq1 : 1 < q := (MeasureTheory.fournierGuillinExponentCond_iff d q).1 hq |>.1
  obtain ⟨C_FG, hCFG_pos, hCFG⟩ :=
    MeasureTheory.exists_integral_wassersteinEDist_one_empiricalMeasure_iid_le_fournierGuillin
      hq hμ_mom hW_meas hW_indep hW_law
  set K : ℝ := 2 * β * (Lc : ℝ) * (Lfw : ℝ) / ((1 - β) * (1 - β * (Lfx : ℝ)))
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have h1βL : 0 < 1 - β * (Lfx : ℝ) := sub_pos.2 hcontr
  refine ⟨max 1 K * C_FG, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 K)) hCFG_pos,
    fun n hn γn hγ_meas hγ_opt hloss_meas ↦
      integrable_and_integral_le_fournierGuillin hq1.le hμ_mom hW_meas hW_law (by positivity)
        hCFG_pos (hCFG n hn) (fun _ ↦ supNorm_nonneg _) hloss_meas
        (hγ_opt.mono fun ω hopt ↦ thrm_driving_noise_wasserstein_discounted hc_nonneg hc_bdd
          hc_cont hc_lip_x hf_meas hf_cont hf_lip_x hf_lip_w hβ0 hβ1 hcontr
          (wassersteinEDist_one_empirical_ne_top hq1.le hμ_mom (fun t ↦ Wseq t ω) n)
          (hγ_meas ω) hopt)⟩

/-- **Theorem 4.3 (`\label{thrm:empirical_driving_noise_rates}`, Part (ii), average cost)**:
under the regularity hypotheses of Theorem 4.2(ii) (compact metric state space $X$, compact Polish
action space $U$, $L_{f,x} < 1$) with Euclidean disturbance space `W = EuclideanSpace ℝ (Fin d)`
and i.i.d. observations `Wseq` drawn from `μ` having finite `q`-th moment
(`FournierGuillinExponentCond d q`), there exists `C > 0` (independent of `n`, `β`, and `γn`) such
that for all `n ≥ 1`, the expected average-cost robustness loss of any empirical vanishing-discount
optimal policy family `γn` is integrable and at most `C * MeasureTheory.fournierGuillinRate d q n`.
-/
theorem thrm_empirical_driving_noise_rates_average {X U Ω : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {q : ℝ} (hq : MeasureTheory.FournierGuillinExponentCond d q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ)
    {Wseq : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW_meas : ∀ t, Measurable (Wseq t))
    (hW_indep : iIndepFun Wseq P) (hW_law : ∀ t, P.map (Wseq t) = μ)
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × EuclideanSpace ℝ (Fin d) → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : EuclideanSpace ℝ (Fin d)),
      LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (γn : Ω → X → U) (hγ_meas : ∀ ω, Measurable (γn ω)),
        (∀ᵐ ω ∂P, ∃ (g_n : ℝ) (h_n : X → ℝ),
          IsCanonicalTriplet c (disturbanceKernel f hf_meas
            (TauCeti.Probability.empiricalMeasure (fun t ↦ Wseq t ω) n :
              Measure (EuclideanSpace ℝ (Fin d)))) g_n h_n (γn ω) ∧
          LipschitzWith
            (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0)
            h_n) →
        AEStronglyMeasurable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
            (disturbanceKernel f hf_meas μ) (stationaryPolicy (γn ω) (hγ_meas ω)) x -
          optAverageValue c (disturbanceKernel f hf_meas μ) x)) P →
        Integrable (fun ω ↦ supNorm (fun x : X ↦ averageValue c (disturbanceKernel f hf_meas μ)
            (stationaryPolicy (γn ω) (hγ_meas ω)) x -
          optAverageValue c (disturbanceKernel f hf_meas μ) x)) P ∧
        ∫ ω, supNorm (fun x : X ↦ averageValue c (disturbanceKernel f hf_meas μ)
            (stationaryPolicy (γn ω) (hγ_meas ω)) x -
          optAverageValue c (disturbanceKernel f hf_meas μ) x) ∂P ≤
          C * MeasureTheory.fournierGuillinRate d q n := by
  have hq1 : 1 < q := (MeasureTheory.fournierGuillinExponentCond_iff d q).1 hq |>.1
  obtain ⟨C_FG, hCFG_pos, hCFG⟩ :=
    MeasureTheory.exists_integral_wassersteinEDist_one_empiricalMeasure_iid_le_fournierGuillin
      hq hμ_mom hW_meas hW_indep hW_law
  set K : ℝ := 2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))
  have h1L : 0 < 1 - (Lfx : ℝ) := sub_pos.2 hcontr
  refine ⟨max 1 K * C_FG, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 K)) hCFG_pos,
    fun n hn γn hγ_meas hγ_opt hloss_meas ↦
      integrable_and_integral_le_fournierGuillin hq1.le hμ_mom hW_meas hW_law (by positivity)
        hCFG_pos (hCFG n hn) (fun _ ↦ supNorm_nonneg _) hloss_meas
        (hγ_opt.mono fun ω ⟨_, _, htrip_n, hlip_n⟩ ↦
          thrm_driving_noise_wasserstein_average hc_nonneg hc_cont hc_lip_x hf_meas hf_cont
            hf_lip_x hf_lip_w hcontr
            (wassersteinEDist_one_empirical_ne_top hq1.le hμ_mom (fun t ↦ Wseq t ω) n)
            htrip_n hlip_n)⟩

end Theorem43

/-! ### 4. Parametric Disturbance Models Remark (Section 4.2.2) -/

section ParametricDisturbance

/-- **Parametric Disturbance Models Remark (Section 4.2.2, lines 1974–1996)**: under the
average-cost assumptions of Theorem 4.2(ii), if the disturbance law belongs to a parametric family
`μFam` over `Θ ⊆ ℝ^m` that is `CΘ`-Lipschitz in $W_1$-distance, and `θHat n` estimates `θ₀ ∈ Θ`
at rate `𝔼[‖θHat n - θ₀‖] ≤ C_est * n^{-1/2}`, then any vanishing-discount optimal policy family
for the plugged-in model `μFam (θHat n)` achieves the parametric $O(n^{-1/2})$ average-cost
robustness rate with explicit constant `(2 * Lc * Lfw / (1 - Lfx)) * CΘ * C_est`. -/
theorem parametric_disturbance_average_rate {X U W Ω : Type*} {m : ℕ}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [PseudoEMetricSpace W] [MeasurableSpace W]
    [MeasurableSpace Ω] {P : Measure Ω} {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p)
    (hc_cont : Continuous c) {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × W → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : W, Continuous (fun p : X × U ↦ f (p.1, p.2, w))) {Lfx Lfw : ℝ≥0}
    (hf_lip_x : ∀ (u : U) (w : W), LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    {μFam : EuclideanSpace ℝ (Fin m) → Measure W} [IsProbabilityMeasure (μFam θ₀)]
    (hμFam_prob : ∀ θ ∈ Θ, IsProbabilityMeasure (μFam θ)) {CΘ : ℝ} (hCΘ_nonneg : 0 ≤ CΘ)
    (hμFam_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      TauCeti.wassersteinEDist 1 (μFam θ₁) (μFam θ₂) ≤ ENNReal.ofReal (CΘ * ‖θ₁ - θ₂‖))
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {C_est : ℝ}
    (hθHat_mem : ∀ n, 1 ≤ n → ∀ ω, θHat n ω ∈ Θ)
    (hθHat_int : ∀ n, 1 ≤ n → Integrable (fun ω ↦ ‖θHat n ω - θ₀‖) P)
    (hθHat_rate : ∀ n, 1 ≤ n → ∫ ω, ‖θHat n ω - θ₀‖ ∂P ≤ C_est * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (γn : Ω → X → U) (hγ_meas : ∀ ω, Measurable (γn ω)),
      (∀ᵐ ω ∂P, ∀ [IsProbabilityMeasure (μFam (θHat n ω))],
        ∃ (g_n : ℝ) (h_n : X → ℝ),
          IsCanonicalTriplet c (disturbanceKernel f hf_meas (μFam (θHat n ω))) g_n h_n (γn ω) ∧
          LipschitzWith
            (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0)
            h_n) →
      AEStronglyMeasurable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
          (disturbanceKernel f hf_meas (μFam θ₀)) (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (μFam θ₀)) x)) P →
      Integrable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
          (disturbanceKernel f hf_meas (μFam θ₀)) (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (μFam θ₀)) x)) P ∧
      ∫ ω, supNorm (fun x : X ↦ averageValue c (disturbanceKernel f hf_meas (μFam θ₀))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (μFam θ₀)) x) ∂P ≤
        (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) * CΘ * C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro n hn γn hγ_meas hγ_opt hloss_meas
  set K : ℝ := 2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))
  have h1L : 0 < 1 - (Lfx : ℝ) := sub_pos.2 hcontr
  have hK_nonneg : 0 ≤ K := by positivity
  let loss : Ω → ℝ := fun ω ↦ supNorm (fun x : X ↦ averageValue c
      (disturbanceKernel f hf_meas (μFam θ₀)) (stationaryPolicy (γn ω) (hγ_meas ω)) x -
    optAverageValue c (disturbanceKernel f hf_meas (μFam θ₀)) x)
  have hpt : ∀ᵐ ω ∂P, loss ω ≤ K * CΘ * ‖θHat n ω - θ₀‖ := by
    filter_upwards [hγ_opt] with ω hopt
    have hmem : θHat n ω ∈ Θ := hθHat_mem n hn ω
    have : IsProbabilityMeasure (μFam (θHat n ω)) := hμFam_prob (θHat n ω) hmem
    obtain ⟨g_n, h_n, htrip_n, hlip_n⟩ := hopt
    have hW_le : TauCeti.wassersteinEDist 1 (μFam θ₀) (μFam (θHat n ω)) ≤
        ENNReal.ofReal (CΘ * ‖θHat n ω - θ₀‖) := by
      simpa only [norm_sub_rev] using hμFam_lip θ₀ hθ₀ (θHat n ω) hmem
    have hW_real : (TauCeti.wassersteinEDist 1 (μFam θ₀) (μFam (θHat n ω))).toReal ≤
        CΘ * ‖θHat n ω - θ₀‖ :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCΘ_nonneg (norm_nonneg _)) hW_le
    have hrob := thrm_driving_noise_wasserstein_average hc_nonneg hc_cont hc_lip_x hf_meas
      hf_cont hf_lip_x hf_lip_w hcontr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_le)
      htrip_n hlip_n
    calc loss ω ≤ K * (TauCeti.wassersteinEDist 1 (μFam θ₀) (μFam (θHat n ω))).toReal := hrob
      _ ≤ K * (CΘ * ‖θHat n ω - θ₀‖) := mul_le_mul_of_nonneg_left hW_real hK_nonneg
      _ = K * CΘ * ‖θHat n ω - θ₀‖ := by ring
  have hmaj_int : Integrable (fun ω ↦ K * CΘ * ‖θHat n ω - θ₀‖) P :=
    (hθHat_int n hn).const_mul (K * CΘ)
  have hloss_int : Integrable loss P :=
    hmaj_int.mono' hloss_meas
      (hpt.mono fun ω hω ↦ (Real.norm_of_nonneg (supNorm_nonneg _)).trans_le hω)
  refine ⟨hloss_int, ?_⟩
  calc ∫ ω, loss ω ∂P
      ≤ ∫ ω, K * CΘ * ‖θHat n ω - θ₀‖ ∂P := integral_mono_ae hloss_int hmaj_int hpt
    _ = K * CΘ * ∫ ω, ‖θHat n ω - θ₀‖ ∂P := integral_const_mul _ _
    _ ≤ K * CΘ * (C_est * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hθHat_rate n hn) (mul_nonneg hK_nonneg hCΘ_nonneg)
    _ = K * CΘ * C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Parametric Disturbance Models Remark (Section 4.2.2, smooth Lebesgue density specialization,
Fréchet derivative form)**: for `W = EuclideanSpace ℝ (Fin d)` and a convex parameter set `Θ ⊆ ℝ^m`
of continuously differentiable Lebesgue densities `p θ` satisfying
`∫ ‖w‖ * (‖Dp θ w‖ + p θ w) dw ≤ CΘ`, the plug-in empirical parametric policy achieves the
$O(n^{-1/2})$ average-cost robustness rate `(2 * Lc * Lfw / (1 - Lfx)) * CΘ * C_est * n^{-1/2}`. -/
theorem parametric_density_disturbance_average_rate {X U Ω : Type*} {m d : ℕ}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [MeasurableSpace Ω] {P : Measure Ω}
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × EuclideanSpace ℝ (Fin d) → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : EuclideanSpace ℝ (Fin d)),
      LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Dp : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)}
    [IsProbabilityMeasure (densityMeasure (p θ₀))] (hp_nonneg : ∀ θ ∈ Θ, ∀ w, 0 ≤ p θ w)
    (hp_meas : ∀ θ ∈ Θ, Measurable (p θ)) (hp_int_one : ∀ θ ∈ Θ, ∫ w, p θ w = 1)
    (hp_deriv : ∀ w, ∀ θ ∈ Θ, HasFDerivAt (fun θ' ↦ p θ' w) (Dp θ w) θ)
    (hDp_cont : ∀ w, ContinuousOn (fun θ ↦ Dp θ w) Θ) {CΘ : ℝ}
    (hCΘ_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * (‖Dp θ w‖ + p θ w)) volume)
    (hCΘ_le : ∀ θ ∈ Θ, ∫ w, ‖w‖ * (‖Dp θ w‖ + p θ w) ≤ CΘ)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {C_est : ℝ}
    (hθHat_mem : ∀ n, 1 ≤ n → ∀ ω, θHat n ω ∈ Θ)
    (hθHat_int : ∀ n, 1 ≤ n → Integrable (fun ω ↦ ‖θHat n ω - θ₀‖) P)
    (hθHat_rate : ∀ n, 1 ≤ n → ∫ ω, ‖θHat n ω - θ₀‖ ∂P ≤ C_est * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (γn : Ω → X → U) (hγ_meas : ∀ ω, Measurable (γn ω)),
      (∀ᵐ ω ∂P, ∀ [IsProbabilityMeasure (densityMeasure (p (θHat n ω)))],
        ∃ (g_n : ℝ) (h_n : X → ℝ),
          IsCanonicalTriplet c (disturbanceKernel f hf_meas (densityMeasure (p (θHat n ω))))
            g_n h_n (γn ω) ∧
          LipschitzWith
            (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0)
            h_n) →
      AEStronglyMeasurable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
          (disturbanceKernel f hf_meas (densityMeasure (p θ₀)))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀))) x)) P →
      Integrable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
          (disturbanceKernel f hf_meas (densityMeasure (p θ₀)))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀))) x)) P ∧
      ∫ ω, supNorm (fun x : X ↦ averageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀)))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀))) x) ∂P ≤
        (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) * CΘ * C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hCΘ_nonneg : 0 ≤ CΘ :=
    (integral_nonneg fun w ↦ mul_nonneg (norm_nonneg w)
      (add_nonneg (norm_nonneg _) (hp_nonneg θ₀ hθ₀ w))).trans (hCΘ_le θ₀ hθ₀)
  exact parametric_disturbance_average_rate hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x
    hf_lip_w hcontr hθ₀ (μFam := fun θ ↦ densityMeasure (p θ))
    (fun θ hθ ↦ isProbabilityMeasure_densityMeasure (hp_nonneg θ hθ) (hp_int_one θ hθ))
    hCΘ_nonneg
    (fun θ₁ hθ₁ θ₂ hθ₂ ↦ wassersteinEDist_one_densityMeasure_le hΘ hp_nonneg hp_meas hp_int_one
      hp_deriv hDp_cont hCΘ_int hCΘ_le hθ₁ hθ₂)
    hθHat_mem hθHat_int hθHat_rate

/-- **Parametric Disturbance Models Remark (Section 4.2.2, smooth Lebesgue density specialization,
Euclidean gradient form)**: specializes `parametric_disturbance_average_rate` directly to the
gradient integrability condition `∫ ‖w‖ * (‖grad_p θ w‖ + p θ w) dw ≤ CΘ` from lines 1998–2034. -/
theorem parametric_density_disturbance_average_rate_of_hasGradientAt {X U Ω : Type*} {m d : ℕ}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]
    [BorelSpace U] [OpensMeasurableSpace (X × U)] [MeasurableSpace Ω] {P : Measure Ω}
    {c : X × U → ℝ} (hc_nonneg : ∀ p, 0 ≤ c p) (hc_cont : Continuous c)
    {Lc : ℝ≥0} (hc_lip_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u)))
    {f : X × U × EuclideanSpace ℝ (Fin d) → X} (hf_meas : Measurable f)
    (hf_cont : ∀ w : EuclideanSpace ℝ (Fin d), Continuous (fun p : X × U ↦ f (p.1, p.2, w)))
    {Lfx Lfw : ℝ≥0} (hf_lip_x : ∀ (u : U) (w : EuclideanSpace ℝ (Fin d)),
      LipschitzWith Lfx (fun x ↦ f (x, u, w)))
    (hf_lip_w : ∀ (x : X) (u : U), LipschitzWith Lfw (fun w ↦ f (x, u, w)))
    (hcontr : (Lfx : ℝ) < 1) {Θ : Set (EuclideanSpace ℝ (Fin m))} (hΘ : Convex ℝ Θ)
    {θ₀ : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ₀ ∈ Θ)
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    [IsProbabilityMeasure (densityMeasure (p θ₀))] (hp_nonneg : ∀ θ ∈ Θ, ∀ w, 0 ≤ p θ w)
    (hp_meas : ∀ θ ∈ Θ, Measurable (p θ)) (hp_int_one : ∀ θ ∈ Θ, ∫ w, p θ w = 1)
    (hp_grad : ∀ w, ∀ θ ∈ Θ, HasGradientAt (fun θ' ↦ p θ' w) (grad_p θ w) θ)
    (hgrad_cont : ∀ w, ContinuousOn (fun θ ↦ grad_p θ w) Θ) {CΘ : ℝ}
    (hCΘ_int : ∀ θ ∈ Θ, Integrable (fun w ↦ ‖w‖ * (‖grad_p θ w‖ + p θ w)) volume)
    (hCΘ_le : ∀ θ ∈ Θ, ∫ w, ‖w‖ * (‖grad_p θ w‖ + p θ w) ≤ CΘ)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {C_est : ℝ}
    (hθHat_mem : ∀ n, 1 ≤ n → ∀ ω, θHat n ω ∈ Θ)
    (hθHat_int : ∀ n, 1 ≤ n → Integrable (fun ω ↦ ‖θHat n ω - θ₀‖) P)
    (hθHat_rate : ∀ n, 1 ≤ n → ∫ ω, ‖θHat n ω - θ₀‖ ∂P ≤ C_est * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (γn : Ω → X → U) (hγ_meas : ∀ ω, Measurable (γn ω)),
      (∀ᵐ ω ∂P, ∀ [IsProbabilityMeasure (densityMeasure (p (θHat n ω)))],
        ∃ (g_n : ℝ) (h_n : X → ℝ),
          IsCanonicalTriplet c (disturbanceKernel f hf_meas (densityMeasure (p (θHat n ω))))
            g_n h_n (γn ω) ∧
          LipschitzWith
            (⟨(Lc : ℝ) / (1 - (Lfx : ℝ)), div_nonneg Lc.coe_nonneg (sub_pos.2 hcontr).le⟩ : ℝ≥0)
            h_n) →
      AEStronglyMeasurable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
          (disturbanceKernel f hf_meas (densityMeasure (p θ₀)))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀))) x)) P →
      Integrable (fun ω ↦ supNorm (fun x : X ↦ averageValue c
          (disturbanceKernel f hf_meas (densityMeasure (p θ₀)))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀))) x)) P ∧
      ∫ ω, supNorm (fun x : X ↦ averageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀)))
          (stationaryPolicy (γn ω) (hγ_meas ω)) x -
        optAverageValue c (disturbanceKernel f hf_meas (densityMeasure (p θ₀))) x) ∂P ≤
        (2 * (Lc : ℝ) * (Lfw : ℝ) / (1 - (Lfx : ℝ))) * CΘ * C_est * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hCΘ_nonneg : 0 ≤ CΘ :=
    (integral_nonneg fun w ↦ mul_nonneg (norm_nonneg w)
      (add_nonneg (norm_nonneg _) (hp_nonneg θ₀ hθ₀ w))).trans (hCΘ_le θ₀ hθ₀)
  exact parametric_disturbance_average_rate hc_nonneg hc_cont hc_lip_x hf_meas hf_cont hf_lip_x
    hf_lip_w hcontr hθ₀ (μFam := fun θ ↦ densityMeasure (p θ))
    (fun θ hθ ↦ isProbabilityMeasure_densityMeasure (hp_nonneg θ hθ) (hp_int_one θ hθ))
    hCΘ_nonneg
    (fun θ₁ hθ₁ θ₂ hθ₂ ↦ wassersteinEDist_one_densityMeasure_le_of_hasGradientAt hΘ hp_nonneg
      hp_meas hp_int_one hp_grad hgrad_cont hCΘ_int hCΘ_le hθ₁ hθ₂)
    hθHat_mem hθHat_int hθHat_rate

end ParametricDisturbance

end Papers.arxiv_2410_14116
