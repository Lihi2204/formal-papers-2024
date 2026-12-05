module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Le,
   "Generative Modeling with Diffusion", arXiv:2412.10948 (v1),
   https://arxiv.org/abs/2412.10948. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.10948/README.md.
-/

public import «Papers».arxiv_2412_10948.Schedule
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Forward Ornstein--Uhlenbeck Diffusion Process

This module formalizes the forward Ornstein--Uhlenbeck diffusion process in 1D and $\mathbb{R}^d$,
deterministic Wiener integral properties, integral SDE uniqueness, stochastic-integral solution
representation, exact Gaussian marginals, random initial samples, and asymptotic weak convergence
to $\mathcal{N}(\mathbf{0}, \mathbf{I})$ from Justin Le, *"Generative Modeling with Diffusion"*,
`arXiv:2412.10948v1` (Section 2.1 and Appendix A).

## Main declarations

* **Appendix A deterministic Wiener integral (`\label{Evans_Lemma}`)**:
  * `Papers.«arxiv-2412.10948».wienerIntegralIoc`, `wienerIntegralIoc_def`,
    `wienerIntegralIoc_apply`, `hasLaw_wienerIntegralIoc`,
    `integral_wienerIntegralIoc_eq_zero`, `integral_sq_wienerIntegralIoc`,
    `indepFun_wienerIntegralIoc_of_le`.
* **Section 2.1 & Appendix A forward Ornstein--Uhlenbeck solution (`\label{Prop_OUE_solution}`)**:
  * `hasDerivAt_forwardDriftODE`, `eq_gammaSchedule_smul_of_hasDerivAt`.
  * `Papers.«arxiv-2412.10948».forwardOU1D`, `forwardOU1D_def`, `forwardOU1D_apply`,
    `forwardOU1D_zero`, `forwardOU1D_eq_integral`, `eq_forwardOU1D_of_integral_eq`,
    `forwardOU1D_eq_mul_add_zero`.
  * `memLp_exp_Ioc_timeMeasure`, `memLp_ouKernel_Ioc_timeMeasure`,
    `forwardOU1D_ae_eq_wienerIntegral`, `forwardOU1D_ae_eq_wienerIntegral_kernel`,
    `forwardOU_noise_variance_integral`, `hasLaw_forwardOU1D`,
    `map_forwardSolution1D_gaussianReal`, `hasLaw_forwardSolution1D_of_indepFun`,
    `tendsto_probabilityMeasure_forwardOU1D_atTop`.
  * `Papers.«arxiv-2412.10948».forwardOUMulti`, `forwardOUMulti_def`, `forwardOUMulti_apply`,
    `forwardOUMulti_coord`, `forwardOUMulti_zero`, `continuous_forwardOUMulti`,
    `forwardOUMulti_eq_integral`, `eq_forwardOUMulti_of_integral_eq`,
    `forwardOUMulti_ae_eq_wienerIntegral`, `forwardOUMulti_eq_smul_add_zero`,
    `hasLaw_forwardOUMulti`, `map_forwardSolutionMulti_stdGaussian`,
    `hasLaw_forwardSolutionMulti_of_indepFun`, `hasLaw_forwardOUMulti_randomInit`,
    `tendsto_probabilityMeasure_forwardOUMulti_atTop`,
    `tendstoInDistribution_forwardSolutionMulti_atTop`,
    `tendstoInDistribution_forwardOUMulti_randomInit_atTop`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10948v1`):
* Appendix A Lemma 1 (`\label{Evans_Lemma}`): `wienerIntegralIoc`, `hasLaw_wienerIntegralIoc`,
  `integral_wienerIntegralIoc_eq_zero`, `integral_sq_wienerIntegralIoc`, and
  `indepFun_wienerIntegralIoc_of_le`.
* Section 2.1 Proposition 1 (`\label{Prop_OUE_solution}`, `\eqref{eq:Ornstein-Uhlenbeck}`,
  `\eqref{eq:Ornstein-Uhlenbeck_Solution_Integral}`,
  `\eqref{eq:Ornstein-Uhlenbeck_Solution_Unsimplified}`, `\eqref{eq:Forward_Solution}`) and
  Appendix A proof (`\label{sec:forward_solution}`): `hasDerivAt_forwardDriftODE`,
  `eq_gammaSchedule_smul_of_hasDerivAt`, `forwardOU1D`, `forwardOUMulti`,
  `forwardOU1D_eq_integral`, `eq_forwardOU1D_of_integral_eq`, `forwardOUMulti_eq_integral`,
  `eq_forwardOUMulti_of_integral_eq`, `forwardOU1D_ae_eq_wienerIntegral`,
  `forwardOU1D_ae_eq_wienerIntegral_kernel`, `forwardOUMulti_ae_eq_wienerIntegral`,
  `forwardOU_noise_variance_integral`, `forwardOUMulti_eq_smul_add_zero`, `hasLaw_forwardOU1D`,
  `hasLaw_forwardOUMulti`, `map_forwardSolutionMulti_stdGaussian`,
  `hasLaw_forwardSolutionMulti_of_indepFun`, `hasLaw_forwardOUMulti_randomInit`,
  `tendsto_probabilityMeasure_forwardOU1D_atTop`,
  `tendsto_probabilityMeasure_forwardOUMulti_atTop`,
  `tendstoInDistribution_forwardSolutionMulti_atTop`, and
  `tendstoInDistribution_forwardOUMulti_randomInit_atTop`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2412_10948

/-! ### Appendix A: Deterministic Wiener Integral (`\label{Evans_Lemma}`) -/

section DeterministicWienerIntegral

private lemma integral_timeMeasure_eq_intervalIntegral (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s, f (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..T, f u := by
  have hmap :
      (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) T) ↦ mem_Ici.mpr hu.1.le]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ f (s : ℝ)) (timeMeasure T) := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom, integral_undef hint]

private lemma norm_sq_indicator_Ioc_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ≥0 → ℝ}
    (hg : MemLp ((Set.Ioc a b).indicator g) 2 (timeMeasure b)) :
    ‖hg.toLp ((Set.Ioc a b).indicator g)‖ ^ 2 =
      ∫ u in (a : ℝ)..(b : ℝ), g u.toNNReal ^ 2 := by
  let fLp : Lp ℝ 2 (timeMeasure b) := hg.toLp ((Set.Ioc a b).indicator g)
  change ‖fLp‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun s : ℝ≥0 ↦ ⟪fLp s, fLp s⟫_ℝ) =ᵐ[timeMeasure b]
      fun s : ℝ≥0 ↦ ((Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun u : ℝ ↦ g u.toNNReal ^ 2)) s := by
    filter_upwards [hg.coeFn_toLp] with s hs
    rw [RCLike.inner_apply, conj_trivial, show fLp s = _ from hs]
    by_cases hmem : s ∈ Set.Ioc a b
    · have hmemR : (s : ℝ) ∈ Set.Ioc (a : ℝ) (b : ℝ) :=
        ⟨NNReal.coe_lt_coe.mpr hmem.1, NNReal.coe_le_coe.mpr hmem.2⟩
      simp [hmem, hmemR, sq]
    · have hmemR : (s : ℝ) ∉ Set.Ioc (a : ℝ) (b : ℝ) := fun hr ↦
        hmem ⟨NNReal.coe_lt_coe.mp hr.1, NNReal.coe_le_coe.mp hr.2⟩
      simp [hmem, hmemR]
  rw [integral_congr_ae hae,
    integral_timeMeasure_eq_intervalIntegral b
      ((Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun u : ℝ ↦ g u.toNNReal ^ 2)),
    intervalIntegral.integral_of_le b.coe_nonneg,
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc (a : ℝ) b ∩ Set.Ioc (0 : ℝ) b = Set.Ioc (a : ℝ) b :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨lt_of_le_of_lt a.coe_nonneg hu.1, hu.2⟩
  rw [hinter]

private lemma norm_sq_indicator_Ioc_real_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : MemLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s)) 2 (timeMeasure b)) :
    ‖hg.toLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s))‖ ^ 2 =
      ∫ u in (a : ℝ)..(b : ℝ), g u ^ 2 := by
  rw [norm_sq_indicator_Ioc_eq_intervalIntegral hab hg,
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [Real.coe_toNNReal u (lt_of_le_of_lt a.coe_nonneg hu.1).le]

/-- Deterministic Paley--Wiener--Zygmund integral $\int_a^b g(s)\,\mathrm{d}B_s$ on $(a, b]$
for a pre-Brownian motion $B$ and square-integrable integrand $g : \mathbb{R}_{\ge 0} \to
\mathbb{R}$ on $(a, b]$. -/
def wienerIntegralIoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (a b : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hg : MemLp ((Set.Ioc a b).indicator g) 2 (timeMeasure b)) : Ω → ℝ :=
  ⇑(hB.wienerIntegralL2 b (hg.toLp ((Set.Ioc a b).indicator g)))

/-- Definitional function equality for `wienerIntegralIoc`. -/
theorem wienerIntegralIoc_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (a b : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hg : MemLp ((Set.Ioc a b).indicator g) 2 (timeMeasure b)) :
    wienerIntegralIoc hB a b g hg =
      ⇑(hB.wienerIntegralL2 b (hg.toLp ((Set.Ioc a b).indicator g))) := rfl

/-- Pointwise evaluation of `wienerIntegralIoc`. -/
@[simp, grind =]
theorem wienerIntegralIoc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (a b : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hg : MemLp ((Set.Ioc a b).indicator g) 2 (timeMeasure b)) (ω : Ω) :
    wienerIntegralIoc hB a b g hg ω =
      hB.wienerIntegralL2 b (hg.toLp ((Set.Ioc a b).indicator g)) ω := rfl

/-- Centered Gaussian law of the deterministic Wiener integral (`\label{Evans_Lemma}`):
for $0 \le a \le b$ and $g : \mathbb{R} \to \mathbb{R}$ square-integrable on $(a, b]$,
$\int_a^b g(s)\,\mathrm{d}B_s \sim \mathcal{N}\!\left(0, \int_a^b g(s)^2\,\mathrm{d}s\right)$. -/
theorem hasLaw_wienerIntegralIoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : MemLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s)) 2 (timeMeasure b)) :
    HasLaw (wienerIntegralIoc hB a b (fun s ↦ g s) hg)
      (gaussianReal 0 (Real.toNNReal (∫ s in (a : ℝ)..(b : ℝ), g s ^ 2))) P := by
  rw [wienerIntegralIoc_def]
  have hlaw := hB.hasLaw_wienerIntegralL2 b (hg.toLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s)))
  have hvar : (‖hg.toLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s))‖₊ ^ 2 : ℝ≥0) =
      Real.toNNReal (∫ s in (a : ℝ)..(b : ℝ), g s ^ 2) := by
    apply NNReal.coe_injective
    have hsq := norm_sq_indicator_Ioc_real_eq_intervalIntegral hab hg
    have hnn : 0 ≤ ∫ s in (a : ℝ)..(b : ℝ), g s ^ 2 := by rw [← hsq]; positivity
    rw [NNReal.coe_pow, coe_nnNorm, Real.coe_toNNReal _ hnn, hsq]
  rwa [hvar] at hlaw

/-- Zero expectation $\mathbb{E}\!\left[\int_a^b g(s)\,\mathrm{d}B_s\right] = 0$
(`\label{Evans_Lemma}`). -/
theorem integral_wienerIntegralIoc_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (a b : ℝ≥0) (g : ℝ≥0 → ℝ)
    (hg : MemLp ((Set.Ioc a b).indicator g) 2 (timeMeasure b)) :
    ∫ ω, wienerIntegralIoc hB a b g hg ω ∂P = 0 :=
  hB.integral_wienerIntegralL2_eq_zero b (hg.toLp ((Set.Ioc a b).indicator g))

/-- Itô--Wiener second-moment isometry
$\mathbb{E}\!\left[\left(\int_a^b g(s)\,\mathrm{d}B_s\right)^2\right] =
\int_a^b g(s)^2\,\mathrm{d}s$ (`\label{Evans_Lemma}`). -/
theorem integral_sq_wienerIntegralIoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : MemLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s)) 2 (timeMeasure b)) :
    (∫ ω, (wienerIntegralIoc hB a b (fun s ↦ g s) hg ω) ^ 2 ∂P) =
      ∫ s in (a : ℝ)..(b : ℝ), g s ^ 2 := by
  let fLp := hg.toLp ((Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ g s))
  let W := hB.wienerIntegralL2 b fLp
  have hinner : (∫ ω, (W ω) ^ 2 ∂P) = ⟪W, W⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [sq]
  rw [wienerIntegralIoc_def, hinner, hB.inner_wienerIntegralL2, real_inner_self_eq_norm_sq]
  exact norm_sq_indicator_Ioc_real_eq_intervalIntegral hab hg

/-- Independence of deterministic Wiener integrals on disjoint intervals $(a_1, b_1]$ and
$(a_2, b_2]$ when $b_1 \le a_2 \le b_2$. -/
theorem indepFun_wienerIntegralIoc_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {a₁ b₁ a₂ b₂ : ℝ≥0}
    (hb₁a₂ : b₁ ≤ a₂) (hab₂ : a₂ ≤ b₂) (g₁ g₂ : ℝ≥0 → ℝ)
    (hg₁ : MemLp ((Set.Ioc a₁ b₁).indicator g₁) 2 (timeMeasure b₁))
    (hg₂ : MemLp ((Set.Ioc a₂ b₂).indicator g₂) 2 (timeMeasure b₂)) :
    IndepFun (wienerIntegralIoc hB a₁ b₁ g₁ hg₁)
      (wienerIntegralIoc hB a₂ b₂ g₂ hg₂) P := by
  have hb₁b₂ : b₁ ≤ b₂ := hb₁a₂.trans hab₂
  let f₁_b₁ : Lp ℝ 2 (timeMeasure b₁) := hg₁.toLp ((Set.Ioc a₁ b₁).indicator g₁)
  have hg₁_b₂ : MemLp ((Set.Ioc a₁ b₁).indicator g₁) 2 (timeMeasure b₂) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet] at hg₁ ⊢
    have hsub : Set.Ioc a₁ b₁ ⊆ Set.Ioc 0 b₁ := fun s hs ↦
      ⟨lt_of_le_of_lt (zero_le : 0 ≤ a₁) hs.1, hs.2⟩
    have hres : (timeMeasure b₂).restrict (Set.Ioc a₁ b₁) =
        (timeMeasure b₁).restrict (Set.Ioc a₁ b₁) := by
      rw [← Measure.restrict_restrict_of_subset hsub, timeMeasure_restrict, min_eq_left hb₁b₂]
    rwa [hres]
  let f₁_b₂ : Lp ℝ 2 (timeMeasure b₂) := hg₁_b₂.toLp ((Set.Ioc a₁ b₁).indicator g₁)
  let f₂_b₂ : Lp ℝ 2 (timeMeasure b₂) := hg₂.toLp ((Set.Ioc a₂ b₂).indicator g₂)
  have hind_ae : ⇑f₁_b₂ =ᵐ[timeMeasure b₂] (Set.Ioc 0 b₁).indicator ⇑f₁_b₁ := by
    have hres : ((Set.Ioc a₁ b₁).indicator g₁) =ᵐ[(timeMeasure b₂).restrict (Set.Ioc 0 b₁)]
        ⇑f₁_b₁ := by
      rw [timeMeasure_restrict, min_eq_left hb₁b₂]
      exact hg₁.coeFn_toLp.symm
    filter_upwards [hg₁_b₂.coeFn_toLp, (ae_restrict_iff' measurableSet_Ioc).mp hres] with s hs1 hs2
    rw [show f₁_b₂ s = _ from hs1]
    by_cases h0 : s ∈ Set.Ioc 0 b₁
    · rw [Set.indicator_of_mem h0, ← hs2 h0]
    · rw [Set.indicator_of_notMem h0]
      have hnot : s ∉ Set.Ioc a₁ b₁ := fun hs ↦ h0 ⟨lt_of_le_of_lt (zero_le : 0 ≤ a₁) hs.1, hs.2⟩
      exact Set.indicator_of_notMem hnot _
  have hrest := hB.wienerIntegralL2_restriction_eq hb₁b₂ f₁_b₁ hind_ae
  rw [wienerIntegralIoc_def, wienerIntegralIoc_def, ← hrest, hB.indepFun_wienerIntegralL2_iff]
  rw [L2.inner_def]
  have hae0 : (fun s : ℝ≥0 ↦ ⟪f₁_b₂ s, f₂_b₂ s⟫_ℝ) =ᵐ[timeMeasure b₂] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hg₁_b₂.coeFn_toLp, hg₂.coeFn_toLp] with s hs1 hs2
    rw [RCLike.inner_apply, conj_trivial, show f₁_b₂ s = _ from hs1, show f₂_b₂ s = _ from hs2]
    by_cases hm₁ : s ∈ Set.Ioc a₁ b₁
    · have hm₂ : s ∉ Set.Ioc a₂ b₂ := fun hm₂ ↦
        (lt_of_le_of_lt (hm₁.2.trans hb₁a₂) hm₂.1).false
      simp [hm₁, hm₂]
    · simp [hm₁]
  rw [integral_congr_ae hae0, integral_zero]

end DeterministicWienerIntegral

/-! ### Section 2.1 & Appendix A: Forward Ornstein--Uhlenbeck Process -/

section ForwardOrnsteinUhlenbeck

/-- One-dimensional forward Ornstein--Uhlenbeck process solving
$\mathrm{d}X_t = -X_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}B_t$ with initial position $x_0 \in
\mathbb{R}$. -/
def forwardOU1D {Ω : Type*} (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B t ω

/-- Definitional function equality for `forwardOU1D`. -/
theorem forwardOU1D_def {Ω : Type*} (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    forwardOU1D x₀ B = ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B := rfl

/-- Pointwise evaluation of `forwardOU1D`. -/
@[simp, grind =]
theorem forwardOU1D_apply {Ω : Type*} (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    forwardOU1D x₀ B t ω =
      ProbabilityTheory.ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) x₀ B t ω := rfl

/-- Initial condition $X_0 = x_0$ of `forwardOU1D`. -/
theorem forwardOU1D_zero {Ω : Type*} (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    forwardOU1D x₀ B 0 ω = x₀ := by
  simp [forwardOU1D_apply]

/-- Linear separation of the initial condition in 1D:
`forwardOU1D x₀ B t ω = gammaSchedule t * x₀ + forwardOU1D 0 B t ω`. -/
theorem forwardOU1D_eq_mul_add_zero {Ω : Type*} (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    forwardOU1D x₀ B t ω = gammaSchedule t * x₀ + forwardOU1D 0 B t ω := by
  simp only [forwardOU1D_apply, ornsteinUhlenbeckPathwise_apply, gammaSchedule_apply, neg_one_mul]
  ring

/-- Pathwise integral SDE satisfied by `forwardOU1D` (`\eqref{eq:Ornstein-Uhlenbeck}`):
$X_t = x_0 - \int_0^t X_s\,\mathrm{d}s + \sqrt{2}(B_t - B_0)$. -/
theorem forwardOU1D_eq_integral {Ω : Type*} (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous fun t : ℝ≥0 ↦ B t ω) (t : ℝ≥0) :
    forwardOU1D x₀ B t ω =
      x₀ - (∫ s in (0 : ℝ)..(t : ℝ), forwardOU1D x₀ B s.toNNReal ω) +
        Real.sqrt 2 * (B t ω - B 0 ω) := by
  have h := ornsteinUhlenbeckPathwise_eq_integral 1 0 (Real.sqrt 2) x₀ hBc t
  simpa [forwardOU1D_apply] using h

/-- Pathwise uniqueness of continuous solutions to `\eqref{eq:Ornstein-Uhlenbeck}` in 1D. -/
theorem eq_forwardOU1D_of_integral_eq {Ω : Type*} (x₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous fun t : ℝ≥0 ↦ B t ω) {Y : ℝ≥0 → ℝ} (hYc : Continuous Y)
    (hY : ∀ t : ℝ≥0, Y t =
      x₀ - (∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal) + Real.sqrt 2 * (B t ω - B 0 ω)) :
    Y = fun t ↦ forwardOU1D x₀ B t ω := by
  refine eq_ornsteinUhlenbeckPathwise_of_integral_eq 1 0 (Real.sqrt 2) x₀ hBc hYc fun t ↦ ?_
  simpa using hY t

/-- Square-integrability of the integrating-factor integrand $s \mapsto e^s$ on $(0, t]$. -/
theorem memLp_exp_Ioc_timeMeasure (t : ℝ≥0) :
    MemLp ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) 2 (timeMeasure t) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t
    (g := fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) (by fun_prop)).indicator
    measurableSet_Ioc.nullMeasurableSet

/-- Square-integrability of the Ornstein--Uhlenbeck kernel $s \mapsto e^{-(t - s)}$ on $(0, t]$. -/
theorem memLp_ouKernel_Ioc_timeMeasure (t : ℝ≥0) :
    MemLp ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - s))) 2 (timeMeasure t) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t
    (g := fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - s))) (by fun_prop)).indicator
    measurableSet_Ioc.nullMeasurableSet

/-- Integrating-factor Wiener-integral representation of `forwardOU1D`
(`\label{sec:forward_solution}`):
$X_t = \gamma(t)x_0 + \sqrt{2}\gamma(t)\int_0^t e^s\,\mathrm{d}B_s$ almost surely. -/
theorem forwardOU1D_ae_eq_wienerIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (x₀ : ℝ) (t : ℝ≥0) :
    forwardOU1D x₀ B t =ᵐ[P] fun ω ↦
      gammaSchedule t * x₀ + Real.sqrt 2 * gammaSchedule t *
        wienerIntegralIoc hB.toIsPreBrownianReal 0 t
          (fun s : ℝ≥0 ↦ Real.exp (s : ℝ)) (memLp_exp_Ioc_timeMeasure t) ω := by
  let expLp : Lp ℝ 2 (timeMeasure t) :=
    (memLp_exp_Ioc_timeMeasure t).toLp ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (s : ℝ))
  let kLp : Lp ℝ 2 (timeMeasure t) := gammaSchedule t • expLp
  have hae_mem : ∀ᵐ s ∂timeMeasure t, s ∈ Set.Ioc 0 t := by
    rw [timeMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  have hkLp : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-1 * ((t : ℝ) - s)) := by
    filter_upwards [Lp.coeFn_smul (gammaSchedule t) expLp,
      (memLp_exp_Ioc_timeMeasure t).coeFn_toLp, hae_mem] with s hsmul hexp hmem
    rw [hsmul, Pi.smul_apply, smul_eq_mul, show expLp s = _ from hexp,
      Set.indicator_of_mem hmem, gammaSchedule_apply, ← Real.exp_add]
    congr 1
    ring
  have hou := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 1 0 (Real.sqrt 2) x₀ t hkLp
  have hlin : hB.toIsPreBrownianReal.wienerIntegralL2 t kLp =
      gammaSchedule t • hB.toIsPreBrownianReal.wienerIntegralL2 t expLp :=
    map_smul _ _ _
  filter_upwards [hou,
    Lp.coeFn_smul (gammaSchedule t) (hB.toIsPreBrownianReal.wienerIntegralL2 t expLp)]
    with ω hω hsmul
  rw [forwardOU1D_apply, hω, ornsteinUhlenbeckMean_apply, hlin, hsmul, Pi.smul_apply,
    smul_eq_mul, gammaSchedule_apply, wienerIntegralIoc_apply, neg_one_mul]
  dsimp only [expLp]
  ring

/-- Exact kernel Wiener-integral representation of `forwardOU1D`
(`\eqref{eq:Ornstein-Uhlenbeck_Solution_Integral}`):
$X_t = \gamma(t)x_0 + \sqrt{2}\int_0^t e^{-(t-s)}\,\mathrm{d}B_s$ almost surely. -/
theorem forwardOU1D_ae_eq_wienerIntegral_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (x₀ : ℝ) (t : ℝ≥0) :
    forwardOU1D x₀ B t =ᵐ[P] fun ω ↦
      gammaSchedule t * x₀ + Real.sqrt 2 *
        wienerIntegralIoc hB.toIsPreBrownianReal 0 t
          (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - s))) (memLp_ouKernel_Ioc_timeMeasure t) ω := by
  let kLp : Lp ℝ 2 (timeMeasure t) :=
    (memLp_ouKernel_Ioc_timeMeasure t).toLp
      ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - s)))
  have hae_mem : ∀ᵐ s ∂timeMeasure t, s ∈ Set.Ioc 0 t := by
    rw [timeMeasure_def]
    exact ae_restrict_mem measurableSet_Ioc
  have hkLp : ⇑kLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-1 * ((t : ℝ) - s)) := by
    filter_upwards [(memLp_ouKernel_Ioc_timeMeasure t).coeFn_toLp, hae_mem] with s hs hmem
    rw [show kLp s = _ from hs, Set.indicator_of_mem hmem]
    congr 1
    ring
  filter_upwards [hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 1 0 (Real.sqrt 2) x₀ t hkLp]
    with ω hω
  rw [forwardOU1D_apply, hω, ornsteinUhlenbeckMean_apply, gammaSchedule_apply,
    wienerIntegralIoc_apply, neg_one_mul]
  dsimp only [kLp]
  ring

/-- Appendix A variance-integral calculation:
$2 e^{-2t} \int_0^t e^{2s}\,\mathrm{d}s = 1 - e^{-2t} = \beta(t)^2$ for $t \ge 0$. -/
theorem forwardOU_noise_variance_integral {t : ℝ} (ht : 0 ≤ t) :
    2 * Real.exp (-2 * t) * (∫ s in (0 : ℝ)..t, Real.exp (2 * s)) = betaSchedule t ^ 2 ∧
      betaSchedule t ^ 2 = 1 - Real.exp (-2 * t) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u) / 2) (Real.exp (2 * s)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    simpa using hlin.exp.div_const (2 : ℝ)
  have hint : (∫ s in (0 : ℝ)..t, Real.exp (2 * s)) = (Real.exp (2 * t) - 1) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero]
    ring
  have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hval : 2 * Real.exp (-2 * t) * (∫ s in (0 : ℝ)..t, Real.exp (2 * s)) =
      1 - Real.exp (-2 * t) := by
    rw [hint]
    linear_combination hexp
  rw [hval, betaSchedule_sq ht]
  exact ⟨rfl, rfl⟩

/-- Exact 1D Gaussian marginal law of `forwardOU1D`:
$X_t \sim \mathcal{N}(\gamma(t)x_0, \beta(t)^2)$ (`\label{Prop_OUE_solution}`). -/
theorem hasLaw_forwardOU1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (x₀ : ℝ) (t : ℝ≥0) :
    HasLaw (forwardOU1D x₀ B t)
      (gaussianReal (gammaSchedule t * x₀) ⟨betaSchedule t ^ 2, sq_nonneg _⟩) P := by
  have hlaw := hB.hasLaw_ornsteinUhlenbeckPathwise one_pos 0 (Real.sqrt 2) x₀ t
  have hmean : ornsteinUhlenbeckMean 1 0 (t : ℝ) x₀ = gammaSchedule t * x₀ := by
    rw [ornsteinUhlenbeckMean_apply, gammaSchedule_apply, neg_one_mul]
    ring
  have hvar : ornsteinUhlenbeckVar 1 (Real.sqrt 2) (t : ℝ) =
      ⟨betaSchedule t ^ 2, sq_nonneg _⟩ := Subtype.ext <| by
    change (ornsteinUhlenbeckVar 1 (Real.sqrt 2) (t : ℝ) : ℝ) = betaSchedule t ^ 2
    rw [coe_ornsteinUhlenbeckVar one_pos t.coe_nonneg (Real.sqrt 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), betaSchedule_sq t.coe_nonneg, mul_one]
    ring
  rw [forwardOU1D_def, ← hmean, ← hvar]
  exact hlaw

/-- Distributional representation `\eqref{eq:Forward_Solution}` in 1D: pushing forward
$Z \sim \mathcal{N}(0, 1)$ along $z \mapsto \gamma(t)x_0 + \beta(t)z$ yields
$\mathcal{N}(\gamma(t)x_0, \beta(t)^2)$. -/
theorem map_forwardSolution1D_gaussianReal (x₀ : ℝ) (t : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ gammaSchedule t * x₀ + betaSchedule t * z) =
      gaussianReal (gammaSchedule t * x₀) ⟨betaSchedule t ^ 2, sq_nonneg _⟩ := by
  rw [gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · exact Subtype.ext (by simp)

/-- General 1D distributional forward solution `\eqref{eq:Forward_Solution}` for an arbitrary
initial random variable $X_0 \sim \mu_0$ independent of $Z \sim \mathcal{N}(0, 1)$. -/
theorem hasLaw_forwardSolution1D_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ Z : Ω → ℝ} {μ₀ : Measure ℝ} (t : ℝ)
    (hX₀ : HasLaw X₀ μ₀ P) (hZ : HasLaw Z (gaussianReal 0 1) P) (hind : IndepFun X₀ Z P) :
    HasLaw (fun ω ↦ gammaSchedule t * X₀ ω + betaSchedule t * Z ω)
      ((μ₀.map (fun x ↦ gammaSchedule t * x)) ∗
        gaussianReal 0 ⟨betaSchedule t ^ 2, sq_nonneg _⟩) P := by
  have hind' : IndepFun (fun ω ↦ gammaSchedule t * X₀ ω) (fun ω ↦ betaSchedule t * Z ω) P :=
    hind.comp (measurable_const_mul _) (measurable_const_mul _)
  have hX' : HasLaw (fun ω ↦ gammaSchedule t * X₀ ω) (μ₀.map (fun x ↦ gammaSchedule t * x)) P :=
    ⟨(measurable_const_mul _).aemeasurable.comp_aemeasurable hX₀.aemeasurable, by
      rw [← hX₀.map_eq, AEMeasurable.map_map_of_aemeasurable
        (measurable_const_mul _).aemeasurable hX₀.aemeasurable]
      rfl⟩
  have hZ' : HasLaw (fun ω ↦ betaSchedule t * Z ω)
      (gaussianReal 0 ⟨betaSchedule t ^ 2, sq_nonneg _⟩) P := by
    have hmul := gaussianReal_const_mul hZ (betaSchedule t)
    have hvar : NNReal.mk (betaSchedule t ^ 2) (sq_nonneg _) * 1 =
        ⟨betaSchedule t ^ 2, sq_nonneg _⟩ := Subtype.ext (by simp)
    rw [mul_zero, hvar] at hmul
    exact hmul
  refine ⟨hX'.aemeasurable.add hZ'.aemeasurable, ?_⟩
  change P.map ((fun ω ↦ gammaSchedule t * X₀ ω) + (fun ω ↦ betaSchedule t * Z ω)) = _
  rw [hind'.map_add_eq_map_conv_map₀ hX'.aemeasurable hZ'.aemeasurable, hX'.map_eq, hZ'.map_eq]

/-- $d$-dimensional forward Ornstein--Uhlenbeck process on `EuclideanSpace ℝ (Fin d)` driven by
coordinate Brownian motions $B : \mathrm{Fin}\,d \to \mathbb{R}_{\ge 0} \to \Omega \to
\mathbb{R}$. -/
def forwardOUMulti {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ forwardOU1D (x₀ i) (B i) t ω

/-- Definitional function equality for `forwardOUMulti`. -/
theorem forwardOUMulti_def {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) :
    forwardOUMulti x₀ B =
      fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦ forwardOU1D (x₀ i) (B i) t ω := rfl

/-- Pointwise evaluation of `forwardOUMulti`. -/
@[simp, grind =]
theorem forwardOUMulti_apply {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    forwardOUMulti x₀ B t ω =
      WithLp.toLp 2 fun i : Fin d ↦ forwardOU1D (x₀ i) (B i) t ω := rfl

/-- Coordinatewise evaluation of `forwardOUMulti`. -/
@[simp, grind =]
theorem forwardOUMulti_coord {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    forwardOUMulti x₀ B t ω i = forwardOU1D (x₀ i) (B i) t ω := rfl

/-- Initial condition $\mathbf{X}_0 = x_0$ of `forwardOUMulti`. -/
theorem forwardOUMulti_zero {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    forwardOUMulti x₀ B 0 ω = x₀ := by
  ext i
  simp

/-- Linear separation of the initial vector in $\mathbb{R}^d$:
`forwardOUMulti x₀ B t ω = gammaSchedule t • x₀ + forwardOUMulti 0 B t ω`. -/
theorem forwardOUMulti_eq_smul_add_zero {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    (B : Fin d → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    forwardOUMulti x₀ B t ω = gammaSchedule t • x₀ + forwardOUMulti 0 B t ω := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, forwardOUMulti_coord]
  exact forwardOU1D_eq_mul_add_zero (x₀ i) (B i) t ω

/-- Sample-path continuity of `forwardOUMulti x₀ B · ω` whenever each coordinate path
$t \mapsto B_i(t, \omega)$ is continuous. -/
theorem continuous_forwardOUMulti {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    {B : Fin d → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : ∀ i : Fin d, Continuous fun t : ℝ≥0 ↦ B i t ω) :
    Continuous fun t : ℝ≥0 ↦ forwardOUMulti x₀ B t ω := by
  have hpi : Continuous fun (t : ℝ≥0) (i : Fin d) ↦ forwardOU1D (x₀ i) (B i) t ω :=
    continuous_pi fun i ↦ continuous_ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 2) (x₀ i) (hBc i)
  exact (PiLp.continuous_toLp 2 _).comp hpi

private lemma coord_intervalIntegral_piLp {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (a b : ℝ) (i : Fin d) :
    (∫ s in a..b, f s) i = ∫ s in a..b, f s i := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hcomm := proj.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) a b)
  exact hcomm.symm

/-- Pathwise integral SDE satisfied by `forwardOUMulti` in $\mathbb{R}^d$
(`\eqref{eq:Ornstein-Uhlenbeck}`):
$\mathbf{X}_t = x_0 - \int_0^t \mathbf{X}_s\,\mathrm{d}s +
\sqrt{2}(\mathbf{B}_t - \mathbf{B}_0)$. -/
theorem forwardOUMulti_eq_integral {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    {B : Fin d → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : ∀ i : Fin d, Continuous fun t : ℝ≥0 ↦ B i t ω) (t : ℝ≥0) :
    forwardOUMulti x₀ B t ω =
      x₀ - (∫ s in (0 : ℝ)..(t : ℝ), forwardOUMulti x₀ B s.toNNReal ω) +
        Real.sqrt 2 • WithLp.toLp 2 (fun i : Fin d ↦ B i t ω - B i 0 ω) := by
  have hcont : Continuous fun s : ℝ ↦ forwardOUMulti x₀ B s.toNNReal ω :=
    (continuous_forwardOUMulti x₀ hBc).comp continuous_real_toNNReal
  ext i
  rw [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    coord_intervalIntegral_piLp hcont 0 t i, forwardOUMulti_coord]
  exact forwardOU1D_eq_integral (x₀ i) (hBc i) t

/-- Pathwise uniqueness of continuous $\mathbb{R}^d$ solutions to
`\eqref{eq:Ornstein-Uhlenbeck}`. -/
theorem eq_forwardOUMulti_of_integral_eq {d : ℕ} {Ω : Type*} (x₀ : EuclideanSpace ℝ (Fin d))
    {B : Fin d → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : ∀ i : Fin d, Continuous fun t : ℝ≥0 ↦ B i t ω)
    {Y : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hYc : Continuous Y)
    (hY : ∀ t : ℝ≥0, Y t =
      x₀ - (∫ s in (0 : ℝ)..(t : ℝ), Y s.toNNReal) +
        Real.sqrt 2 • WithLp.toLp 2 (fun i : Fin d ↦ B i t ω - B i 0 ω)) :
    Y = fun t ↦ forwardOUMulti x₀ B t ω := by
  have hYr : Continuous fun s : ℝ ↦ Y s.toNNReal := hYc.comp continuous_real_toNNReal
  have hcoord : ∀ i : Fin d, (fun t : ℝ≥0 ↦ Y t i) = fun t ↦ forwardOU1D (x₀ i) (B i) t ω := by
    intro i
    have hYi_cont : Continuous fun t : ℝ≥0 ↦ Y t i :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hYc
    refine eq_forwardOU1D_of_integral_eq (x₀ i) (hBc i) hYi_cont fun t ↦ ?_
    have ht := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hY t)
    rwa [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      coord_intervalIntegral_piLp hYr 0 t i] at ht
  ext t i
  exact congrFun (hcoord i) t

/-- Proposition 1 (`\label{Prop_OUE_solution}`, `\eqref{eq:Ornstein-Uhlenbeck_Solution_Integral}`)
in $\mathbb{R}^d$: `forwardOUMulti` equals
$e^{-t}x_0 + \sqrt{2}\int_0^t e^{-(t-s)}\,\mathrm{d}\mathbf{B}_s$ almost surely. -/
theorem forwardOUMulti_ae_eq_wienerIntegral {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i : Fin d, IsBrownianReal (B i) P)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    forwardOUMulti x₀ B t =ᵐ[P] fun ω ↦
      gammaSchedule t • x₀ +
        Real.sqrt 2 • WithLp.toLp 2 (fun i : Fin d ↦
          wienerIntegralIoc (hB i).toIsPreBrownianReal 0 t
            (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - s))) (memLp_ouKernel_Ioc_timeMeasure t) ω) := by
  filter_upwards [ae_all_iff.mpr fun i : Fin d ↦
    forwardOU1D_ae_eq_wienerIntegral_kernel (hB i) (x₀ i) t] with ω hω
  ext i
  simp only [forwardOUMulti_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact hω i

/-- Product-of-coordinate Gaussians mapped to `EuclideanSpace ℝ (Fin d)` equals isotropic
`multivariateGaussian`. -/
lemma pi_gaussianReal_map_toLp_eq_multivariateGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (Measure.pi fun i : Fin d ↦ gaussianReal (m i) ⟨σ ^ 2, sq_nonneg _⟩).map (WithLp.toLp 2) =
      multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hcoord : (fun i : Fin d ↦ gaussianReal (m i) ⟨σ ^ 2, sq_nonneg _⟩) =
      fun i : Fin d ↦ (gaussianReal 0 1).map (fun z ↦ m i + σ * z) := by
    ext i : 1
    rw [gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · exact Subtype.ext (by simp)
  have hpi : (Measure.pi fun i : Fin d ↦ gaussianReal (m i) ⟨σ ^ 2, sq_nonneg _⟩) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun z i ↦ m i + σ * z i) := by
    rw [hcoord, ← Measure.pi_map_pi (f := fun i z ↦ m i + σ * z)
      (fun i ↦ ((measurable_const_add (m i)).comp (measurable_const_mul σ)).aemeasurable)]
  have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) m σ
  rw [multivariateGaussian_zero_one, smul_zero, add_zero] at haff
  rw [← haff, ← map_pi_eq_stdGaussian, hpi,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map f) ?_
  ext z i
  simp

private lemma riemannPathFunctional_measurable (γ μ σ x₀ : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable fun w : ℝ≥0 → ℝ ↦
      μ + Real.exp (-γ * (t : ℝ)) * (x₀ - μ) + σ * (w t - w 0) -
        γ * σ * ∑ k ∈ Finset.range (n + 1),
          ((t : ℝ) / ((n : ℝ) + 1)) *
            (Real.exp (-γ * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
              (w ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal - w 0)) := by
  have hm_diff (u : ℝ≥0) : Measurable fun w : ℝ≥0 → ℝ ↦ w u - w 0 :=
    (measurable_pi_apply u).sub (measurable_pi_apply 0)
  have hm_sum : Measurable fun w : ℝ≥0 → ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) *
        (Real.exp (-γ * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
          (w ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal - w 0)) :=
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.mul (hm_diff _))
  exact ((measurable_const.add (measurable_const.mul (hm_diff t))).sub
    (measurable_const.mul hm_sum))

private lemma tendsto_riemannPathFunctional (γ μ σ x₀ : ℝ) (t : ℝ≥0) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) :
    Tendsto (fun n : ℕ ↦
      μ + Real.exp (-γ * (t : ℝ)) * (x₀ - μ) + σ * (w t - w 0) -
        γ * σ * ∑ k ∈ Finset.range (n + 1),
          ((t : ℝ) / ((n : ℝ) + 1)) *
            (Real.exp (-γ * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
              (w ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal - w 0)))
      atTop (𝓝 (ornsteinUhlenbeckPathwise γ μ σ x₀ (fun s (_ : Unit) ↦ w s) t ())) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-γ * ((t : ℝ) - s)) * (w s.toNNReal - w 0)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hint : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) * f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), f s)) := by
    rcases eq_or_ne t 0 with rfl | ht_ne
    · simp
    have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
      (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
    have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
      simp only [a, Nat.cast_add, Nat.cast_one]; ring
    have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
      have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
        ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
      rw [show (0 : ℝ) = a 0 by simp [a],
        show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        hf.intervalIntegrable _ _).symm
    have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a k) =
        ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k, smul_eq_mul]
    rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
    have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
        ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u‖ ≤
          ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
      rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
      have hle_ak : a k ≤ a (k + 1) :=
        by linarith [hstep k, show 0 ≤ (t : ℝ) / ((n : ℝ) + 1) by positivity]
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)),
          ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
        rw [uIoc_of_le hle_ak] at hu
        have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
          (div_le_iff₀ hn1).mpr
            (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
        have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
          (div_le_iff₀ hn1).mpr
            (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
        have hdist : dist (a k) u < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
          linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
        rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by
      field_simp]
    exact half_lt_self hε
  rw [ornsteinUhlenbeckPathwise_apply]
  exact tendsto_const_nhds.sub (hint.const_mul (γ * σ))

/-- Measurable Riemann-sum `limsup` path functional coinciding with `forwardOU1D x₀ B t` on all
continuous sample paths. -/
noncomputable def riemannLimsupPathFunctional (x₀ : ℝ) (t : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  limsup (fun n : ℕ ↦
    0 + Real.exp (-1 * (t : ℝ)) * (x₀ - 0) + Real.sqrt 2 * (w t - w 0) -
      1 * Real.sqrt 2 * ∑ k ∈ Finset.range (n + 1),
        ((t : ℝ) / ((n : ℝ) + 1)) *
          (Real.exp (-1 * ((t : ℝ) - (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) *
            (w ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal - w 0))) atTop

/-- Measurability of `riemannLimsupPathFunctional`. -/
lemma measurable_riemannLimsupPathFunctional (x₀ : ℝ) (t : ℝ≥0) :
    Measurable (riemannLimsupPathFunctional x₀ t) :=
  Measurable.limsup fun n ↦ riemannPathFunctional_measurable 1 0 (Real.sqrt 2) x₀ t n

/-- Agreement of `riemannLimsupPathFunctional` with `forwardOU1D` on continuous paths. -/
lemma riemannLimsupPathFunctional_eq_forwardOU1D {Ω : Type*} (x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) {ω : Ω} (hBc : Continuous fun s : ℝ≥0 ↦ B s ω) :
    riemannLimsupPathFunctional x₀ t (fun s ↦ B s ω) = forwardOU1D x₀ B t ω :=
  (tendsto_riemannPathFunctional 1 0 (Real.sqrt 2) x₀ t hBc).limsup_eq

private lemma iIndepFun_forwardOU1D_coords {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    iIndepFun (fun i : Fin d ↦ forwardOU1D (x₀ i) (B i) t) P := by
  have hind_lim : iIndepFun
      (fun i : Fin d ↦ riemannLimsupPathFunctional (x₀ i) t ∘ (fun ω s ↦ B i s ω)) P :=
    hindB.comp (fun i ↦ riemannLimsupPathFunctional (x₀ i) t)
      (fun i ↦ measurable_riemannLimsupPathFunctional (x₀ i) t)
  refine hind_lim.congr fun i ↦ ?_
  filter_upwards [(hB i).cont] with ω hBc
  exact riemannLimsupPathFunctional_eq_forwardOU1D (x₀ i) (B i) t hBc

/-- Exact $d$-dimensional Gaussian marginal law of `forwardOUMulti` (`\label{Prop_OUE_solution}`):
for independent coordinate Brownian motions $B_1, \ldots, B_d$,
$\mathbf{X}_t \sim \mathcal{N}(\gamma(t)x_0, \beta(t)^2 \mathbf{I})$. -/
theorem hasLaw_forwardOUMulti {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    HasLaw (forwardOUMulti x₀ B t)
      (multivariateGaussian (gammaSchedule t • x₀)
        (betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hcoord : ∀ i : Fin d, HasLaw (forwardOU1D (x₀ i) (B i) t)
      (gaussianReal ((gammaSchedule t • x₀) i) ⟨betaSchedule t ^ 2, sq_nonneg _⟩) P := fun i ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using hasLaw_forwardOU1D (hB i) (x₀ i) t
  have hind := iIndepFun_forwardOU1D_coords hB hindB x₀ t
  have haemeas_pi : AEMeasurable (fun ω (i : Fin d) ↦ forwardOU1D (x₀ i) (B i) t ω) P :=
    AEMeasurable.of_eval fun i ↦ (hcoord i).aemeasurable
  have hpi_map : P.map (fun ω (i : Fin d) ↦ forwardOU1D (x₀ i) (B i) t ω) =
      Measure.pi fun i : Fin d ↦
        gaussianReal ((gammaSchedule t • x₀) i) ⟨betaSchedule t ^ 2, sq_nonneg _⟩ := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hcoord i).aemeasurable]
    congr 1
    ext i : 1
    exact (hcoord i).map_eq
  refine ⟨(WithLp.measurable_toLp 2 _).aemeasurable.comp_aemeasurable haemeas_pi, ?_⟩
  change P.map ((WithLp.toLp 2) ∘ fun ω (i : Fin d) ↦ forwardOU1D (x₀ i) (B i) t ω) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable haemeas_pi,
    hpi_map, pi_gaussianReal_map_toLp_eq_multivariateGaussian]

/-- Distributional representation `\eqref{eq:Forward_Solution}` in $\mathbb{R}^d$: pushing forward
$\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ along
$z \mapsto \gamma(t)x_0 + \beta(t)z$ yields
$\mathcal{N}(\gamma(t)x_0, \beta(t)^2 \mathbf{I})$. -/
theorem map_forwardSolutionMulti_stdGaussian {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun z ↦ gammaSchedule t • x₀ + betaSchedule t • z) =
      multivariateGaussian (gammaSchedule t • x₀)
        (betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) (gammaSchedule t • x₀) (betaSchedule t)
  simpa [multivariateGaussian_zero_one] using h

/-- General $d$-dimensional distributional forward solution `\eqref{eq:Forward_Solution}` for an
arbitrary initial random vector $\mathbf{X}_0 \sim \mu_0$ independent of
$\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$. -/
theorem hasLaw_forwardSolutionMulti_of_indepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ Z : Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} (t : ℝ)
    (hX₀ : HasLaw X₀ μ₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hind : IndepFun X₀ Z P) :
    HasLaw (fun ω ↦ gammaSchedule t • X₀ ω + betaSchedule t • Z ω)
      ((μ₀.map (fun x ↦ gammaSchedule t • x)) ∗
        multivariateGaussian 0 (betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hm_smul (c : ℝ) : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    continuous_const_smul c |>.measurable
  have hind' : IndepFun (fun ω ↦ gammaSchedule t • X₀ ω) (fun ω ↦ betaSchedule t • Z ω) P :=
    hind.comp (hm_smul _) (hm_smul _)
  have hX' : HasLaw (fun ω ↦ gammaSchedule t • X₀ ω) (μ₀.map (fun x ↦ gammaSchedule t • x)) P :=
    ⟨(hm_smul _).aemeasurable.comp_aemeasurable hX₀.aemeasurable, by
      rw [← hX₀.map_eq, AEMeasurable.map_map_of_aemeasurable
        (hm_smul _).aemeasurable hX₀.aemeasurable]
      rfl⟩
  have hZ' : HasLaw (fun ω ↦ betaSchedule t • Z ω)
      (multivariateGaussian 0 (betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    refine ⟨(hm_smul _).aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    have hmap := map_forwardSolutionMulti_stdGaussian (0 : EuclideanSpace ℝ (Fin d)) t
    simp only [smul_zero, zero_add] at hmap
    rw [← hmap, ← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable
      (hm_smul _).aemeasurable hZ.aemeasurable]
    rfl
  refine ⟨hX'.aemeasurable.add hZ'.aemeasurable, ?_⟩
  change P.map ((fun ω ↦ gammaSchedule t • X₀ ω) + (fun ω ↦ betaSchedule t • Z ω)) = _
  rw [hind'.map_add_eq_map_conv_map₀ hX'.aemeasurable hZ'.aemeasurable, hX'.map_eq, hZ'.map_eq]

/-- Marginal law of `forwardOUMulti` started from a random initial sample
$\mathbf{X}_0 \sim \mu_0$ independent of the driving $d$-dimensional Brownian motion $\mathbf{B}$
(`\eqref{eq:Ornstein-Uhlenbeck}`, `\eqref{eq:Forward_Solution}`). -/
theorem hasLaw_forwardOUMulti_randomInit {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i : Fin d, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hX₀ : HasLaw X₀ μ₀ P)
    (hindXB : IndepFun X₀ (fun ω (i : Fin d) (t : ℝ≥0) ↦ B i t ω) P)
    (t : ℝ≥0) :
    HasLaw (fun ω ↦ forwardOUMulti (X₀ ω) B t ω)
      ((μ₀.map (fun x ↦ gammaSchedule t • x)) ∗
        multivariateGaussian 0 (betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have := hindB.isProbabilityMeasure
  let Φ : (Fin d → ℝ≥0 → ℝ) → EuclideanSpace ℝ (Fin d) := fun w ↦
    WithLp.toLp 2 fun i : Fin d ↦ riemannLimsupPathFunctional 0 t (w i)
  have hΦ_meas : Measurable Φ :=
    (WithLp.measurable_toLp 2 _).comp <|
      measurable_pi_iff.mpr fun i ↦
        (measurable_riemannLimsupPathFunctional 0 t).comp (measurable_pi_apply i)
  have hae_zero : (Φ ∘ fun ω i s ↦ B i s ω) =ᵐ[P] forwardOUMulti 0 B t := by
    filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ (hB i).cont] with ω hBc
    ext i
    exact riemannLimsupPathFunctional_eq_forwardOU1D 0 (B i) t (hBc i)
  have hind0 : IndepFun X₀ (forwardOUMulti 0 B t) P :=
    (hindXB.comp measurable_id hΦ_meas).congr (ae_of_all _ fun _ ↦ rfl) hae_zero
  have hm_smul : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ gammaSchedule t • x) :=
    (continuous_const_smul (gammaSchedule t)).measurable
  have hind' : IndepFun (fun ω ↦ gammaSchedule t • X₀ ω) (forwardOUMulti 0 B t) P :=
    hind0.comp hm_smul measurable_id
  have hX' : HasLaw (fun ω ↦ gammaSchedule t • X₀ ω) (μ₀.map (fun x ↦ gammaSchedule t • x)) P :=
    ⟨hm_smul.aemeasurable.comp_aemeasurable hX₀.aemeasurable, by
      rw [← hX₀.map_eq, AEMeasurable.map_map_of_aemeasurable hm_smul.aemeasurable hX₀.aemeasurable]
      rfl⟩
  have hN0 : HasLaw (forwardOUMulti 0 B t)
      (multivariateGaussian 0 (betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    simpa [smul_zero] using hasLaw_forwardOUMulti hB hindB 0 t
  have heq : (fun ω ↦ forwardOUMulti (X₀ ω) B t ω) =
      (fun ω ↦ gammaSchedule t • X₀ ω) + forwardOUMulti 0 B t :=
    funext fun ω ↦ forwardOUMulti_eq_smul_add_zero (X₀ ω) B t ω
  rw [heq]
  refine ⟨hX'.aemeasurable.add hN0.aemeasurable, ?_⟩
  rw [hind'.map_add_eq_map_conv_map₀ hX'.aemeasurable hN0.aemeasurable, hX'.map_eq, hN0.map_eq]

/-- Deterministic drift ODE solution (Section 2.1): $t \mapsto \gamma(t) x_0 = e^{-t} x_0$ solves
$\frac{\mathrm{d}}{\mathrm{d}t} y(t) = -y(t)$ in any real normed space `E`. -/
theorem hasDerivAt_forwardDriftODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gammaSchedule s • x₀) (-(gammaSchedule t • x₀)) t := by
  have hexp : HasDerivAt gammaSchedule (-gammaSchedule t) t := by
    simpa [gammaSchedule_def] using (hasDerivAt_neg t).exp
  simpa [neg_smul] using hexp.smul_const x₀

/-- Uniqueness of the deterministic drift ODE (Section 2.1): if $y(0) = x_0$ and
$\frac{\mathrm{d}}{\mathrm{d}t} y(t) = -y(t)$ for all $t \in \mathbb{R}$, then
$y(t) = \gamma(t) x_0 = e^{-t} x_0$. -/
theorem eq_gammaSchedule_smul_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {x₀ : E} (hy₀ : y 0 = x₀) (hy : ∀ t : ℝ, HasDerivAt y (-y t) t) (t : ℝ) :
    y t = gammaSchedule t • x₀ := by
  let z : ℝ → E := fun s ↦ Real.exp s • y s
  have hz : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    have h := (Real.hasDerivAt_exp s).smul (hy s)
    rwa [smul_neg, neg_add_cancel] at h
  have hconst : z t = z 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt) (fun s ↦ (hz s).deriv) t 0
  have hz0 : z 0 = x₀ := by simp [z, hy₀]
  rw [hz0] at hconst
  calc
    y t = Real.exp (-t) • (Real.exp t • y t) := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = gammaSchedule t • x₀ := by
      rw [gammaSchedule_apply]
      exact congrArg (Real.exp (-t) • ·) hconst

private lemma tendsto_coe_nnreal_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨b.toNNReal, fun _ ht ↦ le_trans (Real.le_coe_toNNReal b) (NNReal.coe_le_coe.mpr ht)⟩

/-- 1D asymptotic convergence in distribution (Section 2.1): the marginal law of
`forwardOU1D x₀ B t` converges weakly to $\mathcal{N}(0, 1)$ as $t \to \infty$. -/
theorem tendsto_probabilityMeasure_forwardOU1D_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (x₀ : ℝ) :
    Tendsto
      (fun t : ℝ≥0 ↦
        have hP := @HasLaw.isProbabilityMeasure _ _ _ _ _ _ _
          (instIsProbabilityMeasureGaussianReal _ _) (hasLaw_forwardOU1D hB x₀ t)
        have := (Measure.isProbabilityMeasure_map_iff
          (hasLaw_forwardOU1D hB x₀ t).aemeasurable).mpr hP
        (P.map (forwardOU1D x₀ B t)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hmean : Tendsto (fun t : ℝ≥0 ↦ gammaSchedule t * x₀) atTop (𝓝 0) := by
    simpa using (tendsto_gammaSchedule_atTop.comp tendsto_coe_nnreal_atTop).mul_const x₀
  have hvar :
      Tendsto (fun t : ℝ≥0 ↦ (⟨betaSchedule t ^ 2, sq_nonneg _⟩ : ℝ≥0)) atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    simpa using ((tendsto_betaSchedule_atTop.comp tendsto_coe_nnreal_atTop).pow 2)
  have hlim := (TauCeti.Probability.continuous_gaussianReal.tendsto (0, (1 : ℝ≥0))).comp
    (hmean.prodMk_nhds hvar)
  exact hlim.congr fun t ↦ Subtype.ext (hasLaw_forwardOU1D hB x₀ t).map_eq.symm

/-- Asymptotic convergence in distribution (Section 2.1) in $\mathbb{R}^d$: for any
$x_0 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$, the marginal law of
`forwardOUMulti x₀ B t` converges weakly to $\mathcal{N}(\mathbf{0}, \mathbf{I})$ as
$t \to \infty$. -/
theorem tendsto_probabilityMeasure_forwardOUMulti_atTop {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t : ℝ≥0 ↦
        have := (Measure.isProbabilityMeasure_map_iff
          (hasLaw_forwardOUMulti hB hindB x₀ t).aemeasurable).mpr hindB.isProbabilityMeasure
        (P.map (forwardOUMulti x₀ B t)).toProbabilityMeasure)
      atTop (𝓝 (stdGaussian (EuclideanSpace ℝ (Fin d))).toProbabilityMeasure) := by
  have := hindB.isProbabilityMeasure
  have hmean : Tendsto (fun t : ℝ≥0 ↦ gammaSchedule t • x₀) atTop (𝓝 0) := by
    simpa using (tendsto_gammaSchedule_atTop.comp tendsto_coe_nnreal_atTop).smul_const x₀
  have hcov :
      Tendsto (fun t : ℝ≥0 ↦
          (⟨betaSchedule t ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ),
            Matrix.PosSemidef.one.smul (sq_nonneg _)⟩ :
              {S : Matrix (Fin d) (Fin d) ℝ // S.PosSemidef}))
        atTop (𝓝 ⟨1, Matrix.PosSemidef.one⟩) := by
    rw [tendsto_subtype_rng]
    simpa using ((tendsto_betaSchedule_atTop.comp tendsto_coe_nnreal_atTop).pow 2).smul
      (tendsto_const_nhds (x := (1 : Matrix (Fin d) (Fin d) ℝ)))
  have hlim := ((TauCeti.Probability.continuous_multivariateGaussian (ι := Fin d)).tendsto
    (0, ⟨1, Matrix.PosSemidef.one⟩)).comp (hmean.prodMk_nhds hcov)
  have hstd : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (1 : Matrix (Fin d) (Fin d) ℝ)).toProbabilityMeasure =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).toProbabilityMeasure :=
    Subtype.ext multivariateGaussian_zero_one
  rw [← hstd]
  exact hlim.congr fun t ↦ Subtype.ext (hasLaw_forwardOUMulti hB hindB x₀ t).map_eq.symm

/-- Asymptotic convergence in distribution (Section 2.1) from a general random initial vector
$\mathbf{X}_0$: for any measurable $\mathbf{X}_0$ and $\mathbf{Z} \sim \mathcal{N}(\mathbf{0},
\mathbf{I})$, $\gamma(t)\mathbf{X}_0 + \beta(t)\mathbf{Z}$ converges in distribution to
$\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ as $t \to \infty$. -/
theorem tendstoInDistribution_forwardSolutionMulti_atTop {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : AEMeasurable X₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    TendstoInDistribution (fun (t : ℝ) ω ↦ gammaSchedule t • X₀ ω + betaSchedule t • Z ω)
      atTop Z (fun _ ↦ P) P := by
  have hm : ∀ t : ℝ, AEMeasurable (fun ω ↦ gammaSchedule t • X₀ ω + betaSchedule t • Z ω) P :=
    fun t ↦ (hX₀.const_smul (gammaSchedule t)).add (hZ.aemeasurable.const_smul (betaSchedule t))
  refine tendstoInDistribution_of_ae_tendsto hm hZ.aemeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1 : Tendsto (fun t : ℝ ↦ gammaSchedule t • X₀ ω) atTop (𝓝 0) := by
    simpa using tendsto_gammaSchedule_atTop.smul_const (X₀ ω)
  have h2 : Tendsto (fun t : ℝ ↦ betaSchedule t • Z ω) atTop (𝓝 (Z ω)) := by
    simpa using tendsto_betaSchedule_atTop.smul_const (Z ω)
  simpa using h1.add h2

/-- Asymptotic convergence in distribution (Section 2.1) for the pathwise $d$-dimensional
Ornstein--Uhlenbeck process `forwardOUMulti (X₀ ω) B t ω` started from an arbitrary measurable
random initial sample $\mathbf{X}_0$: as $t \to \infty$, its marginal law converges weakly to
$\mathcal{N}(\mathbf{0}, \mathbf{I})$. -/
theorem tendstoInDistribution_forwardOUMulti_randomInit_atTop {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i : Fin d, IsBrownianReal (B i) P)
    (hindB : iIndepFun (fun i ω t ↦ B i t ω) P)
    {X₀ Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : AEMeasurable X₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    TendstoInDistribution (fun (t : ℝ≥0) ω ↦ forwardOUMulti (X₀ ω) B t ω)
      atTop Z (fun _ ↦ P) P := by
  have hm0 : ∀ t : ℝ≥0, AEMeasurable (forwardOUMulti 0 B t) P :=
    fun t ↦ (hasLaw_forwardOUMulti hB hindB 0 t).aemeasurable
  have hmY : ∀ t : ℝ≥0, AEMeasurable (fun ω ↦ forwardOUMulti (X₀ ω) B t ω) P := fun t ↦ by
    have heq : (fun ω ↦ forwardOUMulti (X₀ ω) B t ω) =
        fun ω ↦ gammaSchedule t • X₀ ω + forwardOUMulti 0 B t ω :=
      funext fun ω ↦ forwardOUMulti_eq_smul_add_zero (X₀ ω) B t ω
    rw [heq]
    exact (hX₀.const_smul (gammaSchedule t)).add (hm0 t)
  have h0_td : TendstoInDistribution (forwardOUMulti 0 B) atTop Z (fun _ ↦ P) P := by
    have hZ_pm : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    refine ⟨hm0, hZ.aemeasurable, ?_⟩
    have hZ_eq : (⟨P.map Z, hZ_pm⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).toProbabilityMeasure :=
      Subtype.ext hZ.map_eq
    rw [hZ_eq]
    refine (tendsto_probabilityMeasure_forwardOUMulti_atTop hB hindB 0).congr fun t ↦ ?_
    exact Subtype.ext rfl
  have hsub_eq : ((fun (t : ℝ≥0) ω ↦ forwardOUMulti (X₀ ω) B t ω) - forwardOUMulti 0 B) =
      fun (t : ℝ≥0) ω ↦ gammaSchedule t • X₀ ω := by
    funext t ω
    change forwardOUMulti (X₀ ω) B t ω - forwardOUMulti 0 B t ω = gammaSchedule t • X₀ ω
    rw [forwardOUMulti_eq_smul_add_zero (X₀ ω) B t ω, add_sub_cancel_right]
  have hsub_meas : TendstoInMeasure P
      ((fun (t : ℝ≥0) ω ↦ forwardOUMulti (X₀ ω) B t ω) - forwardOUMulti 0 B) atTop 0 := by
    rw [hsub_eq]
    refine tendstoInMeasure_of_tendsto_ae_filter
      (fun t ↦ (hX₀.const_smul (gammaSchedule t)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    simpa using (tendsto_gammaSchedule_atTop.comp tendsto_coe_nnreal_atTop).smul_const (X₀ ω)
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (t : ℝ≥0) ω ↦ forwardOUMulti (X₀ ω) B t ω) Z h0_td hsub_meas hmY

end ForwardOrnsteinUhlenbeck

end Papers.arxiv_2412_10948
