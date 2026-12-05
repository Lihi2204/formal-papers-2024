module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08806.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Posterior Concentration and Predictive Indistinguishability Bounds

General high-probability, expectation, Kullback–Leibler, and shrinking-temperature predictive
bounds under standard Lean axioms for power posteriors and generalized Bayesian (Gibbs)
posteriors, formalizing Sections 3 and 4 and Appendix A of McLatchie, Fong, Frazier, and Knoblauch
(`arXiv:2408.08806`).

## Main declarations

* `Papers.arxiv_2408_08806.IsPredictiveModelFamily`,
  `Papers.arxiv_2408_08806.IsLocalHellingerLipschitz`: jointly measurable normalized predictive
  density families $f_\theta(\cdot \mid y)$ over a $\sigma$-finite reference measure $\lambda$ and
  the local squared-Hellinger Lipschitz condition around $\theta^\star$ with radius-indexed modulus
  $M_r > 0$.
* `Papers.arxiv_2408_08806.HasPosteriorConcentration`: posterior concentration around
  $\theta^\star$ at scale $K \ge M_{\varepsilon_n}^{-1/2}$ together with plug-in convergence of
  $\hat{\theta}_n$ at rate $\nu_n / M_{\nu_n}^{1/2}$ over a compact positive temperature interval
  $[\underline{\tau}, \overline{\tau}]$.
* `Papers.arxiv_2408_08806.lemma_tvd`, `Papers.arxiv_2408_08806.lemma_tvd_uniform`,
  `Papers.arxiv_2408_08806.lemma_tvd_expectation`: high-probability plug-in-to-posterior
  predictive total-variation bound, its uniform-over-$\tau \in [\underline{\tau}, \overline{\tau}]$
  vanishing corollary, and the expected oracle-to-posterior predictive total-variation bound.
* `Papers.arxiv_2408_08806.lintegral_sq_eq_top_of_eq_top_pos`,
  `Papers.arxiv_2408_08806.lintegral_sub_sq_eq_top_of_eq_top_pos`,
  `Papers.arxiv_2408_08806.IsLocalKLLipschitz`,
  `Papers.arxiv_2408_08806.HasKLPosteriorConcentration`,
  `Papers.arxiv_2408_08806.lemma_kl`: divergence of the second moment and centered second moment
  of cross-validation temperature selection whenever $\mathbb{P}(\tau_{\mathrm{CV}}^\star = \infty)
  > 0$, and finiteness together with the $\varepsilon_n^2 + \exp(-C n \tau \varepsilon_n^2) + o(1)$
  upper bound for the predictive Kullback–Leibler divergence.
* `Papers.arxiv_2408_08806.klvNeighborhood`, `Papers.arxiv_2408_08806.HasUniformLossDecay`,
  `Papers.arxiv_2408_08806.HasPriorKLVNeighborhoodMass`,
  `Papers.arxiv_2408_08806.lemma_partition_lower_bound_nonasymptotic`,
  `Papers.arxiv_2408_08806.lemma_extra1`, `Papers.arxiv_2408_08806.lemma_extra_conv`,
  `Papers.arxiv_2408_08806.shrinking_temp_predictive_tvd_bound`,
  `Papers.arxiv_2408_08806.shrinking_temp_predictive_tvd_expectation`: shrinking-temperature
  partition lower bound, Gibbs posterior concentration at rate
  $\varepsilon_n = \max(s_n, t_n^{1/2})$, and predictive total-variation convergence in probability
  and expectation when $\tau_n \to 0$ with $n \tau_n \varepsilon_n^2 \to \infty$.

## Source correspondence

* `tex/body.tex` (arXiv:2408.08806):
  Section 3.1 (Assumption 1 `\label{ass:lipz}`, Assumption 2 `\label{ass:concentration}`, Lemma 1
  `\label{lemma:tvd}` and uniform-in-$\tau$ remark), Section 3.3 (generalized Bayes extension), and
  Section 4 (`\label{eq:tau-loss-cv}` infinite-variance observation and Lemma 2 `\label{lemma:kl}`).
* `tex/supp.tex` (arXiv:2408.08806):
  Section A.2 (proofs of Lemmas 1 and 2, lines 28–156) and Section A.3 (Lemma 3
  `\label{lemma:tvd-expectation}`, Assumption 3 `\label{ass:concentration_alt1}`, Assumption 4
  `\label{ass:concentration_alt2}`, Lemma 4 `\label{lem:extra1}`, Lemma 5 `\label{lem:extra_conv}`,
  and shrinking-temperature predictive consequences, lines 158–350).

## Formalization Notes

* In Assumption 2 (`body.tex` line 90), the side condition $M_{\nu_n} \ll \nu_n$ would force
  $M_{\nu_n} \to 0$ as $\nu_n \to 0$, whereas positive Fisher information keeps $M_\varepsilon$
  bounded away from zero; the proof (`supp.tex` lines 52–54, 71–85) instead requires the rescaled
  radii $\varepsilon_n / M_{\varepsilon_n}^{1/2}$ and $\nu_n / M_{\nu_n}^{1/2}$ to lie within the
  local Lipschitz radius $\varepsilon_0$ of Assumption 1 (with $M(r / M_r^{1/2}) \le M_r$, which
  holds automatically for constant $M_0$ or radius-monotone $M \ge 1$) and evaluates posterior
  concentration at $K = M_{\varepsilon_n}^{-1/2}$.
* Lemma 2 (`body.tex` lines 153–159) cites Assumption 2 alone, whereas its proof (`supp.tex`
  `eq:kl-set`, line 106) uses posterior concentration on Kullback–Leibler balls
  $\{\theta : D_{\mathrm{KL}}(f_{\theta^\star} \Vert f_\theta) \le \varepsilon_n^2\}$. We formalize
  both `HasKLPosteriorConcentration` and its derivation from `IsLocalKLLipschitz` together with
  `HasPosteriorConcentration`.
* In Section A.3 (`supp.tex` lines 207–212, 227–343), Assumption 3 is invoked at radius
  $K \varepsilon_n \ge s_n$ in Lemma 5 (following Syring and Martin, 2023), and in Lemma 4 the
  fluctuation event for $L_n(\theta^\star) - L_n(\theta)$ at scale $t_n / 2$ avoids dividing by
  $V(\theta^\star, \theta)^{1/2}$ at $\theta = \theta^\star$ and gives the non-asymptotic Chebyshev
  bound $8 / (n t_n)$, which is bounded by $2 (n \tau_n t_n)^{-1}$ once $\tau_n \le 1/4$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_08806

/-! ### Private probability and asymptotic helpers -/

private lemma measureReal_compl_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by rw [measureReal_compl hs, probReal_univ]
private lemma probReal_inter_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {a b : ℝ} (ha : 1 - a ≤ μ.real E₁) (hb : 1 - b ≤ μ.real E₂) :
    1 - (a + b) ≤ μ.real (E₁ ∩ E₂) := by
  have hc₁ : μ.real E₁ᶜ ≤ a := by rw [measureReal_compl_prob μ hE₁]; linarith
  have hc₂ : μ.real E₂ᶜ ≤ b := by rw [measureReal_compl_prob μ hE₂]; linarith
  have hunion : μ.real (E₁ ∩ E₂)ᶜ ≤ a + b := by
    rw [compl_inter]; exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add hc₁ hc₂)
  rw [measureReal_compl_prob μ (hE₁.inter hE₂)] at hunion; linarith
private lemma tendsto_exp_neg_const_mul_atTop {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : Tendsto g atTop atTop) : Tendsto (fun n : ℕ ↦ Real.exp (-(c * g n))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hc hg))
private lemma integral_le_add_compl_of_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg_le1 : ∀ ω, g ω ≤ 1) {b : ℝ} (hb_nn : 0 ≤ b) :
    Integrable g μ ∧ ∫ ω, g ω ∂μ ≤ b + μ.real {ω | g ω ≤ b}ᶜ := by
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn ω)]; exact hg_le1 ω)
  refine ⟨hg_int, ?_⟩
  let E : Set Ω := {ω | g ω ≤ b}
  have hE : MeasurableSet E := measurableSet_le hg_meas measurable_const
  have hPE_le1 : μ.real E ≤ 1 := by simp
  have h1 : ∫ ω in E, g ω ∂μ ≤ b := (integral_mono_ae hg_int.integrableOn (integrable_const _)
    (by filter_upwards [ae_restrict_mem hE] with _ h; exact h)).trans
    (by rw [setIntegral_const, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hPE_le1 hb_nn).trans_eq (one_mul b))
  have h2 : ∫ ω in Eᶜ, g ω ∂μ ≤ μ.real Eᶜ := (integral_mono_ae hg_int.integrableOn
    (integrable_const _) (ae_of_all _ hg_le1)).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_one])
  rw [← integral_add_compl hE hg_int]; linarith

/-! ### Statistical predictive families, Assumption 1, and kernel measurability helpers -/

section PredictiveFamilyAndLipschitz
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]
/-- Data-indexed family of conditional predictive densities $f_{n, y, \theta}(x) =
f_\theta(x \mid y)$ over a reference measure `lam`, requiring joint measurability on
`Yn n × Θ × X`, pointwise nonnegativity, and unit `lam`-integral for every `n`, `y`, and `θ`. -/
structure IsPredictiveModelFamily (lam : Measure X) (f : ∀ n : ℕ, Yn n → Θ → X → ℝ) : Prop where
  /-- Joint measurability of `(y, θ, x) ↦ f n y θ x`. -/
  measurable_joint : ∀ n : ℕ, Measurable fun p : Yn n × Θ × X ↦ f n p.1 p.2.1 p.2.2
  /-- Nonnegativity of predictive densities. -/ nonneg : ∀ n y θ x, 0 ≤ f n y θ x
  /-- Unit normalization wrt `lam`. -/ integral_eq_one : ∀ n y θ, ∫ x, f n y θ x ∂lam = 1
/-- Characterization of `IsPredictiveModelFamily`. -/
@[simp, grind =] theorem isPredictiveModelFamily_iff {lam : Measure X}
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} :
    IsPredictiveModelFamily lam f ↔
      (∀ n : ℕ, Measurable fun p : Yn n × Θ × X ↦ f n p.1 p.2.1 p.2.2) ∧
      (∀ (n : ℕ) (y : Yn n) (θ : Θ) (x : X), 0 ≤ f n y θ x) ∧
      (∀ (n : ℕ) (y : Yn n) (θ : Θ), ∫ x, f n y θ x ∂lam = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
/-- Observation-independent statistical model constructor for `IsPredictiveModelFamily`. -/
theorem IsPredictiveModelFamily.of_statModel {lam : Measure X} {f₀ : Θ → X → ℝ}
    (hf_meas : Measurable (Function.uncurry f₀)) (hf_nn : ∀ θ x, 0 ≤ f₀ θ x)
    (hf_int1 : ∀ θ, ∫ x, f₀ θ x ∂lam = 1) :
    IsPredictiveModelFamily (Yn := Yn) lam (fun _ _ ↦ f₀) :=
  ⟨fun _ ↦ hf_meas.comp measurable_snd, fun _ _ ↦ hf_nn, fun _ _ ↦ hf_int1⟩
/-- For any fixed `n` and `y`, `(θ, x) ↦ f n y θ x` is jointly measurable on `Θ × X`. -/
theorem IsPredictiveModelFamily.measurable_uncurry {lam : Measure X}
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} (hf : IsPredictiveModelFamily lam f) (n : ℕ) (y : Yn n) :
    Measurable (Function.uncurry (f n y)) :=
  (hf.measurable_joint n).comp (measurable_const.prodMk measurable_id)
/-- Under `IsPredictiveModelFamily`, every `modelMeasure lam (f n y) θ` is a probability measure. -/
theorem IsPredictiveModelFamily.isProbabilityMeasure_modelMeasure {lam : Measure X}
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} (hf : IsPredictiveModelFamily lam f)
    (n : ℕ) (y : Yn n) (θ : Θ) : IsProbabilityMeasure (modelMeasure lam (f n y) θ) :=
  Papers.arxiv_2408_08806.isProbabilityMeasure_modelMeasure
    (ae_of_all _ (hf.nonneg n y θ)) (hf.integral_eq_one n y θ)
/-- Under `IsPredictiveModelFamily` over an `s`-finite reference measure `lam`, `predictiveMeasure`
is a probability measure for every probability mixing measure `Q` on `Θ`. -/
theorem IsPredictiveModelFamily.isProbabilityMeasure_predictiveMeasure {lam : Measure X}
    [SFinite lam] {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} (hf : IsPredictiveModelFamily lam f)
    (n : ℕ) (y : Yn n) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (predictiveMeasure lam (f n y) Q) :=
  Papers.arxiv_2408_08806.isProbabilityMeasure_predictiveMeasure Q
    (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y)
/-- Measurability of a centered Gibbs posterior map `y ↦ centeredGibbsPosterior π n τ (Ln y) θStar`
from joint measurability of `(y, θ) ↦ Ln y θ - Ln y θStar` over an `s`-finite prior `π`. -/
theorem measurable_centeredGibbsPosterior {Y : Type*} [MeasurableSpace Y] (π : Measure Θ)
    [SFinite π] (n : ℕ) (τ : ℝ) {Ln : Y → Θ → ℝ} (θStar : Θ)
    (hL : Measurable fun p : Y × Θ ↦ Ln p.1 p.2 - Ln p.1 θStar) :
    Measurable fun y : Y ↦ centeredGibbsPosterior π n τ (Ln y) θStar := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hexp : Measurable fun p : Y × Θ ↦
      Real.exp ((n : ℝ) * τ * (Ln p.1 p.2 - Ln p.1 θStar)) := by fun_prop
  have hZ : Measurable fun y : Y ↦ centeredGibbsPartition π n τ (Ln y) θStar := by
    rw [funext fun y ↦ centeredGibbsPartition_def π n τ (Ln y) θStar]
    exact (StronglyMeasurable.integral_prod_right' hexp.stronglyMeasurable).measurable
  have hd : Measurable fun p : Y × Θ ↦ ENNReal.ofReal
      (Real.exp ((n : ℝ) * τ * (Ln p.1 p.2 - Ln p.1 θStar)) /
        centeredGibbsPartition π n τ (Ln p.1) θStar) :=
    (hexp.div (hZ.comp measurable_fst)).ennreal_ofReal
  have heq : (fun y : Y ↦ centeredGibbsPosterior π n τ (Ln y) θStar s) =
      fun y : Y ↦ ∫⁻ θ in s, ENNReal.ofReal
        (Real.exp ((n : ℝ) * τ * (Ln y θ - Ln y θStar)) /
          centeredGibbsPartition π n τ (Ln y) θStar) ∂π := by
    ext y; rw [centeredGibbsPosterior_eq_withDensity, withDensity_apply _ hs]
  rw [heq]; exact hd.lintegral_prod_right'
/-- Measurability of `(y, x) ↦ predictiveDensity (f n y) (πY y) x` when `f` is a predictive model
family and `πY : Yn n → Measure Θ` is a measurable family of probability measures. -/
theorem IsPredictiveModelFamily.measurable_predictiveDensity_joint {lam : Measure X}
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} (hf : IsPredictiveModelFamily lam f) (n : ℕ)
    {πY : Yn n → Measure Θ} (hπ_meas : Measurable πY)
    (hπ_prob : ∀ y : Yn n, IsProbabilityMeasure (πY y)) :
    Measurable fun p : Yn n × X ↦ predictiveDensity (f n p.1) (πY p.1) p.2 := by
  let κ₀ : Kernel (Yn n) Θ := ⟨πY, hπ_meas⟩; have : IsMarkovKernel κ₀ := ⟨fun y ↦ hπ_prob y⟩
  let η : Kernel (Yn n × X) Θ := κ₀.comap Prod.fst measurable_fst
  let g : (Yn n × X) → Θ → ℝ := fun p θ ↦ f n p.1 θ p.2
  have hg : Measurable (Function.uncurry g) := (hf.measurable_joint n).comp
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have hsm := StronglyMeasurable.integral_kernel_prod_right (κ := η) hg.stronglyMeasurable
  rw [funext fun p : Yn n × X ↦ predictiveDensity_apply (f n p.1) (πY p.1) p.2]
  exact hsm.measurable
/-- Measurability of `y ↦ predictiveTvDist (modelMeasure lam (f n y) θStar)
(predictiveMeasure lam (f n y) (πY y))` for a measurable family of probability posteriors `πY`. -/
theorem IsPredictiveModelFamily.measurable_predictiveTvDist_predictiveMeasure {lam : Measure X}
    [SFinite lam] {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} (hf : IsPredictiveModelFamily lam f)
    (n : ℕ) (θStar : Θ) {πY : Yn n → Measure Θ} (hπ_meas : Measurable πY)
    (hπ_prob : ∀ y : Yn n, IsProbabilityMeasure (πY y)) :
    Measurable fun y : Yn n ↦ predictiveTvDist (modelMeasure lam (f n y) θStar)
      (predictiveMeasure lam (f n y) (πY y)) := by
  have hp_meas := hf.measurable_predictiveDensity_joint n hπ_meas hπ_prob
  have hfStar_meas : Measurable fun p : Yn n × X ↦ f n p.1 θStar p.2 :=
    (hf.measurable_joint n).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have heq : (fun y : Yn n ↦ predictiveTvDist (modelMeasure lam (f n y) θStar)
        (predictiveMeasure lam (f n y) (πY y))) =
      fun y : Yn n ↦ (1 / 2 : ℝ) *
        ∫ x, |f n y θStar x - predictiveDensity (f n y) (πY y) x| ∂lam := by
    ext y; have := hπ_prob y; rw [modelMeasure_def, predictiveMeasure_def]
    exact predictiveTvDist_withDensity_ofReal
      (integrable_of_integral_eq_one (hf.integral_eq_one n y θStar))
      (integrable_predictiveDensity (πY y) (hf.measurable_uncurry n y)
        (hf.nonneg n y) (hf.integral_eq_one n y))
      (ae_of_all _ (hf.nonneg n y θStar))
      (ae_of_all _ fun x ↦ predictiveDensity_nonneg (πY y) (hf.nonneg n y · x))
  rw [heq]
  have hsub : Measurable fun p : Yn n × X ↦
      |f n p.1 θStar p.2 - predictiveDensity (f n p.1) (πY p.1) p.2| := by fun_prop
  exact measurable_const.mul
    (StronglyMeasurable.integral_prod_right' hsub.stronglyMeasurable).measurable
end PredictiveFamilyAndLipschitz

section LocalHellingerLipschitz
variable {Θ X : Type*} [MeasurableSpace X] {Yn : ℕ → Type*}
/-- Local squared-Hellinger Lipschitz condition around `θStar` with local radius `ε₀ > 0` and
radius-indexed positive modulus `M : ℝ → ℝ`: for every `0 < r ≤ ε₀`, `0 < M r` and every parameter
`θ` with $d(\theta, \theta^\star) \le r$ satisfies
$\int (\sqrt{f_\theta(x \mid y)} - \sqrt{f_{\theta^\star}(x \mid y)})^2\,\mathrm{d}\lambda(x) \le
M_r\,d(\theta, \theta^\star)^2$ uniformly in `n` and `y`. -/
structure IsLocalHellingerLipschitz (lam : Measure X) (f : ∀ n : ℕ, Yn n → Θ → X → ℝ)
    (d : Θ → Θ → ℝ) (θStar : Θ) (ε₀ : ℝ) (M : ℝ → ℝ) : Prop where
  /-- Strict positivity of `ε₀`. -/ ε₀_pos : 0 < ε₀
  /-- Strict positivity of `M r` for `0 < r ≤ ε₀`. -/ M_pos : ∀ {r : ℝ}, 0 < r → r ≤ ε₀ → 0 < M r
  /-- Uniform local quadratic Hellinger bound within divergence radius `r`. -/
  sq_hellinger_integral_le :
    ∀ {r : ℝ}, 0 < r → r ≤ ε₀ → ∀ (n : ℕ) (y : Yn n) {θ : Θ}, d θ θStar ≤ r →
      ∫ x, (√(f n y θ x) - √(f n y θStar x)) ^ 2 ∂lam ≤ M r * d θ θStar ^ 2
/-- Characterization of `IsLocalHellingerLipschitz`. -/
@[simp, grind =] theorem isLocalHellingerLipschitz_iff {lam : Measure X}
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ : ℝ} {M : ℝ → ℝ} :
    IsLocalHellingerLipschitz lam f d θStar ε₀ M ↔
      0 < ε₀ ∧ (∀ ⦃r : ℝ⦄, 0 < r → r ≤ ε₀ → 0 < M r) ∧
      (∀ ⦃r : ℝ⦄, 0 < r → r ≤ ε₀ → ∀ (n : ℕ) (y : Yn n) ⦃θ : Θ⦄, d θ θStar ≤ r →
        ∫ x, (√(f n y θ x) - √(f n y θStar x)) ^ 2 ∂lam ≤ M r * d θ θStar ^ 2) :=
  ⟨fun h ↦ ⟨h.1, fun _ hr1 hr2 ↦ h.2 hr1 hr2, fun _ hr1 hr2 n y _ hθ ↦ h.3 hr1 hr2 n y hθ⟩,
    fun h ↦ ⟨h.1, fun hr1 hr2 ↦ h.2.1 hr1 hr2, fun hr1 hr2 n y _ hθ ↦ h.2.2 hr1 hr2 n y hθ⟩⟩
/-- Constructor for `IsLocalHellingerLipschitz` with a constant modulus `M := fun _ ↦ M₀`. -/
theorem IsLocalHellingerLipschitz.of_const {lam : Measure X} {f : ∀ n : ℕ, Yn n → Θ → X → ℝ}
    {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ M₀ : ℝ} (hε₀ : 0 < ε₀) (hM₀ : 0 < M₀)
    (hb : ∀ (n : ℕ) (y : Yn n) {θ : Θ}, d θ θStar ≤ ε₀ →
      ∫ x, (√(f n y θ x) - √(f n y θStar x)) ^ 2 ∂lam ≤ M₀ * d θ θStar ^ 2) :
    IsLocalHellingerLipschitz lam f d θStar ε₀ (fun _ ↦ M₀) :=
  ⟨hε₀, fun _ _ ↦ hM₀, fun _ hr2 n y _ hθ ↦ hb n y (hθ.trans hr2)⟩
/-- Normalized squared Hellinger consequence of `IsLocalHellingerLipschitz`: for `0 < r ≤ ε₀` and
`d θ θStar ≤ r`, `predictiveHellingerSq P_⋆ P_θ ≤ (1 / 2) * M r * d θ θStar ^ 2`. -/
theorem IsLocalHellingerLipschitz.predictiveHellingerSq_le [MeasurableSpace Θ]
    [∀ n, MeasurableSpace (Yn n)] {lam : Measure X} [SigmaFinite lam]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ : ℝ} {M : ℝ → ℝ}
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ M) (hf : IsPredictiveModelFamily lam f)
    {r : ℝ} (hr0 : 0 < r) (hrε : r ≤ ε₀) (n : ℕ) (y : Yn n) {θ : Θ} (hθ : d θ θStar ≤ r) :
    predictiveHellingerSq (modelMeasure lam (f n y) θStar) (modelMeasure lam (f n y) θ) ≤
      (1 / 2 : ℝ) * M r * d θ θStar ^ 2 := by
  have hf_unc := hf.measurable_uncurry n y
  have hfθ : Measurable (f n y θ) := hf_unc.comp (measurable_const.prodMk measurable_id)
  have hfStar : Measurable (f n y θStar) := hf_unc.comp (measurable_const.prodMk measurable_id)
  rw [predictiveHellingerSq_comm, modelMeasure_def, modelMeasure_def,
    show (fun x ↦ ENNReal.ofReal (f n y θ x)) = ENNReal.ofReal ∘ f n y θ from rfl,
    show (fun x ↦ ENNReal.ofReal (f n y θStar x)) = ENNReal.ofReal ∘ f n y θStar from rfl,
    predictiveHellingerSq_withDensity_ofReal hfθ.aemeasurable hfStar.aemeasurable
      (ae_of_all _ (hf.nonneg n y θ)) (ae_of_all _ (hf.nonneg n y θStar)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip.sq_hellinger_integral_le hr0 hrε n y hθ) (by positivity)
/-- Pointwise Le Cam consequence of `IsLocalHellingerLipschitz`: for `0 < r ≤ ε₀` and
`0 ≤ d θ θStar ≤ r`, `predictiveTvDist P_⋆ P_θ ≤ √(M r) * d θ θStar`. -/
theorem IsLocalHellingerLipschitz.predictiveTvDist_le [MeasurableSpace Θ]
    [∀ n, MeasurableSpace (Yn n)] {lam : Measure X} [SigmaFinite lam]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ : ℝ} {M : ℝ → ℝ}
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ M) (hf : IsPredictiveModelFamily lam f)
    {r : ℝ} (hr0 : 0 < r) (hrε : r ≤ ε₀) (n : ℕ) (y : Yn n) {θ : Θ}
    (hd_nn : 0 ≤ d θ θStar) (hθ : d θ θStar ≤ r) :
    predictiveTvDist (modelMeasure lam (f n y) θStar) (modelMeasure lam (f n y) θ) ≤
      √(M r) * d θ θStar := by
  have hsq : predictiveTvDist (modelMeasure lam (f n y) θ)
      (modelMeasure lam (f n y) θStar) ^ 2 ≤ (√(M r) * d θ θStar) ^ 2 := by
    rw [modelMeasure_def, modelMeasure_def, mul_pow, Real.sq_sqrt (hlip.M_pos hr0 hrε).le]
    exact (predictiveTvDist_withDensity_ofReal_sq_le
      (ae_of_all _ (hf.nonneg n y θ)) (ae_of_all _ (hf.nonneg n y θStar))
      (hf.integral_eq_one n y θ) (hf.integral_eq_one n y θStar)).trans
      (hlip.sq_hellinger_integral_le hr0 hrε n y hθ)
  rw [predictiveTvDist_comm, ← Real.sqrt_sq (predictiveTvDist_nonneg _ _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hd_nn)]
  exact Real.sqrt_le_sqrt hsq
end LocalHellingerLipschitz

/-! ### Assumption 2, Lemma 1 (high-probability TV bound), and Lemma 3 (expectation TV bound) -/

section PosteriorConcentrationAndTVBound
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]

/-- Posterior concentration and plug-in estimation rate around `θStar` on a compact positive
temperature interval `[τMin, τMax]`, incorporating compatibility of the rescaled radii
$\varepsilon_n / \sqrt{M_{\varepsilon_n}}$ and $\nu_n / \sqrt{M_{\nu_n}}$ with the local Lipschitz
radius `ε₀` and posterior concentration for all $K \ge K_0$ with $K_0 \le M_{\varepsilon_n}^{-1/2}$.
-/
structure HasPosteriorConcentration (P : ∀ n : ℕ, Measure (Yn n))
    (πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ) (θHat : ∀ n : ℕ, Yn n → Θ)
    (d : Θ → Θ → ℝ) (θStar : Θ) (τMin τMax ε₀ : ℝ) (M : ℝ → ℝ) (C : ℝ)
    (ε ν : ℕ → ℝ) : Prop where
  /-- Strict positivity of `τMin`. -/ τMin_pos : 0 < τMin
  /-- Nonemptiness of `[τMin, τMax]`. -/ τMin_le_τMax : τMin ≤ τMax
  /-- Strict positivity of `C`. -/ C_pos : 0 < C
  /-- Measurability of `θ ↦ d θ θStar`. -/ measurable_dist : Measurable fun θ ↦ d θ θStar
  /-- Measurability of `y ↦ πPost n τ y` for `1 ≤ n` and `τ ∈ [τMin, τMax]`. -/
  measurable_posterior : ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax → Measurable (πPost n τ)
  /-- Every posterior `πPost n τ y` for `1 ≤ n` and `τ ∈ [τMin, τMax]` is a probability measure. -/
  isProbabilityMeasure_posterior :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax → ∀ y : Yn n,
      IsProbabilityMeasure (πPost n τ y)
  /-- Measurability of `y ↦ d (θHat n y) θStar` for `1 ≤ n`. -/
  measurable_estimator_dist : ∀ {n : ℕ}, 1 ≤ n → Measurable fun y : Yn n ↦ d (θHat n y) θStar
  /-- Strict positivity of `ε n`. -/ ε_pos : ∀ n : ℕ, 0 < ε n
  /-- Vanishing of `ε n → 0`. -/ tendsto_ε : Tendsto ε atTop (nhds 0)
  /-- Divergence of `n * ε n ^ 2 / M (ε n) → ∞`. -/
  tendsto_effective_rate : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2 / M (ε n)) atTop atTop
  /-- Positivity of `M (ε n)` for `1 ≤ n`. -/ M_ε_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < M (ε n)
  /-- Inclusion of `ε n / √(M (ε n))` in `(0, ε₀]` for `1 ≤ n`. -/
  rescaled_ε_le : ∀ {n : ℕ}, 1 ≤ n → ε n / √(M (ε n)) ≤ ε₀
  /-- Modulus compatibility `M (ε n / √(M (ε n))) ≤ M (ε n)` for `1 ≤ n`. -/
  M_rescaled_ε_le : ∀ {n : ℕ}, 1 ≤ n → M (ε n / √(M (ε n))) ≤ M (ε n)
  /-- Exponential posterior tail concentration for `K ≥ K₀` with `K₀ ≤ (√(M (ε n)))⁻¹`. -/
  posterior_tail :
    ∃ K₀ > 0, (∀ {n : ℕ}, 1 ≤ n → K₀ ≤ (√(M (ε n)))⁻¹) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax → ∀ {K : ℝ}, K₀ ≤ K →
        1 - Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 * K ^ 2) ≤
          (P n).real {y | (πPost n τ y).real (paramBall d θStar (K * ε n))ᶜ ≤
            Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 * K ^ 2)}
  /-- Nonnegativity of `ν n`. -/ ν_nonneg : ∀ n : ℕ, 0 ≤ ν n
  /-- Vanishing of `ν n → 0`. -/ tendsto_ν : Tendsto ν atTop (nhds 0)
  /-- Positivity of `M (ν n)` for `1 ≤ n`. -/ M_ν_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < M (ν n)
  /-- Inclusion of `ν n / √(M (ν n))` in `[0, ε₀]` for `1 ≤ n`. -/
  rescaled_ν_le : ∀ {n : ℕ}, 1 ≤ n → ν n / √(M (ν n)) ≤ ε₀
  /-- Modulus compatibility `M (ν n / √(M (ν n))) ≤ M (ν n)` for `1 ≤ n`. -/
  M_rescaled_ν_le : ∀ {n : ℕ}, 1 ≤ n → M (ν n / √(M (ν n))) ≤ M (ν n)
  /-- High-probability convergence of `θHat n` at rate `ν n / √(M (ν n))`. -/
  plugin_bound :
    ∀ {n : ℕ}, 1 ≤ n → 1 - ν n ≤ (P n).real {y | d (θHat n y) θStar ≤ ν n / √(M (ν n))}
/-- Measurability of `y ↦ (πPost n τ y).real (paramBall d θStar r)ᶜ` under
`HasPosteriorConcentration`. -/
theorem HasPosteriorConcentration.measurable_posterior_compl_paramBall
    {P : ∀ n : ℕ, Measure (Yn n)} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θHat : ∀ n : ℕ, Yn n → Θ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τMin τMax ε₀ : ℝ} {M : ℝ → ℝ} {C : ℝ} {ε ν : ℕ → ℝ}
    (hconc : HasPosteriorConcentration P πPost θHat d θStar τMin τMax ε₀ M C ε ν)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ∈ Icc τMin τMax) (r : ℝ) :
    Measurable fun y : Yn n ↦ (πPost n τ y).real (paramBall d θStar r)ᶜ := by
  let κ : Kernel (Yn n) Θ := ⟨πPost n τ, hconc.measurable_posterior hn hτ⟩
  exact (κ.measurable_coe (measurableSet_paramBall hconc.measurable_dist r).compl).ennreal_toReal
/-- Specialization of `HasPosteriorConcentration.posterior_tail` at `K = (√(M (ε n)))⁻¹`, yielding
posterior tail probability at most `exp (-C * n * τ * ε n ^ 2 / M (ε n))` outside
`paramBall d θStar (ε n / √(M (ε n)))`. -/
theorem HasPosteriorConcentration.posterior_tail_rescaled
    {P : ∀ n : ℕ, Measure (Yn n)} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θHat : ∀ n : ℕ, Yn n → Θ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τMin τMax ε₀ : ℝ} {M : ℝ → ℝ} {C : ℝ} {ε ν : ℕ → ℝ}
    (hconc : HasPosteriorConcentration P πPost θHat d θStar τMin τMax ε₀ M C ε ν)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ∈ Icc τMin τMax) :
    1 - Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n)) ≤
      (P n).real {y | (πPost n τ y).real (paramBall d θStar (ε n / √(M (ε n))))ᶜ ≤
        Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))} := by
  rcases hconc.posterior_tail with ⟨K₀, _, hK₀_le, htail⟩
  have hrad : (√(M (ε n)))⁻¹ * ε n = ε n / √(M (ε n)) := inv_mul_eq_div _ _
  have hexp : -C * (n : ℝ) * τ * ε n ^ 2 * ((√(M (ε n)))⁻¹) ^ 2 =
      -C * (n : ℝ) * τ * ε n ^ 2 / M (ε n) := by
    rw [inv_pow, Real.sq_sqrt (hconc.M_ε_pos hn).le, div_eq_mul_inv]
  simpa only [hrad, hexp] using htail hn hτ (hK₀_le hn)
/-- Deterministic mixture-convexity + Le Cam oracle-predictive TV bound: for any probability
measure `Q` on `Θ` and radius `0 < r ≤ ε₀`,
`predictiveTvDist P_⋆ P_Q ≤ √(M r) * r + Q.real (paramBall d θStar r)ᶜ`. -/
theorem predictiveTvDist_oracle_predictiveMeasure_le {lam : Measure X} [SigmaFinite lam]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ : ℝ} {M : ℝ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hd_meas : Measurable fun θ ↦ d θ θStar)
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ M)
    (n : ℕ) (y : Yn n) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {r : ℝ} (hr0 : 0 < r) (hrε : r ≤ ε₀) :
    predictiveTvDist (modelMeasure lam (f n y) θStar) (predictiveMeasure lam (f n y) Q) ≤
      √(M r) * r + Q.real (paramBall d θStar r)ᶜ := by
  let A := paramBall d θStar r
  have hA : MeasurableSet A := measurableSet_paramBall hd_meas r
  let g : Θ → ℝ := fun θ ↦
    predictiveTvDist (modelMeasure lam (f n y) θStar) (modelMeasure lam (f n y) θ)
  have hg_int : Integrable g Q := integrable_predictiveTvDist_modelMeasure θStar Q
    (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y)
  have hmix := predictiveTvDist_modelMeasure_predictiveMeasure_le θStar Q
    (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y)
  rw [← integral_add_compl hA hg_int] at hmix
  have hQA_le1 : Q.real A ≤ 1 := by simp
  have h_on_A : ∫ θ in A, g θ ∂Q ≤ √(M r) * r := by
    have hpt : ∀ᵐ θ ∂Q.restrict A, g θ ≤ √(M r) * r := by
      filter_upwards [ae_restrict_mem hA] with θ hθ
      rw [mem_paramBall_iff] at hθ
      exact (hlip.predictiveTvDist_le hf hr0 hrε n y (hd.nonneg θ θStar) hθ).trans
        (mul_le_mul_of_nonneg_left hθ (Real.sqrt_nonneg _))
    calc ∫ θ in A, g θ ∂Q
        ≤ ∫ _ in A, (√(M r) * r) ∂Q :=
          integral_mono_ae hg_int.integrableOn (integrable_const _) hpt
      _ = Q.real A * (√(M r) * r) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (√(M r) * r) := mul_le_mul_of_nonneg_right hQA_le1 (by positivity)
      _ = √(M r) * r := one_mul _
  have h_on_Ac : ∫ θ in Aᶜ, g θ ∂Q ≤ Q.real Aᶜ := by
    have hpt : ∀ᵐ θ ∂Q.restrict Aᶜ, g θ ≤ 1 := ae_of_all _ fun θ ↦ by
      have := hf.isProbabilityMeasure_modelMeasure n y θStar
      have := hf.isProbabilityMeasure_modelMeasure n y θ
      exact predictiveTvDist_le_one _ _
    calc ∫ θ in Aᶜ, g θ ∂Q
        ≤ ∫ _ in Aᶜ, (1 : ℝ) ∂Q := integral_mono_ae hg_int.integrableOn (integrable_const _) hpt
      _ = Q.real Aᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  linarith
/-- **High-probability predictive total-variation bound between plug-in and generalized/power
posterior predictives**: under local Hellinger Lipschitz regularity and posterior concentration, for
every `1 ≤ n` and `τ ∈ [τMin, τMax]`, the normalized total-variation distance between
`modelMeasure lam (f n y) (θHat n y)` and `predictiveMeasure lam (f n y) (πPost n τ y)` is at most
`2 * max (ε n + exp (-C * n * τ * ε n ^ 2 / M (ε n))) (ν n)` with `(P n)`-probability at least
`1 - 2 * max (ε n + exp (-C * n * τ * ε n ^ 2 / M (ε n))) (ν n)`. -/
theorem lemma_tvd {lam : Measure X} [SigmaFinite lam]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θHat : ∀ n : ℕ, Yn n → Θ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τMin τMax ε₀ : ℝ} {M : ℝ → ℝ} {C : ℝ} {ε ν : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ M)
    (hconc : HasPosteriorConcentration P πPost θHat d θStar τMin τMax ε₀ M C ε ν)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ∈ Icc τMin τMax) :
    let bound := 2 * max (ε n + Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))) (ν n)
    1 - bound ≤ (P n).real {y |
      predictiveTvDist (modelMeasure lam (f n y) (θHat n y))
        (predictiveMeasure lam (f n y) (πPost n τ y)) ≤ bound} := by
  intro bound
  set δ := Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))
  set r₁ := ε n / √(M (ε n))
  have hMε : 0 < M (ε n) := hconc.M_ε_pos hn
  have hr₁_pos : 0 < r₁ := div_pos (hconc.ε_pos n) (Real.sqrt_pos.mpr hMε)
  let E₁ : Set (Yn n) := {y | (πPost n τ y).real (paramBall d θStar r₁)ᶜ ≤ δ}
  let E₂ : Set (Yn n) := {y | d (θHat n y) θStar ≤ ν n / √(M (ν n))}
  have hprob_inter : 1 - (δ + ν n) ≤ (P n).real (E₁ ∩ E₂) :=
    probReal_inter_ge (P n)
      (measurableSet_le (hconc.measurable_posterior_compl_paramBall hn hτ r₁) measurable_const)
      (measurableSet_le (hconc.measurable_estimator_dist hn) measurable_const)
      (hconc.posterior_tail_rescaled hn hτ) (hconc.plugin_bound hn)
  have hδ_le : δ + ν n ≤ bound := by
    change δ + ν n ≤ 2 * max (ε n + δ) (ν n)
    linarith [(hconc.ε_pos n).le, le_max_left (ε n + δ) (ν n), le_max_right (ε n + δ) (ν n)]
  refine (by linarith : 1 - bound ≤ 1 - (δ + ν n)).trans (hprob_inter.trans ?_)
  refine measureReal_mono fun y ⟨hy₁, hy₂⟩ ↦ ?_
  change (πPost n τ y).real (paramBall d θStar r₁)ᶜ ≤ δ at hy₁
  change d (θHat n y) θStar ≤ ν n / √(M (ν n)) at hy₂
  have := hconc.isProbabilityMeasure_posterior hn hτ y
  have := hf.isProbabilityMeasure_modelMeasure n y θStar
  have horacle : predictiveTvDist (modelMeasure lam (f n y) θStar)
      (predictiveMeasure lam (f n y) (πPost n τ y)) ≤ ε n + δ := by
    have h1 := predictiveTvDist_oracle_predictiveMeasure_le hf hd hconc.measurable_dist hlip
      n y (πPost n τ y) hr₁_pos (hconc.rescaled_ε_le hn)
    have hM_le : √(M r₁) * r₁ ≤ ε n :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hconc.M_rescaled_ε_le hn))
        hr₁_pos.le).trans_eq (mul_div_cancel₀ (ε n) (Real.sqrt_pos.mpr hMε).ne')
    linarith
  have hplugin : predictiveTvDist (modelMeasure lam (f n y) (θHat n y))
      (modelMeasure lam (f n y) θStar) ≤ ν n := by
    rw [predictiveTvDist_comm]
    rcases (hconc.ν_nonneg n).eq_or_lt with hν0 | hν_pos
    · have hd0 : d (θHat n y) θStar = 0 :=
        le_antisymm (by simpa [← hν0] using hy₂) (hd.nonneg _ _)
      rw [hd.eq_of_eq_zero hd0, predictiveTvDist_self, ← hν0]
    · have hMν : 0 < M (ν n) := hconc.M_ν_pos hn
      set r₂ := ν n / √(M (ν n))
      have hr₂_pos : 0 < r₂ := div_pos hν_pos (Real.sqrt_pos.mpr hMν)
      have h2 := hlip.predictiveTvDist_le hf hr₂_pos (hconc.rescaled_ν_le hn) n y
        (hd.nonneg _ _) hy₂
      have hM_le : √(M r₂) * r₂ ≤ ν n :=
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hconc.M_rescaled_ν_le hn))
          hr₂_pos.le).trans_eq (mul_div_cancel₀ (ν n) (Real.sqrt_pos.mpr hMν).ne')
      exact h2.trans ((mul_le_mul_of_nonneg_left hy₂ (Real.sqrt_nonneg _)).trans hM_le)
  have htri := predictiveTvDist_triangle (modelMeasure lam (f n y) (θHat n y))
    (modelMeasure lam (f n y) θStar) (predictiveMeasure lam (f n y) (πPost n τ y))
  change predictiveTvDist (modelMeasure lam (f n y) (θHat n y))
    (predictiveMeasure lam (f n y) (πPost n τ y)) ≤ 2 * max (ε n + δ) (ν n)
  linarith [le_max_left (ε n + δ) (ν n), le_max_right (ε n + δ) (ν n)]
/-- **Uniform-over-temperature vanishing corollary**: the temperature-free deterministic upper bound
`b n = 2 * max (ε n + exp (-C * n * τMin * ε n ^ 2 / M (ε n))) (ν n)` converges to `0` as `n → ∞`,
and for every `1 ≤ n` and every `τ ∈ [τMin, τMax]`, `predictiveTvDist ≤ b n` holds with
`(P n)`-probability at least `1 - b n` (which converges to `1`). -/
theorem lemma_tvd_uniform {lam : Measure X} [SigmaFinite lam]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θHat : ∀ n : ℕ, Yn n → Θ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τMin τMax ε₀ : ℝ} {M : ℝ → ℝ} {C : ℝ} {ε ν : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ M)
    (hconc : HasPosteriorConcentration P πPost θHat d θStar τMin τMax ε₀ M C ε ν) :
    let b : ℕ → ℝ := fun n ↦
      2 * max (ε n + Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2 / M (ε n))) (ν n)
    Tendsto b atTop (nhds 0) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
        1 - b n ≤ (P n).real {y |
          predictiveTvDist (modelMeasure lam (f n y) (θHat n y))
            (predictiveMeasure lam (f n y) (πPost n τ y)) ≤ b n}) := by
  intro b; refine ⟨?_, fun {n} hn {τ} hτ ↦ ?_⟩
  · have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2 / M (ε n)))
        atTop (nhds 0) := by
      have hcongr : (fun n : ℕ ↦ Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2 / M (ε n))) =
          fun n : ℕ ↦ Real.exp (-((C * τMin) * ((n : ℝ) * ε n ^ 2 / M (ε n)))) := by
        ext n; congr 1; ring
      rw [hcongr]
      exact tendsto_exp_neg_const_mul_atTop (mul_pos hconc.C_pos hconc.τMin_pos)
        hconc.tendsto_effective_rate
    have hsum : Tendsto (fun n : ℕ ↦ ε n + Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2 / M (ε n)))
        atTop (nhds 0) := by simpa using hconc.tendsto_ε.add hexp_zero
    have hmax : Tendsto (fun n : ℕ ↦
        max (ε n + Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2 / M (ε n))) (ν n))
        atTop (nhds 0) := by simpa using hsum.max hconc.tendsto_ν
    simpa [b] using hmax.const_mul 2
  · have hstep := lemma_tvd hf hd hlip hconc hn hτ; dsimp only at hstep
    have hexp_le : Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n)) ≤
        Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2 / M (ε n)) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (hconc.M_ε_pos hn).le)
      have h1 : C * (n : ℝ) * τMin ≤ C * (n : ℝ) * τ :=
        mul_le_mul_of_nonneg_left hτ.1 (mul_nonneg hconc.C_pos.le (Nat.cast_nonneg n))
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (ε n))]
    have hb_le : 2 * max (ε n + Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))) (ν n) ≤ b n := by
      dsimp only [b]; gcongr
    exact (by linarith : 1 - b n ≤ _).trans
      (hstep.trans (measureReal_mono fun _ hy ↦ hy.trans hb_le))
/-- **Expected oracle-to-posterior predictive total-variation bound**: under local Hellinger
Lipschitz regularity and `HasPosteriorConcentration`, for every `τ ∈ [τMin, τMax]`, the remainder
`rem n = 2 * exp (-C * n * τ * ε n ^ 2 / M (ε n))` is nonnegative, converges to `0`, and for every
`1 ≤ n`, `P n`-integrability holds with
`∫ y, predictiveTvDist P_⋆ P_{π_n^(τ)(·|y)} ∂(P n) ≤ ε n + rem n`. -/
theorem lemma_tvd_expectation {lam : Measure X} [SigmaFinite lam]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θHat : ∀ n : ℕ, Yn n → Θ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τMin τMax ε₀ : ℝ} {M : ℝ → ℝ} {C : ℝ} {ε ν : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ M)
    (hconc : HasPosteriorConcentration P πPost θHat d θStar τMin τMax ε₀ M C ε ν)
    {τ : ℝ} (hτ : τ ∈ Icc τMin τMax) :
    ∃ rem : ℕ → ℝ, (∀ n : ℕ, 0 ≤ rem n) ∧ Tendsto rem atTop (nhds 0) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        Integrable (fun y : Yn n ↦ predictiveTvDist (modelMeasure lam (f n y) θStar)
          (predictiveMeasure lam (f n y) (πPost n τ y))) (P n) ∧
        ∫ y : Yn n, predictiveTvDist (modelMeasure lam (f n y) θStar)
          (predictiveMeasure lam (f n y) (πPost n τ y)) ∂(P n) ≤ ε n + rem n := by
  let rem : ℕ → ℝ := fun n ↦ 2 * Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))
  have hτ_pos : 0 < τ := lt_of_lt_of_le hconc.τMin_pos hτ.1
  have hrem_tendsto : Tendsto rem atTop (nhds 0) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n)))
        atTop (nhds 0) := by
      have hcongr : (fun n : ℕ ↦ Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))) =
          fun n : ℕ ↦ Real.exp (-((C * τ) * ((n : ℝ) * ε n ^ 2 / M (ε n)))) := by
        ext n; congr 1; ring
      rw [hcongr]
      exact tendsto_exp_neg_const_mul_atTop (mul_pos hconc.C_pos hτ_pos)
        hconc.tendsto_effective_rate
    simpa [rem] using hexp_zero.const_mul 2
  refine ⟨rem, fun _ ↦ by positivity, hrem_tendsto, fun {n} hn ↦ ?_⟩
  let T : Yn n → ℝ := fun y ↦ predictiveTvDist (modelMeasure lam (f n y) θStar)
    (predictiveMeasure lam (f n y) (πPost n τ y))
  have hT_meas := hf.measurable_predictiveTvDist_predictiveMeasure n θStar
    (hconc.measurable_posterior hn hτ) (hconc.isProbabilityMeasure_posterior hn hτ)
  have hT_le1 : ∀ y : Yn n, T y ≤ 1 := fun y ↦ by
    have := hf.isProbabilityMeasure_modelMeasure n y θStar
    have := hconc.isProbabilityMeasure_posterior hn hτ y
    have := hf.isProbabilityMeasure_predictiveMeasure n y (πPost n τ y)
    exact predictiveTvDist_le_one _ _
  have hT_int := (integral_le_add_compl_of_le_one (P n) hT_meas
    (fun _ ↦ predictiveTvDist_nonneg _ _) hT_le1 (b := 1) zero_le_one).1
  refine ⟨hT_int, ?_⟩
  set r₁ := ε n / √(M (ε n)); set δ := Real.exp (-C * (n : ℝ) * τ * ε n ^ 2 / M (ε n))
  have hMε : 0 < M (ε n) := hconc.M_ε_pos hn
  have hr₁_pos : 0 < r₁ := div_pos (hconc.ε_pos n) (Real.sqrt_pos.mpr hMε)
  let QAc : Yn n → ℝ := fun y ↦ (πPost n τ y).real (paramBall d θStar r₁)ᶜ
  have hQAc_meas := hconc.measurable_posterior_compl_paramBall hn hτ r₁
  have ⟨hQAc_int, hQAc_split⟩ := integral_le_add_compl_of_le_one (P n) hQAc_meas
    (fun _ ↦ measureReal_nonneg)
    (fun y ↦ by have := hconc.isProbabilityMeasure_posterior hn hτ y; simp)
    (b := δ) (Real.exp_nonneg _)
  have hpt : ∀ y : Yn n, T y ≤ ε n + QAc y := fun y ↦ by
    have := hconc.isProbabilityMeasure_posterior hn hτ y
    have h1 := predictiveTvDist_oracle_predictiveMeasure_le hf hd hconc.measurable_dist hlip
      n y (πPost n τ y) hr₁_pos (hconc.rescaled_ε_le hn)
    have hM_le : √(M r₁) * r₁ ≤ ε n :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hconc.M_rescaled_ε_le hn))
        hr₁_pos.le).trans_eq (mul_div_cancel₀ (ε n) (Real.sqrt_pos.mpr hMε).ne')
    linarith
  have hint_le : ∫ y, T y ∂(P n) ≤ ε n + ∫ y, QAc y ∂(P n) := by
    have hadd : Integrable (fun y ↦ ε n + QAc y) (P n) := (integrable_const (ε n)).add hQAc_int
    refine (integral_mono hT_int hadd hpt).trans_eq ?_
    rw [integral_add (integrable_const (ε n)) hQAc_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hE₁_compl : (P n).real {y | QAc y ≤ δ}ᶜ ≤ δ := by
    rw [measureReal_compl_prob (P n) (measurableSet_le hQAc_meas measurable_const)]
    linarith [hconc.posterior_tail_rescaled hn hτ]
  change ∫ y, T y ∂(P n) ≤ ε n + 2 * δ; linarith
end PosteriorConcentrationAndTVBound

/-! ### Section 4: Cross-validation infinite variance and Lemma 2 (predictive KL bound) -/

section CrossValidationInfiniteVariance
/-- **Infinite second moment of cross-validation temperature selection**: if a measurable
`ℝ≥0∞`-valued selector `τCV` takes the plug-in value `∞` with nonzero probability, its second
moment `∫⁻ ω, τCV ω ^ 2 ∂P` is infinite. -/
theorem lintegral_sq_eq_top_of_eq_top_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {τCV : Ω → ℝ≥0∞} (hτ : Measurable τCV) (hpos : P {ω | τCV ω = ∞} ≠ 0) :
    ∫⁻ ω, τCV ω ^ 2 ∂P = ∞ := by
  let S : Set Ω := {ω | τCV ω = ∞}
  have hS_eq : S = {ω | ∞ ≤ τCV ω} := by ext ω; simp [S]
  have hS_meas : MeasurableSet S := hS_eq ▸ measurableSet_le measurable_const hτ
  have hset : ∫⁻ ω in S, τCV ω ^ 2 ∂P = ∞ := by
    have hcongr : EqOn (fun ω ↦ τCV ω ^ 2) (fun _ ↦ (∞ : ℝ≥0∞)) S :=
      fun ω hω ↦ by simp [S] at hω; simp [hω]
    rw [setLIntegral_congr_fun hS_meas hcongr, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.top_mul hpos]
  exact top_unique (hset ▸ setLIntegral_le_lintegral S _)
/-- **Infinite centered second moment (variance) of cross-validation temperature selection**: for
any finite centering constant `c : ℝ≥0`, nonzero probability of `τCV ω = ∞` forces
`∫⁻ ω, (τCV ω - c) ^ 2 ∂P = ∞`. -/
theorem lintegral_sub_sq_eq_top_of_eq_top_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {τCV : Ω → ℝ≥0∞} (hτ : Measurable τCV) (hpos : P {ω | τCV ω = ∞} ≠ 0) (c : ℝ≥0) :
    ∫⁻ ω, (τCV ω - (c : ℝ≥0∞)) ^ 2 ∂P = ∞ := by
  refine lintegral_sq_eq_top_of_eq_top_pos P (hτ.sub measurable_const) ?_
  have hS : {ω | τCV ω - (c : ℝ≥0∞) = ∞} = {ω | τCV ω = ∞} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by by_contra hne; exact ENNReal.sub_ne_top hne h,
      fun h ↦ by rw [h, ENNReal.top_sub ENNReal.coe_ne_top]⟩
  rwa [hS]
end CrossValidationInfiniteVariance

section KLLipschitzPure
variable {Θ X : Type*} [MeasurableSpace X] {Yn : ℕ → Type*}

/-- Closed Kullback–Leibler ball $\{ \theta \in \Theta : D_{\mathrm{KL}}(P_{\theta^\star} \Vert
P_\theta) \le r^2 \}$ around the oracle model distribution `modelMeasure lam f θStar`. -/
def klBall (lam : Measure X) (f : Θ → X → ℝ) (θStar : Θ) (r : ℝ) : Set Θ :=
  {θ | InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
    ENNReal.ofReal (r ^ 2)}
/-- Definitional unfolding of `klBall`. -/
theorem klBall_def (lam : Measure X) (f : Θ → X → ℝ) (θStar : Θ) (r : ℝ) :
    klBall lam f θStar r =
      {θ | InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
        ENNReal.ofReal (r ^ 2)} := by rfl
/-- Membership characterization for `klBall`. -/
@[simp, grind =] theorem mem_klBall_iff {lam : Measure X} {f : Θ → X → ℝ}
    {θStar θ : Θ} {r : ℝ} :
    θ ∈ klBall lam f θStar r ↔
      InformationTheory.klDiv (modelMeasure lam f θStar) (modelMeasure lam f θ) ≤
        ENNReal.ofReal (r ^ 2) := Iff.rfl
/-- Measurability of `klBall lam f θStar r` for jointly measurable normalized model densities. -/
theorem measurableSet_klBall [MeasurableSpace Θ] {lam : Measure X} [SigmaFinite lam]
    {f : Θ → X → ℝ} (θStar : Θ) (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int1 : ∀ θ, ∫ x, f θ x ∂lam = 1) (r : ℝ) :
    MeasurableSet (klBall lam f θStar r) :=
  measurableSet_le (measurable_klDiv_modelMeasure θStar hf_meas hf_nn hf_int1) measurable_const
/-- Local quadratic Kullback–Leibler Lipschitz condition around `θStar` with radius `ε₀ > 0` and
modulus `M_KL : ℝ → ℝ`: for `0 < r ≤ ε₀` and `d θ θStar ≤ r`,
$D_{\mathrm{KL}}(P_{\theta^\star} \Vert P_\theta) \le
M_{\mathrm{KL}}(r)\,d(\theta, \theta^\star)^2$. -/
structure IsLocalKLLipschitz (lam : Measure X) (f : ∀ n : ℕ, Yn n → Θ → X → ℝ)
    (d : Θ → Θ → ℝ) (θStar : Θ) (ε₀ : ℝ) (M_KL : ℝ → ℝ) : Prop where
  /-- Strict positivity of the local neighborhood radius `ε₀`. -/
  ε₀_pos : 0 < ε₀
  /-- Strict positivity of the KL modulus `M_KL r` for every `0 < r ≤ ε₀`. -/
  M_pos : ∀ {r : ℝ}, 0 < r → r ≤ ε₀ → 0 < M_KL r
  /-- Local quadratic KL bound within divergence radius `r`. -/
  klDiv_le :
    ∀ {r : ℝ}, 0 < r → r ≤ ε₀ → ∀ (n : ℕ) (y : Yn n) {θ : Θ}, d θ θStar ≤ r →
      InformationTheory.klDiv (modelMeasure lam (f n y) θStar) (modelMeasure lam (f n y) θ) ≤
        ENNReal.ofReal (M_KL r * d θ θStar ^ 2)
/-- Characterization of `IsLocalKLLipschitz`. -/
@[simp, grind =] theorem isLocalKLLipschitz_iff {lam : Measure X}
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ : ℝ} {M_KL : ℝ → ℝ} :
    IsLocalKLLipschitz lam f d θStar ε₀ M_KL ↔
      0 < ε₀ ∧ (∀ ⦃r : ℝ⦄, 0 < r → r ≤ ε₀ → 0 < M_KL r) ∧
      (∀ ⦃r : ℝ⦄, 0 < r → r ≤ ε₀ → ∀ (n : ℕ) (y : Yn n) ⦃θ : Θ⦄, d θ θStar ≤ r →
        InformationTheory.klDiv (modelMeasure lam (f n y) θStar) (modelMeasure lam (f n y) θ) ≤
          ENNReal.ofReal (M_KL r * d θ θStar ^ 2)) :=
  ⟨fun h ↦ ⟨h.1, fun _ hr1 hr2 ↦ h.2 hr1 hr2, fun _ hr1 hr2 n y _ hθ ↦ h.3 hr1 hr2 n y hθ⟩,
    fun h ↦ ⟨h.1, fun hr1 hr2 ↦ h.2.1 hr1 hr2, fun hr1 hr2 n y _ hθ ↦ h.2.2 hr1 hr2 n y hθ⟩⟩
/-- Constant-modulus constructor for `IsLocalKLLipschitz`. -/
theorem IsLocalKLLipschitz.of_const {lam : Measure X} {f : ∀ n : ℕ, Yn n → Θ → X → ℝ}
    {d : Θ → Θ → ℝ} {θStar : Θ} {ε₀ M₁ : ℝ} (hε₀ : 0 < ε₀) (hM₁ : 0 < M₁)
    (hb : ∀ (n : ℕ) (y : Yn n) {θ : Θ}, d θ θStar ≤ ε₀ →
      InformationTheory.klDiv (modelMeasure lam (f n y) θStar) (modelMeasure lam (f n y) θ) ≤
        ENNReal.ofReal (M₁ * d θ θStar ^ 2)) :
    IsLocalKLLipschitz lam f d θStar ε₀ (fun _ ↦ M₁) :=
  ⟨hε₀, fun _ _ ↦ hM₁, fun _ hr2 n y _ hθ ↦ hb n y (hθ.trans hr2)⟩
end KLLipschitzPure

section KLPosteriorBound
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]

/-- Posterior concentration on Kullback–Leibler balls `klBall lam (f n y) θStar (ε n)` over a
compact positive temperature interval `[τMin, τMax]`. -/
structure HasKLPosteriorConcentration (lam : Measure X) (P : ∀ n : ℕ, Measure (Yn n))
    (f : ∀ n : ℕ, Yn n → Θ → X → ℝ) (πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ)
    (θStar : Θ) (τMin τMax C : ℝ) (ε : ℕ → ℝ) : Prop where
  /-- Strict positivity of `τMin`. -/ τMin_pos : 0 < τMin
  /-- Nonemptiness of `[τMin, τMax]`. -/ τMin_le_τMax : τMin ≤ τMax
  /-- Strict positivity of `C`. -/ C_pos : 0 < C
  /-- Probability-measure property of every posterior `πPost n τ y` for `1 ≤ n`. -/
  isProbabilityMeasure_posterior :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax → ∀ y : Yn n,
      IsProbabilityMeasure (πPost n τ y)
  /-- Strict positivity of `ε n`. -/ ε_pos : ∀ n : ℕ, 0 < ε n
  /-- Vanishing of `ε n → 0`. -/ tendsto_ε : Tendsto ε atTop (nhds 0)
  /-- Divergence of `n * ε n ^ 2 → ∞`. -/
  tendsto_effective_rate : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop atTop
  /-- High-probability exponential concentration outside `klBall lam (f n y) θStar (ε n)`. -/
  posterior_kl_tail :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
      1 - Real.exp (-C * (n : ℝ) * τ * ε n ^ 2) ≤
        (P n).real {y | (πPost n τ y).real (klBall lam (f n y) θStar (ε n))ᶜ ≤
          Real.exp (-C * (n : ℝ) * τ * ε n ^ 2)}
/-- Characterization of `HasKLPosteriorConcentration`. -/
@[simp, grind =] theorem hasKLPosteriorConcentration_iff {lam : Measure X}
    {P : ∀ n : ℕ, Measure (Yn n)} {f : ∀ n : ℕ, Yn n → Θ → X → ℝ}
    {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ} {θStar : Θ} {τMin τMax C : ℝ} {ε : ℕ → ℝ} :
    HasKLPosteriorConcentration lam P f πPost θStar τMin τMax C ε ↔
      0 < τMin ∧ τMin ≤ τMax ∧ 0 < C ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃τ : ℝ⦄, τ ∈ Icc τMin τMax → ∀ y : Yn n,
        IsProbabilityMeasure (πPost n τ y)) ∧
      (∀ n : ℕ, 0 < ε n) ∧ Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop atTop ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃τ : ℝ⦄, τ ∈ Icc τMin τMax →
        1 - Real.exp (-C * (n : ℝ) * τ * ε n ^ 2) ≤
          (P n).real {y | (πPost n τ y).real (klBall lam (f n y) θStar (ε n))ᶜ ≤
            Real.exp (-C * (n : ℝ) * τ * ε n ^ 2)}) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, fun _ hn _ hτ y ↦ h.4 hn hτ y, h.5, h.6, h.7,
    fun _ hn _ hτ ↦ h.8 hn hτ⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun {_} hn {_} hτ y ↦ h.2.2.2.1 hn hτ y, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun {_} hn {_} hτ ↦ h.2.2.2.2.2.2.2 hn hτ⟩⟩
/-- Bridge deriving `HasKLPosteriorConcentration` from `HasPosteriorConcentration` and a uniform
local Kullback–Leibler Lipschitz bound `IsLocalKLLipschitz lam f d θStar ε₀ (fun _ ↦ M₁)` when
`M (ε n)` is bounded below by `M_min > 0`. -/
theorem HasPosteriorConcentration.hasKLPosteriorConcentration {lam : Measure X}
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θHat : ∀ n : ℕ, Yn n → Θ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τMin τMax ε₀ : ℝ} {M : ℝ → ℝ} {C M₁ M_min : ℝ} {ε ν : ℕ → ℝ}
    (hd : IsParamDivergence d)
    (hconc : HasPosteriorConcentration P πPost θHat d θStar τMin τMax ε₀ M C ε ν)
    (hkl : IsLocalKLLipschitz lam f d θStar ε₀ (fun _ ↦ M₁))
    (hM₁ : 0 < M₁) (hM_min_pos : 0 < M_min) (hM_ge : ∀ {n : ℕ}, 1 ≤ n → M_min ≤ M (ε n)) :
    ∃ (C_KL : ℝ) (ε_KL : ℕ → ℝ),
      HasKLPosteriorConcentration lam P f πPost θStar τMin τMax C_KL ε_KL := by
  rcases hconc.posterior_tail with ⟨K₀, hK₀_pos, hK₀_le, htail⟩
  let C_KL := C / M₁; let ε_KL : ℕ → ℝ := fun n ↦ √M₁ * K₀ * ε n
  refine ⟨C_KL, ε_KL, ⟨hconc.τMin_pos, hconc.τMin_le_τMax, div_pos hconc.C_pos hM₁,
    hconc.isProbabilityMeasure_posterior,
    fun n ↦ mul_pos (mul_pos (Real.sqrt_pos.mpr hM₁) hK₀_pos) (hconc.ε_pos n),
    by simpa [ε_KL] using hconc.tendsto_ε.const_mul (√M₁ * K₀), ?_, fun {n} hn {τ} hτ ↦ ?_⟩⟩
  · refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop (by positivity : 0 < M₁ * K₀ ^ 2 * M_min)
        hconc.tendsto_effective_rate)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hM_pos : 0 < M (ε n) := hconc.M_ε_pos hn
    have h1 : M_min * ((n : ℝ) * ε n ^ 2 / M (ε n)) ≤ (n : ℝ) * ε n ^ 2 :=
      (mul_le_mul_of_nonneg_right (hM_ge hn) (by positivity)).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne')
    have hsq : ε_KL n ^ 2 = M₁ * K₀ ^ 2 * ε n ^ 2 := by
      dsimp only [ε_KL]; rw [mul_pow, mul_pow, Real.sq_sqrt hM₁.le]
    calc (M₁ * K₀ ^ 2 * M_min) * ((n : ℝ) * ε n ^ 2 / M (ε n))
        = (M₁ * K₀ ^ 2) * (M_min * ((n : ℝ) * ε n ^ 2 / M (ε n))) := by ring
      _ ≤ (M₁ * K₀ ^ 2) * ((n : ℝ) * ε n ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ) * ε_KL n ^ 2 := by rw [hsq]; ring
  · set r := K₀ * ε n
    have hr_pos : 0 < r := mul_pos hK₀_pos (hconc.ε_pos n)
    have hr_le : r ≤ ε₀ :=
      (mul_le_mul_of_nonneg_right (hK₀_le hn) (hconc.ε_pos n).le).trans
        ((inv_mul_eq_div _ _).le.trans (hconc.rescaled_ε_le hn))
    have hexp_eq : -C_KL * (n : ℝ) * τ * ε_KL n ^ 2 = -C * (n : ℝ) * τ * ε n ^ 2 * K₀ ^ 2 := by
      dsimp only [C_KL, ε_KL]; rw [mul_pow, mul_pow, Real.sq_sqrt hM₁.le]
      have := hM₁.ne'; field_simp
    rw [hexp_eq]
    refine (htail hn hτ le_rfl).trans (measureReal_mono fun y hy ↦ ?_)
    change (πPost n τ y).real (paramBall d θStar r)ᶜ ≤ _ at hy
    have hsub : paramBall d θStar r ⊆ klBall lam (f n y) θStar (ε_KL n) := fun θ hθ ↦ by
      rw [mem_paramBall_iff] at hθ; rw [mem_klBall_iff]
      refine (hkl.klDiv_le hr_pos hr_le n y hθ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq : ε_KL n ^ 2 = M₁ * r ^ 2 := by
        dsimp only [ε_KL, r]; rw [mul_pow, mul_pow, Real.sq_sqrt hM₁.le]; ring
      rw [hsq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd.nonneg θ θStar) hθ 2) hM₁.le
    have := hconc.isProbabilityMeasure_posterior hn hτ y
    exact (measureReal_mono (compl_subset_compl.mpr hsub)).trans hy
private lemma neg_log_one_sub_le {u : ℝ} (hu_half : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1u_half : 1 / 2 ≤ 1 - u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hlog : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  have hfrac : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by have := h1u_pos.ne'; field_simp; ring
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity : (0 : ℝ) < 1 / 2) h1u_half
  linarith
/-- **High-probability predictive Kullback–Leibler finiteness and upper bound**: under
`IsPredictiveModelFamily` and `HasKLPosteriorConcentration`, there exists a deterministic
nonnegative sequence `rem : ℕ → ℝ` converging to `0`
(`rem n = 2 * exp (-2 * C * n * τMin * ε n ^ 2)`) such that eventually in `n`, for every
`τ ∈ [τMin, τMax]`, with `(P n)`-probability at least `1 - exp (-C * n * τ * ε n ^ 2)`, the
predictive KL divergence is finite (`≠ ∞`) and its real value is at most
`ε n ^ 2 + exp (-C * n * τ * ε n ^ 2) + rem n`. -/
theorem lemma_kl {lam : Measure X} [SigmaFinite lam]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {πPost : ∀ n : ℕ, ℝ → Yn n → Measure Θ}
    {θStar : Θ} {τMin τMax C : ℝ} {ε : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f)
    (hkl : HasKLPosteriorConcentration lam P f πPost θStar τMin τMax C ε) :
    ∃ rem : ℕ → ℝ, (∀ n : ℕ, 0 ≤ rem n) ∧ Tendsto rem atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
        1 - Real.exp (-C * (n : ℝ) * τ * ε n ^ 2) ≤
          (P n).real {y |
            InformationTheory.klDiv (modelMeasure lam (f n y) θStar)
              (predictiveMeasure lam (f n y) (πPost n τ y)) ≠ ∞ ∧
            (InformationTheory.klDiv (modelMeasure lam (f n y) θStar)
              (predictiveMeasure lam (f n y) (πPost n τ y))).toReal ≤
              ε n ^ 2 + Real.exp (-C * (n : ℝ) * τ * ε n ^ 2) + rem n} := by
  let uMin : ℕ → ℝ := fun n ↦ Real.exp (-C * (n : ℝ) * τMin * ε n ^ 2)
  let rem : ℕ → ℝ := fun n ↦ 2 * uMin n ^ 2
  have huMin_zero : Tendsto uMin atTop (nhds 0) := by
    have hcongr : uMin = fun n : ℕ ↦ Real.exp (-((C * τMin) * ((n : ℝ) * ε n ^ 2))) := by
      ext n; dsimp only [uMin]; congr 1; ring
    rw [hcongr]
    exact tendsto_exp_neg_const_mul_atTop (mul_pos hkl.C_pos hkl.τMin_pos)
      hkl.tendsto_effective_rate
  refine ⟨rem, fun _ ↦ by positivity, by simpa [rem] using (huMin_zero.pow 2).const_mul 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    huMin_zero.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))] with n hn hhalf
  intro τ hτ
  set u := Real.exp (-C * (n : ℝ) * τ * ε n ^ 2)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_le_uMin : u ≤ uMin n := Real.exp_le_exp.mpr (by
    have h1 : C * (n : ℝ) * τMin ≤ C * (n : ℝ) * τ :=
      mul_le_mul_of_nonneg_left hτ.1 (mul_nonneg hkl.C_pos.le (Nat.cast_nonneg n))
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (ε n))])
  have hu_half : u ≤ 1 / 2 := hu_le_uMin.trans hhalf
  refine (hkl.posterior_kl_tail hn hτ).trans (measureReal_mono fun y hy ↦ ?_)
  change (πPost n τ y).real (klBall lam (f n y) θStar (ε n))ᶜ ≤ u at hy
  have := hkl.isProbabilityMeasure_posterior hn hτ y
  let A := klBall lam (f n y) θStar (ε n)
  have hA_meas : MeasurableSet A := measurableSet_klBall θStar (hf.measurable_uncurry n y)
    (hf.nonneg n y) (hf.integral_eq_one n y) (ε n)
  have hQA_ge : 1 - u ≤ (πPost n τ y).real A := by
    linarith [measureReal_compl_prob (πPost n τ y) hA_meas]
  have hQA_pos : 0 < (πPost n τ y).real A := by linarith
  refine ⟨klDiv_modelMeasure_predictiveMeasure_ne_top_of_forall_mem θStar (πPost n τ y) hA_meas
    hQA_pos (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y) (sq_nonneg (ε n))
    (fun θ hθ ↦ hθ),
    (toReal_klDiv_modelMeasure_predictiveMeasure_le_of_forall_mem θStar (πPost n τ y) hA_meas
      hQA_pos (hf.measurable_uncurry n y) (hf.nonneg n y) (hf.integral_eq_one n y)
      (sq_nonneg (ε n)) (fun θ hθ ↦ hθ)).trans ?_⟩
  have hneg_log : -Real.log ((πPost n τ y).real A) ≤ u + 2 * u ^ 2 :=
    (neg_le_neg (Real.log_le_log (by linarith) hQA_ge)).trans (neg_log_one_sub_le hu_half)
  have hu_sq_le : u ^ 2 ≤ uMin n ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le_uMin 2
  change _ ≤ ε n ^ 2 + u + 2 * uMin n ^ 2; linarith
end KLPosteriorBound

/-! ### Shrinking-temperature theory: Assumptions 3 & 4, Lemmas 4 & 5, and predictive corollaries -/

section KLVNeighborhoodPure
variable {Θ : Type*}
/-- Prior mean-variance neighborhood $G_n = \{ \theta \in \Theta : \max(K(\theta^\star, \theta),
V(\theta^\star, \theta)) \le t \}$ around `θStar`. -/
def klvNeighborhood (K V : Θ → Θ → ℝ) (θStar : Θ) (t : ℝ) : Set Θ :=
  {θ | max (K θStar θ) (V θStar θ) ≤ t}
/-- Definitional unfolding of `klvNeighborhood`. -/
theorem klvNeighborhood_def (K V : Θ → Θ → ℝ) (θStar : Θ) (t : ℝ) :
    klvNeighborhood K V θStar t = {θ | max (K θStar θ) (V θStar θ) ≤ t} := by rfl
/-- Membership characterization for `klvNeighborhood`. -/
@[simp, grind =] theorem mem_klvNeighborhood_iff {K V : Θ → Θ → ℝ} {θStar θ : Θ} {t : ℝ} :
    θ ∈ klvNeighborhood K V θStar t ↔ max (K θStar θ) (V θStar θ) ≤ t := Iff.rfl
/-- Conjunction characterization of membership in `klvNeighborhood`. -/
theorem mem_klvNeighborhood_iff_and {K V : Θ → Θ → ℝ} {θStar θ : Θ} {t : ℝ} :
    θ ∈ klvNeighborhood K V θStar t ↔ K θStar θ ≤ t ∧ V θStar θ ≤ t := by
  simp [mem_klvNeighborhood_iff]
/-- Measurability of `klvNeighborhood K V θStar t` when `K θStar` and `V θStar` are measurable. -/
theorem measurableSet_klvNeighborhood [MeasurableSpace Θ] {K V : Θ → Θ → ℝ} {θStar : Θ}
    (hK : Measurable (K θStar)) (hV : Measurable (V θStar)) (t : ℝ) :
    MeasurableSet (klvNeighborhood K V θStar t) :=
  measurableSet_le (hK.max hV) measurable_const
end KLVNeighborhoodPure

section UniformLossDecayPure
variable {Θ : Type*} {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]
/-- Uniform empirical-objective decay outside divergence balls of radius `r n ≥ s n` under a
temperature sequence `τSeq`, following the Syring–Martin uniform tail condition. -/
structure HasUniformLossDecay (P : ∀ n : ℕ, Measure (Yn n))
    (Ln : ∀ n : ℕ, Yn n → Θ → ℝ) (d : Θ → Θ → ℝ) (θStar : Θ)
    (τSeq s : ℕ → ℝ) (c₁ : ℝ) : Prop where
  /-- Strict positivity of `c₁`. -/ c₁_pos : 0 < c₁
  /-- Strict positivity of `s n`. -/ s_pos : ∀ n : ℕ, 0 < s n
  /-- Vanishing of `s n → 0`. -/ tendsto_s : Tendsto s atTop (nhds 0)
  /-- Strict positivity of `τSeq n`. -/ τSeq_pos : ∀ n : ℕ, 0 < τSeq n
  /-- Divergence of `n * s n ^ 2 * τSeq n → ∞`. -/
  tendsto_scaled : Tendsto (fun n : ℕ ↦ (n : ℝ) * s n ^ 2 * τSeq n) atTop atTop
  /-- Uniform vanishing outer probability of objective excess beyond radius `r n ≥ s n`. -/
  uniform_decay :
    ∀ {r : ℕ → ℝ}, (∀ n : ℕ, s n ≤ r n) →
      Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
        ∃ θ : Θ, r n ≤ d θ θStar ∧
          -(c₁ * (n : ℝ) * r n ^ 2 * τSeq n) <
            (n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)}) atTop (nhds 0)
/-- Characterization of `HasUniformLossDecay`. -/
@[simp, grind =] theorem hasUniformLossDecay_iff {P : ∀ n : ℕ, Measure (Yn n)}
    {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ}
    {τSeq s : ℕ → ℝ} {c₁ : ℝ} :
    HasUniformLossDecay P Ln d θStar τSeq s c₁ ↔
      0 < c₁ ∧ (∀ n : ℕ, 0 < s n) ∧ Tendsto s atTop (nhds 0) ∧ (∀ n : ℕ, 0 < τSeq n) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * s n ^ 2 * τSeq n) atTop atTop ∧
      (∀ ⦃r : ℕ → ℝ⦄, (∀ n : ℕ, s n ≤ r n) →
        Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
          ∃ θ : Θ, r n ≤ d θ θStar ∧
            -(c₁ * (n : ℝ) * r n ^ 2 * τSeq n) <
              (n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)}) atTop (nhds 0)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, fun _ hr ↦ h.6 hr⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hr ↦ h.2.2.2.2.2 hr⟩⟩
/-- Under `HasUniformLossDecay`, setting `εSeq n = max (s n) √(t n)` satisfies
`n * τSeq n * εSeq n ^ 2 → ∞`. -/
theorem HasUniformLossDecay.tendsto_scaled_max_sqrt {P : ∀ n : ℕ, Measure (Yn n)}
    {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {d : Θ → Θ → ℝ} {θStar : Θ} {τSeq s : ℕ → ℝ} {c₁ : ℝ}
    (hdecay : HasUniformLossDecay P Ln d θStar τSeq s c₁) (t : ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * τSeq n * (max (s n) √(t n)) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) hdecay.tendsto_scaled
  have hs_le := pow_le_pow_left₀ (hdecay.s_pos n).le (le_max_left (s n) √(t n)) 2
  have hnτ_nn : 0 ≤ (n : ℝ) * τSeq n := mul_nonneg (Nat.cast_nonneg n) (hdecay.τSeq_pos n).le
  linarith [mul_le_mul_of_nonneg_left hs_le hnτ_nn]
end UniformLossDecayPure

section ShrinkingTemperatureTheory
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {Yn : ℕ → Type*} [∀ n, MeasurableSpace (Yn n)]
/-- Prior mass and empirical-objective mean/variance condition on `klvNeighborhood K V θStar (t n)`
under a temperature sequence `τSeq`. -/
structure HasPriorKLVNeighborhoodMass (π : Measure Θ) (P : ∀ n : ℕ, Measure (Yn n))
    (Ln : ∀ n : ℕ, Yn n → Θ → ℝ) (K V : Θ → Θ → ℝ) (θStar : Θ)
    (τSeq t : ℕ → ℝ) : Prop where
  /-- Strict positivity of `t n`. -/ t_pos : ∀ n : ℕ, 0 < t n
  /-- Vanishing of `t n → 0`. -/ tendsto_t : Tendsto t atTop (nhds 0)
  /-- Divergence of `n * t n * τSeq n → ∞`. -/
  tendsto_scaled : Tendsto (fun n : ℕ ↦ (n : ℝ) * t n * τSeq n) atTop atTop
  /-- Measurability of `θ ↦ K θStar θ`. -/ measurable_K : Measurable (K θStar)
  /-- Measurability of `θ ↦ V θStar θ`. -/ measurable_V : Measurable (V θStar)
  /-- Joint measurability of `(θ, y) ↦ Ln n y θStar - Ln n y θ`. -/
  measurable_loss_diff : ∀ n : ℕ, Measurable fun p : Θ × Yn n ↦ Ln n p.2 θStar - Ln n p.2 p.1
  /-- Integrability of the centered Gibbs weight against `π` for `1 ≤ n`. -/
  integrable_gibbs :
    ∀ {n : ℕ}, 1 ≤ n → ∀ y : Yn n,
      Integrable (fun θ : Θ ↦ Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar))) π
  /-- `(P n)`-integrability of `Ln n y θStar - Ln n y θ` on `klvNeighborhood`. -/
  integrable_loss_diff :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {θ : Θ}, θ ∈ klvNeighborhood K V θStar (t n) →
      Integrable (fun y : Yn n ↦ Ln n y θStar - Ln n y θ) (P n)
  /-- Mean identity `𝔼[Ln(θ★) - Ln(θ)] = K(θ★, θ)` on `klvNeighborhood`. -/
  integral_loss_diff :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {θ : Θ}, θ ∈ klvNeighborhood K V θStar (t n) →
      ∫ y : Yn n, (Ln n y θStar - Ln n y θ) ∂(P n) = K θStar θ
  /-- Finite second centered moment of `Ln n y θStar - Ln n y θ` on `klvNeighborhood`. -/
  integrable_sq_loss_diff :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {θ : Θ}, θ ∈ klvNeighborhood K V θStar (t n) →
      Integrable (fun y : Yn n ↦ ((Ln n y θStar - Ln n y θ) - K θStar θ) ^ 2) (P n)
  /-- Scaled variance bound `n * 𝔼[((Ln(θ★) - Ln(θ)) - K(θ★, θ))^2] ≤ V(θ★, θ)`. -/
  variance_loss_diff_le :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {θ : Θ}, θ ∈ klvNeighborhood K V θStar (t n) →
      (n : ℝ) * ∫ y : Yn n, ((Ln n y θStar - Ln n y θ) - K θStar θ) ^ 2 ∂(P n) ≤ V θStar θ
  /-- Asymptotic prior mass lower bound `c₀ * exp (-2 * n * τSeq n * t n) ≤ π(G_n)`. -/
  prior_mass :
    ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      c₀ * Real.exp (-2 * (n : ℝ) * τSeq n * t n) ≤ π.real (klvNeighborhood K V θStar (t n))
private lemma HasPriorKLVNeighborhoodMass.measurable_loss_swap {π : Measure Θ}
    {P : ∀ n : ℕ, Measure (Yn n)} {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {K V : Θ → Θ → ℝ}
    {θStar : Θ} {τSeq t : ℕ → ℝ}
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t) (n : ℕ) :
    Measurable fun p : Yn n × Θ ↦ Ln n p.1 p.2 - Ln n p.1 θStar := by
  have heq : (fun p : Yn n × Θ ↦ Ln n p.1 p.2 - Ln n p.1 θStar) =
      fun p : Yn n × Θ ↦ -((fun q : Θ × Yn n ↦ Ln n q.2 θStar - Ln n q.2 q.1) (Prod.swap p)) := by
    ext ⟨y, θ⟩; simp
  rw [heq]; exact ((hprior.measurable_loss_diff n).comp measurable_swap).neg
private lemma HasPriorKLVNeighborhoodMass.measurable_partition {π : Measure Θ} [SFinite π]
    {P : ∀ n : ℕ, Measure (Yn n)} {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {K V : Θ → Θ → ℝ}
    {θStar : Θ} {τSeq t : ℕ → ℝ}
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t) (n : ℕ) :
    Measurable fun y : Yn n ↦ centeredGibbsPartition π n (τSeq n) (Ln n y) θStar := by
  have hL := hprior.measurable_loss_swap n
  have hexp : Measurable fun p : Yn n × Θ ↦
      Real.exp ((n : ℝ) * τSeq n * (Ln n p.1 p.2 - Ln n p.1 θStar)) := by fun_prop
  rw [funext fun y ↦ centeredGibbsPartition_def π n (τSeq n) (Ln n y) θStar]
  exact (StronglyMeasurable.integral_prod_right' hexp.stronglyMeasurable).measurable
private lemma HasPriorKLVNeighborhoodMass.measurable_posterior {π : Measure Θ} [SFinite π]
    {P : ∀ n : ℕ, Measure (Yn n)} {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {K V : Θ → Θ → ℝ}
    {θStar : Θ} {τSeq t : ℕ → ℝ}
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t) (n : ℕ) :
    Measurable fun y : Yn n ↦ centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar :=
  measurable_centeredGibbsPosterior π n (τSeq n) θStar (hprior.measurable_loss_swap n)
/-- **Non-asymptotic centered Gibbs partition lower bound**: for any `1 ≤ n` with `0 < τSeq n`,
`Real.log 2 ≤ (1 / 2) * n * τSeq n * t n`, and `0 < π.real (klvNeighborhood K V θStar (t n))`,
`(P n).real {y | Z_n ≤ π(G_n) * exp (-2 * n * t n * τSeq n)} ≤ 8 / (n * t n)`. -/
theorem lemma_partition_lower_bound_nonasymptotic {π : Measure Θ} [IsProbabilityMeasure π]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {K V : Θ → Θ → ℝ} {θStar : Θ} {τSeq t : ℕ → ℝ}
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t)
    {n : ℕ} (hn : 1 ≤ n) (hτ_pos : 0 < τSeq n)
    (hlog2 : Real.log 2 ≤ (1 / 2) * (n : ℝ) * τSeq n * t n)
    (hG_pos : 0 < π.real (klvNeighborhood K V θStar (t n))) :
    (P n).real {y : Yn n |
      centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
        π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n)} ≤
      8 / ((n : ℝ) * t n) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t n := hprior.t_pos n
  let G : Set Θ := klvNeighborhood K V θStar (t n)
  have hG_meas : MeasurableSet G :=
    measurableSet_klvNeighborhood hprior.measurable_K hprior.measurable_V (t n)
  let B : Set (Θ × Yn n) := {p | t n / 2 ≤ |(Ln n p.2 θStar - Ln n p.2 p.1) - K θStar p.1|}
  have hB_meas : MeasurableSet B := by
    have hd_meas := hprior.measurable_loss_diff n; have hK_meas := hprior.measurable_K
    have hfluc : Measurable fun p : Θ × Yn n ↦
        |(Ln n p.2 θStar - Ln n p.2 p.1) - K θStar p.1| := by fun_prop
    exact measurableSet_le measurable_const hfluc
  let S : Set (Θ × Yn n) := (G ×ˢ (univ : Set (Yn n))) ∩ B
  have hS_meas : MeasurableSet S := (hG_meas.prod MeasurableSet.univ).inter hB_meas
  let By : Yn n → Set Θ := fun y ↦ {θ | (θ, y) ∈ B}
  let Bθ : Θ → Set (Yn n) := fun θ ↦ {y | (θ, y) ∈ B}
  have hBy_meas : ∀ y : Yn n, MeasurableSet (By y) :=
    fun y ↦ hB_meas.preimage (measurable_id.prodMk measurable_const)
  have hBθ_meas : ∀ θ : Θ, MeasurableSet (Bθ θ) :=
    fun θ ↦ hB_meas.preimage (measurable_const.prodMk measurable_id)
  have hcheb : ∀ θ ∈ G, (P n) (Bθ θ) ≤ ENNReal.ofReal (4 / ((n : ℝ) * t n)) := fun θ hθ ↦ by
    let sqf : Yn n → ℝ := fun y ↦ ((Ln n y θStar - Ln n y θ) - K θStar θ) ^ 2
    have hsq_int : Integrable sqf (P n) := hprior.integrable_sq_loss_diff hn hθ
    have hpt : ∀ᵐ y ∂(P n).restrict (Bθ θ), t n ^ 2 / 4 ≤ sqf y := by
      filter_upwards [ae_restrict_mem (hBθ_meas θ)] with y hy
      change t n / 2 ≤ |(Ln n y θStar - Ln n y θ) - K θStar θ| at hy; dsimp only [sqf]
      nlinarith [sq_abs ((Ln n y θStar - Ln n y θ) - K θStar θ),
        abs_nonneg ((Ln n y θStar - Ln n y θ) - K θStar θ)]
    have hset_le : (P n).real (Bθ θ) * (t n ^ 2 / 4) ≤ ∫ y, sqf y ∂(P n) := by
      calc (P n).real (Bθ θ) * (t n ^ 2 / 4)
          = ∫ _ in Bθ θ, (t n ^ 2 / 4) ∂(P n) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in Bθ θ, sqf y ∂(P n) :=
            integral_mono_ae (integrable_const _) hsq_int.integrableOn hpt
        _ ≤ ∫ y, sqf y ∂(P n) :=
            setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hmul_n : (P n).real (Bθ θ) * ((n : ℝ) * (t n ^ 2 / 4)) ≤ t n := by
      linarith [mul_le_mul_of_nonneg_left hset_le hn_pos.le,
        hprior.variance_loss_diff_le hn hθ, (mem_klvNeighborhood_iff_and.mp hθ).2]
    have hreal_le : (P n).real (Bθ θ) ≤ 4 / ((n : ℝ) * t n) := by
      calc (P n).real (Bθ θ)
          ≤ t n / ((n : ℝ) * (t n ^ 2 / 4)) :=
            (le_div_iff₀ (by positivity : 0 < (n : ℝ) * (t n ^ 2 / 4))).mpr hmul_n
        _ = 4 / ((n : ℝ) * t n) := by have := hn_pos.ne'; have := ht_pos.ne'; field_simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) (Bθ θ))]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hlint_le : ∫⁻ y, π (G ∩ By y) ∂(P n) ≤ ENNReal.ofReal (4 / ((n : ℝ) * t n)) * π G := by
    have hp1 : (π.prod (P n)) S = ∫⁻ y, π (G ∩ By y) ∂(P n) :=
      (Measure.prod_apply_symm hS_meas).trans
        (lintegral_congr fun y ↦ congrArg π (by ext θ; simp [S, By]))
    have hp2 : (π.prod (P n)) S = ∫⁻ θ in G, (P n) (Bθ θ) ∂π := by
      rw [Measure.prod_apply hS_meas, ← lintegral_indicator hG_meas]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ G
      · rw [indicator_of_mem hθ]; congr 1; ext y; simp [S, Bθ, hθ]
      · rw [indicator_of_notMem hθ, show Prod.mk θ ⁻¹' S = ∅ by ext y; simp [S, hθ], measure_empty]
    rw [← hp1, hp2]
    exact (setLIntegral_mono' hG_meas fun θ hθ ↦ hcheb θ hθ).trans_eq
      (by rw [lintegral_const, Measure.restrict_apply_univ])
  have hmeas_g : Measurable fun y : Yn n ↦ π (G ∩ By y) := by
    let S_swap : Set (Yn n × Θ) := Prod.swap ⁻¹' S
    have hind : Measurable fun p : Yn n × Θ ↦ S_swap.indicator (fun _ ↦ (1 : ℝ≥0∞)) p :=
      measurable_const.indicator (hS_meas.preimage measurable_swap)
    have heq : (fun y : Yn n ↦ π (G ∩ By y)) =
        fun y : Yn n ↦ ∫⁻ θ, S_swap.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, θ) ∂π := by
      ext y
      have hind_eq : (fun θ : Θ ↦ S_swap.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, θ)) =
          (G ∩ By y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext θ; by_cases h : θ ∈ G ∩ By y
        · have hs : (y, θ) ∈ S_swap := by simpa [S_swap, S, By] using h
          rw [indicator_of_mem hs, indicator_of_mem h]
        · have hs : (y, θ) ∉ S_swap := by simpa [S_swap, S, By] using h
          rw [indicator_of_notMem hs, indicator_of_notMem h]
      rw [hind_eq, lintegral_indicator (hG_meas.inter (hBy_meas y)), lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    rw [heq]; exact hind.lintegral_prod_right'
  let E_fluc : Set (Yn n) := {y | ENNReal.ofReal ((1 / 2 : ℝ) * π.real G) ≤ π (G ∩ By y)}
  have hmarkov2 : ENNReal.ofReal ((1 / 2 : ℝ) * π.real G) * (P n) E_fluc ≤
      ENNReal.ofReal (4 / ((n : ℝ) * t n) * π.real G) := by
    refine (mul_meas_ge_le_lintegral₀ hmeas_g.aemeasurable _).trans (hlint_le.trans_eq ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top π G), ← measureReal_def,
      ← ENNReal.ofReal_mul (by positivity)]
  have hfluc_real : (P n).real E_fluc ≤ 8 / ((n : ℝ) * t n) := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hto
    calc (P n).real E_fluc
        ≤ (4 / ((n : ℝ) * t n) * π.real G) / ((1 / 2 : ℝ) * π.real G) :=
          (le_div_iff₀ (by positivity : 0 < (1 / 2 : ℝ) * π.real G)).mpr (by linarith)
      _ = 8 / ((n : ℝ) * t n) := by
          have hG_ne : π.real G ≠ 0 := hG_pos.ne'
          have := hn_pos.ne'; have := ht_pos.ne'; field_simp; norm_num
  refine (measureReal_mono fun y hy ↦ ?_).trans hfluc_real
  change centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
    π.real G * Real.exp (-2 * (n : ℝ) * t n * τSeq n) at hy
  change ENNReal.ofReal ((1 / 2 : ℝ) * π.real G) ≤ π (G ∩ By y)
  by_contra hlt; rw [not_le] at hlt
  have hlt_real : π.real (G ∩ By y) < (1 / 2 : ℝ) * π.real G := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top π _) ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h
  have hdiff_meas : MeasurableSet (G \ By y) := hG_meas.diff (hBy_meas y)
  have hdisj : Disjoint (G \ By y) (G ∩ By y) := disjoint_sdiff_left.mono_right inter_subset_right
  have hadd_G : π.real (G \ By y) + π.real (G ∩ By y) = π.real G := by
    rw [← measureReal_union hdisj (hG_meas.inter (hBy_meas y)), sdiff_union_inter]
  have hdiff_gt : (1 / 2 : ℝ) * π.real G < π.real (G \ By y) := by linarith
  have hpt_exp : ∀ᵐ θ ∂π.restrict (G \ By y),
      Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) ≤
        Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)) := by
    filter_upwards [ae_restrict_mem hdiff_meas] with θ ⟨hθG, hθB⟩
    change ¬ t n / 2 ≤ |(Ln n y θStar - Ln n y θ) - K θStar θ| at hθB
    have hK_le : K θStar θ ≤ t n := (mem_klvNeighborhood_iff_and.mp hθG).1
    have hloss_gt : -(3 / 2 : ℝ) * t n < Ln n y θ - Ln n y θStar := by
      linarith [(abs_lt.mp (lt_of_not_ge hθB)).2]
    exact Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left hloss_gt.le (mul_nonneg hn_pos.le hτ_pos.le)])
  have hZ_ge1 : π.real (G \ By y) * Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) ≤
      centeredGibbsPartition π n (τSeq n) (Ln n y) θStar := by
    rw [centeredGibbsPartition_def]
    calc π.real (G \ By y) * Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n)
        = ∫ _ in G \ By y, Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) ∂π := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ θ in G \ By y, Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)) ∂π :=
            integral_mono_ae (integrable_const _) (hprior.integrable_gibbs hn y).integrableOn
              hpt_exp
      _ ≤ ∫ θ, Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)) ∂π :=
            setIntegral_le_integral (hprior.integrable_gibbs hn y)
              (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hexp_half : Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (by rw [one_div, Real.log_inv]; linarith)).trans_eq
      (Real.exp_log (by positivity))
  have hexp_prod : Real.exp (-2 * (n : ℝ) * t n * τSeq n) ≤
      (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) := by
    rw [show -2 * (n : ℝ) * t n * τSeq n = -(1 / 2 : ℝ) * (n : ℝ) * t n * τSeq n +
      -(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hexp_half (Real.exp_nonneg _)
  have hZ_gt : π.real G * Real.exp (-2 * (n : ℝ) * t n * τSeq n) <
      centeredGibbsPartition π n (τSeq n) (Ln n y) θStar :=
    calc π.real G * Real.exp (-2 * (n : ℝ) * t n * τSeq n)
        ≤ ((1 / 2 : ℝ) * π.real G) * Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) := by
          linarith [mul_le_mul_of_nonneg_left hexp_prod hG_pos.le]
      _ < π.real (G \ By y) * Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * t n * τSeq n) :=
          mul_lt_mul_of_pos_right hdiff_gt (Real.exp_pos _)
      _ ≤ centeredGibbsPartition π n (τSeq n) (Ln n y) θStar := hZ_ge1
  linarith
/-- **Asymptotic shrinking-temperature partition lower bound**: under `HasPriorKLVNeighborhoodMass`
with `0 < τSeq n` and `τSeq n → 0`, eventually in `n`,
`(P n).real {y | Z_n ≤ π(G_n) * exp (-2 * n * t n * τSeq n)} ≤ 2 * (n * τSeq n * t n)⁻¹`, and
`(P n).real {y | π(G_n) * exp (-2 * n * t n * τSeq n) < Z_n} → 1`. -/
theorem lemma_extra1 {π : Measure Θ} [IsProbabilityMeasure π]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {K V : Θ → Θ → ℝ} {θStar : Θ} {τSeq t : ℕ → ℝ}
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t)
    (hτ_pos : ∀ n : ℕ, 0 < τSeq n) (hτ_zero : Tendsto τSeq atTop (nhds 0)) :
    (∀ᶠ n : ℕ in atTop,
      (P n).real {y : Yn n |
        centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
          π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n)} ≤
        2 * ((n : ℝ) * τSeq n * t n)⁻¹) ∧
    Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
      π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n) <
        centeredGibbsPartition π n (τSeq n) (Ln n y) θStar}) atTop (nhds 1) := by
  rcases hprior.prior_mass with ⟨c₀, hc₀_pos, hG_ev⟩
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      (P n).real {y : Yn n |
        centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
          π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n)} ≤
        2 * ((n : ℝ) * τSeq n * t n)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, hG_ev,
      hprior.tendsto_scaled.eventually (eventually_ge_atTop (2 * Real.log 2)),
      hτ_zero.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 4))]
      with n hn hG_lb hlog hquarter
    have hG_pos : 0 < π.real (klvNeighborhood K V θStar (t n)) :=
      lt_of_lt_of_le (mul_pos hc₀_pos (Real.exp_pos _)) hG_lb
    refine (lemma_partition_lower_bound_nonasymptotic hprior hn (hτ_pos n) (by linarith)
      hG_pos).trans ?_
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have ht_pos : 0 < t n := hprior.t_pos n; have hτn_pos : 0 < τSeq n := hτ_pos n
    calc 8 / ((n : ℝ) * t n)
        = (8 * τSeq n) / ((n : ℝ) * τSeq n * t n) := by
            have := hn_pos.ne'; have := ht_pos.ne'; have := hτn_pos.ne'; field_simp
      _ ≤ (8 * (1 / 4 : ℝ)) / ((n : ℝ) * τSeq n * t n) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * ((n : ℝ) * τSeq n * t n)⁻¹ := by rw [← div_eq_mul_inv]; ring
  refine ⟨hbound_ev, ?_⟩
  have hrhs_zero : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * τSeq n * t n)⁻¹) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * τSeq n * t n)⁻¹) atTop (nhds 0) := by
      have hcongr : (fun n : ℕ ↦ ((n : ℝ) * τSeq n * t n)⁻¹) =
          fun n : ℕ ↦ ((n : ℝ) * t n * τSeq n)⁻¹ := funext fun _ ↦ by congr 1; ring
      rw [hcongr]; exact tendsto_inv_atTop_zero.comp hprior.tendsto_scaled
    simpa only [mul_zero] using hinv.const_mul 2
  have hbad_zero := squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hbound_ev hrhs_zero
  have heq_compl : (fun n : ℕ ↦ (P n).real {y : Yn n |
        π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n) <
          centeredGibbsPartition π n (τSeq n) (Ln n y) θStar}) =
      fun n : ℕ ↦ 1 - (P n).real {y : Yn n |
        centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
          π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n)} := by
    ext n
    let E_bad : Set (Yn n) := {y | centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
      π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n)}
    have hcompl : {y : Yn n | π.real (klvNeighborhood K V θStar (t n)) *
        Real.exp (-2 * (n : ℝ) * t n * τSeq n) <
        centeredGibbsPartition π n (τSeq n) (Ln n y) θStar} = E_badᶜ := by ext y; simp [E_bad]
    rw [hcompl, measureReal_compl_prob (P n)
      (measurableSet_le (hprior.measurable_partition n) measurable_const)]
  rw [heq_compl]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
/-- **Shrinking-temperature Gibbs posterior concentration**: under `HasUniformLossDecay` and
`HasPriorKLVNeighborhoodMass` with shrinking temperature `τSeq → 0`, setting
`εSeq n = max (s n) √(t n)`, there exist constants `c > 0`, `C₀ > 0`, and `K₀ > 0` such that for
every `K_mult ≥ K₀`, `C₀ * exp (-n * K_mult ^ 2 * c * τSeq n * εSeq n ^ 2 / 2) → 0` and the
`(P n)`-probability that `(centeredGibbsPosterior ...).real (paramBall d θStar (K_mult * εSeq n))ᶜ`
is bounded by it converges to `1`. -/
theorem lemma_extra_conv {π : Measure Θ} [IsProbabilityMeasure π]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ln : ∀ n : ℕ, Yn n → Θ → ℝ} {d K V : Θ → Θ → ℝ} {θStar : Θ}
    {τSeq s t : ℕ → ℝ} {c₁ : ℝ}
    (hd_meas : Measurable fun θ ↦ d θ θStar)
    (hdecay : HasUniformLossDecay P Ln d θStar τSeq s c₁)
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t)
    (hτ_zero : Tendsto τSeq atTop (nhds 0)) :
    let εSeq : ℕ → ℝ := fun n ↦ max (s n) √(t n)
    ∃ c > 0, ∃ C₀ > 0, ∃ K₀ > 0, ∀ {K_mult : ℝ}, K₀ ≤ K_mult →
      Tendsto (fun n : ℕ ↦ C₀ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c * τSeq n * εSeq n ^ 2 / 2))
        atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
        (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar).real
          (paramBall d θStar (K_mult * εSeq n))ᶜ ≤
          C₀ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c * τSeq n * εSeq n ^ 2 / 2)})
        atTop (nhds 1) := by
  intro εSeq
  rcases hprior.prior_mass with ⟨c₀, hc₀_pos, hG_ev⟩
  let K₀ : ℝ := max 1 √(8 / c₁)
  have hc₁_pos : 0 < c₁ := hdecay.c₁_pos
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, c₀⁻¹, inv_pos.mpr hc₀_pos, K₀, hK₀_pos, fun {K_mult} hK_mult ↦ ?_⟩
  have hK_pos : 0 < K_mult := lt_of_lt_of_le hK₀_pos hK_mult
  have htail_bound_zero :
      Tendsto (fun n : ℕ ↦ c₀⁻¹ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c₁ * τSeq n * εSeq n ^ 2 / 2))
        atTop (nhds 0) := by
    have hexp_z : Tendsto (fun n : ℕ ↦
        Real.exp (-(n : ℝ) * K_mult ^ 2 * c₁ * τSeq n * εSeq n ^ 2 / 2)) atTop (nhds 0) := by
      have hcongr : (fun n : ℕ ↦ Real.exp (-(n : ℝ) * K_mult ^ 2 * c₁ * τSeq n * εSeq n ^ 2 / 2)) =
          fun n : ℕ ↦ Real.exp (-((K_mult ^ 2 * c₁ / 2) * ((n : ℝ) * τSeq n * εSeq n ^ 2))) :=
        funext fun _ ↦ by congr 1; ring
      rw [hcongr]
      exact tendsto_exp_neg_const_mul_atTop (by positivity) (hdecay.tendsto_scaled_max_sqrt t)
    simpa using hexp_z.const_mul c₀⁻¹
  refine ⟨htail_bound_zero, ?_⟩
  have hK_ge1 : 1 ≤ K_mult := (le_max_left 1 √(8 / c₁)).trans hK_mult
  have hK_sq : 8 / c₁ ≤ K_mult ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right 1 √(8 / c₁)).trans hK_mult) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hc₁_K : 8 ≤ c₁ * K_mult ^ 2 := (div_le_iff₀' hc₁_pos).mp hK_sq
  let r : ℕ → ℝ := fun n ↦ K_mult * εSeq n
  have hr_ge_s : ∀ n : ℕ, s n ≤ r n := fun n ↦
    (one_mul (s n)).symm.le.trans ((mul_le_mul_of_nonneg_right hK_ge1 (hdecay.s_pos n).le).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le))
  let E_decay : ∀ n : ℕ, Set (Yn n) := fun n ↦ {y : Yn n |
    ∃ θ : Θ, r n ≤ d θ θStar ∧
      -(c₁ * (n : ℝ) * r n ^ 2 * τSeq n) < (n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)}
  let E_part : ∀ n : ℕ, Set (Yn n) := fun n ↦ {y : Yn n |
    centeredGibbsPartition π n (τSeq n) (Ln n y) θStar ≤
      π.real (klvNeighborhood K V θStar (t n)) * Real.exp (-2 * (n : ℝ) * t n * τSeq n)}
  have hpart_zero : Tendsto (fun n : ℕ ↦ (P n).real (E_part n)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * τSeq n * t n)⁻¹) atTop (nhds 0) := by
      have hcongr : (fun n : ℕ ↦ ((n : ℝ) * τSeq n * t n)⁻¹) =
          fun n : ℕ ↦ ((n : ℝ) * t n * τSeq n)⁻¹ := funext fun _ ↦ by congr 1; ring
      rw [hcongr]; exact tendsto_inv_atTop_zero.comp hprior.tendsto_scaled
    have hrhs_zero : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * τSeq n * t n)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using hinv.const_mul 2
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (lemma_extra1 hprior hdecay.τSeq_pos hτ_zero).1 hrhs_zero
  let Good : ∀ n : ℕ, Set (Yn n) := fun n ↦ {y : Yn n |
    (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar).real
      (paramBall d θStar (K_mult * εSeq n))ᶜ ≤
      c₀⁻¹ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c₁ * τSeq n * εSeq n ^ 2 / 2)}
  have hGood_meas : ∀ n : ℕ, MeasurableSet (Good n) := fun n ↦ by
    let κ : Kernel (Yn n) Θ := ⟨_, hprior.measurable_posterior n⟩
    exact measurableSet_le
      (κ.measurable_coe (measurableSet_paramBall hd_meas _).compl).ennreal_toReal measurable_const
  have hGood_compl_zero : Tendsto (fun n : ℕ ↦ (P n).real (Good n)ᶜ) atTop (nhds 0) := by
    have hsum_zero : Tendsto (fun n : ℕ ↦ (P n).real (E_decay n) + (P n).real (E_part n))
        atTop (nhds 0) := by simpa using (hdecay.uniform_decay hr_ge_s).add hpart_zero
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
    filter_upwards [eventually_ge_atTop 1, hG_ev] with n hn hG_lb
    have hsub : (Good n)ᶜ ⊆ E_decay n ∪ E_part n := fun y hy ↦ by
      by_contra hnot; rw [mem_union, not_or] at hnot; rcases hnot with ⟨hy_dec, hy_part⟩; apply hy
      change (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar).real
        (paramBall d θStar (r n))ᶜ ≤
        c₀⁻¹ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c₁ * τSeq n * εSeq n ^ 2 / 2)
      have hAc_meas : MeasurableSet (paramBall d θStar (r n))ᶜ :=
        (measurableSet_paramBall hd_meas (r n)).compl
      rw [centeredGibbsPosterior_real_apply hAc_meas (hprior.integrable_gibbs hn y)]
      have hZ_eq : c₀ * Real.exp (-4 * (n : ℝ) * τSeq n * t n) =
          (c₀ * Real.exp (-2 * (n : ℝ) * τSeq n * t n)) *
            Real.exp (-2 * (n : ℝ) * t n * τSeq n) := by
        symm; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hZ_lb : c₀ * Real.exp (-4 * (n : ℝ) * τSeq n * t n) ≤
          centeredGibbsPartition π n (τSeq n) (Ln n y) θStar :=
        (hZ_eq.trans_le (mul_le_mul_of_nonneg_right hG_lb (Real.exp_nonneg _))).trans
          (lt_of_not_ge hy_part).le
      have hnum_le : ∫ θ in (paramBall d θStar (r n))ᶜ,
          Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)) ∂π ≤
          Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) := by
        have hpt : ∀ᵐ θ ∂π.restrict (paramBall d θStar (r n))ᶜ,
            Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)) ≤
              Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) := by
          filter_upwards [ae_restrict_mem hAc_meas] with θ hθ
          rw [mem_compl_paramBall_iff] at hθ
          exact Real.exp_le_exp.mpr (le_of_not_gt fun hgt ↦ hy_dec ⟨θ, hθ.le, hgt⟩)
        have hπAc_le1 : π.real (paramBall d θStar (r n))ᶜ ≤ 1 := by simp
        calc ∫ θ in (paramBall d θStar (r n))ᶜ,
              Real.exp ((n : ℝ) * τSeq n * (Ln n y θ - Ln n y θStar)) ∂π
            ≤ ∫ _ in (paramBall d θStar (r n))ᶜ,
                Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) ∂π :=
              integral_mono_ae (hprior.integrable_gibbs hn y).integrableOn
                (integrable_const _) hpt
          _ = π.real (paramBall d θStar (r n))ᶜ *
                Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) :=
              mul_le_mul_of_nonneg_right hπAc_le1 (Real.exp_nonneg _)
          _ = Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) := one_mul _
      have ht_le_ε : t n ≤ εSeq n ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (s n) √(t n)) 2
        rwa [Real.sq_sqrt (hprior.t_pos n).le] at h
      have hexp_comb : Real.exp (-(c₁ * (n : ℝ) * r n ^ 2 * τSeq n)) /
          (c₀ * Real.exp (-4 * (n : ℝ) * τSeq n * t n)) ≤
          c₀⁻¹ * Real.exp (-(n : ℝ) * K_mult ^ 2 * c₁ * τSeq n * εSeq n ^ 2 / 2) := by
        rw [div_mul_eq_div_div_swap, div_eq_inv_mul, ← Real.exp_sub]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hc₀_pos.le)
        rw [show r n ^ 2 = K_mult ^ 2 * εSeq n ^ 2 by dsimp only [r]; ring]
        have hn_nn : 0 ≤ (n : ℝ) * τSeq n := mul_nonneg (Nat.cast_nonneg n) (hdecay.τSeq_pos n).le
        linarith [mul_le_mul_of_nonneg_left ht_le_ε hn_nn,
          mul_le_mul_of_nonneg_right hc₁_K (mul_nonneg hn_nn (sq_nonneg (εSeq n)))]
      exact (div_le_div₀ (Real.exp_nonneg _) hnum_le (mul_pos hc₀_pos (Real.exp_pos _))
        hZ_lb).trans hexp_comb
    exact (measureReal_mono hsub).trans (measureReal_union_le (E_decay n) (E_part n))
  have heq : (fun n : ℕ ↦ (P n).real (Good n)) = fun n : ℕ ↦ 1 - (P n).real (Good n)ᶜ := by
    ext n; rw [measureReal_compl_prob (P n) (hGood_meas n)]; ring
  rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hGood_compl_zero
/-- **Shrinking-temperature predictive total-variation high-probability convergence**: combining
`lemma_extra_conv` with `IsLocalHellingerLipschitz` (constant modulus `M₀ > 0`), there exist
`C₁ > 0` and a nonnegative sequence `rem → 0` such that `C₁ * εSeq n + rem n → 0` and
`(P n).real {y | predictiveTvDist P_⋆ P_{π_n^(τ_n)(·|y)} ≤ C₁ * εSeq n + rem n} → 1`. -/
theorem shrinking_temp_predictive_tvd_bound {lam : Measure X} [SigmaFinite lam]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {Ln : ∀ n : ℕ, Yn n → Θ → ℝ}
    {d K V : Θ → Θ → ℝ} {θStar : Θ} {ε₀ M₀ c₁ : ℝ} {τSeq s t : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hd_meas : Measurable fun θ ↦ d θ θStar)
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ (fun _ ↦ M₀))
    (hdecay : HasUniformLossDecay P Ln d θStar τSeq s c₁)
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t)
    (hτ_zero : Tendsto τSeq atTop (nhds 0)) :
    let εSeq : ℕ → ℝ := fun n ↦ max (s n) √(t n)
    ∃ (C₁ : ℝ) (rem : ℕ → ℝ), 0 < C₁ ∧ (∀ n : ℕ, 0 ≤ rem n) ∧ Tendsto rem atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ C₁ * εSeq n + rem n) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (P n).real {y : Yn n |
        predictiveTvDist (modelMeasure lam (f n y) θStar)
          (predictiveMeasure lam (f n y)
            (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar)) ≤
          C₁ * εSeq n + rem n}) atTop (nhds 1) := by
  intro εSeq
  have hconv0 := lemma_extra_conv hd_meas hdecay hprior hτ_zero
  dsimp only at hconv0
  rcases hconv0 with ⟨c, _, C₀, hC₀_pos, K₀, hK₀_pos, hconv⟩
  rcases hconv le_rfl with ⟨hrem_zero, htail_one⟩
  have hM₀_pos : 0 < M₀ := hlip.M_pos hlip.ε₀_pos le_rfl
  let C₁ : ℝ := √M₀ * K₀
  let rem : ℕ → ℝ := fun n ↦ C₀ * Real.exp (-(n : ℝ) * K₀ ^ 2 * c * τSeq n * εSeq n ^ 2 / 2)
  have hεSeq_pos : ∀ n : ℕ, 0 < εSeq n :=
    fun n ↦ lt_of_lt_of_le (hdecay.s_pos n) (le_max_left _ _)
  have hεSeq_zero : Tendsto εSeq atTop (nhds 0) := by
    have hsqrt_t : Tendsto (fun n : ℕ ↦ √(t n)) atTop (nhds 0) := by
      rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hprior.tendsto_t
    simpa [εSeq] using hdecay.tendsto_s.max hsqrt_t
  have htot_zero : Tendsto (fun n : ℕ ↦ C₁ * εSeq n + rem n) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using (hεSeq_zero.const_mul C₁).add hrem_zero
  refine ⟨C₁, rem, mul_pos (Real.sqrt_pos.mpr hM₀_pos) hK₀_pos, fun _ ↦ by positivity,
    hrem_zero, htot_zero, ?_⟩
  have hrad_zero : Tendsto (fun n : ℕ ↦ K₀ * εSeq n) atTop (nhds 0) := by
    simpa using hεSeq_zero.const_mul K₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htail_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ by simp)
  filter_upwards [eventually_ge_atTop 1, hrad_zero.eventually (ge_mem_nhds hlip.ε₀_pos)]
    with n hn hrad_le
  refine measureReal_mono fun y hy ↦ ?_
  change (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar).real
    (paramBall d θStar (K₀ * max (s n) √(t n)))ᶜ ≤ rem n at hy
  change predictiveTvDist (modelMeasure lam (f n y) θStar)
    (predictiveMeasure lam (f n y) (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar)) ≤
    C₁ * εSeq n + rem n
  have := isProbabilityMeasure_centeredGibbsPosterior (hprior.integrable_gibbs hn y)
  have htv := predictiveTvDist_oracle_predictiveMeasure_le hf hd hd_meas hlip n y
    (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar)
    (mul_pos hK₀_pos (hεSeq_pos n)) hrad_le
  have hmul_eq : √M₀ * (K₀ * εSeq n) = C₁ * εSeq n := by dsimp only [C₁]; ring
  dsimp only [εSeq] at htv hmul_eq ⊢; linarith
/-- **Shrinking-temperature expected predictive total-variation convergence**: under the hypotheses
of `shrinking_temp_predictive_tvd_bound`, the expected oracle-to-posterior predictive total
variation `∫ y, predictiveTvDist P_⋆ P_{π_n^(τ_n)(·|y)} ∂(P n)` converges to `0` as `n → ∞`. -/
theorem shrinking_temp_predictive_tvd_expectation {lam : Measure X} [SigmaFinite lam]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {P : ∀ n : ℕ, Measure (Yn n)} [∀ n, IsProbabilityMeasure (P n)]
    {f : ∀ n : ℕ, Yn n → Θ → X → ℝ} {Ln : ∀ n : ℕ, Yn n → Θ → ℝ}
    {d K V : Θ → Θ → ℝ} {θStar : Θ} {ε₀ M₀ c₁ : ℝ} {τSeq s t : ℕ → ℝ}
    (hf : IsPredictiveModelFamily lam f) (hd : IsParamDivergence d)
    (hd_meas : Measurable fun θ ↦ d θ θStar)
    (hlip : IsLocalHellingerLipschitz lam f d θStar ε₀ (fun _ ↦ M₀))
    (hdecay : HasUniformLossDecay P Ln d θStar τSeq s c₁)
    (hprior : HasPriorKLVNeighborhoodMass π P Ln K V θStar τSeq t)
    (hτ_zero : Tendsto τSeq atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∫ y : Yn n,
      predictiveTvDist (modelMeasure lam (f n y) θStar)
        (predictiveMeasure lam (f n y)
          (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar)) ∂(P n))
      atTop (nhds 0) := by
  have hb0 := shrinking_temp_predictive_tvd_bound hf hd hd_meas hlip hdecay hprior hτ_zero
  dsimp only at hb0
  rcases hb0 with ⟨C₁, rem, hC₁_pos, hrem_nn, _, htot_zero, hprob_one⟩
  let b : ℕ → ℝ := fun n ↦ C₁ * max (s n) √(t n) + rem n
  let T : ∀ n : ℕ, Yn n → ℝ := fun n y ↦ predictiveTvDist (modelMeasure lam (f n y) θStar)
    (predictiveMeasure lam (f n y) (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar))
  have hcompl_zero : Tendsto (fun n : ℕ ↦ 1 - (P n).real {y | T n y ≤ b n}) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprob_one
  have hupper_zero : Tendsto (fun n : ℕ ↦ b n + (1 - (P n).real {y | T n y ≤ b n}))
      atTop (nhds 0) := by simpa only [add_zero] using htot_zero.add hcompl_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
    predictiveTvDist_nonneg _ _) ?_ hupper_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hπ_prob : ∀ y : Yn n,
      IsProbabilityMeasure (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar) :=
    fun y ↦ isProbabilityMeasure_centeredGibbsPosterior (hprior.integrable_gibbs hn y)
  have hT_meas := hf.measurable_predictiveTvDist_predictiveMeasure n θStar
    (hprior.measurable_posterior n) hπ_prob
  have hT_le1 : ∀ y : Yn n, T n y ≤ 1 := fun y ↦ by
    have := hf.isProbabilityMeasure_modelMeasure n y θStar; have := hπ_prob y
    have := hf.isProbabilityMeasure_predictiveMeasure n y
      (centeredGibbsPosterior π n (τSeq n) (Ln n y) θStar)
    exact predictiveTvDist_le_one _ _
  have hbn_nn : 0 ≤ b n := add_nonneg
    (mul_nonneg hC₁_pos.le (lt_of_lt_of_le (hdecay.s_pos n) (le_max_left _ _)).le) (hrem_nn n)
  have ⟨_, hsplit⟩ := integral_le_add_compl_of_le_one (P n) hT_meas
    (fun _ ↦ predictiveTvDist_nonneg _ _) hT_le1 hbn_nn
  rwa [measureReal_compl_prob (P n) (measurableSet_le hT_meas measurable_const)] at hsplit
end ShrinkingTemperatureTheory

end Papers.arxiv_2408_08806
