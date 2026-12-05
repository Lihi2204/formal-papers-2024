module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "High Probability Latency Sequential Change Detection over an Unknown Finite Horizon",
   arXiv:2408.05817 (v1), https://arxiv.org/abs/2408.05817v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Problem Formulation and Change-of-Measure Foundations for Finite-Horizon QCD

This module formalizes the probabilistic model, natural observation filtration, likelihood-ratio
change-of-measure identities, cumulant generating function $\Lambda(\theta)$, upper constant $C$,
and finite-horizon quickest change detection (QCD) minimax latency optimization problem from
Yu-Han Huang and Venugopal V. Veeravalli, *High Probability Latency Quickest Change Detection over
a Finite Horizon* (`arXiv:2408.05817v1`), under standard Lean axioms.

## Main declarations

- Observation coordinates, likelihood ratios, and step/path measures:
  `Papers.arxiv_2408_05817.obs`, `Papers.arxiv_2408_05817.lr`, `Papers.arxiv_2408_05817.llr`,
  `Papers.arxiv_2408_05817.preStepMeasure`, `Papers.arxiv_2408_05817.postStepMeasure`,
  `Papers.arxiv_2408_05817.preChangeMeasure`, `Papers.arxiv_2408_05817.postChangeMeasure`,
  together with probability, i.i.d. law, and almost-sure positivity results.
- Natural observation filtration and likelihood-ratio measure change:
  `Papers.arxiv_2408_05817.obsFiltration`,
  `Papers.arxiv_2408_05817.postChangeMeasure_eq_preChangeMeasure_of_lt`,
  `Papers.arxiv_2408_05817.postChangeMeasure_stoppingTime_lt_eq`, and
  `Papers.arxiv_2408_05817.postChangeMeasure_real_le_mul_preChangeMeasure`.
- Null log-likelihood ratio CGF and upper constant:
  `Papers.arxiv_2408_05817.nullLLRCgf`, `Papers.arxiv_2408_05817.nullLLRCgf_neg_of_mem_Ioo`,
  `Papers.arxiv_2408_05817.chi2UpperConst`, `Papers.arxiv_2408_05817.chi2UpperConst_pos`, and
  `Papers.arxiv_2408_05817.klDiv_le_chi2UpperConst`.
- Finite-horizon QCD optimization:
  `Papers.arxiv_2408_05817.IsQCDFeasible`, `Papers.arxiv_2408_05817.optLatency`,
  `Papers.arxiv_2408_05817.IsObliviousQCDFeasible`,
  `Papers.arxiv_2408_05817.obliviousOptLatency`, and monotonicity/horizon-comparison theorems.

## Source correspondence

- `\label{sec:ProbForm}` (`arXiv:2408.05817v1`, Section II): sequential observation model,
  change-point measures $\mathbb{P}_\nu$ and $\mathbb{P}_\infty$, and oblivious stopping rules.
- `\label{eq:sample_distr}` (`arXiv:2408.05817v1`, Eq. (1)): pre-change density $f_0$ for $n < \nu$
  and post-change density $f_1$ for $n \ge \nu$ with respect to $\lambda$, formalized via
  `preStepMeasure`, `postStepMeasure`, `preChangeMeasure`, and `postChangeMeasure`.
- `\label{eq:QCD}` (`arXiv:2408.05817v1`, Eq. (2)): finite-horizon QCD optimization problem,
  formalized via `IsQCDFeasible`, `optLatency`, `IsObliviousQCDFeasible`, and
  `obliviousOptLatency`.
- `\label{eq:cumulant}` (`arXiv:2408.05817v1`, Eq. (8)): cumulant generating function
  $\Lambda(\theta) = \log \mathbb{E}_{f_1}[\exp(\theta \log(f_0(X) / f_1(X)))]$, formalized via
  `nullLLRCgf`.
- `\label{eq:C_const}` (`arXiv:2408.05817v1`, Eq. (13)): upper constant
  $C = \log \mathbb{E}_{f_1}[f_1(X) / f_0(X)]$, formalized via `chi2UpperConst`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05817

section ObservationsAndMeasures

variable {𝒳 : Type*}

/-- The `n`-th observation coordinate `ω ↦ ω n` on the sequence space `ℕ → 𝒳`. -/
def obs (n : ℕ) (ω : ℕ → 𝒳) : 𝒳 := ω n

theorem obs_def (n : ℕ) : obs (𝒳 := 𝒳) n = fun ω ↦ ω n := rfl

@[simp, grind =]
theorem obs_apply (n : ℕ) (ω : ℕ → 𝒳) : obs n ω = ω n := rfl

@[fun_prop]
theorem measurable_obs [MeasurableSpace 𝒳] (n : ℕ) : Measurable (obs (𝒳 := 𝒳) n) :=
  measurable_pi_apply n

/-- Pointwise likelihood ratio `f₁(x) / f₀(x)` between post-change and pre-change densities. -/
noncomputable def lr (f₀ f₁ : 𝒳 → ℝ) (x : 𝒳) : ℝ := f₁ x / f₀ x

theorem lr_def (f₀ f₁ : 𝒳 → ℝ) : lr f₀ f₁ = fun x ↦ f₁ x / f₀ x := rfl

@[simp, grind =]
theorem lr_apply (f₀ f₁ : 𝒳 → ℝ) (x : 𝒳) : lr f₀ f₁ x = f₁ x / f₀ x := rfl

@[fun_prop]
theorem measurable_lr [MeasurableSpace 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable (lr f₀ f₁) :=
  hf₁.div hf₀

theorem lr_nonneg {f₀ f₁ : 𝒳 → ℝ} (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x) (x : 𝒳) :
    0 ≤ lr f₀ f₁ x :=
  div_nonneg (hf₁ x) (hf₀ x)

/-- Pointwise log-likelihood ratio `log (f₁(x) / f₀(x))`. -/
noncomputable def llr (f₀ f₁ : 𝒳 → ℝ) (x : 𝒳) : ℝ := Real.log (f₁ x / f₀ x)

theorem llr_def (f₀ f₁ : 𝒳 → ℝ) : llr f₀ f₁ = fun x ↦ Real.log (f₁ x / f₀ x) := rfl

@[simp, grind =]
theorem llr_apply (f₀ f₁ : 𝒳 → ℝ) (x : 𝒳) : llr f₀ f₁ x = Real.log (f₁ x / f₀ x) := rfl

@[fun_prop]
theorem measurable_llr [MeasurableSpace 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable (llr f₀ f₁) :=
  (hf₁.div hf₀).log

variable [MeasurableSpace 𝒳]

/-- Pre-change single-step observation distribution `f₀ dλ` on `𝒳`. -/
noncomputable def preStepMeasure (lam : Measure 𝒳) (f₀ : 𝒳 → ℝ) : Measure 𝒳 :=
  lam.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))

theorem preStepMeasure_def (lam : Measure 𝒳) (f₀ : 𝒳 → ℝ) :
    preStepMeasure lam f₀ = lam.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) :=
  rfl

/-- Post-change single-step observation distribution `f₁ dλ` on `𝒳`. -/
noncomputable def postStepMeasure (lam : Measure 𝒳) (f₁ : 𝒳 → ℝ) : Measure 𝒳 :=
  lam.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))

theorem postStepMeasure_def (lam : Measure 𝒳) (f₁ : 𝒳 → ℝ) :
    postStepMeasure lam f₁ = lam.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) :=
  rfl

/-- The pre-change step measure is a probability measure when `f₀` integrates to `1`. -/
theorem isProbabilityMeasure_preStepMeasure {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) :
    IsProbabilityMeasure (preStepMeasure lam f₀) where
  measure_univ := by
    rw [preStepMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf₀_lint]

/-- The post-change step measure is a probability measure when `f₁` integrates to `1`. -/
theorem isProbabilityMeasure_postStepMeasure {lam : Measure 𝒳} {f₁ : 𝒳 → ℝ}
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) :
    IsProbabilityMeasure (postStepMeasure lam f₁) where
  measure_univ := by
    rw [postStepMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf₁_lint]

/-- A nonnegative measurable density with Lebesgue integral `1` is Bochner integrable. -/
theorem integrable_density_of_lintegral_eq_one {lam : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hf_lint : ∫⁻ x, ENNReal.ofReal (f x) ∂lam = 1) :
    Integrable f lam := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_of_nonneg (hf_nn _)]
  rw [hf_lint]
  exact ENNReal.one_lt_top

/-- A nonnegative measurable density with Lebesgue integral `1` has Bochner integral `1`. -/
theorem integral_density_eq_one {lam : Measure 𝒳} {f : 𝒳 → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hf_lint : ∫⁻ x, ENNReal.ofReal (f x) ∂lam = 1) :
    ∫ x, f x ∂lam = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
    hf_meas.aestronglyMeasurable, hf_lint, ENNReal.toReal_one]

/-- Bochner integration against `preStepMeasure lam f₀` reduces to integration against `lam`
weighted by `f₀`. -/
theorem integral_preStepMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_meas : Measurable f₀) (g : 𝒳 → E) :
    ∫ x, g x ∂preStepMeasure lam f₀ = ∫ x, f₀ x • g x ∂lam := by
  rw [preStepMeasure_def, integral_withDensity_eq_integral_toReal_smul hf₀_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hf₀_nn x)]

/-- Bochner integration against `postStepMeasure lam f₁` reduces to integration against `lam`
weighted by `f₁`. -/
theorem integral_postStepMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : Measure 𝒳} {f₁ : 𝒳 → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₁_meas : Measurable f₁) (g : 𝒳 → E) :
    ∫ x, g x ∂postStepMeasure lam f₁ = ∫ x, f₁ x • g x ∂lam := by
  rw [postStepMeasure_def, integral_withDensity_eq_integral_toReal_smul hf₁_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hf₁_nn x)]

/-- Bochner integrability with respect to `preStepMeasure lam f₀` is equivalent to
integrability of `x ↦ g x * f₀ x` with respect to `lam`. -/
theorem integrable_preStepMeasure_iff {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_meas : Measurable f₀) (g : 𝒳 → ℝ) :
    Integrable g (preStepMeasure lam f₀) ↔ Integrable (fun x ↦ g x * f₀ x) lam := by
  rw [preStepMeasure_def, integrable_withDensity_iff hf₀_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hf₀_nn x)]

/-- Bochner integrability with respect to `postStepMeasure lam f₁` is equivalent to
integrability of `x ↦ g x * f₁ x` with respect to `lam`. -/
theorem integrable_postStepMeasure_iff {lam : Measure 𝒳} {f₁ : 𝒳 → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₁_meas : Measurable f₁) (g : 𝒳 → ℝ) :
    Integrable g (postStepMeasure lam f₁) ↔ Integrable (fun x ↦ g x * f₁ x) lam := by
  rw [postStepMeasure_def, integrable_withDensity_iff hf₁_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hf₁_nn x)]

/-- Pre-change product measure `ℙ_∞` on `ℕ → 𝒳`, under which all observations follow `f₀`. -/
noncomputable def preChangeMeasure (lam : Measure 𝒳) (f₀ : 𝒳 → ℝ) : Measure (ℕ → 𝒳) :=
  Measure.infinitePi (fun _ : ℕ ↦ preStepMeasure lam f₀)

theorem preChangeMeasure_def (lam : Measure 𝒳) (f₀ : 𝒳 → ℝ) :
    preChangeMeasure lam f₀ = Measure.infinitePi (fun _ : ℕ ↦ preStepMeasure lam f₀) :=
  rfl

/-- Post-change product measure `ℙ_ν` on `ℕ → 𝒳`, under which `X_n ~ f₀` for `n < ν` and
`X_n ~ f₁` for `n ≥ ν`. -/
noncomputable def postChangeMeasure (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (ν : ℕ) :
    Measure (ℕ → 𝒳) :=
  Measure.infinitePi (fun n : ℕ ↦ if n < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁)

theorem postChangeMeasure_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (ν : ℕ) :
    postChangeMeasure lam f₀ f₁ ν =
      Measure.infinitePi
        (fun n : ℕ ↦ if n < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁) :=
  rfl

private lemma isProbabilityMeasure_postStepFamily {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (ν : ℕ) :
    ∀ k : ℕ, IsProbabilityMeasure
      (if k < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁) := by
  have := isProbabilityMeasure_preStepMeasure hf₀_lint
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  intro k
  split_ifs <;> infer_instance

/-- The pre-change path measure `ℙ_∞` is a probability measure. -/
theorem isProbabilityMeasure_preChangeMeasure {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) :
    IsProbabilityMeasure (preChangeMeasure lam f₀) := by
  have := isProbabilityMeasure_preStepMeasure hf₀_lint
  rw [preChangeMeasure_def]
  infer_instance

/-- The post-change path measure `ℙ_ν` is a probability measure. -/
theorem isProbabilityMeasure_postChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (ν : ℕ) :
    IsProbabilityMeasure (postChangeMeasure lam f₀ f₁ ν) := by
  let _ := isProbabilityMeasure_postStepFamily hf₀_lint hf₁_lint ν
  rw [postChangeMeasure_def]
  infer_instance

/-- Under `ℙ_∞`, the observation coordinates `(X_n)_{n ≥ 0}` are mutually independent. -/
theorem iIndepFun_obs_preChangeMeasure {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) :
    iIndepFun (obs (𝒳 := 𝒳)) (preChangeMeasure lam f₀) := by
  have := isProbabilityMeasure_preStepMeasure hf₀_lint
  rw [preChangeMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : 𝒳) ↦ x) (fun _ ↦ measurable_id)

/-- Under `ℙ_∞`, each observation coordinate `X_n` has law `preStepMeasure lam f₀`. -/
theorem hasLaw_obs_preChangeMeasure {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) (n : ℕ) :
    HasLaw (obs n) (preStepMeasure lam f₀) (preChangeMeasure lam f₀) := by
  have := isProbabilityMeasure_preStepMeasure hf₀_lint
  rw [preChangeMeasure_def]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ preStepMeasure lam f₀) n).hasLaw

/-- Under `ℙ_ν`, the observation coordinates `(X_n)_{n ≥ 0}` are mutually independent. -/
theorem iIndepFun_obs_postChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (ν : ℕ) :
    iIndepFun (obs (𝒳 := 𝒳)) (postChangeMeasure lam f₀ f₁ ν) := by
  let _ := isProbabilityMeasure_postStepFamily hf₀_lint hf₁_lint ν
  rw [postChangeMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : 𝒳) ↦ x) (fun _ ↦ measurable_id)

/-- Under `ℙ_ν`, for `n < ν`, `X_n` has law `preStepMeasure lam f₀`. -/
theorem hasLaw_obs_postChangeMeasure_of_lt {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {n ν : ℕ} (hn : n < ν) :
    HasLaw (obs n) (preStepMeasure lam f₀) (postChangeMeasure lam f₀ f₁ ν) := by
  let _ := isProbabilityMeasure_postStepFamily hf₀_lint hf₁_lint ν
  have h := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ if k < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁) n).hasLaw
  rw [postChangeMeasure_def, obs_def]
  simpa [hn] using h

/-- Under `ℙ_ν`, for `ν ≤ n`, `X_n` has law `postStepMeasure lam f₁`. -/
theorem hasLaw_obs_postChangeMeasure_of_ge {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {n ν : ℕ} (hn : ν ≤ n) :
    HasLaw (obs n) (postStepMeasure lam f₁) (postChangeMeasure lam f₀ f₁ ν) := by
  let _ := isProbabilityMeasure_postStepFamily hf₀_lint hf₁_lint ν
  have h := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ if k < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁) n).hasLaw
  rw [postChangeMeasure_def, obs_def]
  simpa [not_lt.mpr hn] using h

private lemma ae_forall_pos_infinitePi {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (μ : ℕ → Measure 𝒳) (hμ_ac : ∀ n, μ n ≪ lam) :
    ∀ᵐ ω ∂Measure.infinitePi μ, ∀ n, 0 < f₀ (ω n) ∧ 0 < f₁ (ω n) := by
  by_cases hprob : ∀ n, IsProbabilityMeasure (μ n)
  · let _ : ∀ n, IsProbabilityMeasure (μ n) := hprob
    have hboth : ∀ᵐ x ∂lam, 0 < f₀ x ∧ 0 < f₁ x := hf₀_pos.and hf₁_pos
    let N : Set 𝒳 := {x | ¬ (0 < f₀ x ∧ 0 < f₁ x)}
    let A : Set 𝒳 := toMeasurable lam N
    have hA_meas : MeasurableSet A := measurableSet_toMeasurable lam N
    have hNA : N ⊆ A := subset_toMeasurable lam N
    have hlamA : lam A = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hboth
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    refine measure_mono_null (Set.preimage_mono hNA) ?_
    have hmap : (Measure.infinitePi μ).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ n :=
      (measurePreserving_eval_infinitePi μ n).map_eq
    change (Measure.infinitePi μ) ((fun ω : ℕ → 𝒳 ↦ ω n) ⁻¹' A) = 0
    rw [← Measure.map_apply (measurable_pi_apply n) hA_meas, hmap]
    exact hμ_ac n hlamA
  · have hzero : Measure.infinitePi μ = 0 := by
      rw [Measure.infinitePi, dite_eq_right hprob]
    simp [hzero]

/-- Under `ℙ_∞`, both `f₀(ω_n)` and `f₁(ω_n)` are strictly positive at every index `n` almost
surely. -/
theorem ae_forall_pos_preChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x) :
    ∀ᵐ ω ∂preChangeMeasure lam f₀, ∀ n, 0 < f₀ (ω n) ∧ 0 < f₁ (ω n) := by
  rw [preChangeMeasure_def]
  exact ae_forall_pos_infinitePi hf₀_pos hf₁_pos _ fun _ ↦ withDensity_absolutelyContinuous _ _

/-- Under `ℙ_ν`, both `f₀(ω_n)` and `f₁(ω_n)` are strictly positive at every index `n` almost
surely. -/
theorem ae_forall_pos_postChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x) (ν : ℕ) :
    ∀ᵐ ω ∂postChangeMeasure lam f₀ f₁ ν, ∀ n, 0 < f₀ (ω n) ∧ 0 < f₁ (ω n) := by
  rw [postChangeMeasure_def]
  exact ae_forall_pos_infinitePi hf₀_pos hf₁_pos _
    fun n ↦ by split_ifs <;> exact withDensity_absolutelyContinuous _ _

end ObservationsAndMeasures

section FiltrationAndMeasureChange

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The natural observation filtration `(ℱ_n)_{n ≥ 0}` generated by `X_1, ..., X_n`, with
`ℱ_0 = ⊥`. -/
noncomputable def obsFiltration : Filtration ℕ (@MeasurableSpace.pi ℕ (fun _ ↦ 𝒳) _) where
  seq n := TauCeti.Probability.blockSigma (fun i (ω : ℕ → 𝒳) ↦ ω i) (Finset.Icc 1 n : Set ℕ)
  mono' _ _ hmn := by
    exact TauCeti.Probability.blockSigma_mono
      (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right hmn))
  le' _ := by
    exact TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i)

theorem obsFiltration_def (n : ℕ) :
    obsFiltration (𝒳 := 𝒳) n =
      TauCeti.Probability.blockSigma (fun i (ω : ℕ → 𝒳) ↦ ω i) (Finset.Icc 1 n : Set ℕ) :=
  rfl

theorem obsFiltration_zero : obsFiltration (𝒳 := 𝒳) 0 = ⊥ := by
  rw [obsFiltration_def, Finset.coe_Icc, Set.Icc_eq_empty (by omega),
    TauCeti.Probability.blockSigma_empty]

/-- For `i ∈ {1, ..., n}`, the `i`-th coordinate `obs i` is `obsFiltration n`-measurable. -/
theorem measurable_obs_of_mem_Icc {i n : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    Measurable[obsFiltration n] (obs (𝒳 := 𝒳) i) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (by exact_mod_cast hi)

/-- For `i ∈ {1, ..., n}` and any measurable `g : 𝒳 → E` into a second-countable metrizable
space, `ω ↦ g (obs i ω)` is `obsFiltration n`-strongly measurable. -/
theorem stronglyMeasurable_obs_of_mem_Icc {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {g : 𝒳 → E} (hg : Measurable g)
    {i n : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    StronglyMeasurable[obsFiltration n] (fun ω ↦ g (obs i ω)) :=
  (hg.comp (measurable_obs_of_mem_Icc hi)).stronglyMeasurable

/-- The observation filtration is `σ`-finite with respect to `ℙ_∞`. -/
theorem sigmaFiniteFiltration_preChangeMeasure {lam : Measure 𝒳} {f₀ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) :
    SigmaFiniteFiltration (preChangeMeasure lam f₀) obsFiltration := by
  have := isProbabilityMeasure_preChangeMeasure hf₀_lint
  infer_instance

/-- The observation filtration is `σ`-finite with respect to `ℙ_ν`. -/
theorem sigmaFiniteFiltration_postChangeMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) (ν : ℕ) :
    SigmaFiniteFiltration (postChangeMeasure lam f₀ f₁ ν) obsFiltration := by
  have := isProbabilityMeasure_postChangeMeasure hf₀_lint hf₁_lint ν
  infer_instance

/-- Before the change-point `ν` (`m < ν`), `ℙ_ν` and `ℙ_∞` agree on `obsFiltration m`. -/
theorem postChangeMeasure_eq_preChangeMeasure_of_lt {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {m ν : ℕ} (hmν : m < ν) {E : Set (ℕ → 𝒳)} (hE : MeasurableSet[obsFiltration m] E) :
    postChangeMeasure lam f₀ f₁ ν E = preChangeMeasure lam f₀ E := by
  have := isProbabilityMeasure_preStepMeasure hf₀_lint
  let _ := isProbabilityMeasure_postStepFamily hf₀_lint hf₁_lint ν
  rw [obsFiltration_def m, TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict] at hE
  obtain ⟨S, hS, rfl⟩ := hE
  rw [postChangeMeasure_def, preChangeMeasure_def,
    ← Measure.map_apply (Finset.measurable_restrict _) hS,
    ← Measure.map_apply (Finset.measurable_restrict _) hS,
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  have hpi : (fun i : Finset.Icc 1 m ↦
      if i.1 < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁) =
      fun _ : Finset.Icc 1 m ↦ preStepMeasure lam f₀ := by
    funext i
    rw [ite_eq_left (lt_of_le_of_lt (Finset.mem_Icc.mp i.2).2 hmν)]
  rw [hpi]

/-- For `1 ≤ ν` and any `obsFiltration`-stopping time `τ`, the pre-change event `{τ < ν}` has the
same probability under `ℙ_ν` and `ℙ_∞`. -/
theorem postChangeMeasure_stoppingTime_lt_eq {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {ν : ℕ} (hν : 1 ≤ ν) {τ : (ℕ → 𝒳) → WithTop ℕ}
    (hτ : IsStoppingTime obsFiltration τ) :
    (postChangeMeasure lam f₀ f₁ ν).real {ω | τ ω < (ν : WithTop ℕ)} =
      (preChangeMeasure lam f₀).real {ω | τ ω < (ν : WithTop ℕ)} := by
  let m := ν - 1
  have hset : {ω | τ ω < WithTop.some ν} = {ω | τ ω ≤ WithTop.some m} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    cases τ ω with
    | top => simp
    | coe k =>
      simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
      omega
  have hset' : {ω | τ ω < (ν : WithTop ℕ)} = {ω | τ ω ≤ m} := hset
  rw [hset', measureReal_def, measureReal_def]
  congr 1
  exact postChangeMeasure_eq_preChangeMeasure_of_lt (m := m) (ν := ν) hf₀_lint hf₁_lint
    (by omega) (hτ.measurableSet_le m)

/-- Likelihood-ratio change of measure on `obsFiltration m`: if `1 ≤ ν`, `E` is
`obsFiltration m`-measurable, and the cumulative likelihood ratio `∏_{i=ν}^m (f₁(ω_i) / f₀(ω_i))`
is bounded above by `B ≥ 0` on `E`, then `ℙ_ν(E) ≤ B · ℙ_∞(E)`. -/
theorem postChangeMeasure_real_le_mul_preChangeMeasure
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {ν m : ℕ} (hν : 1 ≤ ν) {E : Set (ℕ → 𝒳)} (hE : MeasurableSet[obsFiltration m] E)
    {B : ℝ} (hB : 0 ≤ B)
    (h_prod : ∀ ω ∈ E, ∏ i ∈ Finset.Icc ν m, lr f₀ f₁ (ω i) ≤ B) :
    (postChangeMeasure lam f₀ f₁ ν).real E ≤ B * (preChangeMeasure lam f₀).real E := by
  have hP₀_step := isProbabilityMeasure_preStepMeasure hf₀_lint
  have hP₁_step := isProbabilityMeasure_postStepMeasure hf₁_lint
  have hP₀_path := isProbabilityMeasure_preChangeMeasure hf₀_lint
  by_cases hmν : m < ν
  · have h_eq : postChangeMeasure lam f₀ f₁ ν E = preChangeMeasure lam f₀ E :=
      postChangeMeasure_eq_preChangeMeasure_of_lt hf₀_lint hf₁_lint hmν hE
    rcases E.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
    · simp
    · have hB_ge_one : 1 ≤ B := by
        simpa [Finset.Icc_eq_empty_of_lt hmν] using h_prod ω₀ hω₀
      rw [measureReal_def, h_eq, ← measureReal_def]
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg hB_ge_one
  · push Not at hmν
    let I : Finset ℕ := Finset.Icc 1 m
    rw [obsFiltration_def m, TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict] at hE
    obtain ⟨S, hS, rfl⟩ := hE
    let _ := isProbabilityMeasure_postStepFamily hf₀_lint hf₁_lint ν
    let g_post : I → 𝒳 → ℝ≥0∞ :=
      fun i x ↦ if i.1 < ν then ENNReal.ofReal (f₀ x) else ENNReal.ofReal (f₁ x)
    let g_pre : I → 𝒳 → ℝ≥0∞ := fun _ x ↦ ENNReal.ofReal (f₀ x)
    have hg_post_meas : ∀ i : I, Measurable (g_post i) := fun i ↦ by
      dsimp only [g_post]
      split_ifs
      · exact hf₀_meas.ennreal_ofReal
      · exact hf₁_meas.ennreal_ofReal
    have hg_pre_meas : ∀ i : I, Measurable (g_pre i) := fun _ ↦ hf₀_meas.ennreal_ofReal
    have hwd_post : ∀ i : I, lam.withDensity (g_post i) =
        if i.1 < ν then preStepMeasure lam f₀ else postStepMeasure lam f₁ := fun i ↦ by
      dsimp only [g_post]
      split_ifs <;> rfl
    have hsf_post : ∀ i : I, SigmaFinite (lam.withDensity (g_post i)) := fun i ↦ by
      rw [hwd_post i]
      infer_instance
    have hsf_pre : ∀ i : I, SigmaFinite (lam.withDensity (g_pre i)) := fun _ ↦ by
      exact inferInstanceAs (SigmaFinite (preStepMeasure lam f₀))
    let lamI : Measure (∀ i : I, 𝒳) := Measure.pi (fun _ : I ↦ lam)
    have hpost_eq : postChangeMeasure lam f₀ f₁ ν (I.restrict ⁻¹' S) =
        ∫⁻ y in S, (∏ i : I, g_post i (y i)) ∂lamI := by
      rw [postChangeMeasure_def, ← Measure.map_apply (Finset.measurable_restrict I) hS,
        Measure.infinitePi_map_restrict, ← funext hwd_post,
        TauCeti.pi_withDensity (fun _ : I ↦ lam) hg_post_meas, withDensity_apply _ hS]
    have hpre_eq : preChangeMeasure lam f₀ (I.restrict ⁻¹' S) =
        ∫⁻ y in S, (∏ i : I, g_pre i (y i)) ∂lamI := by
      rw [preChangeMeasure_def, ← Measure.map_apply (Finset.measurable_restrict I) hS,
        Measure.infinitePi_map_restrict]
      change Measure.pi (fun i : I ↦ lam.withDensity (g_pre i)) S = _
      rw [TauCeti.pi_withDensity (fun _ : I ↦ lam) hg_pre_meas, withDensity_apply _ hS]
    obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (preStepMeasure lam f₀)
    let N₀ : Set 𝒳 := {x | ¬ 0 < f₀ x}
    let A₀ : Set 𝒳 := toMeasurable lam N₀
    have hNA₀ : N₀ ⊆ A₀ := subset_toMeasurable lam N₀
    have hlamA₀ : lam A₀ = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hf₀_pos
    have hae_pos : ∀ᵐ y ∂lamI, ∀ i : I, 0 < f₀ (y i) := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      refine measure_mono_null (μ := lamI)
        (t := Set.univ.pi (fun j : I ↦ if j = i then A₀ else Set.univ)) ?_ ?_
      · intro y hy j _
        dsimp only
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left rfl]
          exact hNA₀ (by simpa [N₀] using hy)
        · rw [ite_eq_right hji]
          trivial
      · dsimp only [lamI]
        rw [Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hlamA₀])
    have h_ae_le : ∀ᵐ y ∂lamI.restrict S,
        (∏ i : I, g_post i (y i)) ≤ ENNReal.ofReal B * (∏ i : I, g_pre i (y i)) := by
      rw [ae_restrict_iff' hS]
      filter_upwards [hae_pos] with y hy hyS
      let ω : ℕ → 𝒳 := fun n ↦ if hn : n ∈ I then y ⟨n, hn⟩ else x₀
      have hω_res : I.restrict ω = y := by
        ext i
        simp [ω, i.2]
      have hωE : ω ∈ I.restrict ⁻¹' S := by
        simpa [Set.mem_preimage, hω_res] using hyS
      have hprod_ω : ∏ k ∈ Finset.Icc ν m, lr f₀ f₁ (ω k) ≤ B := h_prod ω hωE
      have hfactor : ∀ i : I, g_post i (y i) =
          (if ν ≤ i.1 then ENNReal.ofReal (lr f₀ f₁ (y i)) else 1) * g_pre i (y i) := by
        intro i
        dsimp only [g_post, g_pre]
        by_cases hlt : i.1 < ν
        · simp [hlt, not_le.mpr hlt]
        · have hle : ν ≤ i.1 := not_lt.mp hlt
          rw [ite_eq_right hlt, ite_eq_left hle,
            ← ENNReal.ofReal_mul (lr_nonneg hf₀_nn hf₁_nn (y i)), lr_apply,
            div_mul_cancel₀ _ (hy i).ne']
      calc ∏ i : I, g_post i (y i)
        _ = (∏ i : I, if ν ≤ i.1 then ENNReal.ofReal (lr f₀ f₁ (y i)) else 1) *
              (∏ i : I, g_pre i (y i)) := by
            simp_rw [hfactor]
            exact Finset.prod_mul_distrib
        _ ≤ ENNReal.ofReal B * (∏ i : I, g_pre i (y i)) := by
            gcongr
            rw [← Finset.prod_filter,
              ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ lr_nonneg hf₀_nn hf₁_nn (y i))]
            refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hprod_ω)
            refine Finset.prod_bij (fun (i : I) _ ↦ i.1) ?_ ?_ ?_ ?_
            · intro i hi
              rw [Finset.mem_filter] at hi
              exact Finset.mem_Icc.mpr ⟨hi.2, (Finset.mem_Icc.mp i.2).2⟩
            · intro i₁ _ i₂ _ h
              exact Subtype.ext h
            · intro k hk
              refine ⟨⟨k, Finset.mem_Icc.mpr
                ⟨hν.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩⟩, ?_, rfl⟩
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hk).1⟩
            · intro i _
              simp [ω]
    have h_lint_le : postChangeMeasure lam f₀ f₁ ν (I.restrict ⁻¹' S) ≤
        ENNReal.ofReal B * preChangeMeasure lam f₀ (I.restrict ⁻¹' S) := by
      rw [hpost_eq, hpre_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
      exact lintegral_mono_ae h_ae_le
    rw [measureReal_def, measureReal_def]
    calc (postChangeMeasure lam f₀ f₁ ν (I.restrict ⁻¹' S)).toReal
      _ ≤ (ENNReal.ofReal B * preChangeMeasure lam f₀ (I.restrict ⁻¹' S)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            h_lint_le
      _ = B * (preChangeMeasure lam f₀ (I.restrict ⁻¹' S)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

end FiltrationAndMeasureChange

section CGFAndUpperConstant

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Cumulant generating function `Λ(θ)` of `log (f₀(X) / f₁(X))` under the post-change
distribution `f₁ dλ`. -/
noncomputable def nullLLRCgf (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (θ : ℝ) : ℝ :=
  cgf (fun x ↦ Real.log (f₀ x / f₁ x)) (postStepMeasure lam f₁) θ

theorem nullLLRCgf_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (θ : ℝ) :
    nullLLRCgf lam f₀ f₁ θ =
      cgf (fun x ↦ Real.log (f₀ x / f₁ x)) (postStepMeasure lam f₁) θ :=
  rfl

theorem nullLLRCgf_eq_log_integral (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (θ : ℝ) :
    nullLLRCgf lam f₀ f₁ θ =
      Real.log (∫ x, Real.exp (θ * Real.log (f₀ x / f₁ x)) ∂postStepMeasure lam f₁) :=
  rfl

/-- At `θ = 0`, the null log-likelihood ratio CGF vanishes: `Λ(0) = 0`. -/
theorem nullLLRCgf_zero {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1) :
    nullLLRCgf lam f₀ f₁ 0 = 0 := by
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  rw [nullLLRCgf_def, cgf_zero]

/-- At `θ = 1`, the null log-likelihood ratio CGF vanishes: `Λ(1) = 0`. -/
theorem nullLLRCgf_one {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1) :
    nullLLRCgf lam f₀ f₁ 1 = 0 := by
  rw [nullLLRCgf_eq_log_integral, postStepMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hf₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae : (fun x ↦ (ENNReal.ofReal (f₁ x)).toReal •
      Real.exp (1 * Real.log (f₀ x / f₁ x))) =ᵐ[lam] f₀ := by
    filter_upwards [hf₀_pos, hf₁_pos] with x h0 h1
    rw [ENNReal.toReal_ofReal (hf₁_nn x), smul_eq_mul, one_mul,
      Real.exp_log (div_pos h0 h1), mul_div_cancel₀ _ h1.ne']
  rw [integral_congr_ae hae, integral_density_eq_one hf₀_nn hf₀_meas hf₀_lint, Real.log_one]

/-- For every `θ ∈ [0, 1]`, `exp(θ log(f₀ / f₁))` is integrable under `postStepMeasure lam f₁`. -/
theorem integrable_exp_mul_log_postStepMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    Integrable (fun x ↦ Real.exp (θ * Real.log (f₀ x / f₁ x))) (postStepMeasure lam f₁) := by
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  have h0 :
      Integrable (fun x ↦ Real.exp (0 * Real.log (f₀ x / f₁ x))) (postStepMeasure lam f₁) := by
    simp
  have h1 :
      Integrable (fun x ↦ Real.exp (1 * Real.log (f₀ x / f₁ x))) (postStepMeasure lam f₁) := by
    rw [postStepMeasure_def, integrable_withDensity_iff hf₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_density_of_lintegral_eq_one hf₀_nn hf₀_meas hf₀_lint).congr ?_
    filter_upwards [hf₀_pos, hf₁_pos] with x hx0 hx1
    rw [ENNReal.toReal_ofReal (hf₁_nn x), one_mul, Real.exp_log (div_pos hx0 hx1),
      div_mul_cancel₀ _ hx1.ne']
  exact integrable_exp_mul_of_le_of_le h0 h1 hθ.1 hθ.2

/-- When `f₀` and `f₁` are not `λ`-almost everywhere equal, `Λ(θ) < 0` for all `θ ∈ (0, 1)`. -/
theorem nullLLRCgf_neg_of_mem_Ioo {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    nullLLRCgf lam f₀ f₁ θ < 0 := by
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  have hint_P₁ := integrable_exp_mul_log_postStepMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint (Set.Ioo_subset_Icc_self hθ)
  have hmgf_pos : 0 < mgf (fun x ↦ Real.log (f₀ x / f₁ x)) (postStepMeasure lam f₁) θ :=
    mgf_pos hint_P₁
  rw [nullLLRCgf_def, cgf, Real.log_neg_iff hmgf_pos]
  let g : 𝒳 → ℝ := fun x ↦ f₁ x * Real.exp (θ * Real.log (f₀ x / f₁ x))
  let h : 𝒳 → ℝ := fun x ↦ θ * f₀ x + (1 - θ) * f₁ x
  have hg_int : Integrable g lam := by
    have htmp := hint_P₁
    rw [postStepMeasure_def, integrable_withDensity_iff hf₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at htmp
    refine htmp.congr ?_
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hf₁_nn x), mul_comm]
  have hf₀_int : Integrable f₀ lam :=
    integrable_density_of_lintegral_eq_one hf₀_nn hf₀_meas hf₀_lint
  have hf₁_int : Integrable f₁ lam :=
    integrable_density_of_lintegral_eq_one hf₁_nn hf₁_meas hf₁_lint
  have hh_int : Integrable h lam := (hf₀_int.const_mul θ).add (hf₁_int.const_mul (1 - θ))
  have hh_integral : ∫ x, h x ∂lam = 1 := by
    change ∫ x, (θ * f₀ x + (1 - θ) * f₁ x) ∂lam = 1
    rw [integral_add (hf₀_int.const_mul θ) (hf₁_int.const_mul (1 - θ)),
      integral_const_mul, integral_const_mul,
      integral_density_eq_one hf₀_nn hf₀_meas hf₀_lint,
      integral_density_eq_one hf₁_nn hf₁_meas hf₁_lint]
    ring
  have hmgf_eq : mgf (fun x ↦ Real.log (f₀ x / f₁ x)) (postStepMeasure lam f₁) θ =
      ∫ x, g x ∂lam := by
    rw [mgf, postStepMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hf₁_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hf₁_nn x), smul_eq_mul]
  have h_ae_rpow : ∀ᵐ x ∂lam, g x = (f₀ x) ^ θ * (f₁ x) ^ (1 - θ) := by
    filter_upwards [hf₀_pos, hf₁_pos] with x hx0 hx1
    dsimp only [g]
    rw [mul_comm θ, ← Real.rpow_def_of_pos (div_pos hx0 hx1), Real.div_rpow hx0.le hx1.le,
      div_eq_mul_inv, ← Real.rpow_neg hx1.le, mul_left_comm]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one (f₁ x)]
    rw [← Real.rpow_add hx1, ← sub_eq_add_neg]
  have h_ae_le : g ≤ᵐ[lam] h := by
    filter_upwards [h_ae_rpow] with x hx
    rw [hx]
    exact Real.geom_mean_le_arith_mean2_weighted hθ.1.le (sub_nonneg.mpr hθ.2.le)
      (hf₀_nn x) (hf₁_nn x) (add_sub_cancel θ 1)
  have hmgf_le : mgf (fun x ↦ Real.log (f₀ x / f₁ x)) (postStepMeasure lam f₁) θ ≤ 1 := by
    rw [hmgf_eq, ← hh_integral]
    exact integral_mono_ae hg_int hh_int h_ae_le
  by_contra! hge
  have heq_one : ∫ x, (h - g) x ∂lam = 0 := by
    change ∫ x, (h x - g x) ∂lam = 0
    rw [integral_sub hh_int hg_int, hh_integral, ← hmgf_eq]
    linarith
  have hdiff_ae : ∀ᵐ x ∂lam, h x - g x = 0 := by
    rw [integral_eq_zero_iff_of_nonneg_ae _ (hh_int.sub hg_int)] at heq_one
    · exact heq_one
    · filter_upwards [h_ae_le] with x hx
      exact sub_nonneg.mpr hx
  apply hne
  filter_upwards [hdiff_ae, h_ae_rpow] with x hdiff hrpow
  have hgm : (f₀ x) ^ θ * (f₁ x) ^ (1 - θ) = θ * f₀ x + (1 - θ) * f₁ x := by
    rw [← hrpow]
    exact (sub_eq_zero.mp hdiff).symm
  exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hθ.1 (sub_pos.mpr hθ.2)
    (hf₀_nn x) (hf₁_nn x) (add_sub_cancel θ 1)).mp hgm

/-- Upper constant `C = log 𝔼_{f₁}[f₁(X) / f₀(X)]` governing the asymptotic latency lower bound. -/
noncomputable def chi2UpperConst (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) : ℝ :=
  Real.log (∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁)

theorem chi2UpperConst_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) :
    chi2UpperConst lam f₀ f₁ = Real.log (∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁) :=
  rfl

theorem chi2UpperConst_eq_log_integral (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) :
    chi2UpperConst lam f₀ f₁ = Real.log (∫ x, f₁ x / f₀ x ∂postStepMeasure lam f₁) :=
  rfl

private lemma one_le_integral_lr_postStepMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁)) :
    1 ≤ ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ ∧
      (∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ = 1 → f₀ =ᵐ[lam] f₁) := by
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  have hP₁_ac : postStepMeasure lam f₁ ≪ lam := withDensity_absolutelyContinuous _ _
  have hinv_int_lam : Integrable (fun x ↦ (f₀ x / f₁ x) * f₁ x) lam := by
    refine (integrable_density_of_lintegral_eq_one hf₀_nn hf₀_meas hf₀_lint).congr ?_
    filter_upwards [hf₁_pos] with x hx1
    exact (div_mul_cancel₀ _ hx1.ne').symm
  have hinv_int : Integrable (fun x ↦ f₀ x / f₁ x) (postStepMeasure lam f₁) := by
    rw [postStepMeasure_def, integrable_withDensity_iff hf₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hinv_int_lam.congr ?_
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hf₁_nn x)]
  have hinv_integral : ∫ x, f₀ x / f₁ x ∂postStepMeasure lam f₁ = 1 := by
    rw [postStepMeasure_def, integral_withDensity_eq_integral_toReal_smul hf₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : (fun x ↦ (ENNReal.ofReal (f₁ x)).toReal • (f₀ x / f₁ x)) =ᵐ[lam] f₀ := by
      filter_upwards [hf₁_pos] with x hx1
      rw [ENNReal.toReal_ofReal (hf₁_nn x), smul_eq_mul, mul_comm, div_mul_cancel₀ _ hx1.ne']
    rw [integral_congr_ae hae, integral_density_eq_one hf₀_nn hf₀_meas hf₀_lint]
  let lb : 𝒳 → ℝ := fun x ↦ 2 - f₀ x / f₁ x
  have hlb_int : Integrable lb (postStepMeasure lam f₁) :=
    (integrable_const (2 : ℝ)).sub hinv_int
  have hlb_integral : ∫ x, lb x ∂postStepMeasure lam f₁ = 1 := by
    dsimp only [lb]
    rw [integral_sub (integrable_const (2 : ℝ)) hinv_int, integral_const, hinv_integral]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    norm_num
  have hae_pos : ∀ᵐ x ∂postStepMeasure lam f₁, 0 < f₀ x ∧ 0 < f₁ x :=
    hP₁_ac (hf₀_pos.and hf₁_pos)
  have h_ae_le : lb ≤ᵐ[postStepMeasure lam f₁] lr f₀ f₁ := by
    filter_upwards [hae_pos] with x ⟨hx0, hx1⟩
    dsimp only [lb, lr]
    rw [sub_le_iff_le_add]
    have hsq : 0 ≤ (f₁ x - f₀ x) ^ 2 / (f₀ x * f₁ x) := by positivity
    have hid : (f₁ x - f₀ x) ^ 2 / (f₀ x * f₁ x) = f₁ x / f₀ x + f₀ x / f₁ x - 2 := by
      field_simp [hx0.ne', hx1.ne']
      ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [← hlb_integral]
    exact integral_mono_ae hlb_int hlr_int h_ae_le
  · intro heq
    have hdiff_zero : ∫ x, (lr f₀ f₁ - lb) x ∂postStepMeasure lam f₁ = 0 := by
      change ∫ x, (lr f₀ f₁ x - lb x) ∂postStepMeasure lam f₁ = 0
      rw [integral_sub hlr_int hlb_int, heq, hlb_integral, sub_self]
    have hdiff_ae : ∀ᵐ x ∂postStepMeasure lam f₁, lr f₀ f₁ x - lb x = 0 := by
      rw [integral_eq_zero_iff_of_nonneg_ae _ (hlr_int.sub hlb_int)] at hdiff_zero
      · exact hdiff_zero
      · filter_upwards [h_ae_le] with x hx
        exact sub_nonneg.mpr hx
    have h_ae_P₁ : ∀ᵐ x ∂postStepMeasure lam f₁, f₀ x = f₁ x := by
      filter_upwards [hdiff_ae, hae_pos] with x hdiff ⟨hx0, hx1⟩
      have hsq : (f₁ x - f₀ x) ^ 2 / (f₀ x * f₁ x) = 0 := by
        have hid : (f₁ x - f₀ x) ^ 2 / (f₀ x * f₁ x) = lr f₀ f₁ x - lb x := by
          dsimp only [lb, lr]
          field_simp [hx0.ne', hx1.ne']
          ring
        rw [hid, hdiff]
      rcases div_eq_zero_iff.mp hsq with hnum | hden
      · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)).symm
      · exfalso
        exact mul_ne_zero hx0.ne' hx1.ne' hden
    rw [postStepMeasure_def, ae_withDensity_iff hf₁_meas.ennreal_ofReal] at h_ae_P₁
    filter_upwards [h_ae_P₁, hf₁_pos] with x hx hx1
    exact hx (ENNReal.ofReal_pos.mpr hx1).ne'

/-- When `lr f₀ f₁` is integrable under `postStepMeasure lam f₁` and `f₀` is not `λ`-almost
everywhere equal to `f₁`, the upper constant `C` is strictly positive. -/
theorem chi2UpperConst_pos {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁)) :
    0 < chi2UpperConst lam f₀ f₁ := by
  obtain ⟨hge, heq_imp⟩ := one_le_integral_lr_postStepMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int
  have hgt : 1 < ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁ := by
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hlt
    · exact absurd (heq_imp heq.symm) hne
  rw [chi2UpperConst_def]
  exact Real.log_pos hgt

/-- When `lr f₀ f₁` is integrable under `postStepMeasure lam f₁`, the log-likelihood ratio
`llr f₀ f₁` is also integrable under `postStepMeasure lam f₁`. -/
theorem integrable_llr_postStepMeasure {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁)) :
    Integrable (llr f₀ f₁) (postStepMeasure lam f₁) := by
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  have hP₁_ac : postStepMeasure lam f₁ ≪ lam := withDensity_absolutelyContinuous _ _
  have hinv_int : Integrable (fun x ↦ f₀ x / f₁ x) (postStepMeasure lam f₁) := by
    rw [postStepMeasure_def, integrable_withDensity_iff hf₁_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_density_of_lintegral_eq_one hf₀_nn hf₀_meas hf₀_lint).congr ?_
    filter_upwards [hf₁_pos] with x hx1
    rw [ENNReal.toReal_ofReal (hf₁_nn x)]
    exact (div_mul_cancel₀ _ hx1.ne').symm
  have hdom_int : Integrable (fun x ↦ |lr f₀ f₁ x - 1| + |f₀ x / f₁ x - 1|)
      (postStepMeasure lam f₁) :=
    (hlr_int.sub (integrable_const (1 : ℝ))).abs.add
      (hinv_int.sub (integrable_const (1 : ℝ))).abs
  refine hdom_int.mono' (measurable_llr hf₀_meas hf₁_meas).aestronglyMeasurable ?_
  filter_upwards [hP₁_ac (hf₀_pos.and hf₁_pos)] with x ⟨hx0, hx1⟩
  rw [Real.norm_eq_abs, llr_apply]
  have hupper : Real.log (f₁ x / f₀ x) ≤ lr f₀ f₁ x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
  have hlower : -(f₀ x / f₁ x - 1) ≤ Real.log (f₁ x / f₀ x) := by
    have hlog_inv : -Real.log (f₁ x / f₀ x) = Real.log (f₀ x / f₁ x) := by
      rw [← Real.log_inv, inv_div]
    linarith [Real.log_le_sub_one_of_pos (div_pos hx0 hx1)]
  have h1 : 0 ≤ |lr f₀ f₁ x - 1| := abs_nonneg _
  have h2 : 0 ≤ |f₀ x / f₁ x - 1| := abs_nonneg _
  have h3 : lr f₀ f₁ x - 1 ≤ |lr f₀ f₁ x - 1| := le_abs_self _
  have h4 : f₀ x / f₁ x - 1 ≤ |f₀ x / f₁ x - 1| := le_abs_self _
  rw [abs_le]
  constructor <;> linarith

/-- Kullback-Leibler divergence `D(f₁ ‖ f₀)` is bounded above by the chi-squared upper constant
`C = log 𝔼_{f₁}[f₁(X) / f₀(X)]`. -/
theorem klDiv_le_chi2UpperConst {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁)) :
    (InformationTheory.klDiv (postStepMeasure lam f₁) (preStepMeasure lam f₀)).toReal ≤
      chi2UpperConst lam f₀ f₁ := by
  have := isProbabilityMeasure_preStepMeasure hf₀_lint
  have := isProbabilityMeasure_postStepMeasure hf₁_lint
  have h_wd : postStepMeasure lam f₁ =
      (preStepMeasure lam f₀).withDensity (fun x ↦ ENNReal.ofReal (lr f₀ f₁ x)) := by
    rw [postStepMeasure_def, preStepMeasure_def, ← withDensity_mul lam hf₀_meas.ennreal_ofReal
      (measurable_lr hf₀_meas hf₁_meas).ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [hf₀_pos] with x hx0
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf₀_nn x), lr_apply, mul_div_cancel₀ _ hx0.ne']
  have h_ac : postStepMeasure lam f₁ ≪ preStepMeasure lam f₀ := by
    rw [h_wd]
    exact withDensity_absolutelyContinuous _ _
  have h_rn : (postStepMeasure lam f₁).rnDeriv (preStepMeasure lam f₀) =ᵐ[preStepMeasure lam f₀]
      fun x ↦ ENNReal.ofReal (lr f₀ f₁ x) := by
    refine (Measure.eq_rnDeriv (measurable_lr hf₀_meas hf₁_meas).ennreal_ofReal
      Measure.MutuallySingular.zero_left ?_).symm
    rw [zero_add, ← h_wd]
  have h_llr_ae : MeasureTheory.llr (postStepMeasure lam f₁) (preStepMeasure lam f₀) =ᵐ[
      postStepMeasure lam f₁] llr f₀ f₁ := by
    filter_upwards [h_ac.ae_eq h_rn] with x hx
    rw [MeasureTheory.llr, hx, ENNReal.toReal_ofReal (lr_nonneg hf₀_nn hf₁_nn x),
      lr_apply, llr_apply]
  have hkl_eq : (InformationTheory.klDiv (postStepMeasure lam f₁) (preStepMeasure lam f₀)).toReal =
      ∫ x, llr f₀ f₁ x ∂postStepMeasure lam f₁ := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac (by simp), integral_congr_ae h_llr_ae]
  obtain ⟨hc_ge_one, _⟩ := one_le_integral_lr_postStepMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int
  let c : ℝ := ∫ x, lr f₀ f₁ x ∂postStepMeasure lam f₁
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
  have hllr_int : Integrable (llr f₀ f₁) (postStepMeasure lam f₁) :=
    integrable_llr_postStepMeasure hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int
  have hP₁_ac : postStepMeasure lam f₁ ≪ lam := withDensity_absolutelyContinuous _ _
  have h_ae_jensen : (fun x ↦ llr f₀ f₁ x - Real.log c) ≤ᵐ[postStepMeasure lam f₁]
      fun x ↦ lr f₀ f₁ x / c - 1 := by
    filter_upwards [hP₁_ac (hf₀_pos.and hf₁_pos)] with x ⟨hx0, hx1⟩
    have hlr_pos : 0 < lr f₀ f₁ x := div_pos hx1 hx0
    rw [llr_apply, ← lr_apply, ← Real.log_div hlr_pos.ne' hc_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hlr_pos hc_pos)
  have h_int_le : ∫ x, (llr f₀ f₁ x - Real.log c) ∂postStepMeasure lam f₁ ≤
      ∫ x, (lr f₀ f₁ x / c - 1) ∂postStepMeasure lam f₁ :=
    integral_mono_ae (hllr_int.sub (integrable_const _))
      ((hlr_int.div_const c).sub (integrable_const _)) h_ae_jensen
  rw [integral_sub hllr_int (integrable_const _), integral_const,
    integral_sub (hlr_int.div_const c) (integrable_const _), integral_div, integral_const]
    at h_int_le
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    at h_int_le
  change (∫ x, llr f₀ f₁ x ∂postStepMeasure lam f₁) - Real.log c ≤ c / c - 1 at h_int_le
  rw [div_self hc_pos.ne', sub_self] at h_int_le
  rw [hkl_eq, chi2UpperConst_def]
  exact sub_nonpos.mp h_int_le

end CGFAndUpperConstant

section QCDOptimization

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Feasibility predicate for the finite-horizon QCD problem: latency `d ≥ 1`
is achievable at horizon `T` with false-alarm tolerance `δ_F` and detection-delay tolerance `δ_D`
if there exists an `obsFiltration`-stopping time `τ` satisfying `ℙ_∞(τ ≤ T) ≤ δ_F` and
`ℙ_ν(τ ≥ ν + d) ≤ δ_D` for all `ν ∈ {1, ..., T - d}`. -/
def IsQCDFeasible (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (T : ℕ) (δ_F δ_D : ℝ) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ τ : (ℕ → 𝒳) → WithTop ℕ,
    IsStoppingTime obsFiltration τ ∧
    (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F ∧
    ∀ ν ∈ Finset.Icc 1 (T - d),
      (postChangeMeasure lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δ_D

theorem isQCDFeasible_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (T : ℕ) (δ_F δ_D : ℝ) (d : ℕ) :
    IsQCDFeasible lam f₀ f₁ T δ_F δ_D d ↔
      1 ≤ d ∧ ∃ τ : (ℕ → 𝒳) → WithTop ℕ,
        IsStoppingTime obsFiltration τ ∧
        (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} ≤ δ_F ∧
        ∀ ν ∈ Finset.Icc 1 (T - d),
          (postChangeMeasure lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δ_D :=
  Iff.rfl

/-- Minimum high-probability detection latency `d*(T, δ_F, δ_D)` over all causal stopping rules. -/
noncomputable def optLatency (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (T : ℕ) (δ_F δ_D : ℝ) : ℕ :=
  sInf {d : ℕ | IsQCDFeasible lam f₀ f₁ T δ_F δ_D d}

theorem optLatency_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (T : ℕ) (δ_F δ_D : ℝ) :
    optLatency lam f₀ f₁ T δ_F δ_D = sInf {d : ℕ | IsQCDFeasible lam f₀ f₁ T δ_F δ_D d} :=
  rfl

/-- Feasibility predicate for horizon-oblivious detectors: latency `d ≥ 1` is achievable at
horizon `T` by a stopping rule `τ` whose false-alarm constraint `ℙ_∞(τ ≤ T') ≤ δ_F` holds
uniformly over all horizons `T' : ℕ`. -/
def IsObliviousQCDFeasible (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (T : ℕ) (δ_F δ_D : ℝ) (d : ℕ) :
    Prop :=
  1 ≤ d ∧ ∃ τ : (ℕ → 𝒳) → WithTop ℕ,
    IsStoppingTime obsFiltration τ ∧
    (∀ T' : ℕ, (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T' : WithTop ℕ)} ≤ δ_F) ∧
    ∀ ν ∈ Finset.Icc 1 (T - d),
      (postChangeMeasure lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δ_D

theorem isObliviousQCDFeasible_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ)
    (T : ℕ) (δ_F δ_D : ℝ) (d : ℕ) :
    IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d ↔
      1 ≤ d ∧ ∃ τ : (ℕ → 𝒳) → WithTop ℕ,
        IsStoppingTime obsFiltration τ ∧
        (∀ T' : ℕ, (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T' : WithTop ℕ)} ≤ δ_F) ∧
        ∀ ν ∈ Finset.Icc 1 (T - d),
          (postChangeMeasure lam f₀ f₁ ν).real {ω | ((ν + d : ℕ) : WithTop ℕ) ≤ τ ω} ≤ δ_D :=
  Iff.rfl

/-- Minimum high-probability detection latency achievable by a horizon-oblivious detector. -/
noncomputable def obliviousOptLatency (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ)
    (T : ℕ) (δ_F δ_D : ℝ) : ℕ :=
  sInf {d : ℕ | IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d}

theorem obliviousOptLatency_def (lam : Measure 𝒳) (f₀ f₁ : 𝒳 → ℝ) (T : ℕ) (δ_F δ_D : ℝ) :
    obliviousOptLatency lam f₀ f₁ T δ_F δ_D =
      sInf {d : ℕ | IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d} :=
  rfl

private lemma isStoppingTime_top :
    IsStoppingTime (obsFiltration (𝒳 := 𝒳)) (fun _ ↦ (⊤ : WithTop ℕ)) := by
  intro i
  have hempty : {ω : ℕ → 𝒳 | (⊤ : WithTop ℕ) ≤ (i : WithTop ℕ)} = ∅ := by
    ext ω
    simp
  change MeasurableSet[obsFiltration i] {ω : ℕ → 𝒳 | (⊤ : WithTop ℕ) ≤ (i : WithTop ℕ)}
  rw [hempty]
  exact @MeasurableSet.empty _ (obsFiltration i)

private lemma isObliviousQCDFeasible_max_one_horizon {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hδF : 0 ≤ δ_F) :
    IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D (max 1 T) := by
  refine ⟨le_max_left 1 T, fun _ ↦ (⊤ : WithTop ℕ), isStoppingTime_top, ?_, ?_⟩
  · intro T'
    have hempty : {ω : ℕ → 𝒳 | (⊤ : WithTop ℕ) ≤ (T' : WithTop ℕ)} = ∅ := by
      ext ω
      simp
    simpa [hempty] using hδF
  · intro ν hν
    have hsub : T - max 1 T = 0 := Nat.sub_eq_zero_of_le (le_max_right 1 T)
    rw [hsub] at hν
    simp at hν

/-- Every oblivious QCD feasible pair is also QCD feasible at horizon `T`. -/
theorem IsObliviousQCDFeasible.isQCDFeasible {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T d : ℕ} {δ_F δ_D : ℝ} (h : IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d) :
    IsQCDFeasible lam f₀ f₁ T δ_F δ_D d :=
  ⟨h.1, let ⟨τ, hτ, hFA, hDD⟩ := h.2; ⟨τ, hτ, hFA T, hDD⟩⟩

/-- For any horizon `T ≥ 1` and `δ_F ≥ 0`, the top latency `d = T` is QCD feasible (witnessed by
the trivial stopping time `τ ≡ ∞`). -/
theorem isQCDFeasible_top_horizon {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    IsQCDFeasible lam f₀ f₁ T δ_F δ_D T := by
  have h := isObliviousQCDFeasible_max_one_horizon (lam := lam) (f₀ := f₀) (f₁ := f₁)
    (T := T) (δ_D := δ_D) hδF
  rw [Nat.max_eq_right hT] at h
  exact h.isQCDFeasible

/-- For `T ≥ 1` and `δ_F ≥ 0`, the set of QCD feasible latencies is nonempty. -/
theorem optLatency_nonempty {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    {d : ℕ | IsQCDFeasible lam f₀ f₁ T δ_F δ_D d}.Nonempty :=
  ⟨T, isQCDFeasible_top_horizon hT hδF⟩

/-- For `T ≥ 1` and `δ_F ≥ 0`, the optimal latency `d*(T, δ_F, δ_D)` is achieved by a feasible
stopping rule. -/
theorem exists_isQCDFeasible_optLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    IsQCDFeasible lam f₀ f₁ T δ_F δ_D (optLatency lam f₀ f₁ T δ_F δ_D) := by
  rw [optLatency_def]
  exact Nat.sInf_mem (optLatency_nonempty hT hδF)

/-- For `T ≥ 1` and `δ_F ≥ 0`, `1 ≤ d*(T, δ_F, δ_D)`. -/
theorem one_le_optLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    1 ≤ optLatency lam f₀ f₁ T δ_F δ_D :=
  (exists_isQCDFeasible_optLatency hT hδF).1

/-- For `T ≥ 1` and `δ_F ≥ 0`, `d*(T, δ_F, δ_D) ≤ T`. -/
theorem optLatency_le_horizon {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    optLatency lam f₀ f₁ T δ_F δ_D ≤ T := by
  rw [optLatency_def]
  exact Nat.sInf_le (isQCDFeasible_top_horizon hT hδF)

/-- Any QCD feasible latency `d` upper-bounds `d*(T, δ_F, δ_D)`. -/
theorem optLatency_le_of_isQCDFeasible {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T d : ℕ} {δ_F δ_D : ℝ} (hd : IsQCDFeasible lam f₀ f₁ T δ_F δ_D d) :
    optLatency lam f₀ f₁ T δ_F δ_D ≤ d := by
  rw [optLatency_def]
  exact Nat.sInf_le hd

/-- For any horizon `T ≥ 1` and `δ_F ≥ 0`, the top latency `d = T` is oblivious QCD feasible. -/
theorem isObliviousQCDFeasible_top_horizon {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D T := by
  have h := isObliviousQCDFeasible_max_one_horizon (lam := lam) (f₀ := f₀) (f₁ := f₁)
    (T := T) (δ_D := δ_D) hδF
  rwa [Nat.max_eq_right hT] at h

/-- For `T ≥ 1` and `δ_F ≥ 0`, the set of oblivious QCD feasible latencies is nonempty. -/
theorem obliviousOptLatency_nonempty {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    {d : ℕ | IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d}.Nonempty :=
  ⟨T, isObliviousQCDFeasible_top_horizon hT hδF⟩

/-- For `T ≥ 1` and `δ_F ≥ 0`, the optimal oblivious latency is achieved by an oblivious feasible
stopping rule. -/
theorem exists_isObliviousQCDFeasible_obliviousOptLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D (obliviousOptLatency lam f₀ f₁ T δ_F δ_D) := by
  rw [obliviousOptLatency_def]
  exact Nat.sInf_mem (obliviousOptLatency_nonempty hT hδF)

/-- For `T ≥ 1` and `δ_F ≥ 0`, `1 ≤ obliviousOptLatency lam f₀ f₁ T δ_F δ_D`. -/
theorem one_le_obliviousOptLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    1 ≤ obliviousOptLatency lam f₀ f₁ T δ_F δ_D :=
  (exists_isObliviousQCDFeasible_obliviousOptLatency hT hδF).1

/-- For `T ≥ 1` and `δ_F ≥ 0`, `obliviousOptLatency lam f₀ f₁ T δ_F δ_D ≤ T`. -/
theorem obliviousOptLatency_le_horizon {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) :
    obliviousOptLatency lam f₀ f₁ T δ_F δ_D ≤ T := by
  rw [obliviousOptLatency_def]
  exact Nat.sInf_le (isObliviousQCDFeasible_top_horizon hT hδF)

/-- Any oblivious QCD feasible latency `d` upper-bounds
`obliviousOptLatency lam f₀ f₁ T δ_F δ_D`. -/
theorem obliviousOptLatency_le_of_isObliviousQCDFeasible {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T d : ℕ} {δ_F δ_D : ℝ} (hd : IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d) :
    obliviousOptLatency lam f₀ f₁ T δ_F δ_D ≤ d := by
  rw [obliviousOptLatency_def]
  exact Nat.sInf_le hd

private lemma isFiniteMeasure_preChangeMeasure_of_any (lam : Measure 𝒳) (f₀ : 𝒳 → ℝ) :
    IsFiniteMeasure (preChangeMeasure lam f₀) := by
  rw [preChangeMeasure_def]
  by_cases hprob : ∀ _ : ℕ, IsProbabilityMeasure (preStepMeasure lam f₀)
  · let _ : ∀ _ : ℕ, IsProbabilityMeasure (preStepMeasure lam f₀) := hprob
    infer_instance
  · have hzero : Measure.infinitePi (fun _ : ℕ ↦ preStepMeasure lam f₀) = 0 := by
      rw [Measure.infinitePi, dite_eq_right hprob]
    rw [hzero]
    infer_instance

/-- The optimal latency `d*(T, δ_F, δ_D)` is monotone nondecreasing in the horizon `T`. -/
theorem optLatency_mono_horizon {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T₁ T₂ : ℕ} {δ_F δ_D : ℝ} (hT : T₁ ≤ T₂) :
    optLatency lam f₀ f₁ T₁ δ_F δ_D ≤ optLatency lam f₀ f₁ T₂ δ_F δ_D := by
  by_cases hδF : 0 ≤ δ_F
  · have hne₂ : {d : ℕ | IsQCDFeasible lam f₀ f₁ T₂ δ_F δ_D d}.Nonempty :=
      ⟨max 1 T₂, (isObliviousQCDFeasible_max_one_horizon hδF).isQCDFeasible⟩
    have hsub : {d : ℕ | IsQCDFeasible lam f₀ f₁ T₂ δ_F δ_D d} ⊆
        {d : ℕ | IsQCDFeasible lam f₀ f₁ T₁ δ_F δ_D d} := by
      intro d ⟨hd1, τ, hτ, hFA, hDD⟩
      refine ⟨hd1, τ, hτ, ?_, ?_⟩
      · have h_fin := isFiniteMeasure_preChangeMeasure_of_any lam f₀
        refine le_trans ?_ hFA
        exact measureReal_mono fun ω hω ↦ le_trans hω (WithTop.coe_le_coe.mpr hT)
      · intro ν hν
        exact hDD ν (Finset.Icc_subset_Icc_right (Nat.sub_le_sub_right hT d) hν)
    rw [optLatency_def, optLatency_def]
    exact Nat.sInf_le (hsub (Nat.sInf_mem hne₂))
  · push Not at hδF
    have hemp : {d : ℕ | IsQCDFeasible lam f₀ f₁ T₁ δ_F δ_D d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, τ, _, hFA, _⟩
      have hnonneg : 0 ≤ (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T₁ : WithTop ℕ)} :=
        ENNReal.toReal_nonneg
      linarith
    rw [optLatency_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- The optimal causal latency `d*(T, δ_F, δ_D)` never exceeds the optimal horizon-oblivious
latency. -/
theorem optLatency_le_obliviousOptLatency {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    {T : ℕ} {δ_F δ_D : ℝ} :
    optLatency lam f₀ f₁ T δ_F δ_D ≤ obliviousOptLatency lam f₀ f₁ T δ_F δ_D := by
  by_cases hδF : 0 ≤ δ_F
  · have hne : {d : ℕ | IsObliviousQCDFeasible lam f₀ f₁ T δ_F δ_D d}.Nonempty :=
      ⟨max 1 T, isObliviousQCDFeasible_max_one_horizon hδF⟩
    rw [optLatency_def, obliviousOptLatency_def]
    exact Nat.sInf_le (Nat.sInf_mem hne).isQCDFeasible
  · push Not at hδF
    have hemp : {d : ℕ | IsQCDFeasible lam f₀ f₁ T δ_F δ_D d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, τ, _, hFA, _⟩
      have hnonneg : 0 ≤ (preChangeMeasure lam f₀).real {ω | τ ω ≤ (T : WithTop ℕ)} :=
        ENNReal.toReal_nonneg
      linarith
    rw [optLatency_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

end QCDOptimization

end Papers.arxiv_2408_05817
