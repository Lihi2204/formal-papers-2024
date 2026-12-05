module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2409_09558.TradeOff
public import TauCeti.Probability.Quantile
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms
/-!
# Gaussian Differential Privacy, Canonical Noise, Composition, and Privacy-Loss Duality

Gaussian trade-off functions and additive Gaussian mechanisms, canonical noise distributions for
additive $f$-differential privacy, the tensor product $\otimes$ and adaptive $m$-fold sequential
composition of $f$-differentially private mechanisms, privacy central limit theorem moment
functionals, and exact privacy-loss cumulative distribution function conversion to
$(\varepsilon, \delta)$-differential privacy under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2409.09558».gaussianTradeOff`, `Papers.«arxiv-2409.09558».querySensitivity`,
  `Papers.«arxiv-2409.09558».IsGaussianDiffPrivate`,
  `Papers.«arxiv-2409.09558».gaussianTradeOff_apply_of_mem_Ioo`,
  `Papers.«arxiv-2409.09558».maxDiv_gaussianReal_eq_top`,
  `Papers.«arxiv-2409.09558».isGaussianDiffPrivate_scalar_add_gaussianReal`,
  `Papers.«arxiv-2409.09558».isGaussianDiffPrivate_euclidean_add_multivariateGaussian`.
- `Papers.«arxiv-2409.09558».IsCanonicalNoise`,
  `Papers.«arxiv-2409.09558».isFDiffPrivate_add_canonicalNoise`,
  `Papers.«arxiv-2409.09558».isCanonicalNoise_gaussianReal_zero_one`,
  `Papers.«arxiv-2409.09558».not_exists_prob_tradeOff_shift_eq_cdf_quantile_unflipped`,
  `Papers.«arxiv-2409.09558».not_exists_prob_gaussianTradeOff_one_cdf_quantile_unflipped`.
- `Papers.«arxiv-2409.09558».tradeOff_prod_congr`, `Papers.«arxiv-2409.09558».tradeOffTensor`,
  `Papers.«arxiv-2409.09558».tradeOffTensorFin`, `Papers.«arxiv-2409.09558».tradeOff_compProd_ge`,
  `Papers.«arxiv-2409.09558».isFDiffPrivate_adaptiveTranscript`,
  `Papers.«arxiv-2409.09558».tradeOffTensorFin_gaussianTradeOff`.
- `Papers.«arxiv-2409.09558».klTradeOff`, `Papers.«arxiv-2409.09558».kappa2TradeOff`,
  `Papers.«arxiv-2409.09558».cltGaussianParam`, `Papers.«arxiv-2409.09558».privacyLossNullCDF`,
  `Papers.«arxiv-2409.09558».privacyLossAltCDF`,
  `Papers.«arxiv-2409.09558».isApproxIndistinguishable_of_isFDiffPrivate_tradeOffTensorFin`,
  `Papers.«arxiv-2409.09558».isApproxIndistinguishable_of_iIndepFun_privacyLoss`,
  `Papers.«arxiv-2409.09558».isApproxIndistinguishable_of_isGaussianDiffPrivate`.
## Source correspondence
Corresponds to `arXiv:2409.09558v2` (`techniques.tex:61–140`): `techniques.tex:63–76`
(`\label{sec:achi-diff-priv}`), `techniques.tex:78–90`, `techniques.tex:94–104`, and
`techniques.tex:106–128` (`\label{prop:eps_delta_f_dual}`).
-/
public section
namespace Papers.arxiv_2409_09558
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Gaussian trade-off functions $G_\mu$ and Gaussian mechanisms -/
section GaussianTradeOff
/-- The Gaussian trade-off function $G_\mu = T(\mathcal{N}(0, 1), \mathcal{N}(\mu, 1))$. -/
noncomputable def gaussianTradeOff (μ : ℝ) : ℝ → ℝ :=
  tradeOff (gaussianReal 0 1) (gaussianReal μ 1)
/-- Definitional unfolding of `gaussianTradeOff`. -/
lemma gaussianTradeOff_def (μ : ℝ) :
    gaussianTradeOff μ = tradeOff (gaussianReal 0 1) (gaussianReal μ 1) := by rfl
/-- Every `gaussianTradeOff μ` satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_gaussianTradeOff (μ : ℝ) : IsTradeOffFun (gaussianTradeOff μ) := by
  rw [gaussianTradeOff_def]; exact isTradeOffFun_tradeOff _ _
/-- At $\mu = 0$, `gaussianTradeOff 0` coincides with `idTradeOff`. -/
@[simp, grind =] theorem gaussianTradeOff_zero : gaussianTradeOff 0 = idTradeOff := by
  rw [gaussianTradeOff_def]; exact tradeOff_self_eq_idTradeOff _
private def negMeasurableEquiv : ℝ ≃ᵐ ℝ := ⟨Equiv.neg ℝ, measurable_neg, measurable_neg⟩
private def constSubMeasurableEquiv (c : ℝ) : ℝ ≃ᵐ ℝ :=
  ⟨⟨fun x ↦ c - x, fun x ↦ c - x, sub_sub_cancel c, sub_sub_cancel c⟩,
    measurable_const.sub measurable_id, measurable_const.sub measurable_id⟩
/-- `gaussianTradeOff` is even in its mean-shift parameter: $G_{-\mu} = G_\mu$. -/
@[simp, grind =] theorem gaussianTradeOff_neg (μ : ℝ) :
    gaussianTradeOff (-μ) = gaussianTradeOff μ := by
  rw [gaussianTradeOff_def, gaussianTradeOff_def,
    ← tradeOff_map_measurableEquiv (gaussianReal 0 1) (gaussianReal μ 1) negMeasurableEquiv]
  have h0 : (gaussianReal 0 1).map negMeasurableEquiv = gaussianReal 0 1 := by
    change (gaussianReal 0 1).map (fun x ↦ -x) = _; rw [gaussianReal_map_neg, neg_zero]
  have hμ : (gaussianReal μ 1).map negMeasurableEquiv = gaussianReal (-μ) 1 := by
    change (gaussianReal μ 1).map (fun x ↦ -x) = _; exact gaussianReal_map_neg
  rw [h0, hμ]
/-- `gaussianTradeOff |μ|` equals `gaussianTradeOff μ` for all $\mu \in \mathbb{R}$. -/
@[simp, grind =] theorem gaussianTradeOff_abs (μ : ℝ) :
    gaussianTradeOff |μ| = gaussianTradeOff μ := by rcases abs_choice μ with h | h <;> simp [h]
/-- Every Gaussian trade-off function is self-inverse: $G_\mu^{-1} = G_\mu$. -/
@[simp, grind =] theorem tradeOffInv_gaussianTradeOff (μ : ℝ) :
    tradeOffInv (gaussianTradeOff μ) = gaussianTradeOff μ := by
  rw [gaussianTradeOff_def, tradeOffInv_tradeOff, ← tradeOff_map_measurableEquiv
    (gaussianReal μ 1) (gaussianReal 0 1) (constSubMeasurableEquiv μ)]
  have h1 : (gaussianReal μ 1).map (constSubMeasurableEquiv μ) = gaussianReal 0 1 := by
    change (gaussianReal μ 1).map (μ - ·) = _; rw [gaussianReal_map_const_sub, sub_self]
  have h2 : (gaussianReal 0 1).map (constSubMeasurableEquiv μ) = gaussianReal μ 1 := by
    change (gaussianReal 0 1).map (μ - ·) = _; rw [gaussianReal_map_const_sub, sub_zero]
  rw [h1, h2]
private lemma tradeOff_zero_of_ac {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) : tradeOff P Q 0 = 1 := by
  rw [tradeOff_zero_eq_one_sub_singular P Q]; have hsing := isRandomizedTest_npSingularTest P Q
  have hP0 : ∫ x, npSingularTest P Q x ∂P = 0 := by
    rw [← testPower_def]; exact testPower_npSingularTest_left P Q
  have haeP := (integral_eq_zero_iff_of_nonneg hsing.nonneg (hsing.integrable P)).mp hP0
  rw [show testPower (npSingularTest P Q) Q = 0 by
    rw [testPower_def]; exact integral_eq_zero_of_ae (hQP.ae_le haeP), sub_zero]
/-- At level $\alpha = 0$, $G_\mu(0) = 1$ for every $\mu \in \mathbb{R}$. -/
@[simp, grind =] theorem gaussianTradeOff_apply_zero (μ : ℝ) : gaussianTradeOff μ 0 = 1 := by
  rw [gaussianTradeOff_def]; exact tradeOff_zero_of_ac _ _
    (InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal μ 0 one_ne_zero one_ne_zero)
/-- At level $\alpha = 1$, $G_\mu(1) = 0$ for every $\mu \in \mathbb{R}$. -/
@[simp, grind =] theorem gaussianTradeOff_apply_one (μ : ℝ) : gaussianTradeOff μ 1 = 0 :=
  (isTradeOffFun_gaussianTradeOff μ).apply_one
private lemma rnDeriv_gaussianReal_zero_one_ae_volume (μ : ℝ) :
    (fun x ↦ ((gaussianReal 0 1).rnDeriv (gaussianReal μ 1) x).toReal) =ᵐ[volume]
      fun x ↦ Real.exp (-μ * x + μ ^ 2 / 2) := by
  have hdiv := (gaussianReal_absolutelyContinuous' μ one_ne_zero).ae_le
    (Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous 0 one_ne_zero)
      (gaussianReal_absolutelyContinuous μ one_ne_zero))
  filter_upwards [hdiv, rnDeriv_gaussianReal 0 1, rnDeriv_gaussianReal μ 1] with x hx h0 hμ
  have hc : (0 : ℝ) < (√(2 * π * (1 : ℝ≥0)))⁻¹ := by positivity
  rw [hx, h0, hμ, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ hc.ne', ← Real.exp_sub]
  congr 1; simp only [NNReal.coe_one, mul_one, sub_zero]; ring
/-- **Closed-Form Gaussian Trade-Off Formula**: for $\mu \ge 0$ and $\alpha \in (0, 1)$,
$G_\mu(\alpha) = \Phi(\Phi^{-1}(1 - \alpha) - \mu)$. -/
theorem gaussianTradeOff_apply_of_mem_Ioo {μ : ℝ} (hμ : 0 ≤ μ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    gaussianTradeOff μ α = cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α) - μ) := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hcdf_q : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α)) = 1 - α :=
    Measure.cdf_quantile (gaussianReal 0 1) hcont (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [gaussianTradeOff_zero, idTradeOff_of_mem_Icc ⟨hα.1.le, hα.2.le⟩, sub_zero, hcdf_q]
  · let q := (gaussianReal 0 1).quantile (1 - α); let r := Real.exp (-μ * q + μ ^ 2 / 2)
    have hPQ :=
      InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal 0 μ one_ne_zero one_ne_zero
    have hae_vol := rnDeriv_gaussianReal_zero_one_ae_volume μ
    have hP_set : ({x | ((gaussianReal 0 1).rnDeriv (gaussianReal μ 1) x).toReal ≤ r} : Set ℝ)
        =ᵐ[gaussianReal 0 1] Set.Ici q := by
      filter_upwards [(gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hae_vol] with x hx
      rw [hx, Set.mem_Ici]
      exact Real.exp_le_exp.trans ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hQ_set : ({x | r < ((gaussianReal 0 1).rnDeriv (gaussianReal μ 1) x).toReal} : Set ℝ)
        =ᵐ[gaussianReal μ 1] Set.Iio q := by
      filter_upwards [(gaussianReal_absolutelyContinuous μ one_ne_zero).ae_le hae_vol] with x hx
      rw [hx, Set.mem_Iio]
      exact Real.exp_lt_exp.trans ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have _ : NullSingletonClass (gaussianReal μ 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hIci_Ioi : (Set.Ici q : Set ℝ) =ᵐ[gaussianReal 0 1] Set.Ioi q := by
      rw [show Set.Ici q = {q} ∪ Set.Ioi q by ext x; simp [le_iff_eq_or_lt, eq_comm]]
      exact union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.mpr (measure_singleton q))
    have hP_val : (gaussianReal 0 1).real
        {x | ((gaussianReal 0 1).rnDeriv (gaussianReal μ 1) x).toReal ≤ r} = α := by
      rw [measureReal_congr hP_set, measureReal_congr hIci_Ioi, ← compl_Iic,
        probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, hcdf_q, sub_sub_cancel]
    have hQ_val : (gaussianReal μ 1).real
        {x | r < ((gaussianReal 0 1).rnDeriv (gaussianReal μ 1) x).toReal} =
          cdf (gaussianReal 0 1) (q - μ) := by
      rw [measureReal_congr hQ_set, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton q)),
        ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one μ one_ne_zero q]; simp
    rw [gaussianTradeOff_def]
    have htr := tradeOff_measureReal_rnDeriv_le (gaussianReal 0 1) (gaussianReal μ 1) hPQ
      (Real.exp_pos (-μ * q + μ ^ 2 / 2)).le
    rwa [hP_val, hQ_val] at htr
/-- Closed-form evaluation of `gaussianTradeOff μ α` on $(0, 1)$ in terms of $|\mu|$. -/
theorem gaussianTradeOff_apply_abs_of_mem_Ioo (μ : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    gaussianTradeOff μ α = cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α) - |μ|) := by
  rw [← gaussianTradeOff_abs μ]; exact gaussianTradeOff_apply_of_mem_Ioo (abs_nonneg μ) hα
/-- On $[0, \infty)$, $0 \le \mu_1 \le \mu_2 \implies G_{\mu_2} \le G_{\mu_1}$. -/
theorem gaussianTradeOff_antitone_nonneg {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (h : μ₁ ≤ μ₂) :
    gaussianTradeOff μ₂ ≤ gaussianTradeOff μ₁ := by
  rw [(isTradeOffFun_gaussianTradeOff μ₂).le_iff_Icc (isTradeOffFun_gaussianTradeOff μ₁)]
  intro α hα; rcases eq_or_lt_of_le hα.1 with rfl | hα0; · simp
  rcases eq_or_lt_of_le hα.2 with rfl | hα1; · simp
  rw [gaussianTradeOff_apply_of_mem_Ioo (hμ₁.trans h) ⟨hα0, hα1⟩,
    gaussianTradeOff_apply_of_mem_Ioo hμ₁ ⟨hα0, hα1⟩]
  exact monotone_cdf (gaussianReal 0 1) (by linarith)
/-- Dominance characterization: $G_{\mu_2} \le G_{\mu_1} \leftrightarrow |\mu_1| \le |\mu_2|$. -/
@[simp, grind =] theorem gaussianTradeOff_le_gaussianTradeOff_iff {μ₁ μ₂ : ℝ} :
    gaussianTradeOff μ₂ ≤ gaussianTradeOff μ₁ ↔ |μ₁| ≤ |μ₂| := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have h12 := hle (1 / 2)
    rw [gaussianTradeOff_apply_abs_of_mem_Ioo μ₂ hhalf,
      gaussianTradeOff_apply_abs_of_mem_Ioo μ₁ hhalf] at h12
    exact h12.not_gt (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))
  · rw [← gaussianTradeOff_abs μ₁, ← gaussianTradeOff_abs μ₂]
    exact gaussianTradeOff_antitone_nonneg (abs_nonneg μ₁) h
/-- Equality characterization: $G_{\mu_1} = G_{\mu_2} \leftrightarrow |\mu_1| = |\mu_2|$. -/
@[simp, grind =] theorem gaussianTradeOff_eq_gaussianTradeOff_iff {μ₁ μ₂ : ℝ} :
    gaussianTradeOff μ₁ = gaussianTradeOff μ₂ ↔ |μ₁| = |μ₂| := by
  refine ⟨fun h ↦ le_antisymm (gaussianTradeOff_le_gaussianTradeOff_iff.mp h.symm.le)
    (gaussianTradeOff_le_gaussianTradeOff_iff.mp h.le), fun h ↦ ?_⟩
  rw [← gaussianTradeOff_abs μ₁, ← gaussianTradeOff_abs μ₂, h]
/-- **Failure of Pure $\varepsilon$-DP for Distinct-Mean Gaussians**: for $m_1 \ne m_2$ and any
$v \in \mathbb{R}_{\ge 0}$, $D_\infty(\mathcal{N}(m_1, v) \Vert \mathcal{N}(m_2, v)) = \infty$. -/
theorem maxDiv_gaussianReal_eq_top_of_ne {m₁ m₂ : ℝ} (hne : m₁ ≠ m₂) (v : ℝ≥0) :
    InformationTheory.maxDiv (gaussianReal m₁ v) (gaussianReal m₂ v) = ⊤ := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine InformationTheory.maxDiv_of_not_ac fun hac ↦ ?_
    rw [gaussianReal_zero_var, gaussianReal_zero_var] at hac
    have h1 : Measure.dirac m₁ ({m₁} : Set ℝ) = 0 := hac (by simp [hne.symm]); simp at h1
  · by_contra htop
    let c : ℝ := (InformationTheory.maxDiv (gaussianReal m₁ v) (gaussianReal m₂ v)).toReal
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hsq_pos : 0 < (m₁ - m₂) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.mpr hne)
    let q : ℝ := (c + 1) * (2 * (v : ℝ)) / (m₁ - m₂) ^ 2
    have hq_pos : 0 < q := by have : 0 ≤ c := ENNReal.toReal_nonneg; positivity
    have hmono := InformationTheory.renyiDiv_le_renyiDiv
      (μ := gaussianReal m₁ v) (ν := gaussianReal m₂ v) (le_top : ENNReal.ofReal q ≤ ∞)
    rw [InformationTheory.renyiDiv_top,
      InformationTheory.renyiDiv_gaussianReal_same_var m₁ m₂ hv hq_pos,
      show q * (m₁ - m₂) ^ 2 / (2 * (v : ℝ)) = c + 1 by
        dsimp only [q]; field_simp [hsq_pos.ne', hv_pos.ne'],
      ← ENNReal.ofReal_toReal htop] at hmono
    linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmono]
/-- Centered vs shifted Gaussian specialization: for $\mu \ne 0$,
$D_\infty(\mathcal{N}(0, v) \Vert \mathcal{N}(\mu, v)) = \infty$. -/
theorem maxDiv_gaussianReal_eq_top {μ : ℝ} (hμ : μ ≠ 0) (v : ℝ≥0) :
    InformationTheory.maxDiv (gaussianReal 0 v) (gaussianReal μ v) = ⊤ :=
  maxDiv_gaussianReal_eq_top_of_ne hμ.symm v
end GaussianTradeOff

section GaussianMechanism
/-- Global sensitivity $\sup_{(s, s') \in \mathrm{Adj}} \Vert \bar{M}(s) - \bar{M}(s')\Vert$. -/
noncomputable def querySensitivity {S E : Type*} [NormedAddCommGroup E]
    (Adj : S → S → Prop) (Mbar : S → E) : ℝ :=
  sSup ((fun p : S × S ↦ ‖Mbar p.1 - Mbar p.2‖) '' {p | Adj p.1 p.2})
/-- Definitional unfolding of `querySensitivity`. -/
lemma querySensitivity_def {S E : Type*} [NormedAddCommGroup E] (Adj : S → S → Prop)
    (Mbar : S → E) : querySensitivity Adj Mbar =
      sSup ((fun p : S × S ↦ ‖Mbar p.1 - Mbar p.2‖) '' {p | Adj p.1 p.2}) := by rfl
/-- `querySensitivity` is always nonnegative. -/
theorem querySensitivity_nonneg {S E : Type*} [NormedAddCommGroup E] (Adj : S → S → Prop)
    (Mbar : S → E) : 0 ≤ querySensitivity Adj Mbar := by
  rw [querySensitivity_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Bound $\Vert \bar{M}(s) - \bar{M}(s')\Vert \le \mathrm{querySensitivity}(\bar{M})$. -/
theorem norm_sub_le_querySensitivity {S E : Type*} [NormedAddCommGroup E] {Adj : S → S → Prop}
    {Mbar : S → E} (hbdd : BddAbove ((fun p : S × S ↦ ‖Mbar p.1 - Mbar p.2‖) '' {p | Adj p.1 p.2}))
    {s s' : S} (hadj : Adj s s') : ‖Mbar s - Mbar s'‖ ≤ querySensitivity Adj Mbar :=
  le_csSup hbdd ⟨(s, s'), hadj, rfl⟩
/-- **$\mu$-Gaussian Differential Privacy**: $G_\mu$-differential privacy of a mechanism $M$. -/
def IsGaussianDiffPrivate {S Y : Type*} [MeasurableSpace Y] (Adj : S → S → Prop)
    (M : S → Measure Y) (μ : ℝ) : Prop := IsFDiffPrivate Adj M (gaussianTradeOff μ)
/-- Definitional unfolding of `IsGaussianDiffPrivate`. -/
lemma isGaussianDiffPrivate_def {S Y : Type*} [MeasurableSpace Y] (Adj : S → S → Prop)
    (M : S → Measure Y) (μ : ℝ) :
    IsGaussianDiffPrivate Adj M μ = IsFDiffPrivate Adj M (gaussianTradeOff μ) := by rfl
/-- Equivalence characterization of `IsGaussianDiffPrivate`. -/
@[simp, grind =] lemma isGaussianDiffPrivate_iff {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} {M : S → Measure Y} {μ : ℝ} : IsGaussianDiffPrivate Adj M μ ↔
      ∀ ⦃s s'⦄, Adj s s' → gaussianTradeOff μ ≤ tradeOff (M s) (M s') := by
  rw [isGaussianDiffPrivate_def, isFDiffPrivate_iff]
private noncomputable def affineRealMeasurableEquiv (a : ℝ) {b : ℝ} (hb : b ≠ 0) : ℝ ≃ᵐ ℝ :=
  ⟨⟨fun x ↦ a + b * x, fun y ↦ b⁻¹ * (y - a), fun x ↦ by dsimp; field_simp [hb]; ring,
    fun y ↦ by dsimp; field_simp [hb]; ring⟩,
    measurable_const.add (measurable_const.mul measurable_id),
    measurable_const.mul (measurable_id.sub measurable_const)⟩
/-- Exact trade-off $T(\mathcal{N}(m_1, \sigma^2), \mathcal{N}(m_2, \sigma^2)) =
G_{(m_2 - m_1)/\sigma}$. -/
theorem tradeOff_gaussianReal_same_var (m₁ m₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    tradeOff (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩) =
      gaussianTradeOff ((m₂ - m₁) / σ) := by
  let e := affineRealMeasurableEquiv m₁ hσ.ne'
  rw [gaussianTradeOff_def,
    ← tradeOff_map_measurableEquiv (gaussianReal 0 1) (gaussianReal ((m₂ - m₁) / σ) 1) e]
  have hm1 : (gaussianReal 0 1).map e = gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩ := by
    change (gaussianReal 0 1).map (fun x ↦ m₁ + σ * x) = _
    rw [gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]; rfl
  have hm2 : (gaussianReal ((m₂ - m₁) / σ) 1).map e = gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩ := by
    change (gaussianReal ((m₂ - m₁) / σ) 1).map (fun x ↦ m₁ + σ * x) = _
    rw [gaussianReal_map_const_add_const_mul, mul_one]; congr 1; field_simp [hσ.ne']; ring
  rw [hm1, hm2]
/-- **Scalar Gaussian Mechanism ($\sigma$-scale form)**: sensitivity $\Delta \ge 0$ and noise scale
$\sigma > 0$ yield $(\Delta / \sigma)$-Gaussian differential privacy. -/
theorem isGaussianDiffPrivate_scalar_add_gaussianReal {S : Type*} {Adj : S → S → Prop}
    {Mbar : S → ℝ} {Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hσ : 0 < σ)
    (hsens : ∀ ⦃s s'⦄, Adj s s' → |Mbar s - Mbar s'| ≤ Δ) :
    IsGaussianDiffPrivate Adj (fun s ↦ gaussianReal (Mbar s) ⟨σ ^ 2, sq_nonneg σ⟩) (Δ / σ) := by
  rw [isGaussianDiffPrivate_iff]; intro s s' hadj
  rw [tradeOff_gaussianReal_same_var (Mbar s) (Mbar s') hσ,
    gaussianTradeOff_le_gaussianTradeOff_iff, abs_div, abs_of_pos hσ,
    abs_of_nonneg (div_nonneg hΔ hσ.le), abs_sub_comm]
  exact div_le_div_of_nonneg_right (hsens hadj) hσ.le
/-- **Scalar Additive Gaussian Mechanism ($\mu$-GDP parameterization)**: adding
$Z \sim \mathcal{N}(0, (\Delta / \mu)^2)$ to $\bar{M}$ of sensitivity $\le \Delta$ achieves
$\mu$-GDP for $\mu > 0$. -/
theorem isGaussianDiffPrivate_scalar_of_sensitivity {S : Type*} {Adj : S → S → Prop}
    {Mbar : S → ℝ} {Δ μ : ℝ} (hΔ : 0 ≤ Δ) (hμ : 0 < μ)
    (hsens : ∀ ⦃s s'⦄, Adj s s' → |Mbar s - Mbar s'| ≤ Δ) :
    IsGaussianDiffPrivate Adj
      (fun s ↦ (gaussianReal 0 ⟨(Δ / μ) ^ 2, sq_nonneg _⟩).map (Mbar s + ·)) μ := by
  let v : ℝ≥0 := ⟨(Δ / μ) ^ 2, sq_nonneg _⟩
  have hshift : (fun s ↦ (gaussianReal 0 v).map (Mbar s + ·)) = fun s ↦ gaussianReal (Mbar s) v :=
    funext fun s ↦ by simpa using gaussianReal_map_const_add (μ := 0) (v := v) (Mbar s)
  change IsGaussianDiffPrivate Adj (fun s ↦ (gaussianReal 0 v).map (Mbar s + ·)) μ; rw [hshift]
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · rw [isGaussianDiffPrivate_iff]; intro s s' hadj
    have heq : Mbar s = Mbar s' := sub_eq_zero.mp (abs_nonpos_iff.mp (hsens hadj))
    rw [show v = 0 from Subtype.ext (by simp [v]), heq, tradeOff_self_eq_idTradeOff,
      ← gaussianTradeOff_zero]
    exact gaussianTradeOff_antitone_nonneg le_rfl hμ.le
  · have hpriv := isGaussianDiffPrivate_scalar_add_gaussianReal hΔ (div_pos hΔ_pos hμ) hsens
    rwa [show Δ / (Δ / μ) = μ by field_simp [hΔ_pos.ne', hμ.ne']] at hpriv
private lemma isRandomizedTest_kernel_testPower {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] (η : Kernel X Z) [IsMarkovKernel η] {f : X × Z → ℝ}
    (hf : IsRandomizedTest f) : IsRandomizedTest (fun x ↦ testPower (fun z ↦ f (x, z)) (η x)) := by
  have hsm : StronglyMeasurable fun x ↦ ∫ z, f (x, z) ∂(η x) :=
    StronglyMeasurable.integral_kernel_prod_right (f := fun x z ↦ f (x, z))
      hf.measurable.stronglyMeasurable
  refine isRandomizedTest_iff.mpr ⟨by simp_rw [testPower_def]; exact hsm.measurable, fun x ↦ ?_⟩
  exact (isRandomizedTest_iff.mpr
    ⟨hf.measurable.comp measurable_prodMk_left, fun z ↦ hf.mem_Icc (x, z)⟩).testPower_mem_Icc (η x)
private lemma tradeOff_prod_swap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ρ σ : Measure B)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    tradeOff (μ.prod ρ) (ν.prod σ) = tradeOff (ρ.prod μ) (σ.prod ν) := by
  rw [← tradeOff_map_measurableEquiv (μ.prod ρ) (ν.prod σ) MeasurableEquiv.prodComm]
  exact congrArg₂ tradeOff Measure.prod_swap Measure.prod_swap
private lemma tradeOff_prod_self_right {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P Q : Measure X) (R : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] : tradeOff (P.prod R) (Q.prod R) = tradeOff P Q := by
  refine le_antisymm (by simpa using tradeOff_map_ge (P.prod R) (Q.prod R) measurable_fst) ?_
  rw [(isTradeOffFun_tradeOff P Q).le_iff_Icc (isTradeOffFun_tradeOff (P.prod R) (Q.prod R))]
  intro α hα; rw [le_tradeOff_iff (P.prod R) (Q.prod R) hα]; intro φ hφ hPR
  let ψ : X → ℝ := fun x ↦ testPower (fun z ↦ φ (x, z)) R
  have hpull : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      testPower ψ μ = testPower φ (μ.prod R) := fun μ _ ↦ by
    simp_rw [ψ, testPower_def]; exact (integral_prod φ (hφ.integrable (μ.prod R))).symm
  rw [← hpull Q]; exact tradeOff_le_one_sub_testPower P Q
    (isRandomizedTest_kernel_testPower (Kernel.const X R) hφ) ((hpull P).trans_le hPR)
private noncomputable def affineEuclideanMeasurableEquiv {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) {b : ℝ} (hb : b ≠ 0) : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
  ⟨⟨fun x ↦ a + b • x, fun y ↦ b⁻¹ • (y - a), fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hb],
    fun y ↦ by simp [smul_smul, mul_inv_cancel₀ hb]⟩, by dsimp; fun_prop, by dsimp; fun_prop⟩
private lemma tradeOff_multivariateGaussian_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : tradeOff (multivariateGaussian 0 (1 : Matrix ι ι ℝ))
      (multivariateGaussian v (1 : Matrix ι ι ℝ)) = gaussianTradeOff ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv; · simp [tradeOff_self_eq_idTradeOff]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv; let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hv_eq : ‖v‖ • u = v := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
  have hu_sum : ∑ k : ι, u k * u k = 1 := by
    have hnsq := EuclideanSpace.real_norm_sq_eq u; rw [hu_norm, one_pow] at hnsq
    simpa [sq] using hnsq.symm
  have h1u : (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by ext i; simp [Matrix.toEuclideanLin]
  have hu1 : ⟪u, (1 : Matrix ι ι ℝ).toEuclideanLin u⟫ = 1 := by
    rw [h1u, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  refine le_antisymm ?_ ?_
  · have hproj := tradeOff_map_ge (multivariateGaussian 0 (1 : Matrix ι ι ℝ))
      (multivariateGaussian v (1 : Matrix ι ι ℝ)) (g := fun x ↦ ⟪u, x⟫) (by fun_prop)
    have huv : ⟪u, v⟫ = ‖v‖ := by
      conv_lhs => rw [← hv_eq]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rwa [map_inner_multivariateGaussian 0 u Matrix.PosSemidef.one,
      map_inner_multivariateGaussian v u Matrix.PosSemidef.one, hu1, inner_zero_right, huv,
      Real.toNNReal_one, ← gaussianTradeOff_def] at hproj
  · let mRef : ℝ → EuclideanSpace ℝ (Option ι) := fun m ↦ WithLp.toLp 2 (Option.elim · m fun _ ↦ 0)
    let eLp : (Option ι → ℝ) ≃ᵐ EuclideanSpace ℝ (Option ι) :=
      (EuclideanSpace.equiv (Option ι) ℝ).symm.toHomeomorph.toMeasurableEquiv
    let eOpt := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ ℝ)
    let R := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    have hLift : ∀ m : ℝ, multivariateGaussian (mRef m) (1 : Matrix (Option ι) (Option ι) ℝ) =
        ((R.prod (gaussianReal m 1)).map eOpt.symm).map eLp := fun m ↦ by
      rw [multivariateGaussian_one_eq_map_pi (mRef m),
        ← Measure.pi_map_piOptionEquivProd (fun x : Option ι ↦ gaussianReal ((mRef m) x) 1)]; rfl
    have hTradeRef : tradeOff (multivariateGaussian (mRef 0) (1 : Matrix (Option ι) (Option ι) ℝ))
        (multivariateGaussian (mRef ‖v‖) (1 : Matrix (Option ι) (Option ι) ℝ)) =
        gaussianTradeOff ‖v‖ := by
      rw [hLift 0, hLift ‖v‖, tradeOff_map_measurableEquiv, tradeOff_map_measurableEquiv,
        tradeOff_prod_swap, tradeOff_prod_self_right, gaussianTradeOff_def]
    let L : Matrix ι (Option ι) ℝ := Matrix.of fun i x ↦
      Option.elim x (u i) (fun j ↦ (1 : Matrix ι ι ℝ) i j - u i * u j)
    have hL_cov : L * (1 : Matrix (Option ι) (Option ι) ℝ) * L.transpose = 1 := by
      ext i j; rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_option]
      simp only [Matrix.transpose_apply, L, Matrix.of_apply, Option.elim_none, Option.elim_some,
        Matrix.one_apply]
      have hexp : ∀ k : ι, ((if i = k then (1 : ℝ) else 0) - u i * u k) *
          ((if j = k then (1 : ℝ) else 0) - u j * u k) =
          (if i = k then if j = k then (1 : ℝ) else 0 else 0) -
            (if i = k then u j * u k else 0) - (if j = k then u i * u k else 0) +
            (u i * u j) * (u k * u k) := fun k ↦ by
        by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> ring
      have hsum : (∑ k : ι, ((if i = k then (1 : ℝ) else 0) - u i * u k) *
          ((if j = k then (1 : ℝ) else 0) - u j * u k)) = (if i = j then 1 else 0) - u i * u j := by
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
        by_cases hij : i = j; · subst hij; simp
        · simp [hij, Ne.symm hij]; ring
      rw [hsum]; ring
    have hPush : ∀ m : ℝ, (multivariateGaussian (mRef m) (1 : Matrix (Option ι) (Option ι) ℝ)).map
        (fun x ↦ L.toEuclideanLin x + 0) = multivariateGaussian (m • u) 1 := fun m ↦ by
      rw [map_affine_multivariateGaussian (mRef m) Matrix.PosSemidef.one L 0, hL_cov, add_zero]
      congr 1; ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_option, L, mRef, mul_comm]
    have hdom := tradeOff_map_ge (multivariateGaussian (mRef 0) 1)
      (multivariateGaussian (mRef ‖v‖) 1) (g := fun x ↦ L.toEuclideanLin x + 0) (by fun_prop)
    rwa [hTradeRef, hPush 0, hPush ‖v‖, zero_smul, hv_eq] at hdom
/-- Exact trade-off $T(\mathcal{N}(m_1, \sigma^2 I), \mathcal{N}(m_2, \sigma^2 I)) =
G_{\Vert m_1 - m_2\Vert / \sigma}$. -/
theorem tradeOff_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ) :
    tradeOff (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
      gaussianTradeOff (‖m₁ - m₂‖ / σ) := by
  let e := affineEuclideanMeasurableEquiv m₁ hσ.ne'; let v : EuclideanSpace ℝ ι := σ⁻¹ • (m₂ - m₁)
  have hm1 : (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map e =
      multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
    change (multivariateGaussian 0 1).map (fun z ↦ m₁ + σ • z) = _
    rw [map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one m₁ σ, smul_zero, add_zero]
  have hm2 : (multivariateGaussian v (1 : Matrix ι ι ℝ)).map e =
      multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
    change (multivariateGaussian v 1).map (fun z ↦ m₁ + σ • z) = _
    rw [map_add_smul_multivariateGaussian v Matrix.PosSemidef.one m₁ σ]
    congr 1; simp [v, smul_smul, mul_inv_cancel₀ hσ.ne']
  have hnorm : ‖v‖ = ‖m₁ - m₂‖ / σ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ), norm_sub_rev, div_eq_inv_mul]
  rw [← hm1, ← hm2, tradeOff_map_measurableEquiv, tradeOff_multivariateGaussian_zero_one, hnorm]
/-- **Multivariate Euclidean Gaussian Mechanism**: $\Vert \bar{M}(s) - \bar{M}(s')\Vert_2 \le
\Delta$ ($\Delta \ge 0$, $\sigma > 0$) yields $(\Delta / \sigma)$-GDP for
$\mathcal{N}(\bar{M}(s), \sigma^2 I)$. -/
theorem isGaussianDiffPrivate_euclidean_add_multivariateGaussian {S ι : Type*} [Fintype ι]
    [DecidableEq ι] {Adj : S → S → Prop} {Mbar : S → EuclideanSpace ℝ ι} {Δ σ : ℝ}
    (hΔ : 0 ≤ Δ) (hσ : 0 < σ) (hsens : ∀ ⦃s s'⦄, Adj s s' → ‖Mbar s - Mbar s'‖ ≤ Δ) :
    IsGaussianDiffPrivate Adj
      (fun s ↦ multivariateGaussian (Mbar s) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) (Δ / σ) := by
  rw [isGaussianDiffPrivate_iff]; intro s s' hadj
  rw [tradeOff_multivariateGaussian_smul_one (Mbar s) (Mbar s') hσ,
    gaussianTradeOff_le_gaussianTradeOff_iff, abs_of_nonneg (div_nonneg (norm_nonneg _) hσ.le),
    abs_of_nonneg (div_nonneg hΔ hσ.le)]
  exact div_le_div_of_nonneg_right (hsens hadj) hσ.le
end GaussianMechanism

/-! ### Section 2: Canonical noise distributions and Source Discrepancy 3 -/
section CanonicalNoise
/-- **Counterexample to the Unflipped Quantile Formula**: if $f(3/4) < f(1/4)$, no Borel
probability measure $Z$ on $\mathbb{R}$ satisfies $T(Z, Z + 1) = f$ and
$T(Z, Z + 1)(\alpha) = F(F^{-1}(\alpha) - 1)$ on $(0, 1)$. -/
theorem not_exists_prob_tradeOff_shift_eq_cdf_quantile_unflipped {f : ℝ → ℝ}
    (hlt : f (3 / 4) < f (1 / 4)) :
    ¬ ∃ Z : Measure ℝ, IsProbabilityMeasure Z ∧ tradeOff Z (Z.map (· + 1)) = f ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, tradeOff Z (Z.map (· + 1)) α = cdf Z (Z.quantile α - 1) := by
  rintro ⟨Z, _, hZf, hform⟩
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcdf : cdf Z (Z.quantile (1 / 4) - 1) ≤ cdf Z (Z.quantile (3 / 4) - 1) :=
    monotone_cdf Z (sub_le_sub_right (Measure.monotoneOn_quantile Z h14 h34 (by norm_num)) 1)
  linarith [hZf ▸ hform (1 / 4) h14, hZf ▸ hform (3 / 4) h34]
/-- Concrete verification that $G_1$ is symmetric and nontrivial with $G_1(3/4) < G_1(1/4)$. -/
theorem gaussianTradeOff_one_strict_decrease_and_nontrivial :
    IsTradeOffFun (gaussianTradeOff 1) ∧ tradeOffInv (gaussianTradeOff 1) = gaussianTradeOff 1 ∧
      gaussianTradeOff 1 (3 / 4) < gaussianTradeOff 1 (1 / 4) ∧
      gaussianTradeOff 1 (1 / 2) < 1 - 1 / 2 := by
  refine ⟨isTradeOffFun_gaussianTradeOff 1, tradeOffInv_gaussianTradeOff 1, ?_, ?_⟩
  · rw [gaussianTradeOff_apply_of_mem_Ioo zero_le_one ⟨by norm_num, by norm_num⟩,
      gaussianTradeOff_apply_of_mem_Ioo zero_le_one ⟨by norm_num, by norm_num⟩]
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have ha : (1 - 3 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hb : (1 - 1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have hq := Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1) ha hb (by norm_num)
    exact strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  · rw [gaussianTradeOff_apply_of_mem_Ioo zero_le_one ⟨by norm_num, by norm_num⟩]
    have hq0 : (gaussianReal 0 1).quantile (1 - 1 / 2) = 0 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]; simp
    rw [hq0, zero_sub, show (1 : ℝ) - 1 / 2 = cdf (gaussianReal 0 1) 0 by
      rw [cdf_gaussianReal_self 0 one_ne_zero]; norm_num]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
/-- **Concrete Gaussian Counterexample to the Unflipped Quantile Formula** for $f = G_1$. -/
theorem not_exists_prob_gaussianTradeOff_one_cdf_quantile_unflipped :
    ¬ ∃ Z : Measure ℝ, IsProbabilityMeasure Z ∧
      tradeOff Z (Z.map (· + 1)) = gaussianTradeOff 1 ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, tradeOff Z (Z.map (· + 1)) α = cdf Z (Z.quantile α - 1) :=
  not_exists_prob_tradeOff_shift_eq_cdf_quantile_unflipped
    gaussianTradeOff_one_strict_decrease_and_nontrivial.2.2.1
/-- **Canonical Noise Distribution** (Awan–Vadhan): a symmetric Borel probability measure $Z$ on
$\mathbb{R}$ with $f \le T(Z, Z + \Delta)$ on $[0, 1]$, $T(Z, Z + 1) = f$, and
$T(Z, Z + 1)(\alpha) = F(F^{-1}(1 - \alpha) - 1)$ on $(0, 1)$. -/
def IsCanonicalNoise (Z : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure Z ∧
    ((∀ Δ ∈ Set.Icc (0 : ℝ) 1, f ≤ tradeOff Z (Z.map (· + Δ))) ∧ tradeOff Z (Z.map (· + 1)) = f) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, tradeOff Z (Z.map (· + 1)) α = cdf Z (Z.quantile (1 - α) - 1)) ∧
    Z.map Neg.neg = Z
/-- Definitional unfolding of `IsCanonicalNoise`. -/
lemma isCanonicalNoise_def (Z : Measure ℝ) (f : ℝ → ℝ) :
    IsCanonicalNoise Z f = (IsProbabilityMeasure Z ∧
      ((∀ Δ ∈ Set.Icc (0 : ℝ) 1, f ≤ tradeOff Z (Z.map (· + Δ))) ∧
        tradeOff Z (Z.map (· + 1)) = f) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, tradeOff Z (Z.map (· + 1)) α = cdf Z (Z.quantile (1 - α) - 1)) ∧
      Z.map Neg.neg = Z) := by rfl
/-- Equivalence characterization of `IsCanonicalNoise`. -/
@[simp, grind =] lemma isCanonicalNoise_iff {Z : Measure ℝ} {f : ℝ → ℝ} :
    IsCanonicalNoise Z f ↔ IsProbabilityMeasure Z ∧
      ((∀ Δ ∈ Set.Icc (0 : ℝ) 1, f ≤ tradeOff Z (Z.map (· + Δ))) ∧
        tradeOff Z (Z.map (· + 1)) = f) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, tradeOff Z (Z.map (· + 1)) α = cdf Z (Z.quantile (1 - α) - 1)) ∧
      Z.map Neg.neg = Z := Iff.rfl
/-- Every canonical noise distribution is a probability measure. -/
theorem IsCanonicalNoise.isProbabilityMeasure {Z : Measure ℝ} {f : ℝ → ℝ}
    (hZ : IsCanonicalNoise Z f) : IsProbabilityMeasure Z := hZ.1
/-- If $Z$ is a canonical noise distribution for $f$, then $f$ satisfies `IsTradeOffFun`. -/
theorem IsCanonicalNoise.isTradeOffFun {Z : Measure ℝ} {f : ℝ → ℝ}
    (hZ : IsCanonicalNoise Z f) : IsTradeOffFun f := by
  have _ : IsProbabilityMeasure Z := hZ.1
  have _ : IsProbabilityMeasure (Z.map (· + 1)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hZ.1
  rw [← hZ.2.1.2]; exact isTradeOffFun_tradeOff Z (Z.map (· + 1))
/-- Symmetry of $Z$ extends $f \le T(Z, Z + \delta)$ to all $|\delta| \le 1$. -/
theorem IsCanonicalNoise.le_tradeOff_shift_of_abs_le_one {Z : Measure ℝ} {f : ℝ → ℝ}
    (hZ : IsCanonicalNoise Z f) {δ : ℝ} (hδ : |δ| ≤ 1) : f ≤ tradeOff Z (Z.map (· + δ)) := by
  have _ : IsProbabilityMeasure Z := hZ.1
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · exact hZ.2.1.1 δ ⟨hδ0, (le_abs_self δ).trans hδ⟩
  · have _ : IsProbabilityMeasure (Z.map (· + δ)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hZ.1
    have hl : (Z.map (· + δ)).map negMeasurableEquiv = Z.map (fun z ↦ -z + -δ) := by
      change (Z.map (· + δ)).map Neg.neg = _
      rw [Measure.map_map measurable_neg (by fun_prop)]; congr 1 with z; simp; ring
    have hr : Z.map (· + (-δ)) = Z.map (fun z ↦ -z + -δ) := by
      conv_lhs => rw [← hZ.2.2.2]
      have hadd : Measurable (· + (-δ) : ℝ → ℝ) := by fun_prop
      rw [Measure.map_map hadd measurable_neg]; rfl
    rw [← tradeOff_map_measurableEquiv Z (Z.map (· + δ)) negMeasurableEquiv,
      show Z.map negMeasurableEquiv = Z from hZ.2.2.2, hl.trans hr.symm]
    exact hZ.2.1.1 (-δ) ⟨by linarith, (le_abs.mpr (Or.inr le_rfl)).trans hδ⟩
/-- Every trade-off function admitting a canonical noise distribution is symmetric ($f^{-1} = f$).
-/
theorem IsCanonicalNoise.tradeOffInv_eq {Z : Measure ℝ} {f : ℝ → ℝ}
    (hZ : IsCanonicalNoise Z f) : tradeOffInv f = f := by
  have _ : IsProbabilityMeasure Z := hZ.1
  have _ : IsProbabilityMeasure (Z.map (· + 1)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hZ.1
  have h1 : (Z.map (· + 1)).map (constSubMeasurableEquiv 1) = Z := by
    change (Z.map (· + 1)).map (1 - ·) = Z
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; convert hZ.2.2.2 using 2; ext z; simp
  have h2 : Z.map (constSubMeasurableEquiv 1) = Z.map (· + 1) := by
    change Z.map (1 - ·) = Z.map (· + 1); conv_lhs => rw [← hZ.2.2.2]
    rw [Measure.map_map (by fun_prop) measurable_neg]
    congr 1 with z; simp [sub_eq_add_neg, add_comm]
  rw [← hZ.2.1.2, tradeOffInv_tradeOff,
    ← tradeOff_map_measurableEquiv (Z.map (· + 1)) Z (constSubMeasurableEquiv 1), h1, h2]
/-- **Additive Canonical Noise Mechanism**: sensitivity $\le \Delta$ ($\Delta \ge 0$) makes
$\bar{M}(s) + \Delta Z$ $f$-differentially private. -/
theorem isFDiffPrivate_add_canonicalNoise {S : Type*} {Adj : S → S → Prop} {Mbar : S → ℝ}
    {Z : Measure ℝ} {f : ℝ → ℝ} {Δ : ℝ} (hZ : IsCanonicalNoise Z f) (hΔ : 0 ≤ Δ)
    (hsens : ∀ ⦃s s'⦄, Adj s s' → |Mbar s - Mbar s'| ≤ Δ) :
    IsFDiffPrivate Adj (fun s ↦ Z.map (fun z ↦ Mbar s + Δ * z)) f := by
  have _ : IsProbabilityMeasure Z := hZ.1; rw [isFDiffPrivate_iff]; intro s s' hadj
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · have heq : Mbar s = Mbar s' := sub_eq_zero.mp (abs_nonpos_iff.mp (hsens hadj))
    have _ : IsProbabilityMeasure (Z.map (fun z ↦ Mbar s + 0 * z)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hZ.1
    rw [heq, tradeOff_self_eq_idTradeOff, hZ.isTradeOffFun.le_iff_Icc isTradeOffFun_idTradeOff]
    intro α hα; rw [idTradeOff_of_mem_Icc hα]; exact hZ.isTradeOffFun.le_one_sub hα
  · let δ : ℝ := (Mbar s' - Mbar s) / Δ
    have hδ : |δ| ≤ 1 := by
      rw [abs_div, abs_of_pos hΔ_pos, abs_sub_comm]; exact (div_le_one hΔ_pos).mpr (hsens hadj)
    have _ : IsProbabilityMeasure (Z.map (· + δ)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hZ.1
    let e := affineRealMeasurableEquiv (Mbar s) hΔ_pos.ne'
    have h2 : (Z.map (· + δ)).map e = Z.map (fun z ↦ Mbar s' + Δ * z) := by
      change (Z.map (· + δ)).map (fun z ↦ Mbar s + Δ * z) = _
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1 with z; dsimp only [Function.comp_apply, δ]; field_simp [hΔ_pos.ne']; ring
    rw [show Z.map (fun z ↦ Mbar s + Δ * z) = Z.map e from rfl, ← h2, tradeOff_map_measurableEquiv]
    exact hZ.le_tradeOff_shift_of_abs_le_one hδ
/-- **Standard Gaussian Canonical Noise Instantiation**: $\mathcal{N}(0, 1)$ is canonical for $G_1$.
-/
theorem isCanonicalNoise_gaussianReal_zero_one :
    IsCanonicalNoise (gaussianReal 0 1) (gaussianTradeOff 1) := by
  refine ⟨inferInstance, ⟨fun Δ hΔ ↦ ?_, ?_⟩, fun α hα ↦ ?_, ?_⟩
  · rw [gaussianReal_map_add_const, zero_add, ← gaussianTradeOff_def]
    exact gaussianTradeOff_antitone_nonneg hΔ.1 hΔ.2
  · rw [gaussianReal_map_add_const, zero_add, gaussianTradeOff_def]
  · rw [gaussianReal_map_add_const, zero_add, ← gaussianTradeOff_def]
    exact gaussianTradeOff_apply_of_mem_Ioo zero_le_one hα
  · change (gaussianReal 0 1).map (fun x ↦ -x) = _; rw [gaussianReal_map_neg, neg_zero]
end CanonicalNoise

/-! ### Section 3: Tensor product $\otimes$, adaptive composition, and Gaussian composition -/
section Composition
private lemma tradeOff_le_of_forall_bayesRisk {W W' : Type*} [MeasurableSpace W]
    [MeasurableSpace W'] (P₀ Q₀ : Measure W) (P' Q' : Measure W') [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hrisk : ∀ (k : ℝ), 0 ≤ k → ∀ φ : W' → ℝ, IsRandomizedTest φ → ∃ ψ : W → ℝ,
      IsRandomizedTest ψ ∧ k * testPower ψ P₀ - testPower ψ Q₀ ≤
        k * testPower φ P' - testPower φ Q') : tradeOff P₀ Q₀ ≤ tradeOff P' Q' := by
  have hh := isTradeOffFun_tradeOff P₀ Q₀; have hg := isTradeOffFun_tradeOff P' Q'
  have hIoo : ∀ β ∈ Set.Ioo (0 : ℝ) 1, tradeOff P₀ Q₀ β ≤ tradeOff P' Q' β := by
    intro β ⟨hβ0, hβ1⟩; have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ0.le, hβ1.le⟩
    let S : Set ℝ := (fun x : ℝ ↦ (tradeOff P₀ Q₀ x - tradeOff P₀ Q₀ β) / (β - x)) '' Set.Ico 0 β
    have hS_ne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hβ0⟩, rfl⟩
    have hlb : ∀ z ∈ Set.Ioc β 1, ∀ s ∈ S,
        (tradeOff P₀ Q₀ β - tradeOff P₀ Q₀ z) / (z - β) ≤ s := by
      rintro z ⟨hβz, hz1⟩ _ ⟨x, ⟨hx0, hxβ⟩, rfl⟩
      have hsl := hh.convexOn.slope_mono_adjacent ⟨hx0, hxβ.le.trans hβ.2⟩
        ⟨hβ.1.trans hβz.le, hz1⟩ hxβ hβz
      linarith [show (tradeOff P₀ Q₀ x - tradeOff P₀ Q₀ β) / (β - x) =
          -((tradeOff P₀ Q₀ β - tradeOff P₀ Q₀ x) / (β - x)) by ring,
        show (tradeOff P₀ Q₀ β - tradeOff P₀ Q₀ z) / (z - β) =
          -((tradeOff P₀ Q₀ z - tradeOff P₀ Q₀ β) / (z - β)) by ring]
    have hlb1 : ∀ s ∈ S, 0 ≤ s := fun s hs ↦
      (div_nonneg (sub_nonneg.mpr (hh.antitone hβ1.le)) (sub_nonneg.mpr hβ1.le)).trans
        (hlb 1 ⟨hβ1, le_rfl⟩ s hs)
    let k : ℝ := sInf S; have hk : 0 ≤ k := le_csInf hS_ne hlb1
    have hsupp : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        tradeOff P₀ Q₀ β + k * β ≤ tradeOff P₀ Q₀ α + k * α := by
      intro α hα; rcases lt_trichotomy α β with hlt | rfl | hgt
      · linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp (csInf_le ⟨0, hlb1⟩ ⟨α, ⟨hα.1, hlt⟩, rfl⟩)]
      · exact le_rfl
      · linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp (le_csInf hS_ne (hlb α ⟨hgt, hα.2⟩))]
    obtain ⟨φ, hMP, hP', hQ'⟩ := exists_isMostPowerfulTest_attains_tradeOff P' Q' hβ
    obtain ⟨ψ, hψ, hψφ⟩ := hrisk k hk φ (isMostPowerfulTest_iff.mp hMP).1
    have hhα := tradeOff_le_one_sub_testPower P₀ Q₀ hψ le_rfl
    have hlow := hsupp (testPower ψ P₀) (hψ.testPower_mem_Icc P₀)
    rw [hP'] at hψφ; linarith
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ {x | tradeOff P₀ Q₀ x ≤ tradeOff P' Q' x} := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact (isClosed_le hh.continuous hg.continuous).closure_subset_iff.mpr hIoo
  exact (hh.le_iff_Icc hg).mpr fun x hx ↦ hIcc hx
private lemma npTest_bayesRisk_le_of_tradeOff_le {W W' : Type*} [MeasurableSpace W]
    [MeasurableSpace W'] (P₀ Q₀ : Measure W) (P' Q' : Measure W') [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hle : tradeOff P₀ Q₀ ≤ tradeOff P' Q') {k : ℝ} (_hk : 0 ≤ k) {φ : W' → ℝ}
    (hφ : IsRandomizedTest φ) : k * testPower (npTest P₀ Q₀ k 0) P₀ -
      testPower (npTest P₀ Q₀ k 0) Q₀ ≤ k * testPower φ P' - testPower φ Q' := by
  have hQ' := tradeOff_le_one_sub_testPower P' Q' hφ le_rfl
  obtain ⟨φ₀, hMP₀, hP₀, hQ₀⟩ :=
    exists_isMostPowerfulTest_attains_tradeOff P₀ Q₀ (hφ.testPower_mem_Icc P')
  have hex :=
    npTest_excess_power_le P₀ Q₀ k ⟨le_rfl, zero_le_one⟩ (isMostPowerfulTest_iff.mp hMP₀).1
  have hleβ : tradeOff P₀ Q₀ (testPower φ P') ≤ tradeOff P' Q' (testPower φ P') := hle _
  rw [hP₀] at hex; linarith
private lemma bayesRisk_compProd_eq_integral {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P₁ Q₁ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (η₁ η₂ : Kernel X Z) [IsMarkovKernel η₁] [IsMarkovKernel η₂] (k : ℝ) {f : X × Z → ℝ}
    (hf : IsRandomizedTest f) :
    Integrable (fun x ↦ k * ((P₁.rnDeriv (P₁ + Q₁) x).toReal *
        testPower (fun z ↦ f (x, z)) (η₁ x)) -
      (Q₁.rnDeriv (P₁ + Q₁) x).toReal * testPower (fun z ↦ f (x, z)) (η₂ x)) (P₁ + Q₁) ∧
      k * testPower f (P₁ ⊗ₘ η₁) - testPower f (Q₁ ⊗ₘ η₂) =
        ∫ x, (k * ((P₁.rnDeriv (P₁ + Q₁) x).toReal * testPower (fun z ↦ f (x, z)) (η₁ x)) -
          (Q₁.rnDeriv (P₁ + Q₁) x).toReal * testPower (fun z ↦ f (x, z)) (η₂ x)) ∂(P₁ + Q₁) := by
  have hacP : P₁ ≪ P₁ + Q₁ := Measure.AbsolutelyContinuous.rfl.add_right Q₁
  have hacQ : Q₁ ≪ P₁ + Q₁ := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₁
  have hi1 := (integrable_toReal_rnDeriv_mul_iff hacP).mpr
    ((isRandomizedTest_kernel_testPower η₁ hf).integrable P₁)
  have hi2 := (integrable_toReal_rnDeriv_mul_iff hacQ).mpr
    ((isRandomizedTest_kernel_testPower η₂ hf).integrable Q₁)
  refine ⟨(hi1.const_mul k).sub hi2, ?_⟩
  rw [integral_sub (hi1.const_mul k) hi2, integral_const_mul, integral_toReal_rnDeriv_mul hacP,
    integral_toReal_rnDeriv_mul hacQ, testPower_def,
    Measure.integral_compProd (hf.integrable (P₁ ⊗ₘ η₁)), testPower_def,
    Measure.integral_compProd (hf.integrable (Q₁ ⊗ₘ η₂))]
  simp_rw [testPower_def]
/-- **Measure-Kernel Composition Dominance**: if $T(U_2, V_2) \le T(K_1(x), K_2(x))$ for every
$x \in X$, then $T(P_1 \times U_2, Q_1 \times V_2) \le
T(P_1 \otimes_{\mathrm{m}} K_1, Q_1 \otimes_{\mathrm{m}} K_2)$ on arbitrary measurable spaces. -/
theorem tradeOff_prod_le_compProd {X Y Y₀ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Y₀] (P₁ Q₁ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (U₂ V₂ : Measure Y₀) [IsProbabilityMeasure U₂] [IsProbabilityMeasure V₂] (K₁ K₂ : Kernel X Y)
    [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (hK : ∀ x : X, tradeOff U₂ V₂ ≤ tradeOff (K₁ x) (K₂ x)) :
    tradeOff (P₁.prod U₂) (Q₁.prod V₂) ≤ tradeOff (P₁ ⊗ₘ K₁) (Q₁ ⊗ₘ K₂) := by
  refine tradeOff_le_of_forall_bayesRisk (P₁.prod U₂) (Q₁.prod V₂) (P₁ ⊗ₘ K₁) (Q₁ ⊗ₘ K₂)
    fun k hk φ hφ ↦ ?_
  let p₁ : X → ℝ := fun x ↦ (P₁.rnDeriv (P₁ + Q₁) x).toReal
  let q₁ : X → ℝ := fun x ↦ (Q₁.rnDeriv (P₁ + Q₁) x).toReal
  let u₂ : Y₀ → ℝ := fun y ↦ (U₂.rnDeriv (U₂ + V₂) y).toReal
  let v₂ : Y₀ → ℝ := fun y ↦ (V₂.rnDeriv (U₂ + V₂) y).toReal
  let E : Set (X × Y₀) := {w | k * p₁ w.1 * u₂ w.2 < q₁ w.1 * v₂ w.2}
  have hE : MeasurableSet E := measurableSet_lt
    ((measurable_const.mul
        ((Measure.measurable_rnDeriv P₁ _).ennreal_toReal.comp measurable_fst)).mul
      ((Measure.measurable_rnDeriv U₂ _).ennreal_toReal.comp measurable_snd))
    (((Measure.measurable_rnDeriv Q₁ _).ennreal_toReal.comp measurable_fst).mul
      ((Measure.measurable_rnDeriv V₂ _).ennreal_toReal.comp measurable_snd))
  let ψ : X × Y₀ → ℝ := E.indicator 1; have hψ := isRandomizedTest_indicator_one hE
  refine ⟨ψ, hψ, ?_⟩
  obtain ⟨hiL, hL⟩ := bayesRisk_compProd_eq_integral P₁ Q₁ (Kernel.const X U₂) (Kernel.const X V₂)
    k hψ
  obtain ⟨hiR, hR⟩ := bayesRisk_compProd_eq_integral P₁ Q₁ K₁ K₂ k hφ
  rw [Measure.compProd_const, Measure.compProd_const] at hL
  rw [hL, hR]; refine integral_mono hiL hiR fun x ↦ ?_
  dsimp only [Kernel.const_apply]; have hp₁_nn : 0 ≤ p₁ x := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ q₁ x) with hq0 | hq_pos
  · have hq0' : (Q₁.rnDeriv (P₁ + Q₁) x).toReal = 0 := hq0.symm
    have hψ0 : ∀ y : Y₀, ψ (x, y) = 0 := fun y ↦ indicator_of_notMem
      (by change ¬ k * p₁ x * u₂ y < (Q₁.rnDeriv (P₁ + Q₁) x).toReal * v₂ y
          rw [hq0', zero_mul, not_lt]
          exact mul_nonneg (mul_nonneg hk hp₁_nn) ENNReal.toReal_nonneg) 1
    have hgU0 : testPower (fun z ↦ ψ (x, z)) U₂ = 0 := by simp [testPower_def, hψ0]
    rw [hq0', zero_mul, zero_mul, sub_zero, sub_zero, hgU0, mul_zero, mul_zero]
    exact mul_nonneg hk (mul_nonneg hp₁_nn ((isRandomizedTest_kernel_testPower K₁ hφ).nonneg x))
  · let r : ℝ := k * p₁ x / q₁ x; have hr : 0 ≤ r := div_nonneg (mul_nonneg hk hp₁_nn) hq_pos.le
    have hψ_eq : (fun y ↦ ψ (x, y)) = npTest U₂ V₂ r 0 := by
      ext y
      have hiff : k * p₁ x * u₂ y < q₁ x * v₂ y ↔ r * u₂ y < v₂ y := by
        dsimp only [r]; rw [div_mul_eq_mul_div, div_lt_iff₀ hq_pos, mul_comm (v₂ y) (q₁ x)]
      by_cases hlt : r * u₂ y < v₂ y
      · simp only [ψ, show (x, y) ∈ E from hiff.mpr hlt, indicator_of_mem, Pi.one_apply,
          npTest_apply]; exact (ite_eq_left hlt).symm
      · simp only [ψ, show (x, y) ∉ E from fun hm ↦ hlt (hiff.mp hm), not_false_eq_true,
          indicator_of_notMem, npTest_apply]; rw [ite_eq_right hlt, ite_self]
    have hφx : IsRandomizedTest (fun y ↦ φ (x, y)) := isRandomizedTest_iff.mpr
      ⟨hφ.measurable.comp measurable_prodMk_left, fun y ↦ hφ.mem_Icc (x, y)⟩
    have hmul := mul_le_mul_of_nonneg_left
      (npTest_bayesRisk_le_of_tradeOff_le U₂ V₂ (K₁ x) (K₂ x) (hK x) hr hφx) hq_pos.le
    have hqr : q₁ x * r = k * p₁ x := mul_div_cancel₀ _ hq_pos.ne'
    change k * (p₁ x * testPower (fun z ↦ ψ (x, z)) U₂) -
        q₁ x * testPower (fun z ↦ ψ (x, z)) V₂ ≤
      k * (p₁ x * testPower (fun z ↦ φ (x, z)) (K₁ x)) -
        q₁ x * testPower (fun z ↦ φ (x, z)) (K₂ x)
    rw [hψ_eq]
    linear_combination hmul - (testPower (npTest U₂ V₂ r 0) U₂ -
      testPower (fun y ↦ φ (x, y)) (K₁ x)) * hqr
/-- **Product Monotonicity of Trade-Off Functions** on arbitrary measurable spaces. -/
theorem tradeOff_prod_mono {X₁ X₂ Y₁ Y₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (U₁ V₁ : Measure X₁) [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V₁] (U₂ V₂ : Measure X₂) [IsProbabilityMeasure U₂]
    [IsProbabilityMeasure V₂] (P₁ Q₁ : Measure Y₁) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] (P₂ Q₂ : Measure Y₂) [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] (h₁ : tradeOff U₁ V₁ ≤ tradeOff P₁ Q₁)
    (h₂ : tradeOff U₂ V₂ ≤ tradeOff P₂ Q₂) :
    tradeOff (U₁.prod U₂) (V₁.prod V₂) ≤ tradeOff (P₁.prod P₂) (Q₁.prod Q₂) := by
  have h1 : tradeOff (U₁.prod U₂) (V₁.prod V₂) ≤ tradeOff (U₁.prod P₂) (V₁.prod Q₂) := by
    simpa only [Measure.compProd_const] using
      tradeOff_prod_le_compProd U₁ V₁ U₂ V₂ (Kernel.const X₁ P₂) (Kernel.const X₁ Q₂) (fun _ ↦ h₂)
  have h2 : tradeOff (P₂.prod U₁) (Q₂.prod V₁) ≤ tradeOff (P₂.prod P₁) (Q₂.prod Q₁) := by
    simpa only [Measure.compProd_const] using
      tradeOff_prod_le_compProd P₂ Q₂ U₁ V₁ (Kernel.const Y₂ P₁) (Kernel.const Y₂ Q₁) (fun _ ↦ h₁)
  exact h1.trans ((tradeOff_prod_swap U₁ V₁ P₂ Q₂).trans_le
    (h2.trans_eq (tradeOff_prod_swap P₂ Q₂ P₁ Q₁)))
/-- **Representation-Independence of Product Trade-Off Functions** on arbitrary measurable spaces.
-/
theorem tradeOff_prod_congr {X₁ X₂ Y₁ Y₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (U₁ V₁ : Measure X₁) [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V₁] (U₂ V₂ : Measure X₂) [IsProbabilityMeasure U₂]
    [IsProbabilityMeasure V₂] (P₁ Q₁ : Measure Y₁) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₁] (P₂ Q₂ : Measure Y₂) [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₂] (h₁ : tradeOff U₁ V₁ = tradeOff P₁ Q₁)
    (h₂ : tradeOff U₂ V₂ = tradeOff P₂ Q₂) :
    tradeOff (U₁.prod U₂) (V₁.prod V₂) = tradeOff (P₁.prod P₂) (Q₁.prod Q₂) :=
  le_antisymm (tradeOff_prod_mono U₁ V₁ U₂ V₂ P₁ Q₁ P₂ Q₂ h₁.le h₂.le)
    (tradeOff_prod_mono P₁ Q₁ P₂ Q₂ U₁ V₁ U₂ V₂ h₁.ge h₂.ge)
private noncomputable def clampedAltMeasure (f : ℝ → ℝ) : Measure ℝ :=
  @dite (Measure ℝ) (IsTradeOffFun f) (Classical.dec _)
    (fun hf ↦ canonicalAltMeasure f hf) (fun _ ↦ unitUniform)
private instance (f : ℝ → ℝ) : IsProbabilityMeasure (clampedAltMeasure f) := by
  dsimp only [clampedAltMeasure]; split_ifs with hf <;> infer_instance
private lemma tradeOff_unitUniform_clampedAltMeasure {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tradeOff unitUniform (clampedAltMeasure f) = f := by
  dsimp only [clampedAltMeasure]; rw [dite_eq_left hf]
  exact tradeOff_unitUniform_canonicalAltMeasure hf
/-- **Tensor Product of Trade-Off Functions ($f \otimes g$)** via canonical Stieltjes products. -/
noncomputable def tradeOffTensor (f g : ℝ → ℝ) : ℝ → ℝ :=
  tradeOff (unitUniform.prod unitUniform)
    ((@dite _ (IsTradeOffFun f) (Classical.dec _)
        (fun hf ↦ canonicalAltMeasure f hf) (fun _ ↦ unitUniform)).prod
      (@dite _ (IsTradeOffFun g) (Classical.dec _)
        (fun hg ↦ canonicalAltMeasure g hg) (fun _ ↦ unitUniform)))
/-- Definitional unfolding of `tradeOffTensor`. -/
lemma tradeOffTensor_def (f g : ℝ → ℝ) : tradeOffTensor f g =
    tradeOff (unitUniform.prod unitUniform)
      ((@dite _ (IsTradeOffFun f) (Classical.dec _)
          (fun hf ↦ canonicalAltMeasure f hf) (fun _ ↦ unitUniform)).prod
        (@dite _ (IsTradeOffFun g) (Classical.dec _)
          (fun hg ↦ canonicalAltMeasure g hg) (fun _ ↦ unitUniform))) := by rfl
private lemma tradeOffTensor_eq_clamped (f g : ℝ → ℝ) : tradeOffTensor f g =
    tradeOff (unitUniform.prod unitUniform) ((clampedAltMeasure f).prod (clampedAltMeasure g)) :=
  by rfl
/-- `tradeOffTensor f g` always satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_tradeOffTensor (f g : ℝ → ℝ) : IsTradeOffFun (tradeOffTensor f g) := by
  rw [tradeOffTensor_eq_clamped]; exact isTradeOffFun_tradeOff _ _
/-- **Universal Product Realization**: $T(P \times P', Q \times Q') = T(P, Q) \otimes T(P', Q')$. -/
@[simp, grind =] theorem tradeOff_prod_eq_tradeOffTensor {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (P' Q' : Measure Y) [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    tradeOff (P.prod P') (Q.prod Q') = tradeOffTensor (tradeOff P Q) (tradeOff P' Q') := by
  rw [tradeOffTensor_eq_clamped]
  exact tradeOff_prod_congr P Q P' Q' unitUniform (clampedAltMeasure (tradeOff P Q))
    unitUniform (clampedAltMeasure (tradeOff P' Q'))
    (tradeOff_unitUniform_clampedAltMeasure (isTradeOffFun_tradeOff P Q)).symm
    (tradeOff_unitUniform_clampedAltMeasure (isTradeOffFun_tradeOff P' Q')).symm
/-- Commutativity of `tradeOffTensor`: $f \otimes g = g \otimes f$. -/
theorem tradeOffTensor_comm (f g : ℝ → ℝ) : tradeOffTensor f g = tradeOffTensor g f := by
  rw [tradeOffTensor_eq_clamped, tradeOffTensor_eq_clamped]
  exact tradeOff_prod_swap unitUniform (clampedAltMeasure f) unitUniform (clampedAltMeasure g)
private lemma map_prodAssoc_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    ((μ.prod ν).prod ρ).map MeasurableEquiv.prodAssoc = μ.prod (ν.prod ρ) := by
  refine Measure.ext_prod₃ fun {s t u} hs ht hu ↦ ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hs.prod (ht.prod hu)),
    show MeasurableEquiv.prodAssoc ⁻¹' (s ×ˢ (t ×ˢ u)) = (s ×ˢ t) ×ˢ u by
      ext ⟨⟨a, b⟩, c⟩; simp [MeasurableEquiv.prodAssoc],
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]
/-- Associativity of `tradeOffTensor`: $(f \otimes g) \otimes h = f \otimes (g \otimes h)$. -/
theorem tradeOffTensor_assoc (f g h : ℝ → ℝ) :
    tradeOffTensor (tradeOffTensor f g) h = tradeOffTensor f (tradeOffTensor g h) := by
  have hlhs : tradeOffTensor (tradeOffTensor f g) h =
      tradeOff ((unitUniform.prod unitUniform).prod unitUniform)
        (((clampedAltMeasure f).prod (clampedAltMeasure g)).prod (clampedAltMeasure h)) := by
    rw [tradeOffTensor_eq_clamped (tradeOffTensor f g) h]
    exact tradeOff_prod_congr _ _ _ _ _ _ _ _
      ((tradeOff_unitUniform_clampedAltMeasure (isTradeOffFun_tradeOffTensor f g)).trans
        (tradeOffTensor_eq_clamped f g)) rfl
  have hrhs : tradeOffTensor f (tradeOffTensor g h) =
      tradeOff (unitUniform.prod (unitUniform.prod unitUniform))
        ((clampedAltMeasure f).prod ((clampedAltMeasure g).prod (clampedAltMeasure h))) := by
    rw [tradeOffTensor_eq_clamped f (tradeOffTensor g h)]
    exact tradeOff_prod_congr _ _ _ _ _ _ _ _ rfl
      ((tradeOff_unitUniform_clampedAltMeasure (isTradeOffFun_tradeOffTensor g h)).trans
        (tradeOffTensor_eq_clamped g h))
  rw [hlhs, hrhs, ← tradeOff_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc,
    map_prodAssoc_prod, map_prodAssoc_prod]
/-- Right identity law: $f \otimes \mathrm{id} = f$ for `IsTradeOffFun f`. -/
theorem tradeOffTensor_idTradeOff {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tradeOffTensor f idTradeOff = f := by
  rw [← tradeOff_unitUniform_clampedAltMeasure hf, ← tradeOff_self_eq_idTradeOff unitUniform,
    ← tradeOff_prod_eq_tradeOffTensor, tradeOff_prod_self_right,
    tradeOff_unitUniform_clampedAltMeasure hf]
/-- Left identity law: $\mathrm{id} \otimes f = f$ for `IsTradeOffFun f`. -/
theorem idTradeOff_tradeOffTensor {f : ℝ → ℝ} (hf : IsTradeOffFun f) :
    tradeOffTensor idTradeOff f = f := by rw [tradeOffTensor_comm, tradeOffTensor_idTradeOff hf]
/-- Monotonicity of `tradeOffTensor` in both arguments on trade-off functions. -/
theorem tradeOffTensor_mono {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂)
    (hg₁ : IsTradeOffFun g₁) (hg₂ : IsTradeOffFun g₂) (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    tradeOffTensor f₁ g₁ ≤ tradeOffTensor f₂ g₂ := by
  rw [tradeOffTensor_eq_clamped, tradeOffTensor_eq_clamped]
  refine tradeOff_prod_mono _ _ _ _ _ _ _ _ ?_ ?_
  · rwa [tradeOff_unitUniform_clampedAltMeasure hf₁, tradeOff_unitUniform_clampedAltMeasure hf₂]
  · rwa [tradeOff_unitUniform_clampedAltMeasure hg₁, tradeOff_unitUniform_clampedAltMeasure hg₂]
/-- Compatibility with functional inversion: $(f \otimes g)^{-1} = f^{-1} \otimes g^{-1}$. -/
theorem tradeOffInv_tradeOffTensor {f g : ℝ → ℝ} (hf : IsTradeOffFun f) (hg : IsTradeOffFun g) :
    tradeOffInv (tradeOffTensor f g) = tradeOffTensor (tradeOffInv f) (tradeOffInv g) := by
  rw [tradeOffTensor_eq_clamped, tradeOffInv_tradeOff, tradeOff_prod_eq_tradeOffTensor,
    ← tradeOffInv_tradeOff unitUniform (clampedAltMeasure f),
    ← tradeOffInv_tradeOff unitUniform (clampedAltMeasure g),
    tradeOff_unitUniform_clampedAltMeasure hf, tradeOff_unitUniform_clampedAltMeasure hg]
/-- Iterated $m$-fold tensor product $f_0 \otimes \cdots \otimes f_{m-1}$ of `fs : Fin m → ℝ → ℝ`.
-/
noncomputable def tradeOffTensorFin : ∀ {m : ℕ}, (Fin m → ℝ → ℝ) → ℝ → ℝ
  | 0, _ => idTradeOff
  | _ + 1, fs => tradeOffTensor (fs 0) (tradeOffTensorFin (fun i ↦ fs i.succ))
/-- Empty ($0$-fold) tensor product equals `idTradeOff`. -/
@[simp, grind =] lemma tradeOffTensorFin_zero (fs : Fin 0 → ℝ → ℝ) :
    tradeOffTensorFin fs = idTradeOff := by rfl
/-- Recursive unfolding of `tradeOffTensorFin` at `m + 1`. -/
@[simp, grind =] lemma tradeOffTensorFin_succ {m : ℕ} (fs : Fin (m + 1) → ℝ → ℝ) :
    tradeOffTensorFin fs = tradeOffTensor (fs 0) (tradeOffTensorFin (fun i ↦ fs i.succ)) := by rfl
/-- Every iterated tensor product `tradeOffTensorFin fs` satisfies `IsTradeOffFun`. -/
theorem isTradeOffFun_tradeOffTensorFin {m : ℕ} (fs : Fin m → ℝ → ℝ) :
    IsTradeOffFun (tradeOffTensorFin fs) := by
  induction m with | zero => exact isTradeOffFun_idTradeOff | succ _ _ =>
    exact isTradeOffFun_tradeOffTensor _ _
/-- $1$-fold `tradeOffTensorFin` evaluates to `fs 0` when `IsTradeOffFun (fs 0)`. -/
theorem tradeOffTensorFin_one {fs : Fin 1 → ℝ → ℝ} (h0 : IsTradeOffFun (fs 0)) :
    tradeOffTensorFin fs = fs 0 := by
  rw [tradeOffTensorFin_succ, tradeOffTensorFin_zero, tradeOffTensor_idTradeOff h0]
/-- $2$-fold `tradeOffTensorFin` agrees with binary `tradeOffTensor`. -/
theorem tradeOffTensorFin_two {fs : Fin 2 → ℝ → ℝ} (h1 : IsTradeOffFun (fs 1)) :
    tradeOffTensorFin fs = tradeOffTensor (fs 0) (fs 1) := by
  rw [tradeOffTensorFin_succ, tradeOffTensorFin_one h1]; rfl
/-- Coordinatewise monotonicity of `tradeOffTensorFin`. -/
theorem tradeOffTensorFin_mono {m : ℕ} {f g : Fin m → ℝ → ℝ} (hf : ∀ i, IsTradeOffFun (f i))
    (hg : ∀ i, IsTradeOffFun (g i)) (hle : ∀ i, f i ≤ g i) :
    tradeOffTensorFin f ≤ tradeOffTensorFin g := by
  induction m with
  | zero => exact le_rfl
  | succ _ ih =>
    exact tradeOffTensor_mono (hf 0) (hg 0) (isTradeOffFun_tradeOffTensorFin _)
      (isTradeOffFun_tradeOffTensorFin _) (hle 0)
      (ih (fun i ↦ hf i.succ) (fun i ↦ hg i.succ) (fun i ↦ hle i.succ))
/-- Compatibility of `tradeOffTensorFin` with `tradeOffInv`. -/
theorem tradeOffInv_tradeOffTensorFin {m : ℕ} {f : Fin m → ℝ → ℝ} (hf : ∀ i, IsTradeOffFun (f i)) :
    tradeOffInv (tradeOffTensorFin f) = tradeOffTensorFin (fun i ↦ tradeOffInv (f i)) := by
  induction m with
  | zero => exact tradeOffInv_idTradeOff
  | succ _ ih =>
    rw [tradeOffTensorFin_succ,
      tradeOffInv_tradeOffTensor (hf 0) (isTradeOffFun_tradeOffTensorFin _),
      ih (fun i ↦ hf i.succ), tradeOffTensorFin_succ]
private lemma measure_eq_of_subsingleton {Ω : Type*} [MeasurableSpace Ω] [Subsingleton Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : P = Q := by
  ext s _; rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩; · simp
  have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
  rw [hs, measure_univ, measure_univ]
/-- **Finite Product Trade-Off Identity**: $T(\prod_i P_i, \prod_i Q_i) = \bigotimes_i T(P_i, Q_i)$.
-/
theorem tradeOff_pi_eq_tradeOffTensorFin {m : ℕ} {Ω : Fin m → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    tradeOff (Measure.pi P) (Measure.pi Q) = tradeOffTensorFin (fun i ↦ tradeOff (P i) (Q i)) := by
  induction m with
  | zero => rw [measure_eq_of_subsingleton (Measure.pi P) (Measure.pi Q),
      tradeOff_self_eq_idTradeOff, tradeOffTensorFin_zero]
  | succ m ih =>
    rw [← tradeOff_map_measurableEquiv (Measure.pi P) (Measure.pi Q)
        (MeasurableEquiv.piFinSuccAbove Ω 0),
      (measurePreserving_piFinSuccAbove P 0).map_eq, (measurePreserving_piFinSuccAbove Q 0).map_eq,
      tradeOff_prod_eq_tradeOffTensor,
      ih (fun i ↦ P (Fin.succAbove 0 i)) (fun i ↦ Q (Fin.succAbove 0 i)), tradeOffTensorFin_succ]
    simp only [Fin.succAbove_zero]; rfl
/-- Independent $m$-fold product composition satisfies `tradeOffTensorFin`-differential privacy. -/
theorem IsFDiffPrivate.pi {S : Type*} {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    {Adj : S → S → Prop} {M : ∀ i, S → Measure (Y i)} [∀ i s, IsProbabilityMeasure (M i s)]
    {f : Fin m → ℝ → ℝ} (hf : ∀ i, IsTradeOffFun (f i))
    (hM : ∀ i, IsFDiffPrivate Adj (M i) (f i)) :
    IsFDiffPrivate Adj (fun s ↦ Measure.pi (fun i ↦ M i s)) (tradeOffTensorFin f) := by
  rw [isFDiffPrivate_iff]; intro s s' hadj; rw [tradeOff_pi_eq_tradeOffTensorFin]
  exact tradeOffTensorFin_mono hf (fun i ↦ isTradeOffFun_tradeOff (M i s) (M i s'))
    (fun i ↦ isFDiffPrivate_iff.mp (hM i) hadj)
/-- **Two-Step Adaptive Kernel Composition Bound**: $f_1 \le T(P_1, Q_1)$ and $\forall x,\; f_2 \le
T(K_1(x), K_2(x))$ imply $f_1 \otimes f_2 \le T(P_1 \otimes_{\mathrm{m}} K_1,
Q_1 \otimes_{\mathrm{m}} K_2)$. -/
theorem tradeOff_compProd_ge {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₁ Q₁ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (K₁ K₂ : Kernel X Y) [IsMarkovKernel K₁] [IsMarkovKernel K₂] {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂) (h₁ : f₁ ≤ tradeOff P₁ Q₁)
    (h₂ : ∀ x, f₂ ≤ tradeOff (K₁ x) (K₂ x)) :
    tradeOffTensor f₁ f₂ ≤ tradeOff (P₁ ⊗ₘ K₁) (Q₁ ⊗ₘ K₂) := by
  calc tradeOffTensor f₁ f₂
    _ ≤ tradeOffTensor (tradeOff P₁ Q₁) f₂ :=
        tradeOffTensor_mono hf₁ (isTradeOffFun_tradeOff P₁ Q₁) hf₂ hf₂ h₁ le_rfl
    _ = tradeOff (P₁.prod unitUniform) (Q₁.prod (clampedAltMeasure f₂)) := by
        rw [tradeOff_prod_eq_tradeOffTensor, tradeOff_unitUniform_clampedAltMeasure hf₂]
    _ ≤ tradeOff (P₁ ⊗ₘ K₁) (Q₁ ⊗ₘ K₂) :=
        tradeOff_prod_le_compProd P₁ Q₁ unitUniform (clampedAltMeasure f₂) K₁ K₂ fun x ↦ by
          rw [tradeOff_unitUniform_clampedAltMeasure hf₂]; exact h₂ x
/-- **Two-Step Adaptive Mechanism Composition**: composing $f_1$-DP `M₁` with conditionally $f_2$-DP
Markov kernel `K` yields $(f_1 \otimes f_2)$-DP. -/
theorem IsFDiffPrivate.compProd {S X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Adj : S → S → Prop} {M₁ : S → Measure X} [∀ s, IsProbabilityMeasure (M₁ s)]
    {K : S → Kernel X Y} [∀ s, IsMarkovKernel (K s)] {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsTradeOffFun f₁) (hf₂ : IsTradeOffFun f₂) (hM₁ : IsFDiffPrivate Adj M₁ f₁)
    (hK : ∀ x : X, IsFDiffPrivate Adj (fun s ↦ K s x) f₂) :
    IsFDiffPrivate Adj (fun s ↦ M₁ s ⊗ₘ K s) (tradeOffTensor f₁ f₂) := by
  rw [isFDiffPrivate_iff]; intro s s' hadj
  exact tradeOff_compProd_ge (M₁ s) (M₁ s') (K s) (K s') hf₁ hf₂
    (isFDiffPrivate_iff.mp hM₁ hadj) (fun x ↦ isFDiffPrivate_iff.mp (hK x) hadj)
/-- Sequential transcript type `History Y t` recording the first $t$ adaptive mechanism outputs. -/
@[expose] def History.{u} (Y : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | t + 1 => History Y t × Y t
/-- Induced product measurable space on `History Y t`. -/
instance instMeasurableSpaceHistory.{u} {Y : ℕ → Type u} [∀ t, MeasurableSpace (Y t)] :
    ∀ t : ℕ, MeasurableSpace (History Y t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u + 1})
  | t + 1 => @Prod.instMeasurableSpace (History Y t) (Y t) (instMeasurableSpaceHistory t) _
/-- Joint $m$-step transcript distribution produced by adaptive Markov kernels `step`. -/
noncomputable def adaptiveTranscript.{v, u} {S : Type v} {Y : ℕ → Type u}
    [∀ t, MeasurableSpace (Y t)] (step : ∀ t : ℕ, S → Kernel (History Y t) (Y t)) :
    ∀ m : ℕ, S → Measure (History Y m)
  | 0, _ => Measure.dirac (PUnit.unit : History Y 0)
  | t + 1, s => adaptiveTranscript step t s ⊗ₘ step t s
/-- Unfolding of `adaptiveTranscript` at $m = 0$. -/
@[simp, grind =] lemma adaptiveTranscript_zero.{v, u} {S : Type v} {Y : ℕ → Type u}
    [∀ t, MeasurableSpace (Y t)] (step : ∀ t : ℕ, S → Kernel (History Y t) (Y t)) (s : S) :
    adaptiveTranscript step 0 s = Measure.dirac (PUnit.unit : History Y 0) := by rfl
/-- Recursive unfolding of `adaptiveTranscript` at $t + 1$. -/
@[simp, grind =] lemma adaptiveTranscript_succ.{v, u} {S : Type v} {Y : ℕ → Type u}
    [∀ t, MeasurableSpace (Y t)] (step : ∀ t : ℕ, S → Kernel (History Y t) (Y t)) (t : ℕ) (s : S) :
    adaptiveTranscript step (t + 1) s = adaptiveTranscript step t s ⊗ₘ step t s := by rfl
/-- Every transcript measure `adaptiveTranscript step m s` of Markov kernels is a probability
measure. -/
instance isProbabilityMeasure_adaptiveTranscript.{v, u} {S : Type v} {Y : ℕ → Type u}
    [∀ t, MeasurableSpace (Y t)] (step : ∀ t : ℕ, S → Kernel (History Y t) (Y t))
    [∀ t s, IsMarkovKernel (step t s)] :
    ∀ (m : ℕ) (s : S), IsProbabilityMeasure (adaptiveTranscript step m s)
  | 0, s => by rw [adaptiveTranscript_zero]; exact Measure.dirac.isProbabilityMeasure
  | t + 1, s => by
    have _ : IsProbabilityMeasure (adaptiveTranscript step t s) :=
      isProbabilityMeasure_adaptiveTranscript step t s
    have h : IsProbabilityMeasure (adaptiveTranscript step t s ⊗ₘ step t s) :=
      ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
    exact h
private lemma tradeOffTensor_tradeOffTensorFin_castSucc {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ)
    (hf : ∀ i, IsTradeOffFun (f i)) :
    tradeOffTensor (tradeOffTensorFin (fun i : Fin m ↦ f i.castSucc)) (f (Fin.last m)) =
      tradeOffTensorFin f := by
  induction m with
  | zero => rw [tradeOffTensorFin_zero, show Fin.last 0 = (0 : Fin 1) from rfl,
      idTradeOff_tradeOffTensor (hf 0), tradeOffTensorFin_one (hf 0)]
  | succ m ih =>
    rw [tradeOffTensorFin_succ (fun i : Fin (m + 1) ↦ f i.castSucc), tradeOffTensor_assoc,
      tradeOffTensorFin_succ f]
    have hsub := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    simp only [Fin.succ_castSucc, Fin.succ_last] at hsub; rw [hsub]; rfl
/-- **$m$-Fold Adaptive Sequential Composition Theorem**: conditionally $f_i$-DP Markov steps yield
$(f_0 \otimes \cdots \otimes f_{m-1})$-DP on `adaptiveTranscript step m`. -/
theorem isFDiffPrivate_adaptiveTranscript.{v, u} {S : Type v} {Y : ℕ → Type u}
    [∀ t, MeasurableSpace (Y t)] {Adj : S → S → Prop}
    (step : ∀ t : ℕ, S → Kernel (History Y t) (Y t)) [∀ t s, IsMarkovKernel (step t s)]
    {m : ℕ} {f : Fin m → ℝ → ℝ} (hf : ∀ i, IsTradeOffFun (f i))
    (hstep : ∀ (i : Fin m) (h : History Y i.val),
      IsFDiffPrivate Adj (fun s ↦ step i.val s h) (f i)) :
    IsFDiffPrivate Adj (adaptiveTranscript step m) (tradeOffTensorFin f) := by
  induction m with
  | zero =>
    have h0 : adaptiveTranscript step 0 = fun _ ↦ Measure.dirac (PUnit.unit : History Y 0) :=
      funext (adaptiveTranscript_zero step)
    have _ : IsProbabilityMeasure (Measure.dirac (PUnit.unit : History Y 0)) :=
      Measure.dirac.isProbabilityMeasure
    rw [tradeOffTensorFin_zero, h0]
    exact isFDiffPrivate_const Adj (Measure.dirac (PUnit.unit : History Y 0))
  | succ m ih =>
    have hcomp := (ih (fun i ↦ hf i.castSucc) (fun i h ↦ hstep i.castSucc h)).compProd
      (isTradeOffFun_tradeOffTensorFin _) (hf (Fin.last m)) (hstep (Fin.last m))
    rw [tradeOffTensor_tradeOffTensorFin_castSucc f hf] at hcomp
    rwa [show adaptiveTranscript step (m + 1) = fun s ↦ adaptiveTranscript step m s ⊗ₘ step m s
      from funext (adaptiveTranscript_succ step m)]
/-- **$m$-Fold Gaussian Composition**: $\bigotimes_i G_{\mu_i} = G_{\sqrt{\sum_i \mu_i^2}}$. -/
theorem tradeOffTensorFin_gaussianTradeOff {m : ℕ} (μ : Fin m → ℝ) :
    tradeOffTensorFin (fun i ↦ gaussianTradeOff (μ i)) =
      gaussianTradeOff √(∑ i : Fin m, (μ i) ^ 2) := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 μ
  let e : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.toMeasurableEquiv
  have h0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1 =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map e := multivariateGaussian_one_eq_map_pi 0
  have hv : multivariateGaussian v 1 = (Measure.pi fun i : Fin m ↦ gaussianReal (μ i) 1).map e :=
    multivariateGaussian_one_eq_map_pi v
  simp_rw [gaussianTradeOff_def (μ _)]
  rw [← tradeOff_pi_eq_tradeOffTensorFin,
    ← tradeOff_map_measurableEquiv (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (Measure.pi fun i : Fin m ↦ gaussianReal (μ i) 1) e,
    ← h0, ← hv, tradeOff_multivariateGaussian_zero_one, EuclideanSpace.norm_eq]
  simp [v]
/-- **Binary Gaussian Composition**: $G_{\mu_1} \otimes G_{\mu_2} = G_{\sqrt{\mu_1^2 + \mu_2^2}}$.
-/
@[simp, grind =] theorem tradeOffTensor_gaussianTradeOff (μ₁ μ₂ : ℝ) :
    tradeOffTensor (gaussianTradeOff μ₁) (gaussianTradeOff μ₂) =
      gaussianTradeOff √(μ₁ ^ 2 + μ₂ ^ 2) := by
  have h2 := tradeOffTensorFin_gaussianTradeOff ![μ₁, μ₂]
  rwa [tradeOffTensorFin_two (isTradeOffFun_gaussianTradeOff μ₂), Fin.sum_univ_two] at h2
end Composition

/-! ### Section 4: Privacy-CLT moment functionals and privacy-loss CDF duality -/
section CLTMoments
/-- Kullback–Leibler functional $\mathrm{kl}(f) = -\int_{(0, 1)} \log(-f'(x))\,dx$ of $f$. -/
noncomputable def klTradeOff (f : ℝ → ℝ) : ℝ := -∫ x in Set.Ioo 0 1, Real.log (-deriv f x)
/-- Definitional unfolding of `klTradeOff`. -/
lemma klTradeOff_def (f : ℝ → ℝ) :
    klTradeOff f = -∫ x in Set.Ioo 0 1, Real.log (-deriv f x) := by rfl
/-- Second-moment log-derivative functional $\kappa_2(f) = \int_{(0, 1)} (\log(-f'(x)))^2\,dx$. -/
noncomputable def kappa2TradeOff (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ioo 0 1, (Real.log (-deriv f x)) ^ 2
/-- Definitional unfolding of `kappa2TradeOff`. -/
lemma kappa2TradeOff_def (f : ℝ → ℝ) :
    kappa2TradeOff f = ∫ x in Set.Ioo 0 1, (Real.log (-deriv f x)) ^ 2 := by rfl
/-- Privacy-CLT effective Gaussian parameter $2 (\sum_i \mathrm{kl}(f_i)) / \sqrt{\sum_i
\kappa_2(f_i)}$. -/
noncomputable def cltGaussianParam {m : ℕ} (f : Fin m → ℝ → ℝ) : ℝ :=
  2 * (∑ i, klTradeOff (f i)) / √(∑ i, kappa2TradeOff (f i))
/-- Definitional unfolding of `cltGaussianParam`. -/
lemma cltGaussianParam_def {m : ℕ} (f : Fin m → ℝ → ℝ) :
    cltGaussianParam f = 2 * (∑ i, klTradeOff (f i)) / √(∑ i, kappa2TradeOff (f i)) := by rfl
private lemma deriv_idTradeOff_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv idTradeOff x = -1 := by
  have heq : idTradeOff =ᶠ[𝓝 x] fun y ↦ 1 - y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact idTradeOff_of_mem_Icc ⟨hy.1.le, hy.2.le⟩
  rw [heq.deriv_eq]
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  exact hd.deriv
/-- `klTradeOff` vanishes on `idTradeOff`. -/
@[simp, grind =] theorem klTradeOff_idTradeOff : klTradeOff idTradeOff = 0 := by
  rw [klTradeOff_def, setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0) fun x hx ↦ by
    dsimp only; rw [deriv_idTradeOff_of_mem_Ioo hx, neg_neg, Real.log_one]]; simp
/-- `kappa2TradeOff` vanishes on `idTradeOff`. -/
@[simp, grind =] theorem kappa2TradeOff_idTradeOff : kappa2TradeOff idTradeOff = 0 := by
  rw [kappa2TradeOff_def, setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0) fun x hx ↦ by
    dsimp only; rw [deriv_idTradeOff_of_mem_Ioo hx, neg_neg, Real.log_one, zero_pow two_ne_zero]]
  simp
/-- `kappa2TradeOff f` is nonnegative for every $f : \mathbb{R} \to \mathbb{R}$. -/
theorem kappa2TradeOff_nonneg (f : ℝ → ℝ) : 0 ≤ kappa2TradeOff f :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
/-- Exact interior derivative $G_\mu'(x) = -\exp(\mu \Phi^{-1}(1 - x) - \mu^2 / 2)$ on $(0, 1)$. -/
theorem deriv_gaussianTradeOff_of_mem_Ioo {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv (gaussianTradeOff μ) x =
      -Real.exp (μ * (gaussianReal 0 1).quantile (1 - x) - μ ^ 2 / 2) := by
  have heq : gaussianTradeOff μ =ᶠ[𝓝 x]
      fun z ↦ cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * z) - μ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    rw [gaussianTradeOff_apply_of_mem_Ioo hμ hz,
      quantile_gaussianReal_zero_one ⟨sub_pos.mpr hz.2, sub_lt_self 1 hz.1⟩,
      show 2 * (1 - z) - 1 = 1 - 2 * z by ring]
  have hy_mem : 1 - 2 * x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
  have hd2 := (((Real.hasDerivAt_erfInv hy_mem).comp x hd1).const_mul √2).sub_const μ
  have hd3 : HasDerivAt (fun z ↦ cdf (gaussianReal 0 1) (√2 * Real.erfInv (1 - 2 * z) - μ))
      _ x := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (√2 * Real.erfInv (1 - 2 * x) - μ)).comp
        x hd2
  rw [heq.deriv_eq, hd3.deriv]; let q := (gaussianReal 0 1).quantile (1 - x)
  have hq : √2 * Real.erfInv (1 - 2 * x) = q := by
    dsimp only [q]; rw [quantile_gaussianReal_zero_one ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩,
      show 2 * (1 - x) - 1 = 1 - 2 * x by ring]
  have hq_sq : Real.erfInv (1 - 2 * x) ^ 2 = q ^ 2 / 2 := by
    rw [← hq, mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hq, hq_sq, gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two π]
  have hne : (√2 : ℝ) * √π ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc (√2 * √π)⁻¹ * Real.exp (-((q - μ) ^ 2 / 2)) * (√2 * (√π / 2 * Real.exp (q ^ 2 / 2) * -2))
    _ = -(((√2 * √π)⁻¹ * (√2 * √π)) * (Real.exp (-((q - μ) ^ 2 / 2)) * Real.exp (q ^ 2 / 2))) := by
        ring
    _ = -Real.exp (μ * q - μ ^ 2 / 2) := by
        rw [inv_mul_cancel₀ hne, one_mul, ← Real.exp_add]; congr 2; ring
private lemma setIntegral_log_neg_deriv_gaussianTradeOff {g : ℝ → ℝ} (hg : Continuous g) (μ : ℝ) :
    ∫ x in Set.Ioo 0 1, g (Real.log (-deriv (gaussianTradeOff μ) x)) =
      ∫ z, g (-|μ| * z - μ ^ 2 / 2) ∂(gaussianReal 0 1) := by
  rw [← gaussianTradeOff_abs μ]
  have hcongr : EqOn (fun x ↦ g (Real.log (-deriv (gaussianTradeOff |μ|) x)))
      (fun x ↦ g (-|μ| * (gaussianReal 0 1).quantile x - μ ^ 2 / 2)) (Set.Ioo 0 1) := by
    intro x hx; dsimp only
    have hq1 : (gaussianReal 0 1).quantile (1 - x) = -(gaussianReal 0 1).quantile x := by
      rw [quantile_gaussianReal_zero_one ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩,
        quantile_gaussianReal_zero_one hx, show 2 * (1 - x) - 1 = -(2 * x - 1) by ring,
        Real.erfInv_neg, mul_neg]
    rw [deriv_gaussianTradeOff_of_mem_Ioo (abs_nonneg μ) hx, neg_neg, Real.log_exp, hq1, sq_abs]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  conv_rhs => rw [← Measure.map_quantile_volume_Ioo (gaussianReal 0 1)]
  exact (integral_map (Measure.measurable_quantile _).aemeasurable
    (hg.comp ((continuous_const.mul continuous_id).sub continuous_const)).aestronglyMeasurable).symm
/-- Exact evaluation $\mathrm{kl}(G_\mu) = \mu^2 / 2$ for every $\mu \in \mathbb{R}$. -/
@[simp, grind =] theorem klTradeOff_gaussianTradeOff (μ : ℝ) :
    klTradeOff (gaussianTradeOff μ) = μ ^ 2 / 2 := by
  rw [klTradeOff_def, setIntegral_log_neg_deriv_gaussianTradeOff (g := fun y ↦ y) continuous_id μ,
    integral_sub (f := fun z ↦ -|μ| * z) (g := fun _ ↦ μ ^ 2 / 2)
      (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul (-|μ|)) (integrable_const _),
    integral_const_mul, integral_id_gaussianReal, integral_const, probReal_univ]; simp
/-- Exact evaluation $\kappa_2(G_\mu) = \mu^2 + \mu^4 / 4$ for every $\mu \in \mathbb{R}$. -/
@[simp, grind =] theorem kappa2TradeOff_gaussianTradeOff (μ : ℝ) :
    kappa2TradeOff (gaussianTradeOff μ) = μ ^ 2 + μ ^ 4 / 4 := by
  rw [kappa2TradeOff_def,
    setIntegral_log_neg_deriv_gaussianTradeOff (g := fun y ↦ y ^ 2) (continuous_pow 2) μ]
  have hexp : (fun z : ℝ ↦ (-|μ| * z - μ ^ 2 / 2) ^ 2) =
      fun z ↦ (μ ^ 2 * z ^ 2 + (|μ| * μ ^ 2) * z) + μ ^ 4 / 4 := by
    ext z; calc (-|μ| * z - μ ^ 2 / 2) ^ 2
      _ = (|μ| ^ 2 * z ^ 2 + (|μ| * μ ^ 2) * z) + μ ^ 4 / 4 := by ring
      _ = (μ ^ 2 * z ^ 2 + (|μ| * μ ^ 2) * z) + μ ^ 4 / 4 := by rw [sq_abs]
  have hi_sq := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hi_id := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [hexp, integral_add (f := fun z ↦ μ ^ 2 * z ^ 2 + (|μ| * μ ^ 2) * z) (g := fun _ ↦ μ ^ 4 / 4)
      ((hi_sq.const_mul (μ ^ 2)).add (hi_id.const_mul (|μ| * μ ^ 2))) (integrable_const _),
    integral_add (f := fun z ↦ μ ^ 2 * z ^ 2) (g := fun z ↦ (|μ| * μ ^ 2) * z)
      (hi_sq.const_mul (μ ^ 2)) (hi_id.const_mul (|μ| * μ ^ 2)),
    integral_const_mul, integral_const_mul, integral_sq_gaussianReal, integral_id_gaussianReal,
    integral_const, probReal_univ]; simp
/-- **Privacy-CLT Triangular-Array Asymptotics**: for $f_{m, i} = G_{\mu_0 / \sqrt{m}}$,
$\mu_{\mathrm{CLT}}(f_{m, 0}, \dots, f_{m, m-1}) \to |\mu_0|$ as $m \to \infty$. -/
theorem tendsto_cltGaussianParam_gaussianTradeOff (μ₀ : ℝ) :
    Tendsto (fun m : ℕ ↦ cltGaussianParam (fun _ : Fin m ↦ gaussianTradeOff (μ₀ / √(m : ℝ))))
      atTop (𝓝 |μ₀|) := by
  rcases eq_or_ne μ₀ 0 with rfl | hμ₀
  · simp only [zero_div, abs_zero, cltGaussianParam_def, gaussianTradeOff_zero,
      klTradeOff_idTradeOff, Finset.sum_const_zero, mul_zero, zero_div]; exact tendsto_const_nhds
  · have hform : ∀ᶠ m : ℕ in atTop,
        cltGaussianParam (fun _ : Fin m ↦ gaussianTradeOff (μ₀ / √(m : ℝ))) =
          μ₀ ^ 2 / √(μ₀ ^ 2 + μ₀ ^ 4 / 4 * ((m : ℝ)⁻¹)) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; rw [cltGaussianParam_def]
      simp only [klTradeOff_gaussianTradeOff, kappa2TradeOff_gaussianTradeOff, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hm_pos.le]
      rw [show (√(m : ℝ)) ^ 4 = (m : ℝ) ^ 2 by
        rw [show (√(m : ℝ)) ^ 4 = ((√(m : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hm_pos.le]]
      congr 1; · field_simp [hm_pos.ne']
      · congr 1; field_simp [hm_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hform) ?_
    have hinner : Tendsto (fun m : ℕ ↦ μ₀ ^ 2 + μ₀ ^ 4 / 4 * ((m : ℝ)⁻¹)) atTop (𝓝 (μ₀ ^ 2)) := by
      simpa using (tendsto_const_nhds (x := μ₀ ^ 2)).add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (μ₀ ^ 4 / 4))
    have hrad : Tendsto (fun m : ℕ ↦ √(μ₀ ^ 2 + μ₀ ^ 4 / 4 * ((m : ℝ)⁻¹))) atTop (𝓝 |μ₀|) := by
      rw [← Real.sqrt_sq_eq_abs μ₀]; exact (Continuous.tendsto Real.continuous_sqrt _).comp hinner
    have hlim := (tendsto_const_nhds (x := μ₀ ^ 2)).div hrad (abs_ne_zero.mpr hμ₀)
    rwa [show μ₀ ^ 2 / |μ₀| = |μ₀| by
      rw [← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hμ₀)]] at hlim
end CLTMoments

section EdgeworthDuality
variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, MeasurableSpace (Ω i)]
/-- Cumulative distribution function $F_{X, m}$ of the null privacy-loss sum under $\prod_i P_i$. -/
noncomputable def privacyLossNullCDF (P Q : ∀ i, Measure (Ω i)) : ℝ → ℝ :=
  cdf ((Measure.pi P).map (fun ω ↦ ∑ i : Fin m, MeasureTheory.llr (Q i) (P i) (ω i)))
/-- Definitional unfolding of `privacyLossNullCDF`. -/
lemma privacyLossNullCDF_def (P Q : ∀ i, Measure (Ω i)) : privacyLossNullCDF P Q =
    cdf ((Measure.pi P).map (fun ω ↦ ∑ i : Fin m, MeasureTheory.llr (Q i) (P i) (ω i))) := by rfl
/-- Cumulative distribution function $F_{Y, m}$ of the alternative privacy-loss sum under
$\prod_i Q_i$. -/
noncomputable def privacyLossAltCDF (P Q : ∀ i, Measure (Ω i)) : ℝ → ℝ :=
  cdf ((Measure.pi Q).map (fun ω ↦ ∑ i : Fin m, MeasureTheory.llr (Q i) (P i) (ω i)))
/-- Definitional unfolding of `privacyLossAltCDF`. -/
lemma privacyLossAltCDF_def (P Q : ∀ i, Measure (Ω i)) : privacyLossAltCDF P Q =
    cdf ((Measure.pi Q).map (fun ω ↦ ∑ i : Fin m, MeasureTheory.llr (Q i) (P i) (ω i))) := by rfl
/-- Under `Measure.pi P`, coordinate privacy-loss log-likelihood ratios are mutually independent. -/
theorem iIndepFun_llr_pi_left (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i (ω : ∀ j, Ω j) ↦ MeasureTheory.llr (Q i) (P i) (ω i)) (Measure.pi P) :=
  iIndepFun_pi fun i ↦ (measurable_llr (Q i) (P i)).aemeasurable
/-- Under `Measure.pi Q`, coordinate privacy-loss log-likelihood ratios are mutually independent. -/
theorem iIndepFun_llr_pi_right (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (Q i)] :
    iIndepFun (fun i (ω : ∀ j, Ω j) ↦ MeasureTheory.llr (Q i) (P i) (ω i)) (Measure.pi Q) :=
  iIndepFun_pi fun i ↦ (measurable_llr (Q i) (P i)).aemeasurable
private lemma pi_eq_withDensity_prod_rnDeriv (P Q : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] (hQP : ∀ i, Q i ≪ P i) :
    Measure.pi Q =
      (Measure.pi P).withDensity (fun ω ↦ ∏ i : Fin m, (Q i).rnDeriv (P i) (ω i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hind : ∀ ω : ∀ i, Ω i, (univ.pi s).indicator (fun ω ↦ ∏ i, (Q i).rnDeriv (P i) (ω i)) ω =
      ∏ i, (s i).indicator ((Q i).rnDeriv (P i)) (ω i) := fun ω ↦ by
    by_cases hω : ω ∈ univ.pi s
    · simp only [hω, indicator_of_mem]; exact Finset.prod_congr rfl fun i _ ↦
        (indicator_of_mem (hω i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hω]; simp only [mem_univ_pi, not_forall] at hω; obtain ⟨i, hi⟩ := hω
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [hind]; rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (iIndepFun_pi fun i ↦ ((Measure.measurable_rnDeriv _ _).indicator (hs i)).aemeasurable)
    (fun i ↦ ((Measure.measurable_rnDeriv _ _).indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← lintegral_map ((Measure.measurable_rnDeriv _ _).indicator (hs i)) (measurable_pi_apply i),
    (measurePreserving_eval P i).map_eq, lintegral_indicator (hs i),
    Measure.setLIntegral_rnDeriv (hQP i)]
private lemma testPower_sub_exp_mul_le_privacyLoss (P Q : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hPQ : ∀ i, P i ≪ Q i) (hQP : ∀ i, Q i ≪ P i) (ε : ℝ) {ψ : (∀ i, Ω i) → ℝ}
    (hψ : IsRandomizedTest ψ) : testPower ψ (Measure.pi Q) - Real.exp ε * testPower ψ (Measure.pi P)
      ≤ 1 - privacyLossAltCDF P Q ε - Real.exp ε * (1 - privacyLossNullCDF P Q ε) := by
  let S : (∀ i, Ω i) → ℝ := fun ω ↦ ∑ i : Fin m, MeasureTheory.llr (Q i) (P i) (ω i)
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_llr (Q i) (P i)).comp (measurable_pi_apply i)
  let E : Set (∀ i, Ω i) := {ω | ε < S ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hS_meas
  let φStar : (∀ i, Ω i) → ℝ := E.indicator 1; have hφStar := isRandomizedTest_indicator_one hE_meas
  have htail : ∀ (R : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (R i)],
      testPower φStar (Measure.pi R) = 1 - cdf ((Measure.pi R).map S) ε := fun R _ ↦ by
    have _ : IsProbabilityMeasure ((Measure.pi R).map S) :=
      (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
    rw [testPower_indicator_one hE_meas, cdf_eq_real,
      ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
      map_measureReal_apply hS_meas measurableSet_Ioi]; rfl
  have hwd := pi_eq_withDensity_prod_rnDeriv P Q hQP
  have hacQP : Measure.pi Q ≪ Measure.pi P := hwd ▸ withDensity_absolutelyContinuous _ _
  have hrn : (Measure.pi Q).rnDeriv (Measure.pi P) =ᵐ[Measure.pi P]
      fun ω ↦ ∏ i : Fin m, (Q i).rnDeriv (P i) (ω i) := hwd ▸ Measure.rnDeriv_withDensity _
    (Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i))
  have hae_coord : ∀ i : Fin m, ∀ᵐ ω ∂(Measure.pi P),
      ((Q i).rnDeriv (P i) (ω i)).toReal = Real.exp (MeasureTheory.llr (Q i) (P i) (ω i)) :=
    fun i ↦ (Measure.quasiMeasurePreserving_eval P i).ae (exp_llr_of_ac' (Q i) (P i) (hPQ i)).symm
  have hae_exp : (fun ω ↦ ((Measure.pi Q).rnDeriv (Measure.pi P) ω).toReal) =ᵐ[Measure.pi P]
      fun ω ↦ Real.exp (S ω) := by
    rw [← eventually_all] at hae_coord; filter_upwards [hrn, hae_coord] with ω hω hc
    rw [hω, ENNReal.toReal_prod]; simp_rw [hc, ← Real.exp_sum]; rfl
  have hexp_int := (integrable_congr hae_exp).mp
    (by simpa using (integrable_toReal_rnDeriv_mul_iff hacQP).mpr (integrable_const (1 : ℝ)))
  have hint_exp_mul : ∀ {g : (∀ i, Ω i) → ℝ}, IsRandomizedTest g →
      Integrable (fun ω ↦ Real.exp (S ω) * g ω) (Measure.pi P) ∧
        testPower g (Measure.pi Q) = ∫ ω, Real.exp (S ω) * g ω ∂(Measure.pi P) := fun hg ↦
    ⟨hexp_int.mono' (hS_meas.exp.mul hg.measurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hg.nonneg ω)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hg.le_one ω)),
      by rw [testPower_def, ← integral_toReal_rnDeriv_mul hacQP]
         exact integral_congr_ae (hae_exp.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])⟩
  obtain ⟨hi_φStar, hQ_φStar⟩ := hint_exp_mul hφStar; obtain ⟨hi_ψ, hQ_ψ⟩ := hint_exp_mul hψ
  have hgap_nonneg : 0 ≤ ∫ ω, (φStar ω - ψ ω) * (Real.exp (S ω) - Real.exp ε) ∂(Measure.pi P) := by
    refine integral_nonneg fun ω ↦ ?_; by_cases hω : ω ∈ E
    · simp only [φStar, hω, indicator_of_mem, Pi.one_apply]
      exact mul_nonneg (sub_nonneg.mpr (hψ.le_one ω))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_of_lt hω)))
    · rw [show φStar ω = 0 from indicator_of_notMem hω 1, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hψ.nonneg ω))
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (not_lt.mp hω)))
  have hgap_eq : ∫ ω, (φStar ω - ψ ω) * (Real.exp (S ω) - Real.exp ε) ∂(Measure.pi P) =
      (testPower φStar (Measure.pi Q) - testPower ψ (Measure.pi Q)) -
        Real.exp ε * (testPower φStar (Measure.pi P) - testPower ψ (Measure.pi P)) := by
    calc ∫ ω, (φStar ω - ψ ω) * (Real.exp (S ω) - Real.exp ε) ∂(Measure.pi P)
      _ = ∫ ω, ((Real.exp (S ω) * φStar ω - Real.exp (S ω) * ψ ω) -
            Real.exp ε * (φStar ω - ψ ω)) ∂(Measure.pi P) := by congr 1 with ω; ring
      _ = (∫ ω, (Real.exp (S ω) * φStar ω - Real.exp (S ω) * ψ ω) ∂(Measure.pi P)) -
            ∫ ω, Real.exp ε * (φStar ω - ψ ω) ∂(Measure.pi P) :=
          integral_sub (hi_φStar.sub hi_ψ) <|
            ((hφStar.integrable _).sub (hψ.integrable _)).const_mul _
      _ = (testPower φStar (Measure.pi Q) - testPower ψ (Measure.pi Q)) -
            Real.exp ε * (testPower φStar (Measure.pi P) - testPower ψ (Measure.pi P)) := by
          rw [integral_sub hi_φStar hi_ψ, integral_const_mul,
            integral_sub (hφStar.integrable _) (hψ.integrable _),
            ← hQ_φStar, ← hQ_ψ, ← testPower_def, ← testPower_def]
  rw [hgap_eq, htail Q, htail P, ← privacyLossAltCDF_def, ← privacyLossNullCDF_def] at hgap_nonneg
  linarith
/-- Nonnegativity of $\delta(\varepsilon) = 1 - F_{Y, m}(\varepsilon) -
e^\varepsilon(1 - F_{X, m}(\varepsilon))$ for mutually absolutely continuous $(P_i, Q_i)$. -/
theorem privacyLossDelta_nonneg (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (hPQ : ∀ i, P i ≪ Q i) (hQP : ∀ i, Q i ≪ P i) (ε : ℝ) :
    0 ≤ 1 - privacyLossAltCDF P Q ε - Real.exp ε * (1 - privacyLossNullCDF P Q ε) := by
  have h := testPower_sub_exp_mul_le_privacyLoss P Q hPQ hQP ε
    (isRandomizedTest_const (X := ∀ i, Ω i) ⟨le_rfl, zero_le_one⟩)
  have h0Q : testPower (fun _ : ∀ i, Ω i ↦ (0 : ℝ)) (Measure.pi Q) = 0 := by simp [testPower_def]
  have h0P : testPower (fun _ : ∀ i, Ω i ↦ (0 : ℝ)) (Measure.pi P) = 0 := by simp [testPower_def]
  rw [h0Q, h0P] at h; linarith
/-- **Exact Privacy-Loss CDF Conversion to $(\varepsilon, \delta)$-Differential Privacy**
(Wang–Ye–Su): $(f_0 \otimes \cdots \otimes f_{m-1})$-DP with $f_i = T(P_i, Q_i)$ implies
$(\varepsilon, \delta)$-indistinguishability with
$\delta = 1 - F_{Y, m}(\varepsilon) - e^\varepsilon (1 - F_{X, m}(\varepsilon))$. -/
theorem isApproxIndistinguishable_of_isFDiffPrivate_tradeOffTensorFin {S Y : Type*}
    [MeasurableSpace Y] {Adj : S → S → Prop} [Std.Symm Adj] (P Q : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] (hPQ : ∀ i, P i ≪ Q i)
    (hQP : ∀ i, Q i ≪ P i) {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    (hM : IsFDiffPrivate Adj M (tradeOffTensorFin (fun i ↦ tradeOff (P i) (Q i))))
    (ε : ℝ) {s s' : S} (hadj : Adj s s') :
    InformationTheory.IsApproxIndistinguishable ε
      (1 - privacyLossAltCDF P Q ε - Real.exp ε * (1 - privacyLossNullCDF P Q ε)) (M s) (M s') := by
  have hone_side : ∀ {u v : S}, Adj u v → ∀ A : Set Y, MeasurableSet A →
      (M v).real A ≤ Real.exp ε * (M u).real A +
        (1 - privacyLossAltCDF P Q ε - Real.exp ε * (1 - privacyLossNullCDF P Q ε)) := by
    intro u v huv A hA
    have hα : (M u).real A ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩
    have hdom : tradeOff (Measure.pi P) (Measure.pi Q) ((M u).real A) ≤
        tradeOff (M u) (M v) ((M u).real A) := by
      rw [tradeOff_pi_eq_tradeOffTensorFin]; exact isFDiffPrivate_iff.mp hM huv ((M u).real A)
    have hMv : tradeOff (M u) (M v) ((M u).real A) ≤ 1 - (M v).real A := by
      simpa [testPower_indicator_one hA] using tradeOff_le_one_sub_testPower (M u) (M v)
        (isRandomizedTest_indicator_one hA) (by rw [testPower_indicator_one hA])
    obtain ⟨ψ, hMP, hP_ψ, hQ_ψ⟩ :=
      exists_isMostPowerfulTest_attains_tradeOff (Measure.pi P) (Measure.pi Q) hα
    have hb := testPower_sub_exp_mul_le_privacyLoss P Q hPQ hQP ε (isMostPowerfulTest_iff.mp hMP).1
    rw [hP_ψ] at hb; linarith
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  exact fun A hA ↦ ⟨hone_side (symm_of Adj hadj) A hA, hone_side hadj A hA⟩
private lemma map_sum_eq_map_pi_sum {Ω₀ : Type*} [MeasurableSpace Ω₀] (R : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (R i)] {P₀ : Measure Ω₀}
    {Z : Fin m → Ω₀ → ℝ} {g : ∀ i, Ω i → ℝ} (hg : ∀ i, Measurable (g i)) (hInd : iIndepFun Z P₀)
    (hLaw : ∀ i, HasLaw (Z i) ((R i).map (g i)) P₀) :
    P₀.map (fun ω ↦ ∑ i, Z i ω) = (Measure.pi R).map (fun ω ↦ ∑ i, g i (ω i)) := by
  have hsum_meas : Measurable (fun v : Fin m → ℝ ↦ ∑ i : Fin m, v i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hvec_meas : Measurable (fun (ω : ∀ j, Ω j) (i : Fin m) ↦ g i (ω i)) :=
    Measurable.of_eval fun i ↦ (hg i).comp (measurable_pi_apply i)
  have hvec : P₀.map (fun ω i ↦ Z i ω) = (Measure.pi R).map (fun ω i ↦ g i (ω i)) := by
    rw [hInd.map_fun_eq_pi_map (fun i ↦ (hLaw i).aemeasurable),
      Measure.pi_map_pi (fun i ↦ (hg i).aemeasurable)]
    congr 1; funext i; exact (hLaw i).map_eq
  calc P₀.map (fun ω ↦ ∑ i, Z i ω)
    _ = (P₀.map (fun ω i ↦ Z i ω)).map (fun v : Fin m → ℝ ↦ ∑ i, v i) := by
        rw [AEMeasurable.map_map_of_aemeasurable hsum_meas.aemeasurable
          (.of_eval fun i ↦ (hLaw i).aemeasurable)]; rfl
    _ = (Measure.pi R).map (fun ω ↦ ∑ i, g i (ω i)) := by
        rw [hvec, Measure.map_map hsum_meas hvec_meas]; rfl
/-- **Privacy-Loss Duality via Independent Sum Random Variables** $X_0, \dots, X_{m-1}$ and
$Y_0, \dots, Y_{m-1}$ with privacy-loss log-likelihood ratio marginals. -/
theorem isApproxIndistinguishable_of_iIndepFun_privacyLoss {S W ΩX ΩY : Type*} [MeasurableSpace W]
    [MeasurableSpace ΩX] [MeasurableSpace ΩY] {Adj : S → S → Prop} [Std.Symm Adj]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hPQ : ∀ i, P i ≪ Q i) (hQP : ∀ i, Q i ≪ P i) {PX : Measure ΩX} {PY : Measure ΩY}
    {X : Fin m → ΩX → ℝ} {Y : Fin m → ΩY → ℝ}
    (hIndX : iIndepFun X PX) (hIndY : iIndepFun Y PY)
    (hLawX : ∀ i, HasLaw (X i) ((P i).map (MeasureTheory.llr (Q i) (P i))) PX)
    (hLawY : ∀ i, HasLaw (Y i) ((Q i).map (MeasureTheory.llr (Q i) (P i))) PY)
    {M : S → Measure W} [∀ s, IsProbabilityMeasure (M s)]
    (hM : IsFDiffPrivate Adj M (tradeOffTensorFin (fun i ↦ tradeOff (P i) (Q i))))
    (ε : ℝ) {s s' : S} (hadj : Adj s s') :
    InformationTheory.IsApproxIndistinguishable ε
      (1 - cdf (PY.map (fun ω ↦ ∑ i, Y i ω)) ε -
        Real.exp ε * (1 - cdf (PX.map (fun ω ↦ ∑ i, X i ω)) ε)) (M s) (M s') := by
  rw [map_sum_eq_map_pi_sum P (fun i ↦ measurable_llr (Q i) (P i)) hIndX hLawX,
    map_sum_eq_map_pi_sum Q (fun i ↦ measurable_llr (Q i) (P i)) hIndY hLawY,
    ← privacyLossNullCDF_def, ← privacyLossAltCDF_def]
  exact isApproxIndistinguishable_of_isFDiffPrivate_tradeOffTensorFin P Q hPQ hQP hM ε hadj
/-- Dataset-level specialization to `InformationTheory.IsDifferentiallyPrivate` on Hamming-adjacent
$n$-sample datasets `Fin n → Z`. -/
theorem isDifferentiallyPrivate_of_isFDiffPrivate_tradeOffTensorFin {Z Y : Type*}
    [MeasurableSpace Y] {n : ℕ} (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (hPQ : ∀ i, P i ≪ Q i) (hQP : ∀ i, Q i ≪ P i)
    {M : (Fin n → Z) → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    (hM : IsFDiffPrivate (InformationTheory.AdjacentDatasets (Z := Z) (n := n)) M
      (tradeOffTensorFin (fun i ↦ tradeOff (P i) (Q i)))) (ε : ℝ) :
    InformationTheory.IsDifferentiallyPrivate M ε
      (1 - privacyLossAltCDF P Q ε - Real.exp ε * (1 - privacyLossNullCDF P Q ε)) := by
  have _ : Std.Symm (InformationTheory.AdjacentDatasets (Z := Z) (n := n)) := ⟨fun _ _ h ↦ h.symm⟩
  rw [InformationTheory.isDifferentiallyPrivate_iff]; intro s s' hadj
  exact isApproxIndistinguishable_of_isFDiffPrivate_tradeOffTensorFin P Q hPQ hQP hM ε hadj
/-- **Balle–Wang Analytic Gaussian Differential Privacy Formula**: $\mu$-GDP ($\mu > 0$) implies
$(\varepsilon, \delta)$-DP with
$\delta = \Phi(-\varepsilon / \mu + \mu / 2) - e^\varepsilon \Phi(-\varepsilon / \mu - \mu / 2)$. -/
theorem isApproxIndistinguishable_of_isGaussianDiffPrivate {S Y : Type*} [MeasurableSpace Y]
    {Adj : S → S → Prop} [Std.Symm Adj] {M : S → Measure Y} [∀ s, IsProbabilityMeasure (M s)]
    {μ : ℝ} (hμ : 0 < μ) (hM : IsGaussianDiffPrivate Adj M μ) (ε : ℝ) {s s' : S}
    (hadj : Adj s s') : InformationTheory.IsApproxIndistinguishable ε
      (cdf (gaussianReal 0 1) (-ε / μ + μ / 2) -
        Real.exp ε * cdf (gaussianReal 0 1) (-ε / μ - μ / 2)) (M s) (M s') := by
  let P : Fin 1 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let Q : Fin 1 → Measure ℝ := fun _ ↦ gaussianReal μ 1
  have hPQ : ∀ i, P i ≪ Q i := fun _ ↦
    InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal 0 μ one_ne_zero one_ne_zero
  have hQP : ∀ i, Q i ≪ P i := fun _ ↦
    InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal μ 0 one_ne_zero one_ne_zero
  have hM' : IsFDiffPrivate Adj M (tradeOffTensorFin (fun i ↦ tradeOff (P i) (Q i))) := by
    rw [tradeOffTensorFin_one (isTradeOffFun_tradeOff (P 0) (Q 0))]; exact hM
  have hbase := isApproxIndistinguishable_of_isFDiffPrivate_tradeOffTensorFin P Q hPQ hQP hM' ε hadj
  have hllr_vol : MeasureTheory.llr (gaussianReal μ 1) (gaussianReal 0 1) =ᵐ[volume]
      fun x ↦ μ * x - μ ^ 2 / 2 := by
    filter_upwards [InformationTheory.llr_gaussianReal_ae_volume μ 0 one_ne_zero one_ne_zero]
      with x hx; rw [hx]; simp; ring
  have hmap_cdf : ∀ m : ℝ,
      1 - cdf ((Measure.pi fun _ : Fin 1 ↦ gaussianReal m 1).map
          (fun ω ↦ ∑ i : Fin 1, MeasureTheory.llr (gaussianReal μ 1) (gaussianReal 0 1) (ω i))) ε =
        cdf (gaussianReal 0 1) (m - (ε / μ + μ / 2)) := fun m ↦ by
    let R : Fin 1 → Measure ℝ := fun _ ↦ gaussianReal m 1
    have hsum_eq : (fun ω : Fin 1 → ℝ ↦
          ∑ i : Fin 1, MeasureTheory.llr (gaussianReal μ 1) (gaussianReal 0 1) (ω i))
        =ᵐ[Measure.pi R] fun ω ↦ μ * ω 0 - μ ^ 2 / 2 := by
      filter_upwards [(Measure.quasiMeasurePreserving_eval R 0).ae
        ((gaussianReal_absolutelyContinuous m one_ne_zero).ae_le hllr_vol)] with ω hω
      rw [Fin.sum_univ_one]; exact hω
    have houter : Measurable (fun x : ℝ ↦ μ * x - μ ^ 2 / 2) := by fun_prop
    have hmap1 : (Measure.pi R).map
          (fun ω ↦ ∑ i : Fin 1, MeasureTheory.llr (gaussianReal μ 1) (gaussianReal 0 1) (ω i)) =
        (gaussianReal m 1).map (fun x ↦ μ * x - μ ^ 2 / 2) := by
      rw [Measure.map_congr hsum_eq, show gaussianReal m 1 =
          (Measure.pi R).map (fun ω : Fin 1 → ℝ ↦ ω 0) from
            (measurePreserving_eval R 0).map_eq.symm,
        Measure.map_map houter (measurable_pi_apply 0)]; rfl
    have _ : IsProbabilityMeasure ((gaussianReal m 1).map (fun x ↦ μ * x - μ ^ 2 / 2)) :=
      (Measure.isProbabilityMeasure_map_iff houter.aemeasurable).mpr inferInstance
    have hdiv : (ε + μ ^ 2 / 2) / μ = ε / μ + μ / 2 := by field_simp [hμ.ne']
    have hpre : (fun x : ℝ ↦ μ * x - μ ^ 2 / 2) ⁻¹' Set.Ioi ε = Set.Ioi (ε / μ + μ / 2) := by
      ext x; simp only [mem_preimage, mem_Ioi]; constructor <;> intro hx
      · linarith [(div_lt_iff₀ hμ).mpr (show ε + μ ^ 2 / 2 < x * μ by linarith), hdiv]
      · linarith [(div_lt_iff₀ hμ).mp (by linarith [hdiv] : (ε + μ ^ 2 / 2) / μ < x)]
    rw [hmap1, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
      map_measureReal_apply houter measurableSet_Ioi, hpre,
      measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero]; simp
  rw [privacyLossAltCDF_def, privacyLossNullCDF_def, hmap_cdf μ, hmap_cdf 0,
    show μ - (ε / μ + μ / 2) = -ε / μ + μ / 2 by ring,
    show 0 - (ε / μ + μ / 2) = -ε / μ - μ / 2 by ring] at hbase
  exact hbase
end EdgeworthDuality
end Papers.arxiv_2409_09558
