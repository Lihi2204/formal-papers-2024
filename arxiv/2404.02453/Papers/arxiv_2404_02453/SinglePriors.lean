module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Shen, Matthew A. Psioda, Luiz M.
   Carvalho, Joseph G. Ibrahim, "ANPP: the Adapted Normalized Power Prior for Borrowing
   Information from Multiple Historical Datasets in Clinical Trials", arXiv:2404.02453 (v2),
   https://arxiv.org/abs/2404.02453. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02453.SingleConverse
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Section 3.1 Canonical Beta and Inverse-Gamma Induced Priors and Normalizations

Formalization of the Section 3.2 induced prior densities, normalization constants, probability
density uniqueness under Theorem 2.1, and concrete Beta / Inverse-Gamma instantiations from
Section 3.2 (Figures 3 and 4) and Appendix B (Figures 7 and 10) of `arXiv:2404.02453v2`
(`paper2_JBS.tex`).

## Main results

- `Papers.«arxiv-2404.02453».singleInducedPriorVNormalized`,
  `Papers.«arxiv-2404.02453».integral_singleInducedPriorV`,
  `Papers.«arxiv-2404.02453».integral_singleInducedPriorVNormalized`: exact $L^1$ integrals showing
  that the unnormalized expression `singleInducedPriorV` integrates over $(0, \infty)$ to
  $(\sigma_0^2 / (2 n_0)) \int_0^1 \pi(a_0)\,da_0$ (e.g., $3/400 \ne 1$ on Appendix B, Figure 7),
  whereas the Jacobian-scaled density `singleInducedPriorVNormalized` (matching Theorem 2.1 of
  `paper2_JBS.tex`) integrates to $1$.
- `Papers.«arxiv-2404.02453».singleInducedPriorV_eq_normalized_of_marginalPosterior_eq`:
  normalized-density form of the Theorem 2.1 converse forcing $c = 2 n_0 / \sigma_0^2$.
- `Papers.«arxiv-2404.02453».singleInducedPriorVFromBeta`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_beta`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_fig5`:
  $\mathrm{Beta}(\alpha, \beta)$ induced priors on $v$ and Section 3.2 (Figure 3) / Appendix B
  (Figure 7) posterior equivalence and integrability.
- `Papers.«arxiv-2404.02453».singleInducedPriorA0`,
  `Papers.«arxiv-2404.02453».singleInducedPriorA0FromIG`,
  `Papers.«arxiv-2404.02453».integral_singleInducedPriorA0FromIG_eq_one`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_ig`:
  $\mathrm{IG}(c, d)$ induced probability densities on $a_0 \in (0, 1)$, inverse-Jacobian
  normalization ($\int_0^1 = 1$), and Section 3.2 (Figure 4) posterior equivalence.
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Beta and Inverse-Gamma Integral Helper Lemmas -/

lemma integrableOn_betaPDFReal_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (ProbabilityTheory.betaPDFReal α β) (Ioo (0 : ℝ) 1) := by
  have hfin : IsFiniteMeasure (ProbabilityTheory.betaMeasure α β) :=
    ⟨by rw [(ProbabilityTheory.isProbabilityMeasureBeta hα hβ).measure_univ]
        exact ENNReal.one_lt_top⟩
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.betaMeasure α β) :=
    @integrable_const ℝ ℝ _ (ProbabilityTheory.betaMeasure α β) _ hfin (1 : ℝ)
  have hint : Integrable (fun x : ℝ ↦ ProbabilityTheory.betaPDFReal α β x • (1 : ℝ)) volume :=
    (TauCeti.Probability.integrable_betaMeasure_iff hα hβ).mp hint_one
  simpa only [smul_eq_mul, mul_one] using hint.integrableOn

theorem integral_betaPDFReal_Ioo_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ a₀ in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal α β a₀ = 1 := by
  have hprob := ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  have hcompl : ∀ x ∉ Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal α β x = 0 := by
    intro x hx
    rw [ProbabilityTheory.betaPDFReal]
    split_ifs with h
    · exact absurd h hx
    · rfl
  have hset : ∫ x in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal α β x =
      ∫ x : ℝ, ProbabilityTheory.betaPDFReal α β x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl
  have hmeas := TauCeti.Probability.integral_betaMeasure_eq hα hβ (fun _ : ℝ ↦ (1 : ℝ))
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, hprob.measure_univ,
    ENNReal.toReal_one] at hmeas
  simp_rw [smul_eq_mul, mul_one] at hmeas
  rw [hset, ← hmeas]

lemma integrableOn_inverseGammaPDFReal_Ioi {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (TauCeti.Probability.inverseGammaPDFReal c d) (Ioi (0 : ℝ)) := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hc hd
  have hmeas : AEStronglyMeasurable (TauCeti.Probability.inverseGammaPDFReal c d) volume :=
    (TauCeti.Probability.measurable_inverseGammaPDFReal c d).aestronglyMeasurable
  have hlint : ∫⁻ x : ℝ, ‖TauCeti.Probability.inverseGammaPDFReal c d x‖ₑ ∂volume = 1 := by
    have hcongr : (fun x : ℝ ↦ ‖TauCeti.Probability.inverseGammaPDFReal c d x‖ₑ) =
        TauCeti.Probability.inverseGammaPDF c d := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (TauCeti.Probability.inverseGammaPDFReal_nonneg c d x),
        TauCeti.Probability.inverseGammaPDF_eq_ofReal]
    rw [hcongr]
    have hm : Measurable (TauCeti.Probability.inverseGammaPDF c d) :=
      TauCeti.Probability.measurable_inverseGammaPDF c d
    rw [← setLIntegral_univ, ← withDensity_apply (TauCeti.Probability.inverseGammaPDF c d)
      MeasurableSet.univ, ← TauCeti.Probability.inverseGammaMeasure_eq_withDensity,
      hprob.measure_univ]
  have hint : Integrable (TauCeti.Probability.inverseGammaPDFReal c d) volume :=
    ⟨hmeas, by rw [HasFiniteIntegral, hlint]; exact ENNReal.one_lt_top⟩
  exact hint.integrableOn

theorem integral_inverseGammaPDFReal_Ioi_eq_one {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∫ v in Ioi (0 : ℝ), TauCeti.Probability.inverseGammaPDFReal c d v = 1 := by
  have hcompl : ∀ v ∉ Ioi (0 : ℝ), TauCeti.Probability.inverseGammaPDFReal c d v = 0 := by
    intro v hv
    exact TauCeti.Probability.inverseGammaPDFReal_of_nonpos (not_lt.mp hv) c d
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure hc hd
  have hmeas : AEStronglyMeasurable (TauCeti.Probability.inverseGammaPDFReal c d) volume :=
    (TauCeti.Probability.measurable_inverseGammaPDFReal c d).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] TauCeti.Probability.inverseGammaPDFReal c d :=
    Eventually.of_forall (TauCeti.Probability.inverseGammaPDFReal_nonneg c d)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have hcongr : (fun x : ℝ ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal c d x)) =
      TauCeti.Probability.inverseGammaPDF c d := by
    ext x
    rw [TauCeti.Probability.inverseGammaPDF_eq_ofReal]
  rw [hcongr, ← setLIntegral_univ, ← withDensity_apply (TauCeti.Probability.inverseGammaPDF c d)
    MeasurableSet.univ, ← TauCeti.Probability.inverseGammaMeasure_eq_withDensity,
    hprob.measure_univ, ENNReal.toReal_one]

/-! ### Normalized Induced Priors on `v` and Exact Theorem 2.1 Density Normalization -/

/-- Exact probability-normalized induced BHM variance prior
$\pi_{\mathrm{norm}}(v) = \lvert f'(v)\rvert \pi(f(v)) =
\frac{2 n_0}{\sigma_0^2} \left(\frac{2 v n_0}{\sigma_0^2} + 1\right)^{-2} \pi(f(v))$ on
$v \in (0, \infty)$. -/
noncomputable def singleInducedPriorVNormalized (n₀ : ℕ) (σ₀sq : ℝ) (π_a₀ : ℝ → ℝ)
    (v : ℝ) : ℝ :=
  singleDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (singleDiscountMap n₀ σ₀sq v)

lemma singleInducedPriorVNormalized_def (n₀ : ℕ) (σ₀sq : ℝ) (π_a₀ : ℝ → ℝ) (v : ℝ) :
    singleInducedPriorVNormalized n₀ σ₀sq π_a₀ v =
      singleDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (singleDiscountMap n₀ σ₀sq v) := by rfl

lemma singleInducedPriorVNormalized_eq_mul_singleInducedPriorV (n₀ : ℕ) (σ₀sq : ℝ)
    (π_a₀ : ℝ → ℝ) (v : ℝ) :
    singleInducedPriorVNormalized n₀ σ₀sq π_a₀ v =
      (2 * (n₀ : ℝ) / σ₀sq) * singleInducedPriorV n₀ σ₀sq π_a₀ v := by
  rw [singleInducedPriorVNormalized_def, singleDiscountAbsDeriv_def, singleInducedPriorV_def]
  ring

theorem integrableOn_singleInducedPriorVNormalized {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ}
    (hσ₀sq : 0 < σ₀sq) {π_a₀ : ℝ → ℝ} (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1)) :
    IntegrableOn (singleInducedPriorVNormalized n₀ σ₀sq π_a₀) (Ioi (0 : ℝ)) := by
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (singleDiscountMap n₀ σ₀sq)
        (-singleDiscountAbsDeriv n₀ σ₀sq v) (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
  have hinj : InjOn (singleDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) :=
    (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn
  have hback := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    π_a₀).mp (by rwa [image_singleDiscountMap_Ioi hn₀ hσ₀sq])
  refine hback.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  have habs_nn : 0 ≤ singleDiscountAbsDeriv n₀ σ₀sq v := by
    rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
  dsimp only
  rw [singleInducedPriorVNormalized_def, smul_eq_mul, abs_neg, abs_of_nonneg habs_nn]

theorem integrableOn_singleInducedPriorV {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    {π_a₀ : ℝ → ℝ} (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1)) :
    IntegrableOn (singleInducedPriorV n₀ σ₀sq π_a₀) (Ioi (0 : ℝ)) := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hnorm : IntegrableOn (fun v ↦ (σ₀sq / (2 * (n₀ : ℝ))) *
      singleInducedPriorVNormalized n₀ σ₀sq π_a₀ v) (Ioi (0 : ℝ)) :=
    (integrableOn_singleInducedPriorVNormalized hn₀ hσ₀sq hπa_int).const_mul _
  refine hnorm.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [singleInducedPriorVNormalized_eq_mul_singleInducedPriorV]
  field_simp

theorem integral_singleInducedPriorVNormalized {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ}
    (hσ₀sq : 0 < σ₀sq) (π_a₀ : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), singleInducedPriorVNormalized n₀ σ₀sq π_a₀ v) =
      ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (singleDiscountMap n₀ σ₀sq)
        (-singleDiscountAbsDeriv n₀ σ₀sq v) (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
  have hinj : InjOn (singleDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) :=
    (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn
  rw [← image_singleDiscountMap_Ioi hn₀ hσ₀sq,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj π_a₀]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have habs_nn : 0 ≤ singleDiscountAbsDeriv n₀ σ₀sq v := by
    rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
  rw [singleInducedPriorVNormalized_def, smul_eq_mul, abs_neg, abs_of_nonneg habs_nn]

theorem integral_singleInducedPriorV {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (π_a₀ : ℝ → ℝ) :
    (∫ v in Ioi (0 : ℝ), singleInducedPriorV n₀ σ₀sq π_a₀ v) =
      (σ₀sq / (2 * (n₀ : ℝ))) * ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  rw [← integral_singleInducedPriorVNormalized hn₀ hσ₀sq π_a₀, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  rw [singleInducedPriorVNormalized_eq_mul_singleInducedPriorV]
  field_simp

theorem integral_singleInducedPriorVNormalized_eq_one {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ}
    (hσ₀sq : 0 < σ₀sq) {π_a₀ : ℝ → ℝ} (hπa_int_one : ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ = 1) :
    ∫ v in Ioi (0 : ℝ), singleInducedPriorVNormalized n₀ σ₀sq π_a₀ v = 1 := by
  rw [integral_singleInducedPriorVNormalized hn₀ hσ₀sq π_a₀, hπa_int_one]

/-- Normalized-density uniqueness in **Theorem 2.1** (`\label{single}`): when both `π_a₀` on
$(0, 1)$ and `π_v` on $(0, \infty)$ are continuous probability densities ($\int = 1$), equality of
the NPP and BHM marginal posteriors forces the scaling constant $c = 2 n_0 / \sigma_0^2$, so
$\pi(v) = \lvert f'(v)\rvert \pi(f(v))$ for every $v > 0$. -/
theorem singleInducedPriorV_eq_normalized_of_marginalPosterior_eq {n n₀ : ℕ} (hn : n ≠ 0)
    (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {π_a₀ π_v : ℝ → ℝ}
    (hπa_cont : ContinuousOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_one : ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ = 1)
    (hπv_cont : ContinuousOn π_v (Ioi (0 : ℝ)))
    (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπv_one : ∫ v in Ioi (0 : ℝ), π_v v = 1)
    (heq : ∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) :
    ∀ v > 0, π_v v = singleInducedPriorVNormalized n₀ (σ₀ ^ 2) π_a₀ v := by
  have hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by linarith
  have hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v := by linarith
  obtain ⟨c, _, hpt⟩ := singleInducedPriorV_eq_of_continuousOn_marginalPosterior_eq hn hn₀ y hσsq y₀
    hσ₀ hπa_cont hπa_int hπa_nn hπa_pos hπv_cont hπv_int hπv_nn hπv_pos heq
  have hint_c : 1 = c * (σ₀ ^ 2 / (2 * (n₀ : ℝ))) := by
    calc 1 = ∫ v in Ioi (0 : ℝ), π_v v := hπv_one.symm
      _ = ∫ v in Ioi (0 : ℝ), c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v :=
          setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ hpt v hv
      _ = c * ∫ v in Ioi (0 : ℝ), singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := integral_const_mul _ _
      _ = c * ((σ₀ ^ 2 / (2 * (n₀ : ℝ))) * ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀) := by
          rw [integral_singleInducedPriorV hn₀ (sq_pos_of_pos hσ₀) π_a₀]
      _ = c * (σ₀ ^ 2 / (2 * (n₀ : ℝ))) := by rw [hπa_one, mul_one]
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀ ≠ 0 := hσ₀.ne'
  have hc_eq : c = 2 * (n₀ : ℝ) / σ₀ ^ 2 := by
    have : (σ₀ ^ 2 / (2 * (n₀ : ℝ))) ≠ 0 := by positivity
    field_simp at hint_c ⊢
    linarith
  intro v hv
  rw [hpt v hv, hc_eq, singleInducedPriorVNormalized_eq_mul_singleInducedPriorV]

/-! ### Canonical Beta Induced Prior Families (Figures 1, 5, and 7) -/

/-- Unnormalized induced BHM heterogeneity variance prior
$\pi(v) = (\frac{2 v n_0}{\sigma_0^2} + 1)^{-2} \mathrm{Beta}(f(v) \mid \alpha, \beta)$ on
$v \in (0, \infty)$ corresponding to a $\mathrm{Beta}(\alpha, \beta)$ prior on $a_0$
(Section 3.1, Figure 1 `\label{single_beta}`, Figure 5 `\label{test_single}`). -/
noncomputable def singleInducedPriorVFromBeta (n₀ : ℕ) (σ₀sq α β v : ℝ) : ℝ :=
  singleInducedPriorV n₀ σ₀sq (ProbabilityTheory.betaPDFReal α β) v

lemma singleInducedPriorVFromBeta_def (n₀ : ℕ) (σ₀sq α β v : ℝ) :
    singleInducedPriorVFromBeta n₀ σ₀sq α β v =
      singleInducedPriorV n₀ σ₀sq (ProbabilityTheory.betaPDFReal α β) v := by rfl

/-- Exact probability-normalized BHM variance prior induced by $a_0 \sim \mathrm{Beta}(\alpha,
\beta)$ on $(0, \infty)$. -/
noncomputable def singleInducedPriorVNormalizedFromBeta (n₀ : ℕ) (σ₀sq α β v : ℝ) : ℝ :=
  singleInducedPriorVNormalized n₀ σ₀sq (ProbabilityTheory.betaPDFReal α β) v

lemma singleInducedPriorVNormalizedFromBeta_def (n₀ : ℕ) (σ₀sq α β v : ℝ) :
    singleInducedPriorVNormalizedFromBeta n₀ σ₀sq α β v =
      singleInducedPriorVNormalized n₀ σ₀sq (ProbabilityTheory.betaPDFReal α β) v := by rfl

theorem singleInducedPriorVFromBeta_pos {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq α β v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) :
    0 < singleInducedPriorVFromBeta n₀ σ₀sq α β v := by
  have hdenom_pos : 0 < 2 * v * (n₀ : ℝ) / σ₀sq + 1 :=
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hf_mem := singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv
  have hbeta : 0 < ProbabilityTheory.betaPDFReal α β (singleDiscountMap n₀ σ₀sq v) :=
    ProbabilityTheory.betaPDFReal_pos hf_mem.1 hf_mem.2 hα hβ
  rw [singleInducedPriorVFromBeta_def, singleInducedPriorV_def, singleDiscountJacobianFactor_def]
  positivity

theorem integrableOn_singleInducedPriorVFromBeta {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq α β : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (singleInducedPriorVFromBeta n₀ σ₀sq α β) (Ioi (0 : ℝ)) :=
  integrableOn_singleInducedPriorV hn₀ hσ₀sq (integrableOn_betaPDFReal_Ioo hα hβ)

theorem integral_singleInducedPriorVFromBeta {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq α β : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hα : 0 < α) (hβ : 0 < β) :
    (∫ v in Ioi (0 : ℝ), singleInducedPriorVFromBeta n₀ σ₀sq α β v) =
      σ₀sq / (2 * (n₀ : ℝ)) := by
  rw [show singleInducedPriorVFromBeta n₀ σ₀sq α β =
      singleInducedPriorV n₀ σ₀sq (ProbabilityTheory.betaPDFReal α β) from
    funext (singleInducedPriorVFromBeta_def n₀ σ₀sq α β),
    integral_singleInducedPriorV hn₀ hσ₀sq _, integral_betaPDFReal_Ioo_eq_one hα hβ, mul_one]

theorem integral_singleInducedPriorVNormalizedFromBeta_eq_one {n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    {σ₀sq α β : ℝ} (hσ₀sq : 0 < σ₀sq) (hα : 0 < α) (hβ : 0 < β) :
    ∫ v in Ioi (0 : ℝ), singleInducedPriorVNormalizedFromBeta n₀ σ₀sq α β v = 1 :=
  integral_singleInducedPriorVNormalized_eq_one hn₀ hσ₀sq
    (integral_betaPDFReal_Ioo_eq_one hα hβ)

/-- On the Figure 5 (`\label{test_single}`) configuration ($n_0 = 20$, $\sigma_0^2 = 3/10$), the
literal unnormalized expression `singleInducedPriorV` integrates over $(0, \infty)$ to $3/400$,
whereas `singleInducedPriorVNormalizedFromBeta` integrates to $1$. -/
theorem singleInducedPriorV_fig5_integral_eq :
    (∫ v in Ioi (0 : ℝ), singleInducedPriorVFromBeta 20 (3 / 10) 2 2 v) = 3 / 400 ∧
      (∫ v in Ioi (0 : ℝ), singleInducedPriorVFromBeta 20 (3 / 10) 2 2 v) ≠ 1 ∧
      (∫ v in Ioi (0 : ℝ), singleInducedPriorVNormalizedFromBeta 20 (3 / 10) 2 2 v) = 1 := by
  have h1 : (∫ v in Ioi (0 : ℝ), singleInducedPriorVFromBeta 20 (3 / 10) 2 2 v) = 3 / 400 := by
    rw [integral_singleInducedPriorVFromBeta (by decide) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h2 : (∫ v in Ioi (0 : ℝ), singleInducedPriorVNormalizedFromBeta 20 (3 / 10) 2 2 v) = 1 :=
    integral_singleInducedPriorVNormalizedFromBeta_eq_one (by decide) (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨h1, by rw [h1]; norm_num, h2⟩

/-- **Theorem 2.1** (`\label{single}`) instantiated on any $\mathrm{Beta}(\alpha, \beta)$ prior
on $a_0 \in (0, 1)$, proving equality of the normalized NPP and BHM marginal posteriors as well as
unit integrability ($\int_{\mathbb{R}} = 1$) of both marginal posteriors. -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_beta {n n₀ : ℕ} (hn : n ≠ 0)
    (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let π_a₀ : ℝ → ℝ := ProbabilityTheory.betaPDFReal α β
    let π_v : ℝ → ℝ := singleInducedPriorVFromBeta n₀ (σ₀ ^ 2) α β
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
      π_v θ = 1) := by
  intro π_a₀ π_v
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1) := integrableOn_betaPDFReal_Ioo hα hβ
  have hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀ := fun a₀ ha₀ ↦
    TauCeti.Probability.betaPDFReal_nonneg hα hβ a₀
  have hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by
    rw [integral_betaPDFReal_Ioo_eq_one hα hβ]; exact one_pos
  have hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)) :=
    integrableOn_singleInducedPriorVFromBeta hn₀ hσ₀sq hα hβ
  have hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v := fun v hv ↦
    (singleInducedPriorVFromBeta_pos hn₀ hσ₀sq hα hβ hv).le
  have hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v := by
    dsimp [π_v]
    rw [integral_singleInducedPriorVFromBeta hn₀ hσ₀sq hα hβ]
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
    positivity
  refine ⟨?_, ?_, ?_⟩
  · exact (singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior hn hn₀ y hσsq y₀ hσ₀ π_a₀ π_v
      hπa_int hπa_nn hπa_pos (fun _ _ ↦ rfl)).1
  · exact integral_singleNPPMarginalPosterior_eq_one hn hn₀ y hσsq y₀ hσ₀ hπa_int hπa_nn hπa_pos
  · exact integral_singleBHMMarginalPosterior_eq_one hn hσsq (sampleMean y) n₀ hσ₀sq
      (sampleMean y₀) hπv_int hπv_nn hπv_pos

/-- **Theorem 2.1** (`\label{single}`) instantiated on the probability-normalized induced prior
`singleInducedPriorVNormalizedFromBeta` ($\int_0^\infty \pi_v = 1$) corresponding to
$a_0 \sim \mathrm{Beta}(\alpha, \beta)$ with scaling constant $c = 2 n_0 / \sigma_0^2$. -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_normalized_beta
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let π_a₀ : ℝ → ℝ := ProbabilityTheory.betaPDFReal α β
    let π_v : ℝ → ℝ := singleInducedPriorVNormalizedFromBeta n₀ (σ₀ ^ 2) α β
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ∧
    (∫ v in Ioi (0 : ℝ), π_v v = 1) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
      π_v θ = 1) := by
  intro π_a₀ π_v
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hc : 0 < 2 * (n₀ : ℝ) / σ₀ ^ 2 := by
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
    positivity
  have hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1) := integrableOn_betaPDFReal_Ioo hα hβ
  have hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀ := fun a₀ _ ↦
    TauCeti.Probability.betaPDFReal_nonneg hα hβ a₀
  have hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by
    rw [integral_betaPDFReal_Ioo_eq_one hα hβ]; exact one_pos
  have hmatch : ∀ v > 0, π_v v =
      (2 * (n₀ : ℝ) / σ₀ ^ 2) * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := fun v _ ↦ by
    dsimp [π_v, π_a₀]
    rw [singleInducedPriorVNormalizedFromBeta_def,
      singleInducedPriorVNormalized_eq_mul_singleInducedPriorV]
  have hmain := singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const hn hn₀ y hσsq y₀
    hσ₀ π_a₀ π_v hc hπa_int hπa_nn hπa_pos hmatch
  refine ⟨hmain.1, integral_singleInducedPriorVNormalizedFromBeta_eq_one hn₀ hσ₀sq hα hβ,
    hmain.2.1, hmain.2.2⟩

/-- Concrete instantiation of Theorem 2.1 on the Figure 5 (`\label{test_single}`) benchmark
parameters ($n = n_0 = 20$, $\sigma^2 = 1/2$, $\sigma_0^2 = 3/10$, and
$a_0 \sim \mathrm{Beta}(2, 2)$), including posterior equivalence, strict positivity, and
$\int_{\mathbb{R}} = 1$. -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_fig5
    (y y₀ : Fin 20 → ℝ) :
    (∀ θ : ℝ, singleNPPMarginalPosterior y (1 / 2) y₀ (√(3 / 10))
        (ProbabilityTheory.betaPDFReal 2 2) θ =
      singleBHMMarginalPosterior 20 (1 / 2) (sampleMean y) 20 (3 / 10) (sampleMean y₀)
        (singleInducedPriorVFromBeta 20 (3 / 10) 2 2) θ) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y (1 / 2) y₀ (√(3 / 10))
      (ProbabilityTheory.betaPDFReal 2 2) θ = 1) ∧
    (∀ θ : ℝ, 0 < singleNPPMarginalPosterior y (1 / 2) y₀ (√(3 / 10))
      (ProbabilityTheory.betaPDFReal 2 2) θ) := by
  have hsq : (√(3 / 10 : ℝ)) ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
  have hσ₀ : 0 < √(3 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h := singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_beta
    (by decide) (by decide) y (σsq := 1 / 2) (by norm_num) y₀ hσ₀ (α := 2) (β := 2)
    (by norm_num) (by norm_num)
  rw [hsq] at h
  have hπa_int :=
    integrableOn_betaPDFReal_Ioo (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
  have hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ ProbabilityTheory.betaPDFReal 2 2 a₀ := fun a₀ _ ↦
    TauCeti.Probability.betaPDFReal_nonneg (by norm_num) (by norm_num) a₀
  have hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal 2 2 a₀ := by
    rw [integral_betaPDFReal_Ioo_eq_one (by norm_num) (by norm_num)]; exact one_pos
  exact ⟨h.1, h.2.1, fun θ ↦ singleNPPMarginalPosterior_pos (by decide) (by decide) y
    (by norm_num) y₀ hσ₀ hπa_int hπa_nn hπa_pos θ⟩

/-- Joint non-vacuity and strict positivity of the four Figure 1 (`\label{single_beta}`) induced
variance priors ($\mathrm{Beta}(1, 1)$, $\mathrm{Beta}(1/2, 1/2)$, $\mathrm{Beta}(2, 10)$, and
$\mathrm{Beta}(10, 2)$) and the Figure 5 (`\label{test_single}`) $\mathrm{Beta}(2, 2)$ induced
prior, together with Beta mean ordering comparing $\mathrm{Beta}(2, 10)$ and $\mathrm{Beta}(10, 2)$
(Section 3.1, lines 231–235). -/
theorem singleInducedPriorVFromBeta_figures_pos {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    0 < singleInducedPriorVFromBeta n₀ σ₀sq 1 1 v ∧
      0 < singleInducedPriorVFromBeta n₀ σ₀sq (1 / 2) (1 / 2) v ∧
      0 < singleInducedPriorVFromBeta n₀ σ₀sq 2 10 v ∧
      0 < singleInducedPriorVFromBeta n₀ σ₀sq 10 2 v ∧
      0 < singleInducedPriorVFromBeta n₀ σ₀sq 2 2 v ∧
      (∫ x : ℝ, x ∂ProbabilityTheory.betaMeasure 2 10) <
        ∫ x : ℝ, x ∂ProbabilityTheory.betaMeasure 10 2 := by
  rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num)]
  refine ⟨singleInducedPriorVFromBeta_pos hn₀ hσ₀sq (by norm_num) (by norm_num) hv,
    singleInducedPriorVFromBeta_pos hn₀ hσ₀sq (by norm_num) (by norm_num) hv,
    singleInducedPriorVFromBeta_pos hn₀ hσ₀sq (by norm_num) (by norm_num) hv,
    singleInducedPriorVFromBeta_pos hn₀ hσ₀sq (by norm_num) (by norm_num) hv,
    singleInducedPriorVFromBeta_pos hn₀ hσ₀sq (by norm_num) (by norm_num) hv,
    by norm_num⟩

/-- Figure 7 (`\label{IG}`, `KL_IG2.pdf`): the three Beta priors $\mathrm{Beta}(1, 1)$,
$\mathrm{Beta}(5, 5)$, and $\mathrm{Beta}(10, 10)$ each have mean $1/2$ and strictly decreasing
variance ($1/12 > 1/44 > 1/84$), with strictly positive KL-matched Inverse-Gamma priors
$\mathrm{IG}(0.3, 0.006)$, $\mathrm{IG}(2.4, 0.05)$, and $\mathrm{IG}(4.9, 0.1)$ on $v > 0$. -/
theorem fig7_beta_mean_half_and_ig_pos {v : ℝ} (hv : 0 < v) :
    (∫ x : ℝ, x ∂ProbabilityTheory.betaMeasure 1 1) = 1 / 2 ∧
      (∫ x : ℝ, x ∂ProbabilityTheory.betaMeasure 5 5) = 1 / 2 ∧
      (∫ x : ℝ, x ∂ProbabilityTheory.betaMeasure 10 10) = 1 / 2 ∧
      ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure 10 10) <
        ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure 5 5) ∧
      ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure 5 5) <
        ProbabilityTheory.variance id (ProbabilityTheory.betaMeasure 1 1) ∧
      0 < TauCeti.Probability.inverseGammaPDFReal (3 / 10) (6 / 1000) v ∧
      0 < TauCeti.Probability.inverseGammaPDFReal (24 / 10) (5 / 100) v ∧
      0 < TauCeti.Probability.inverseGammaPDFReal (49 / 10) (1 / 10) v := by
  rw [TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integral_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.variance_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.variance_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.variance_id_betaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) hv,
    TauCeti.Probability.inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) hv,
    TauCeti.Probability.inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) hv]
  have hG1 : 0 < Real.Gamma (3 / 10 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (24 / 10 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG3 : 0 < Real.Gamma (49 / 10 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by positivity, by positivity⟩

/-! ### Canonical Inverse-Gamma Induced Priors on `a₀` (Figure 2) and Posterior Equivalence -/

/-- Induced NPP discounting prior
$\pi(a_0) = \frac{\sigma_0^2}{2 n_0 a_0^2} \pi_v(f^{-1}(a_0))$ on $a_0 \in (0, 1)$ corresponding to
a BHM heterogeneity variance prior $\pi_v(v)$ on $(0, \infty)$. -/
noncomputable def singleInducedPriorA0 (n₀ : ℕ) (σ₀sq : ℝ) (π_v : ℝ → ℝ) (a₀ : ℝ) : ℝ :=
  (σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2)) * π_v (singleDiscountMapInv n₀ σ₀sq a₀)

lemma singleInducedPriorA0_def (n₀ : ℕ) (σ₀sq : ℝ) (π_v : ℝ → ℝ) (a₀ : ℝ) :
    singleInducedPriorA0 n₀ σ₀sq π_v a₀ =
      (σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2)) * π_v (singleDiscountMapInv n₀ σ₀sq a₀) := by rfl

lemma hasDerivAt_singleDiscountMapInv {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq a₀ : ℝ}
    (ha₀ : 0 < a₀) :
    HasDerivAt (singleDiscountMapInv n₀ σ₀sq) (-(σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2))) a₀ := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x - 1) (-(a₀ ^ 2)⁻¹) a₀ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(a₀ ^ 2)⁻¹) a₀ := hasDerivAt_inv ha₀.ne'
    simpa only [one_div] using h1.sub_const (1 : ℝ)
  have hmul := hinv.const_mul (σ₀sq / (2 * (n₀ : ℝ)))
  have hfun : (fun x : ℝ ↦ (σ₀sq / (2 * (n₀ : ℝ))) * (1 / x - 1)) =
      singleDiscountMapInv n₀ σ₀sq := by
    ext x; rw [singleDiscountMapInv_def]
  rw [hfun] at hmul
  convert hmul using 1
  field_simp

lemma singleDiscountMapInv_bijOn {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) :
    BijOn (singleDiscountMapInv n₀ σ₀sq) (Ioo (0 : ℝ) 1) (Ioi (0 : ℝ)) := by
  refine ⟨fun a₀ ha₀ ↦ singleDiscountMapInv_pos hn₀ hσ₀sq ha₀, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hEq
    have h1 := congrArg (singleDiscountMap n₀ σ₀sq) hEq
    rwa [singleDiscountMap_singleDiscountMapInv hn₀ hσ₀sq ha₁,
      singleDiscountMap_singleDiscountMapInv hn₀ hσ₀sq ha₂] at h1
  · intro v hv
    exact ⟨singleDiscountMap n₀ σ₀sq v, singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv,
      singleDiscountMapInv_singleDiscountMap hn₀ hσ₀sq hv⟩

lemma integrableOn_singleInducedPriorA0 {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    {π_v : ℝ → ℝ} (hπv_int : IntegrableOn π_v (Ioi (0 : ℝ))) :
    IntegrableOn (singleInducedPriorA0 n₀ σ₀sq π_v) (Ioo (0 : ℝ) 1) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hderiv : ∀ a₀ ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (singleDiscountMapInv n₀ σ₀sq)
        (-(σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2))) (Ioo (0 : ℝ) 1) a₀ :=
    fun a₀ ha₀ ↦ (hasDerivAt_singleDiscountMapInv hn₀ ha₀.1).hasDerivWithinAt
  have hinj : InjOn (singleDiscountMapInv n₀ σ₀sq) (Ioo (0 : ℝ) 1) :=
    (singleDiscountMapInv_bijOn hn₀ hσ₀sq).injOn
  have himg : singleDiscountMapInv n₀ σ₀sq '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) :=
    (singleDiscountMapInv_bijOn hn₀ hσ₀sq).image_eq
  have hback := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
    π_v).mp (by rwa [himg])
  refine hback.congr_fun (fun a₀ ha₀ ↦ ?_) measurableSet_Ioo
  have ha₀_pos : 0 < a₀ := ha₀.1
  have habs : |-(σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2))| = σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  dsimp only
  rw [singleInducedPriorA0_def, smul_eq_mul, habs]

theorem integral_singleInducedPriorA0 {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (π_v : ℝ → ℝ) :
    (∫ a₀ in Ioo (0 : ℝ) 1, singleInducedPriorA0 n₀ σ₀sq π_v a₀) =
      ∫ v in Ioi (0 : ℝ), π_v v := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hderiv : ∀ a₀ ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (singleDiscountMapInv n₀ σ₀sq)
        (-(σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2))) (Ioo (0 : ℝ) 1) a₀ :=
    fun a₀ ha₀ ↦ (hasDerivAt_singleDiscountMapInv hn₀ ha₀.1).hasDerivWithinAt
  have hinj : InjOn (singleDiscountMapInv n₀ σ₀sq) (Ioo (0 : ℝ) 1) :=
    (singleDiscountMapInv_bijOn hn₀ hσ₀sq).injOn
  have himg : singleDiscountMapInv n₀ σ₀sq '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) :=
    (singleDiscountMapInv_bijOn hn₀ hσ₀sq).image_eq
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj π_v]
  refine setIntegral_congr_fun measurableSet_Ioo fun a₀ ha₀ ↦ ?_
  have ha₀_pos : 0 < a₀ := ha₀.1
  have habs : |-(σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2))| = σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [singleInducedPriorA0_def, smul_eq_mul, habs]

lemma singleInducedPriorV_singleInducedPriorA0 {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ}
    (hσ₀sq : 0 < σ₀sq) (π_v : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    singleInducedPriorV n₀ σ₀sq (singleInducedPriorA0 n₀ σ₀sq π_v) v =
      (σ₀sq / (2 * (n₀ : ℝ))) * π_v v := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hdenom_pos : 0 < 2 * v * (n₀ : ℝ) / σ₀sq + 1 :=
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hdenom_ne : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 := hdenom_pos.ne'
  rw [singleInducedPriorV_def, singleInducedPriorA0_def,
    singleDiscountMapInv_singleDiscountMap hn₀ hσ₀sq hv,
    singleDiscountJacobianFactor_def, singleDiscountMap_def,
    zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- Induced NPP discounting prior
$\pi(a_0) = \frac{\sigma_0^2}{2 n_0 a_0^2} \mathrm{IG}(f^{-1}(a_0) \mid c, d)$ on
$a_0 \in (0, 1)$ corresponding to an $\mathrm{IG}(c, d)$ prior on the BHM variance parameter $v$
(Section 3.1, Figure 2 `\label{single_IG}`). -/
noncomputable def singleInducedPriorA0FromIG (n₀ : ℕ) (σ₀sq c d a₀ : ℝ) : ℝ :=
  singleInducedPriorA0 n₀ σ₀sq (TauCeti.Probability.inverseGammaPDFReal c d) a₀

lemma singleInducedPriorA0FromIG_def (n₀ : ℕ) (σ₀sq c d a₀ : ℝ) :
    singleInducedPriorA0FromIG n₀ σ₀sq c d a₀ =
      (σ₀sq / (2 * (n₀ : ℝ) * a₀ ^ 2)) *
        TauCeti.Probability.inverseGammaPDFReal c d (singleDiscountMapInv n₀ σ₀sq a₀) := by rfl

private lemma singleInducedPriorA0FromIG_eq (n₀ : ℕ) (σ₀sq c d : ℝ) :
    singleInducedPriorA0FromIG n₀ σ₀sq c d =
      singleInducedPriorA0 n₀ σ₀sq (TauCeti.Probability.inverseGammaPDFReal c d) := by
  ext a₀; rfl

theorem singleInducedPriorA0FromIG_pos {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq c d a₀ : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hc : 0 < c) (hd : 0 < d) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) :
    0 < singleInducedPriorA0FromIG n₀ σ₀sq c d a₀ := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hv_pos : 0 < singleDiscountMapInv n₀ σ₀sq a₀ := singleDiscountMapInv_pos hn₀ hσ₀sq ha₀
  have hG : 0 < Real.Gamma c := Real.Gamma_pos_of_pos hc
  have ha₀_pos : 0 < a₀ := ha₀.1
  rw [singleInducedPriorA0FromIG_def,
    TauCeti.Probability.inverseGammaPDFReal_of_pos hc hd hv_pos]
  positivity

theorem integrableOn_singleInducedPriorA0FromIG {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq c d : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hc : 0 < c) (hd : 0 < d) :
    IntegrableOn (singleInducedPriorA0FromIG n₀ σ₀sq c d) (Ioo (0 : ℝ) 1) :=
  integrableOn_singleInducedPriorA0 hn₀ hσ₀sq (integrableOn_inverseGammaPDFReal_Ioi hc hd)

theorem integral_singleInducedPriorA0FromIG_eq_one {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq c d : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hc : 0 < c) (hd : 0 < d) :
    ∫ a₀ in Ioo (0 : ℝ) 1, singleInducedPriorA0FromIG n₀ σ₀sq c d a₀ = 1 := by
  rw [singleInducedPriorA0FromIG_eq, integral_singleInducedPriorA0 hn₀ hσ₀sq _,
    integral_inverseGammaPDFReal_Ioi_eq_one hc hd]

/-- **Theorem 2.1** (`\label{single}`) instantiated on any Inverse-Gamma prior $v \sim
\mathrm{IG}(c, d)$ in the BHM and its induced probability density `singleInducedPriorA0FromIG` on
$a_0 \in (0, 1)$, including posterior equality and unit integrability ($\int_{\mathbb{R}} = 1$). -/
theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_ig {n n₀ : ℕ} (hn : n ≠ 0)
    (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let π_a₀ : ℝ → ℝ := singleInducedPriorA0FromIG n₀ (σ₀ ^ 2) c d
    let π_v : ℝ → ℝ := TauCeti.Probability.inverseGammaPDFReal c d
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
      π_v θ = 1) := by
  intro π_a₀ π_v
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hconst_pos : 0 < 2 * (n₀ : ℝ) / σ₀ ^ 2 := by positivity
  have hmatch : ∀ v > 0, π_v v =
      (2 * (n₀ : ℝ) / σ₀ ^ 2) * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v := by
    intro v hv
    dsimp [π_a₀, π_v]
    rw [singleInducedPriorA0FromIG_eq, singleInducedPriorV_singleInducedPriorA0 hn₀ hσ₀sq _ hv]
    have hn₀' : (n₀ : ℝ) ≠ 0 := hn₀_pos.ne'
    have hσ₀' : σ₀ ≠ 0 := hσ₀.ne'
    field_simp
  have hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1) :=
    integrableOn_singleInducedPriorA0FromIG hn₀ hσ₀sq hc hd
  have hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀ := fun a₀ ha₀ ↦
    (singleInducedPriorA0FromIG_pos hn₀ hσ₀sq hc hd ha₀).le
  have hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ := by
    dsimp [π_a₀]
    rw [integral_singleInducedPriorA0FromIG_eq_one hn₀ hσ₀sq hc hd]; exact one_pos
  have hπv_int : IntegrableOn π_v (Ioi (0 : ℝ)) :=
    integrableOn_inverseGammaPDFReal_Ioi hc hd
  have hπv_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v := fun v _ ↦
    TauCeti.Probability.inverseGammaPDFReal_nonneg c d v
  have hπv_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v := by
    dsimp [π_v]
    rw [integral_inverseGammaPDFReal_Ioi_eq_one hc hd]; exact one_pos
  refine ⟨?_, ?_, ?_⟩
  · exact (singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const hn hn₀ y hσsq y₀ hσ₀
      π_a₀ π_v hconst_pos hπa_int hπa_nn hπa_pos hmatch).1
  · exact integral_singleNPPMarginalPosterior_eq_one hn hn₀ y hσsq y₀ hσ₀ hπa_int hπa_nn hπa_pos
  · exact integral_singleBHMMarginalPosterior_eq_one hn hσsq (sampleMean y) n₀ hσ₀sq
      (sampleMean y₀) hπv_int hπv_nn hπv_pos

/-- Joint non-vacuity and strict positivity of the four Figure 2 (`\label{single_IG}`) induced
discounting priors ($\mathrm{IG}(3, 10)$, $\mathrm{IG}(3, 1)$, $\mathrm{IG}(1, 1/10)$, and
$\mathrm{IG}(1, 1/100)$), verifying exact `inverseGammaMeasure` prior means ($5$, $1/2$) and
variances ($25$, $1/4$) for $\mathrm{IG}(3, 10)$ and $\mathrm{IG}(3, 1)$ as well as non-integrable
means for $\mathrm{IG}(1, 1/10)$ and $\mathrm{IG}(1, 1/100)$ (Section 3.1, lines 248–252). -/
theorem singleInducedPriorA0FromIG_fig2_pos {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq a₀ : ℝ}
    (hσ₀sq : 0 < σ₀sq) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) :
    0 < singleInducedPriorA0FromIG n₀ σ₀sq 3 10 a₀ ∧
      0 < singleInducedPriorA0FromIG n₀ σ₀sq 3 1 a₀ ∧
      0 < singleInducedPriorA0FromIG n₀ σ₀sq 1 (1 / 10) a₀ ∧
      0 < singleInducedPriorA0FromIG n₀ σ₀sq 1 (1 / 100) a₀ ∧
      (∫ x : ℝ, x ∂TauCeti.Probability.inverseGammaMeasure 3 10) = 5 ∧
      ProbabilityTheory.variance id (TauCeti.Probability.inverseGammaMeasure 3 10) = 25 ∧
      (∫ x : ℝ, x ∂TauCeti.Probability.inverseGammaMeasure 3 1) = 1 / 2 ∧
      ProbabilityTheory.variance id (TauCeti.Probability.inverseGammaMeasure 3 1) = 1 / 4 ∧
      ¬ Integrable id (TauCeti.Probability.inverseGammaMeasure 1 (1 / 10)) ∧
      ¬ Integrable id (TauCeti.Probability.inverseGammaMeasure 1 (1 / 100)) := by
  rw [TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.variance_id_inverseGammaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.variance_id_inverseGammaMeasure (by norm_num) (by norm_num)]
  exact ⟨singleInducedPriorA0FromIG_pos hn₀ hσ₀sq (by norm_num) (by norm_num) ha₀,
    singleInducedPriorA0FromIG_pos hn₀ hσ₀sq (by norm_num) (by norm_num) ha₀,
    singleInducedPriorA0FromIG_pos hn₀ hσ₀sq (by norm_num) (by norm_num) ha₀,
    singleInducedPriorA0FromIG_pos hn₀ hσ₀sq (by norm_num) (by norm_num) ha₀,
    by norm_num, by norm_num, by norm_num, by norm_num,
    TauCeti.Probability.not_integrable_id_inverseGammaMeasure (by norm_num) (by norm_num) le_rfl,
    TauCeti.Probability.not_integrable_id_inverseGammaMeasure (by norm_num) (by norm_num) le_rfl⟩

end Papers.arxiv_2404_02453
