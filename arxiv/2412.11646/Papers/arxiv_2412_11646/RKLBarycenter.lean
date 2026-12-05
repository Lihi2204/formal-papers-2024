module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Information-Geometric Barycenters for Bayesian Federated
   Learning", arXiv:2412.11646 (v1), https://arxiv.org/abs/2412.11646. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11646.Defs

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian

/-!
# Reverse-KL Barycenters and Variational ELBO Equivalence for Mean-Field Gaussians

This module establishes the closed-form Kullback–Leibler divergence formulas, variational
inference negative evidence lower bound (`ELBO`) equivalence, and the Bregman / Pythagorean
projection theorem proving global optimality and strict uniqueness of the closed-form reverse-KL
barycenter (`RKLB`) for mean-field Gaussian distributions:

* `klDiv_toPiMeasure_ne_top`, `toReal_klDiv_toPiMeasure`, and
  `toReal_klDiv_toPiMeasure_stdNormal`: closed-form KL divergence between mean-field Gaussian
  product measures and specialization to the isotropic standard normal prior
  $\mathcal{N}(\mathbf{0}_d, \mathbf{I}_d)$.
* `toReal_klDiv_posterior_eq_negativeELBO_add` and `negativeELBO_minimizer_iff_klDiv_minimizer`:
  exact equivalence between minimizing the negative ELBO surrogate objective and minimizing the
  forward KL divergence to the Bayesian posterior.
* `rklDivMeanField`: reverse Kullback–Leibler divergence
  $D_{\mathrm{RKL}}(p \Vert q) = D_{\mathrm{KL}}(q \Vert p)$ between mean-field Gaussians.
* `rklBarycenter_pythagorean`: exact Pythagorean / Bregman projection identity for
  simplex-weighted reverse-KL divergence around `rklBarycenter`.
* `rklBarycenter_isDivergenceBarycenter`, `rklBarycenter_unique_barycenter`, and
  `isDivergenceBarycenter_rklDivMeanField_iff`: global optimality and strict uniqueness of
  `rklBarycenter` as the $D_{\mathrm{RKL}}$-barycenter on the mean-field Gaussian manifold.

## Source correspondence

* `main.tex`:
  - Eqs. and, `main.tex:224-232`:
    `toReal_klDiv_posterior_eq_negativeELBO_add`, `negativeELBO_minimizer_iff_klDiv_minimizer`.
  - Assumption 1 (`main.tex:236-238`) and Assumption 2:
    `toReal_klDiv_toPiMeasure_stdNormal`.
  - Problem 1 (`\label{problem:barycenter}`, Eq. `\label{eq:barycenter1}`) and Eq.,
    `main.tex:273-301`: `rklDivMeanField`,
    `rklBarycenter_pythagorean`, `rklBarycenter_isDivergenceBarycenter`,
    `rklBarycenter_unique_barycenter`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2412_11646

public section

/-! ### Closed-Form KL Divergence Between Mean-Field Gaussians -/

/-- Canonical probability measure instance for `MeanFieldGaussianParams.toPiMeasure`. -/
instance instIsProbabilityMeasureToPiMeasure {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) :
    IsProbabilityMeasure ψ.toPiMeasure := by
  rw [MeanFieldGaussianParams.toPiMeasure_def]
  infer_instance

/-- The Kullback–Leibler divergence between two mean-field Gaussian product measures is finite. -/
theorem klDiv_toPiMeasure_ne_top {ι : Type*} [Fintype ι]
    (q p : MeanFieldGaussianParams ι) :
    InformationTheory.klDiv q.toPiMeasure p.toPiMeasure ≠ ∞ := by
  rw [MeanFieldGaussianParams.toPiMeasure_def, MeanFieldGaussianParams.toPiMeasure_def,
    InformationTheory.klDiv_pi_eq_sum]
  exact ENNReal.sum_ne_top.mpr fun j _ ↦
    InformationTheory.klDiv_gaussianReal_ne_top (q.nnVar_ne_zero j) (p.nnVar_ne_zero j)

/-- Any mean-field Gaussian product measure is absolutely continuous with respect to any other. -/
theorem toPiMeasure_absolutelyContinuous {ι : Type*} [Fintype ι]
    (q p : MeanFieldGaussianParams ι) :
    q.toPiMeasure ≪ p.toPiMeasure :=
  (InformationTheory.klDiv_ne_top_iff.mp (klDiv_toPiMeasure_ne_top q p)).1

/-- The log-likelihood ratio between two mean-field Gaussian product measures is integrable. -/
theorem integrable_llr_toPiMeasure {ι : Type*} [Fintype ι]
    (q p : MeanFieldGaussianParams ι) :
    Integrable (MeasureTheory.llr q.toPiMeasure p.toPiMeasure) q.toPiMeasure :=
  (InformationTheory.klDiv_ne_top_iff.mp (klDiv_toPiMeasure_ne_top q p)).2

/-- Closed-form Kullback–Leibler divergence $D_{\mathrm{KL}}(q \Vert p)$ between two mean-field
Gaussian distributions $q = \mathcal{N}(\mu_q, \mathrm{diag}(\sigma_q^2))$ and
$p = \mathcal{N}(\mu_p, \mathrm{diag}(\sigma_p^2))$. -/
theorem toReal_klDiv_toPiMeasure {ι : Type*} [Fintype ι]
    (q p : MeanFieldGaussianParams ι) :
    (InformationTheory.klDiv q.toPiMeasure p.toPiMeasure).toReal =
      2⁻¹ * ∑ j : ι, (Real.log (p.var j / q.var j) +
        (q.var j + (q.mean j - p.mean j) ^ 2) / p.var j - 1) := by
  rw [MeanFieldGaussianParams.toPiMeasure_def, MeanFieldGaussianParams.toPiMeasure_def,
    InformationTheory.klDiv_pi_eq_sum,
    ENNReal.toReal_sum fun j _ ↦
      InformationTheory.klDiv_gaussianReal_ne_top (q.nnVar_ne_zero j) (p.nnVar_ne_zero j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [InformationTheory.toReal_klDiv_gaussianReal (q.mean j) (p.mean j)
    (q.nnVar_ne_zero j) (p.nnVar_ne_zero j)]
  simp only [MeanFieldGaussianParams.coe_nnVar]

/-- Closed-form Kullback–Leibler divergence from a mean-field Gaussian $q$ to the isotropic
standard normal prior $\mathcal{N}(\mathbf{0}_d, \mathbf{I}_d)$. -/
theorem toReal_klDiv_toPiMeasure_stdNormal {ι : Type*} [Fintype ι]
    (q : MeanFieldGaussianParams ι) :
    (InformationTheory.klDiv q.toPiMeasure
      (MeanFieldGaussianParams.stdNormal ι).toPiMeasure).toReal =
      2⁻¹ * ∑ j : ι, (q.var j + q.mean j ^ 2 - 1 - Real.log (q.var j)) := by
  rw [toReal_klDiv_toPiMeasure]
  refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [MeanFieldGaussianParams.stdNormal_mean, MeanFieldGaussianParams.stdNormal_var,
    one_div, Real.log_inv, div_one, sub_zero]
  ring

private theorem klGaussian1D_term_nonneg {m₁ m₂ v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 ≤ Real.log (v₂ / v₁) + (v₁ + (m₁ - m₂) ^ 2) / v₂ - 1 := by
  have hr : 0 < v₁ / v₂ := div_pos hv₁ hv₂
  have hlog : Real.log (v₁ / v₂) ≤ v₁ / v₂ - 1 := Real.log_le_sub_one_of_pos hr
  have hlog_inv : Real.log (v₂ / v₁) = -Real.log (v₁ / v₂) := by
    rw [← inv_div, Real.log_inv]
  have hsq : 0 ≤ (m₁ - m₂) ^ 2 / v₂ := div_nonneg (sq_nonneg _) hv₂.le
  have hid : Real.log (v₂ / v₁) + (v₁ + (m₁ - m₂) ^ 2) / v₂ - 1 =
      (v₁ / v₂ - 1 - Real.log (v₁ / v₂)) + (m₁ - m₂) ^ 2 / v₂ := by
    rw [hlog_inv]
    ring
  linarith

private theorem log_eq_sub_one_imp_eq_one {r : ℝ} (hr : 0 < r) (hlog : Real.log r = r - 1) :
    r = 1 := by
  by_contra hr1
  have hlt : r - 1 + 1 < Real.exp (r - 1) := Real.add_one_lt_exp (sub_ne_zero.mpr hr1)
  rw [← hlog, Real.exp_log hr] at hlt
  linarith

private theorem klGaussian1D_term_eq_zero_iff {m₁ m₂ v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Real.log (v₂ / v₁) + (v₁ + (m₁ - m₂) ^ 2) / v₂ - 1 = 0 ↔ m₁ = m₂ ∧ v₁ = v₂ := by
  constructor
  · intro hzero
    have hr : 0 < v₁ / v₂ := div_pos hv₁ hv₂
    have hlog_le : Real.log (v₁ / v₂) ≤ v₁ / v₂ - 1 := Real.log_le_sub_one_of_pos hr
    have hlog_inv : Real.log (v₂ / v₁) = -Real.log (v₁ / v₂) := by
      rw [← inv_div, Real.log_inv]
    have hsq : 0 ≤ (m₁ - m₂) ^ 2 / v₂ := div_nonneg (sq_nonneg _) hv₂.le
    have hid : (v₁ / v₂ - 1 - Real.log (v₁ / v₂)) + (m₁ - m₂) ^ 2 / v₂ = 0 := by
      linarith [show Real.log (v₂ / v₁) + (v₁ + (m₁ - m₂) ^ 2) / v₂ - 1 =
        (v₁ / v₂ - 1 - Real.log (v₁ / v₂)) + (m₁ - m₂) ^ 2 / v₂ by rw [hlog_inv]; ring]
    have hlog_eq : Real.log (v₁ / v₂) = v₁ / v₂ - 1 := by linarith
    have hsq_eq : (m₁ - m₂) ^ 2 / v₂ = 0 := by linarith
    have hr_one : v₁ / v₂ = 1 := log_eq_sub_one_imp_eq_one hr hlog_eq
    have hv_eq : v₁ = v₂ := (div_eq_one_iff_eq hv₂.ne').mp hr_one
    have hm_sq : (m₁ - m₂) ^ 2 = 0 := (div_eq_zero_iff.mp hsq_eq).resolve_right hv₂.ne'
    have hm_eq : m₁ = m₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hm_sq)
    exact ⟨hm_eq, hv_eq⟩
  · rintro ⟨rfl, rfl⟩
    rw [div_self hv₁.ne', Real.log_one]
    field_simp
    ring

/-- The KL divergence between two mean-field Gaussian product measures vanishes if and only if
their mean and variance parameter vectors coincide. -/
theorem toReal_klDiv_toPiMeasure_eq_zero_iff {ι : Type*} [Fintype ι]
    (q p : MeanFieldGaussianParams ι) :
    (InformationTheory.klDiv q.toPiMeasure p.toPiMeasure).toReal = 0 ↔ q = p := by
  constructor
  · intro hzero
    rw [toReal_klDiv_toPiMeasure, mul_eq_zero] at hzero
    have hsum : ∑ j : ι, (Real.log (p.var j / q.var j) +
        (q.var j + (q.mean j - p.mean j) ^ 2) / p.var j - 1) = 0 :=
      hzero.resolve_left (by norm_num)
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        Real.log (p.var j / q.var j) +
          (q.var j + (q.mean j - p.mean j) ^ 2) / p.var j - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        klGaussian1D_term_nonneg (q.var_pos j) (p.var_pos j)).mp hsum
    ext j
    · exact ((klGaussian1D_term_eq_zero_iff (q.var_pos j) (p.var_pos j)).mp
        (hterm j (Finset.mem_univ j))).1
    · exact ((klGaussian1D_term_eq_zero_iff (q.var_pos j) (p.var_pos j)).mp
        (hterm j (Finset.mem_univ j))).2
  · rintro rfl
    rw [InformationTheory.klDiv_self, ENNReal.toReal_zero]

/-! ### Variational Inference Negative ELBO Equivalence -/

/-- Under Bayes' rule $\log \frac{dq_\psi}{dp(\cdot \mid \mathcal{D})} =
\log \frac{dq_\psi}{dp} - \log p(\mathcal{D} \mid \cdot) + \log p(\mathcal{D})$ almost
everywhere under $q_\psi$, the posterior log-likelihood ratio is $q_\psi$-integrable. -/
theorem integrable_llr_posterior {ι : Type*} [Fintype ι]
    {logLik : (ι → ℝ) → ℝ} {prior q : MeanFieldGaussianParams ι}
    {post : Measure (ι → ℝ)} {logEvidence : ℝ}
    (hlik_int : Integrable logLik q.toPiMeasure)
    (hllr : MeasureTheory.llr q.toPiMeasure post =ᵐ[q.toPiMeasure]
      fun x ↦ MeasureTheory.llr q.toPiMeasure prior.toPiMeasure x -
        logLik x + logEvidence) :
    Integrable (MeasureTheory.llr q.toPiMeasure post) q.toPiMeasure :=
  (((integrable_llr_toPiMeasure q prior).sub hlik_int).add
    (integrable_const logEvidence)).congr hllr.symm

/-- Under Bayes' rule and absolute continuity $q_\psi \ll p(\cdot \mid \mathcal{D})$, the KL
divergence $D_{\mathrm{KL}}(q_\psi \Vert p(\cdot \mid \mathcal{D}))$ is finite. -/
theorem klDiv_posterior_ne_top {ι : Type*} [Fintype ι]
    {logLik : (ι → ℝ) → ℝ} {prior q : MeanFieldGaussianParams ι}
    {post : Measure (ι → ℝ)} {logEvidence : ℝ}
    (hpost_ac : q.toPiMeasure ≪ post)
    (hlik_int : Integrable logLik q.toPiMeasure)
    (hllr : MeasureTheory.llr q.toPiMeasure post =ᵐ[q.toPiMeasure]
      fun x ↦ MeasureTheory.llr q.toPiMeasure prior.toPiMeasure x -
        logLik x + logEvidence) :
    InformationTheory.klDiv q.toPiMeasure post ≠ ∞ :=
  InformationTheory.klDiv_ne_top hpost_ac (integrable_llr_posterior hlik_int hllr)

/-- Exact variational inference ELBO identity:
$D_{\mathrm{KL}}(q_\psi(\theta) \Vert p(\theta \mid \mathcal{D})) =
\mathcal{L}(\psi, \mathcal{D}) + \log p(\mathcal{D})$. -/
theorem toReal_klDiv_posterior_eq_negativeELBO_add {ι : Type*} [Fintype ι]
    {logLik : (ι → ℝ) → ℝ} {prior q : MeanFieldGaussianParams ι}
    {post : Measure (ι → ℝ)} [IsProbabilityMeasure post] {logEvidence : ℝ}
    (hpost_ac : q.toPiMeasure ≪ post)
    (hlik_int : Integrable logLik q.toPiMeasure)
    (hllr : MeasureTheory.llr q.toPiMeasure post =ᵐ[q.toPiMeasure]
      fun x ↦ MeasureTheory.llr q.toPiMeasure prior.toPiMeasure x -
        logLik x + logEvidence) :
    (InformationTheory.klDiv q.toPiMeasure post).toReal =
      negativeELBO logLik prior q + logEvidence := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq hpost_ac (by simp),
    integral_congr_ae hllr,
    integral_add
      (f := fun x ↦ MeasureTheory.llr q.toPiMeasure prior.toPiMeasure x - logLik x)
      (g := fun _ ↦ logEvidence)
      ((integrable_llr_toPiMeasure q prior).sub hlik_int)
      (integrable_const logEvidence),
    integral_sub (integrable_llr_toPiMeasure q prior) hlik_int,
    ← InformationTheory.toReal_klDiv_of_measure_eq
      (toPiMeasure_absolutelyContinuous q prior) (by simp),
    negativeELBO_def, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Minimizing the negative ELBO surrogate objective $\mathcal{L}(\psi, \mathcal{D})$ over a
variational family $S$ is equivalent to minimizing the forward KL divergence
$D_{\mathrm{KL}}(q_\psi \Vert p(\cdot \mid \mathcal{D}))$ to the exact posterior. -/
theorem negativeELBO_minimizer_iff_klDiv_minimizer {ι : Type*} [Fintype ι]
    {S : Set (MeanFieldGaussianParams ι)} {logLik : (ι → ℝ) → ℝ}
    {prior : MeanFieldGaussianParams ι} {post : Measure (ι → ℝ)}
    [IsProbabilityMeasure post] {logEvidence : ℝ}
    (hpost_ac : ∀ q ∈ S, q.toPiMeasure ≪ post)
    (hlik_int : ∀ q ∈ S, Integrable logLik q.toPiMeasure)
    (hllr : ∀ q ∈ S, MeasureTheory.llr q.toPiMeasure post =ᵐ[q.toPiMeasure]
      fun x ↦ MeasureTheory.llr q.toPiMeasure prior.toPiMeasure x -
        logLik x + logEvidence)
    {qStar : MeanFieldGaussianParams ι} (hqStar : qStar ∈ S) :
    (∀ q ∈ S, negativeELBO logLik prior qStar ≤ negativeELBO logLik prior q) ↔
      (∀ q ∈ S, (InformationTheory.klDiv qStar.toPiMeasure post).toReal ≤
        (InformationTheory.klDiv q.toPiMeasure post).toReal) := by
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · rw [toReal_klDiv_posterior_eq_negativeELBO_add (hpost_ac qStar hqStar)
      (hlik_int qStar hqStar) (hllr qStar hqStar),
      toReal_klDiv_posterior_eq_negativeELBO_add (hpost_ac q hq)
      (hlik_int q hq) (hllr q hq)]
    exact add_le_add_left (h q hq) logEvidence
  · have h' := h q hq
    rw [toReal_klDiv_posterior_eq_negativeELBO_add (hpost_ac qStar hqStar)
      (hlik_int qStar hqStar) (hllr qStar hqStar),
      toReal_klDiv_posterior_eq_negativeELBO_add (hpost_ac q hq)
      (hlik_int q hq) (hllr q hq)] at h'
    exact (add_le_add_iff_right logEvidence).mp h'

/-- Extended-real formulation of the variational inference minimization equivalence in
`ℝ≥0∞`. -/
theorem negativeELBO_minimizer_iff_klDiv_ennreal_minimizer {ι : Type*} [Fintype ι]
    {S : Set (MeanFieldGaussianParams ι)} {logLik : (ι → ℝ) → ℝ}
    {prior : MeanFieldGaussianParams ι} {post : Measure (ι → ℝ)}
    [IsProbabilityMeasure post] {logEvidence : ℝ}
    (hpost_ac : ∀ q ∈ S, q.toPiMeasure ≪ post)
    (hlik_int : ∀ q ∈ S, Integrable logLik q.toPiMeasure)
    (hllr : ∀ q ∈ S, MeasureTheory.llr q.toPiMeasure post =ᵐ[q.toPiMeasure]
      fun x ↦ MeasureTheory.llr q.toPiMeasure prior.toPiMeasure x -
        logLik x + logEvidence)
    {qStar : MeanFieldGaussianParams ι} (hqStar : qStar ∈ S) :
    (∀ q ∈ S, negativeELBO logLik prior qStar ≤ negativeELBO logLik prior q) ↔
      (∀ q ∈ S, InformationTheory.klDiv qStar.toPiMeasure post ≤
        InformationTheory.klDiv q.toPiMeasure post) := by
  rw [negativeELBO_minimizer_iff_klDiv_minimizer hpost_ac hlik_int hllr hqStar]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · exact (ENNReal.toReal_le_toReal
      (klDiv_posterior_ne_top (hpost_ac qStar hqStar) (hlik_int qStar hqStar) (hllr qStar hqStar))
      (klDiv_posterior_ne_top (hpost_ac q hq) (hlik_int q hq) (hllr q hq))).mp (h q hq)
  · exact (ENNReal.toReal_le_toReal
      (klDiv_posterior_ne_top (hpost_ac qStar hqStar) (hlik_int qStar hqStar) (hllr qStar hqStar))
      (klDiv_posterior_ne_top (hpost_ac q hq) (hlik_int q hq) (hllr q hq))).mpr (h q hq)

/-! ### Reverse-KL Divergence, Pythagorean Identity, Optimality, and Uniqueness -/

/-- Reverse Kullback–Leibler divergence
$D_{\mathrm{RKL}}(p \Vert q) = D_{\mathrm{KL}}(q \Vert p)$ between two mean-field Gaussian
distributions on `ι → ℝ`. -/
@[expose] noncomputable def rklDivMeanField {ι : Type*} [Fintype ι]
    (p q : MeanFieldGaussianParams ι) : ℝ :=
  (InformationTheory.klDiv q.toPiMeasure p.toPiMeasure).toReal

theorem rklDivMeanField_def {ι : Type*} [Fintype ι]
    (p q : MeanFieldGaussianParams ι) :
    rklDivMeanField p q = (InformationTheory.klDiv q.toPiMeasure p.toPiMeasure).toReal :=
  rfl

/-- Closed-form expression for the reverse Kullback–Leibler divergence
$D_{\mathrm{RKL}}(p \Vert q)$ between mean-field Gaussians. -/
theorem rklDivMeanField_eq_sum {ι : Type*} [Fintype ι]
    (p q : MeanFieldGaussianParams ι) :
    rklDivMeanField p q =
      2⁻¹ * ∑ j : ι, (Real.log (p.var j / q.var j) +
        (q.var j + (q.mean j - p.mean j) ^ 2) / p.var j - 1) :=
  toReal_klDiv_toPiMeasure q p

/-- Nonnegativity of `rklDivMeanField`. -/
theorem rklDivMeanField_nonneg {ι : Type*} [Fintype ι]
    (p q : MeanFieldGaussianParams ι) :
    0 ≤ rklDivMeanField p q :=
  ENNReal.toReal_nonneg

/-- Self-divergence vanishes: $D_{\mathrm{RKL}}(p \Vert p) = 0$. -/
@[simp]
theorem rklDivMeanField_self {ι : Type*} [Fintype ι]
    (p : MeanFieldGaussianParams ι) :
    rklDivMeanField p p = 0 := by
  rw [rklDivMeanField_def, InformationTheory.klDiv_self, ENNReal.toReal_zero]

/-- Strict definiteness of `rklDivMeanField`: $D_{\mathrm{RKL}}(p \Vert q) = 0$ if and only if
$p = q$. -/
theorem rklDivMeanField_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : MeanFieldGaussianParams ι) :
    rklDivMeanField p q = 0 ↔ p = q := by
  rw [rklDivMeanField_def, toReal_klDiv_toPiMeasure_eq_zero_iff, eq_comm]

private theorem rklCoord_pythagorean {κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (m v : κ → ℝ) (hv : ∀ k, 0 < v k) (m0 v0 : ℝ) (hv0 : 0 < v0) :
    let vStar : ℝ := (∑ k, w.weights k * (v k)⁻¹)⁻¹
    let mStar : ℝ := vStar * ∑ k, w.weights k * (v k)⁻¹ * m k
    ∑ k, w.weights k * (Real.log (v k / v0) + (v0 + (m0 - m k) ^ 2) / v k - 1) =
      ∑ k, w.weights k * (Real.log (v k / vStar) + (vStar + (mStar - m k) ^ 2) / v k - 1) +
        (Real.log (vStar / v0) + (v0 + (m0 - mStar) ^ 2) / vStar - 1) := by
  intro vStar mStar
  have hvStar_pos : 0 < vStar := inv_pos.2 (w.sum_mul_pos fun k ↦ inv_pos.2 (hv k))
  have hvStar_inv : vStar⁻¹ = ∑ k, w.weights k * (v k)⁻¹ := inv_inv _
  have hmStar_inv : vStar⁻¹ * mStar = ∑ k, w.weights k * (v k)⁻¹ * m k := by
    dsimp only [mStar]
    rw [← mul_assoc, inv_mul_cancel₀ hvStar_pos.ne', one_mul]
  have hlog : ∑ k, w.weights k * Real.log (v k / v0) =
      ∑ k, w.weights k * Real.log (v k / vStar) + Real.log (vStar / v0) := by
    have hpt : ∀ k, w.weights k * Real.log (v k / v0) =
        w.weights k * Real.log (v k / vStar) + w.weights k * Real.log (vStar / v0) := by
      intro k
      rw [Real.log_div (hv k).ne' hv0.ne', Real.log_div (hv k).ne' hvStar_pos.ne',
        Real.log_div hvStar_pos.ne' hv0.ne']
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, w.sum_eq_one, one_mul]
  have hquad : ∑ k, w.weights k * ((v0 + (m0 - m k) ^ 2) / v k - 1) =
      ∑ k, w.weights k * ((vStar + (mStar - m k) ^ 2) / v k - 1) +
        ((v0 + (m0 - mStar) ^ 2) / vStar - 1) := by
    have hdiff : ∀ k,
        w.weights k * ((v0 + (m0 - m k) ^ 2) / v k - 1) -
          w.weights k * ((vStar + (mStar - m k) ^ 2) / v k - 1) =
        (v0 - vStar + (m0 - mStar) ^ 2) * (w.weights k * (v k)⁻¹) +
          2 * (m0 - mStar) * (mStar * (w.weights k * (v k)⁻¹) -
            w.weights k * (v k)⁻¹ * m k) := by
      intro k
      have hvk : v k ≠ 0 := (hv k).ne'
      field_simp
      ring
    have hsum_diff :
        ∑ k, w.weights k * ((v0 + (m0 - m k) ^ 2) / v k - 1) -
          ∑ k, w.weights k * ((vStar + (mStar - m k) ^ 2) / v k - 1) =
        (v0 + (m0 - mStar) ^ 2) / vStar - 1 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← hvStar_inv, ← hmStar_inv]
      have hvStar_ne : vStar ≠ 0 := hvStar_pos.ne'
      field_simp
      ring
    linarith
  have hsplit1 : ∑ k, w.weights k * (Real.log (v k / v0) + (v0 + (m0 - m k) ^ 2) / v k - 1) =
      ∑ k, w.weights k * Real.log (v k / v0) +
        ∑ k, w.weights k * ((v0 + (m0 - m k) ^ 2) / v k - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsplit2 :
      ∑ k, w.weights k * (Real.log (v k / vStar) + (vStar + (mStar - m k) ^ 2) / v k - 1) =
      ∑ k, w.weights k * Real.log (v k / vStar) +
        ∑ k, w.weights k * ((vStar + (mStar - m k) ^ 2) / v k - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- **Pythagorean / Bregman projection identity** for the reverse-KL barycenter: for any simplex
weights `w`, client mean-field Gaussians `p`, and candidate `q`,
$$\sum_{k \in \kappa} w_k D_{\mathrm{RKL}}(p_k \Vert q) =
\sum_{k \in \kappa} w_k D_{\mathrm{RKL}}(p_k \Vert p^*_{\mathrm{RKL}}) +
D_{\mathrm{RKL}}(p^*_{\mathrm{RKL}} \Vert q).$$ -/
theorem rklBarycenter_pythagorean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι)
    (q : MeanFieldGaussianParams ι) :
    ∑ k, w.weights k * rklDivMeanField (p k) q =
      ∑ k, w.weights k * rklDivMeanField (p k) (rklBarycenter w p) +
        rklDivMeanField (rklBarycenter w p) q := by
  simp only [rklDivMeanField_eq_sum]
  have hcomm1 :
      ∑ k, w.weights k * (2⁻¹ * ∑ j : ι, (Real.log ((p k).var j / q.var j) +
        (q.var j + (q.mean j - (p k).mean j) ^ 2) / (p k).var j - 1)) =
      2⁻¹ * ∑ j : ι, ∑ k : κ, w.weights k * (Real.log ((p k).var j / q.var j) +
        (q.var j + (q.mean j - (p k).mean j) ^ 2) / (p k).var j - 1) := by
    simp_rw [← mul_assoc, mul_comm _ (2⁻¹ : ℝ), mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hcomm2 :
      ∑ k, w.weights k * (2⁻¹ * ∑ j : ι,
        (Real.log ((p k).var j / (rklBarycenter w p).var j) +
          ((rklBarycenter w p).var j + ((rklBarycenter w p).mean j - (p k).mean j) ^ 2) /
            (p k).var j - 1)) =
      2⁻¹ * ∑ j : ι, ∑ k : κ, w.weights k *
        (Real.log ((p k).var j / (rklBarycenter w p).var j) +
          ((rklBarycenter w p).var j + ((rklBarycenter w p).mean j - (p k).mean j) ^ 2) /
            (p k).var j - 1) := by
    simp_rw [← mul_assoc, mul_comm _ (2⁻¹ : ℝ), mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hcomm1, hcomm2, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact rklCoord_pythagorean w (fun k ↦ (p k).mean j) (fun k ↦ (p k).var j)
    (fun k ↦ (p k).var_pos j) (q.mean j) (q.var j) (q.var_pos j)

/-- **Global optimality** of the closed-form reverse-KL barycenter `rklBarycenter`: it minimizes
$\sum_{k \in \kappa} w_k D_{\mathrm{RKL}}(p_k \Vert q)$ over all mean-field Gaussians $q$. -/
theorem rklBarycenter_isDivergenceBarycenter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    IsDivergenceBarycenter Set.univ rklDivMeanField w p (rklBarycenter w p) := by
  refine ⟨Set.mem_univ _, fun q _ ↦ ?_⟩
  rw [rklBarycenter_pythagorean w p q]
  exact le_add_of_nonneg_right (rklDivMeanField_nonneg _ _)

/-- **Strict uniqueness** of the reverse-KL barycenter: any mean-field Gaussian minimizing
$\sum_{k \in \kappa} w_k D_{\mathrm{RKL}}(p_k \Vert q)$ must equal `rklBarycenter w p`. -/
theorem rklBarycenter_unique_barycenter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι)
    {q : MeanFieldGaussianParams ι}
    (hq : IsDivergenceBarycenter Set.univ rklDivMeanField w p q) :
    q = rklBarycenter w p := by
  have hle : ∑ k, w.weights k * rklDivMeanField (p k) q ≤
      ∑ k, w.weights k * rklDivMeanField (p k) (rklBarycenter w p) :=
    hq.2 (rklBarycenter w p) (Set.mem_univ _)
  rw [rklBarycenter_pythagorean w p q] at hle
  have hzero : rklDivMeanField (rklBarycenter w p) q = 0 :=
    le_antisymm (by linarith) (rklDivMeanField_nonneg _ _)
  exact ((rklDivMeanField_eq_zero_iff (rklBarycenter w p) q).mp hzero).symm

/-- Characterization of $D_{\mathrm{RKL}}$-barycenters on the mean-field Gaussian manifold:
$q$ is a reverse-KL barycenter if and only if $q = \mathrm{rklBarycenter}(w, p)$. -/
theorem isDivergenceBarycenter_rklDivMeanField_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι)
    (q : MeanFieldGaussianParams ι) :
    IsDivergenceBarycenter Set.univ rklDivMeanField w p q ↔ q = rklBarycenter w p :=
  ⟨rklBarycenter_unique_barycenter w p, fun h ↦ h ▸ rklBarycenter_isDivergenceBarycenter w p⟩

end

end Papers.arxiv_2412_11646
