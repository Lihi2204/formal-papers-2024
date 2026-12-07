module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Pop, Iuliana Teodorescu, Razvan
   Teodorescu, "Restricted isometric compression of sparse datasets into low-dimensional
   varieties", arXiv:2405.06200 (v1), https://arxiv.org/abs/2405.06200. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.SpectralPerturbation
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_06200.RiemannianProjection

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.RandomMatrix.ComplexMarchenkoPastur
import Papers.arxiv_2405_06200.RiemannianClassification
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Marchenko–Pastur Spectral Law and Gaussian RIP (`Remark 2.4`)

Formalizes the asymptotic empirical spectral distribution (ESD) convergence and fixed-cardinality
restricted-isometry probability convergence from Remark 2.4 of Vasile Pop, Iuliana Teodorescu,
and Razvan Teodorescu, *"Restricted isometric compression of sparse datasets into low-dimensional
varieties"* (`arXiv:2405.06200v1`).

## Main declarations

- `Papers.arxiv_2405_06200.tendstoSpectralDistributionInProb_normalizedSampleCov_marchenkoPastur`:
  weak convergence in probability of the empirical spectral distribution of
  `(1 / m k) A_kᵀ A_k` to `marchenkoPasturMeasure y` when `N k / m k → y > 0`.
- `Papers.arxiv_2405_06200.tendstoSpectralDistributionInProb_normalizedSampleCov_dirac_one`:
  weak convergence in probability of the empirical spectral distribution of
  `(1 / m k) A_kᵀ A_k` to `Measure.dirac 1` when `m k → ∞` and `N k / m k → 0`.
- `Papers.arxiv_2405_06200.integral_sq_sub_norm_sq_mulVec_normalized`:
  exact `L²` variance formula `𝔼[((1 / m) ‖A v‖² - ‖v‖²)²] = 2 ‖v‖⁴ / m`.
- `Papers.arxiv_2405_06200.tendsto_prob_hasRestrictedIsometricProjection_gaussian`,
  `tendsto_prob_hasExtendedRestrictedIsometricProperty_euclideanSpace_gaussian`
  (convergence in probability with explicit `2 n² / (m δ²)` tail bound):
  normalized Gaussian compressions `(1 / √m) A_m` satisfy `HasRestrictedIsometricProjection` and
  embed into `ℝ^m` with the extended restricted isometry property with probability `→ 1` as `m → ∞`
  for fixed dataset cardinality `n`.

## Source correspondence

- `main.tex` (`arXiv:2405.06200v1`, compiled body before `\end{document}`):
  - Remark 2.4 (`main.tex:712–714`):
    `tendstoSpectralDistributionInProb_normalizedSampleCov_marchenkoPastur`,
    `tendstoSpectralDistributionInProb_normalizedSampleCov_dirac_one`,
    `integral_sq_sub_norm_sq_mulVec_normalized`,
    `tendsto_prob_hasRestrictedIsometricProjection_gaussian`,
    `tendsto_prob_hasExtendedRestrictedIsometricProperty_euclideanSpace_gaussian`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Remark 2.4 (`main.tex:712–714`).
-/

public section

open Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal EuclideanSpace Manifold Matrix NNReal Real

namespace Papers.arxiv_2405_06200

section GaussianAsymptotics

private lemma integrable_pow_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (p : ℕ) :
    Integrable (fun x ↦ X x ^ p) P := by
  by_cases hp : p = 0
  · subst hp; have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure; simp
  have hint := (hX.memLp (memLp_id_gaussianReal (p : ℝ≥0))).integrable_norm_rpow
    (by positivity) ENNReal.coe_ne_top
  simp only [ENNReal.coe_toReal, NNReal.coe_natCast, Real.norm_eq_abs] at hint
  exact ⟨(hX.aemeasurable.pow_const p).aestronglyMeasurable,
    by simpa [HasFiniteIntegral, Real.rpow_natCast] using hint.2⟩

private lemma integral_sq_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ x, X x ^ 2 ∂P = 1 := by
  rw [show ∫ x, X x ^ 2 ∂P = ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 from
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)],
    TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma integral_zero_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ x, X x ∂P = 0 := by
  rw [show ∫ x, X x ∂P = ∫ y : ℝ, y ∂gaussianReal 0 1 from
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)], integral_id_gaussianReal]

private lemma integral_pow_four_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) : ∫ x, X x ^ 4 ∂P = 3 := by
  rw [show ∫ x, X x ^ 4 ∂P = ∫ y : ℝ, (y - 0) ^ 4 ∂gaussianReal 0 1 from
    by rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]; simp,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal]; norm_num

private lemma integrable_four_prod_of_hasLaw_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ X₄ : Ω → ℝ}
    (h₁ : HasLaw X₁ (gaussianReal 0 1) P) (h₂ : HasLaw X₂ (gaussianReal 0 1) P)
    (h₃ : HasLaw X₃ (gaussianReal 0 1) P) (h₄ : HasLaw X₄ (gaussianReal 0 1) P) :
    Integrable (fun x ↦ X₁ x * X₂ x * X₃ x * X₄ x) P := by
  have hint : Integrable (fun x ↦ X₁ x ^ 4 + X₂ x ^ 4 + X₃ x ^ 4 + X₄ x ^ 4) P :=
    (((integrable_pow_of_hasLaw_stdGaussian h₁ 4).add
      (integrable_pow_of_hasLaw_stdGaussian h₂ 4)).add
      (integrable_pow_of_hasLaw_stdGaussian h₃ 4)).add
      (integrable_pow_of_hasLaw_stdGaussian h₄ 4)
  refine hint.mono' ((((h₁.aemeasurable.mul h₂.aemeasurable).mul h₃.aemeasurable).mul
    h₄.aemeasurable).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : 2 * |X₁ x * X₂ x * (X₃ x * X₄ x)| ≤ (X₁ x * X₂ x) ^ 2 + (X₃ x * X₄ x) ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|X₁ x * X₂ x| - |X₃ x * X₄ x|),
      sq_abs (X₁ x * X₂ x), sq_abs (X₃ x * X₄ x)]
  have h2 : 2 * (X₁ x * X₂ x) ^ 2 ≤ X₁ x ^ 4 + X₂ x ^ 4 := by
    nlinarith [sq_nonneg (X₁ x ^ 2 - X₂ x ^ 2)]
  have h3 : 2 * (X₃ x * X₄ x) ^ 2 ≤ X₃ x ^ 4 + X₄ x ^ 4 := by
    nlinarith [sq_nonneg (X₃ x ^ 2 - X₄ x ^ 2)]
  have h4 : 0 ≤ X₁ x ^ 4 + X₂ x ^ 4 + X₃ x ^ 4 + X₄ x ^ 4 := by positivity
  linarith [show |X₁ x * X₂ x * X₃ x * X₄ x| = |X₁ x * X₂ x * (X₃ x * X₄ x)| by ring_nf]

private lemma integrable_entry_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (k₁ k₂ : Fin m) (i j : Fin N) : Integrable (fun x ↦ A x k₁ i * A x k₂ j) P := by
  by_cases h : k₁ = k₂ ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [← sq] using integrable_pow_of_hasLaw_stdGaussian (hLaw k₁ i) 2
  · have hne : (k₁, i) ≠ (k₂, j) := fun heq ↦ h ⟨Prod.ext_iff.1 heq |>.1, Prod.ext_iff.1 heq |>.2⟩
    exact (hIndep.indepFun hne).integrable_mul
      ((integrable_pow_of_hasLaw_stdGaussian (hLaw k₁ i) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _))
      ((integrable_pow_of_hasLaw_stdGaussian (hLaw k₂ j) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ pow_one _))

/-- The normalized sample covariance matrix `(m : ℝ)⁻¹ • (Aᵀ * A)` is real symmetric
(`IsHermitian`). -/
lemma isHermitian_normalizedSampleCov {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    ((m : ℝ)⁻¹ • (Aᵀ * A)).IsHermitian := by
  simpa only [Matrix.sampleCovariance_def, one_div, Fintype.card_fin,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.isHermitian_sampleCovariance Aᵀ

/-- **Marchenko–Pastur empirical spectral distribution law (`Remark 2.4`)**: under a
Marchenko–Pastur aspect-ratio schedule `N k / m k → y > 0` (`IsMarchenkoPasturSchedule N m y`),
for any sequence of `m k × N k` real random matrices `A k` with independent `𝒩(0, 1)` entries, the
empirical spectral distribution of the normalized sample covariance matrix
`(m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω)` converges weakly in probability to `marchenkoPasturMeasure y`
(`= TauCeti.Probability.marchenkoPastur ⟨y, hS.aspectRatio_pos.le⟩`). -/
theorem tendstoSpectralDistributionInProb_normalizedSampleCov_marchenkoPastur
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (N m : ℕ → ℕ) {y : ℝ} (hS : ProbabilityTheory.IsMarchenkoPasturSchedule N m y)
    (A : ∀ k, Ω k → Matrix (Fin (m k)) (Fin (N k)) ℝ)
    (hLaw : ∀ k i j, HasLaw (fun ω ↦ A k ω i j) (gaussianReal 0 1) (P k))
    (hIndep : ∀ k, iIndepFun (fun p : Fin (m k) × Fin (N k) ↦ fun ω ↦ A k ω p.1 p.2) (P k)) :
    let _ : ∀ k, Nonempty (Fin (N k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)
    ProbabilityTheory.TendstoSpectralDistributionInProb P
      (fun k ω ↦ (m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω))
      (fun k ω ↦ isHermitian_normalizedSampleCov (A k ω))
      (ProbabilityTheory.marchenkoPasturMeasure y) := by
  let _ : ∀ k, Nonempty (Fin (N k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hS.featureDim_pos k)
  have hProb : ∀ k, IsProbabilityMeasure (P k) := fun k ↦
    (hLaw k ⟨0, hS.sampleSize_pos k⟩ ⟨0, hS.featureDim_pos k⟩).isProbabilityMeasure
  let Z : ∀ k, Ω k → Matrix (Fin (N k)) (Fin (m k)) ℂ :=
    fun k ω ↦ ((A k ω)ᵀ).map Complex.ofReal
  have hZ : ∀ k, ProbabilityTheory.IsStandardizedComplexFourthMomentMatrix (Z k) (P k) 3 := by
    intro k
    rw [ProbabilityTheory.isStandardizedComplexFourthMomentMatrix_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hswap : iIndepFun (fun p : Fin (N k) × Fin (m k) ↦ fun ω ↦ A k ω p.2 p.1) (P k) :=
        (hIndep k).precomp (Equiv.prodComm (Fin (N k)) (Fin (m k))).injective
      exact hswap.comp (fun _ ↦ Complex.ofReal) (fun _ ↦ Complex.continuous_ofReal.measurable)
    · intro i j
      exact ((hLaw k j i).memLp (memLp_id_gaussianReal (4 : ℝ≥0))).mono
        (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable (hLaw k j i).aemeasurable)
        (ae_of_all _ fun ω ↦ by simp [Z])
    · intro i j
      have hint : Integrable (fun ω ↦ A k ω j i) (P k) :=
        (integrable_pow_of_hasLaw_stdGaussian (hLaw k j i) 1).congr
          (Filter.Eventually.of_forall fun _ ↦ pow_one _)
      change ∫ ω, Complex.ofRealCLM (A k ω j i) ∂(P k) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hint,
        integral_zero_of_hasLaw_stdGaussian (hLaw k j i), map_zero]
    · intro i j
      simp only [Z, Matrix.map_apply, Matrix.transpose_apply, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      exact integral_sq_of_hasLaw_stdGaussian (hLaw k j i)
    · intro i j
      simp only [Z, Matrix.map_apply, Matrix.transpose_apply, Complex.norm_real, Real.norm_eq_abs,
        (by decide : Even 4).pow_abs]
      exact (integral_pow_four_of_hasLaw_stdGaussian (hLaw k j i)).le
  have hMP := ProbabilityTheory.tendstoSpectralDistributionInProb_complexSampleCovariance
    hS (by norm_num : (0 : ℝ) ≤ 3) hZ
  have hspec (k : ℕ) (ω : Ω k) :
      ((Matrix.sampleCovariance (Z k ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (Z k ω)) : Measure ℝ) =
        (((m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω)).spectralMeasure
          (isHermitian_normalizedSampleCov (A k ω)) : Measure ℝ) := by
    have hmat : Matrix.sampleCovariance (Z k ω) =
        ((m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω)).map Complex.ofReal := by
      ext i j
      simp only [Z, Matrix.sampleCovariance_apply, one_div, Fintype.card_fin, Matrix.map_apply,
        Matrix.transpose_apply, RCLike.star_def, Complex.conj_ofReal, Complex.real_smul,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have hHermC : (((m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω)).map Complex.ofReal).IsHermitian :=
      hmat ▸ Matrix.isHermitian_sampleCovariance (Z k ω)
    have h1 : (Matrix.sampleCovariance (Z k ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z k ω)) =
        (((m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω)).map Complex.ofReal).spectralMeasure hHermC :=
      Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hmat)
    rw [h1, Matrix.spectralMeasure_map_ofReal _ hHermC]
  intro _ f ε hε
  simpa only [hspec] using hMP f hε

/-- **Flat-regime (`N k / m k → 0`) empirical spectral distribution limit (`Remark 2.4`)**:
when `m k → ∞` and `N k / m k → 0` (in particular for fixed ambient dimension `N` as `m → ∞`),
the empirical spectral distribution of `(m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω)` converges weakly in
probability to the point mass `Measure.dirac 1` (`= marchenkoPasturMeasure 0`). -/
theorem tendstoSpectralDistributionInProb_normalizedSampleCov_dirac_one
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    {N m : ℕ → ℕ} (hN : ∀ k, 0 < N k) (hm : ∀ k, 0 < m k)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun k ↦ (N k : ℝ) / (m k : ℝ)) Filter.atTop (nhds 0))
    (A : ∀ k, Ω k → Matrix (Fin (m k)) (Fin (N k)) ℝ)
    (hLaw : ∀ k i j, HasLaw (fun ω ↦ A k ω i j) (gaussianReal 0 1) (P k))
    (hIndep : ∀ k, iIndepFun (fun p : Fin (m k) × Fin (N k) ↦ fun ω ↦ A k ω p.1 p.2) (P k)) :
    let _ : ∀ k, Nonempty (Fin (N k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hN k)
    ProbabilityTheory.TendstoSpectralDistributionInProb P
      (fun k ω ↦ (m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω))
      (fun k ω ↦ isHermitian_normalizedSampleCov (A k ω))
      (Measure.dirac 1) := by
  let _ : ∀ k, Nonempty (Fin (N k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hN k)
  have hProb : ∀ k, IsProbabilityMeasure (P k) := fun k ↦
    (hLaw k ⟨0, hm k⟩ ⟨0, hN k⟩).isProbabilityMeasure
  let X : ∀ k, Ω k → Matrix (Fin (N k)) (Fin (m k)) ℝ := fun k ω ↦ (A k ω)ᵀ
  have hX_indep : ∀ k,
      iIndepFun (fun q : Fin (N k) × Fin (m k) ↦ fun ω ↦ X k ω q.1 q.2) (P k) :=
    fun k ↦ (hIndep k).precomp (Equiv.prodComm (Fin (N k)) (Fin (m k))).injective
  have hX_mem : ∀ k i t, MemLp (fun ω ↦ X k ω i t) 4 (P k) := fun k i t ↦
    (hLaw k t i).memLp (memLp_id_gaussianReal (4 : ℝ≥0))
  have hX_mean : ∀ k i t, ∫ ω, X k ω i t ∂(P k) = 0 := fun k i t ↦
    integral_zero_of_hasLaw_stdGaussian (hLaw k t i)
  have hX_var : ∀ k i t, ∫ ω, (X k ω i t) ^ 2 ∂(P k) = 1 := fun k i t ↦
    integral_sq_of_hasLaw_stdGaussian (hLaw k t i)
  have hX_m4 : ∀ k i t, ∫ ω, (X k ω i t) ^ 4 ∂(P k) ≤ (3 : ℝ) := fun k i t ↦
    (integral_pow_four_of_hasLaw_stdGaussian (hLaw k t i)).le
  have hM4 : Filter.Tendsto (fun k ↦ (3 : ℝ) / (m k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
  have hdirac := ProbabilityTheory.tendstoSpectralDistributionInProb_sampleCovariance_dirac_one
    (P := P) hm hX_indep hX_mem hX_mean hX_m4 hX_var hratio hM4
  have hmat (k : ℕ) (ω : Ω k) :
      Matrix.sampleCovariance (X k ω) = (m k : ℝ)⁻¹ • ((A k ω)ᵀ * A k ω) := by
    simp only [X, Matrix.sampleCovariance_def, one_div, Fintype.card_fin,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  intro _ f ε hε
  simpa only [hmat] using hdirac f hε

private lemma integral_prod_three_eq_zero_of_indep {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX_meas : ∀ p, AEMeasurable (X p) P)
    (hX_zero : ∀ p, ∫ ω, X p ω ∂P = 0) (hIndep : iIndepFun X P)
    {q r₁ r₂ r₃ : ι} (hq₁ : q ≠ r₁) (hq₂ : q ≠ r₂) (hq₃ : q ≠ r₃) :
    ∫ ω, X q ω * X r₁ ω * X r₂ ω * X r₃ ω ∂P = 0 := by
  classical
  let Y : ι → Ω → ℝ := fun p ↦ (hX_meas p).mk (X p)
  have hXY : ∀ p, X p =ᵐ[P] Y p := fun p ↦ (hX_meas p).ae_eq_mk
  have hY_meas : ∀ p, Measurable (Y p) := fun p ↦ (hX_meas p).measurable_mk
  have hY_indep : iIndepFun Y P := hIndep.congr hXY
  have hY_zero : ∫ ω, Y q ω ∂P = 0 :=
    (integral_congr_ae (hXY q).symm).trans (hX_zero q)
  have hdisj : Disjoint ({q} : Finset ι) {r₁, r₂, r₃} := by
    simp [hq₁, hq₂, hq₃]
  have hind_set := hY_indep.indepFun_finset {q} {r₁, r₂, r₃} hdisj hY_meas
  let φ₁ : (({q} : Finset ι) → ℝ) → ℝ := fun f ↦ f ⟨q, by simp⟩
  let φ₂ : (({r₁, r₂, r₃} : Finset ι) → ℝ) → ℝ := fun f ↦
    f ⟨r₁, by simp⟩ * f ⟨r₂, by simp⟩ * f ⟨r₃, by simp⟩
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hind : IndepFun (fun ω ↦ Y q ω) (fun ω ↦ Y r₁ ω * Y r₂ ω * Y r₃ ω) P :=
    hind_set.comp hφ₁ hφ₂
  have hae : (fun ω ↦ X q ω * X r₁ ω * X r₂ ω * X r₃ ω) =ᵐ[P]
      fun ω ↦ Y q ω * (Y r₁ ω * Y r₂ ω * Y r₃ ω) := by
    filter_upwards [hXY q, hXY r₁, hXY r₂, hXY r₃] with ω h0 h1 h2 h3
    rw [h0, h1, h2, h3]; ring
  have hmeas₁ : AEStronglyMeasurable (fun ω ↦ Y q ω) P := (hY_meas q).aestronglyMeasurable
  have hmeas₂ : AEStronglyMeasurable (fun ω ↦ Y r₁ ω * Y r₂ ω * Y r₃ ω) P :=
    (((hY_meas r₁).mul (hY_meas r₂)).mul (hY_meas r₃)).aestronglyMeasurable
  rw [integral_congr_ae hae, hind.integral_fun_mul_eq_mul_integral hmeas₁ hmeas₂, hY_zero, zero_mul]

private lemma integral_four_entry_prod_isserlis
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (p₁ p₂ p₃ p₄ : Fin m × Fin N) :
    (∫ x, A x p₁.1 p₁.2 * A x p₂.1 p₂.2 * A x p₃.1 p₃.2 * A x p₄.1 p₄.2 ∂P) =
      (if p₁ = p₂ ∧ p₃ = p₄ then (1 : ℝ) else 0) +
      (if p₁ = p₃ ∧ p₂ = p₄ then (1 : ℝ) else 0) +
      (if p₁ = p₄ ∧ p₂ = p₃ then (1 : ℝ) else 0) := by
  have _ : IsProbabilityMeasure P := (hLaw p₁.1 p₁.2).isProbabilityMeasure
  have hzero : ∀ p : Fin m × Fin N, ∫ ω, A ω p.1 p.2 ∂P = 0 :=
    fun p ↦ integral_zero_of_hasLaw_stdGaussian (hLaw p.1 p.2)
  have hmeas : ∀ p : Fin m × Fin N, AEMeasurable (fun ω ↦ A ω p.1 p.2) P :=
    fun p ↦ (hLaw p.1 p.2).aemeasurable
  have hsq_prod {a b : Fin m × Fin N} (hab : a ≠ b) :
      ∫ ω, A ω a.1 a.2 ^ 2 * A ω b.1 b.2 ^ 2 ∂P = 1 := by
    rw [(hIndep.indepFun hab).integral_fun_comp_mul_comp (hmeas a) (hmeas b)
        (continuous_pow 2).aestronglyMeasurable (continuous_pow 2).aestronglyMeasurable,
      integral_sq_of_hasLaw_stdGaussian (hLaw a.1 a.2),
      integral_sq_of_hasLaw_stdGaussian (hLaw b.1 b.2), mul_one]
  by_cases h12 : p₁ = p₂
  · subst h12; by_cases h34 : p₃ = p₄
    · subst h34; by_cases h13 : p₁ = p₃
      · subst h13
        simp only [↓reduceIte, and_self]
        rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2) =
            fun ω ↦ A ω p₁.1 p₁.2 ^ 4 from by ext ω; ring,
          integral_pow_four_of_hasLaw_stdGaussian (hLaw p₁.1 p₁.2)]
        norm_num
      · simp only [↓reduceIte, h13, and_self, add_zero]
        rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₃.1 p₃.2 * A ω p₃.1 p₃.2) =
            fun ω ↦ A ω p₁.1 p₁.2 ^ 2 * A ω p₃.1 p₃.2 ^ 2 from by ext ω; ring]
        exact hsq_prod h13
    · have h_not1 : ¬ (p₁ = p₃ ∧ p₁ = p₄) := fun ⟨h1, h2⟩ ↦ h34 (h1.symm.trans h2)
      have h_not2 : ¬ (p₁ = p₄ ∧ p₁ = p₃) := fun ⟨h1, h2⟩ ↦ h34 (h2.symm.trans h1)
      simp only [h34, h_not1, h_not2, and_false, ↓reduceIte, add_zero]
      by_cases h13 : p₁ = p₃
      · subst h13
        rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₄.1 p₄.2) =
            fun ω ↦ A ω p₄.1 p₄.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 from
            by ext ω; ring]
        exact integral_prod_three_eq_zero_of_indep hmeas hzero hIndep
          (Ne.symm h34) (Ne.symm h34) (Ne.symm h34)
      · rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₃.1 p₃.2 * A ω p₄.1 p₄.2) =
            fun ω ↦ A ω p₃.1 p₃.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₄.1 p₄.2 from
            by ext ω; ring]
        exact integral_prod_three_eq_zero_of_indep hmeas hzero hIndep
          (Ne.symm h13) (Ne.symm h13) h34
  · by_cases h13 : p₁ = p₃
    · subst h13; by_cases h24 : p₂ = p₄
      · subst h24
        simp only [h12, Ne.symm h12, ↓reduceIte, true_and, false_and, zero_add, add_zero]
        rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2) =
            fun ω ↦ A ω p₁.1 p₁.2 ^ 2 * A ω p₂.1 p₂.2 ^ 2 from by ext ω; ring]
        exact hsq_prod h12
      · have h_not2 : ¬ (p₁ = p₄ ∧ p₂ = p₁) := fun ⟨_, h⟩ ↦ h12 h.symm
        simp only [h12, h24, h_not2, and_false, false_and, ↓reduceIte, zero_add]
        by_cases h14 : p₁ = p₄
        · subst h14
          rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2) =
              fun ω ↦ A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 * A ω p₁.1 p₁.2 from
              by ext ω; ring]
          exact integral_prod_three_eq_zero_of_indep hmeas hzero hIndep
            (Ne.symm h12) (Ne.symm h12) (Ne.symm h12)
        · rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2 * A ω p₄.1 p₄.2) =
              fun ω ↦ A ω p₄.1 p₄.2 * A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2 from
              by ext ω; ring]
          exact integral_prod_three_eq_zero_of_indep hmeas hzero hIndep
            (Ne.symm h14) (Ne.symm h24) (Ne.symm h14)
    · by_cases h14 : p₁ = p₄
      · subst h14; by_cases h23 : p₂ = p₃
        · subst h23
          simp only [h12, false_and, ↓reduceIte, zero_add, true_and]
          rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2 * A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2) =
              fun ω ↦ A ω p₁.1 p₁.2 ^ 2 * A ω p₂.1 p₂.2 ^ 2 from by ext ω; ring]
          exact hsq_prod h12
        · simp only [h12, h13, h23, false_and, and_false, ↓reduceIte, zero_add]
          rw [show (fun ω ↦ A ω p₁.1 p₁.2 * A ω p₂.1 p₂.2 * A ω p₃.1 p₃.2 * A ω p₁.1 p₁.2) =
              fun ω ↦ A ω p₂.1 p₂.2 * A ω p₁.1 p₁.2 * A ω p₃.1 p₃.2 * A ω p₁.1 p₁.2 from
              by ext ω; ring]
          exact integral_prod_three_eq_zero_of_indep hmeas hzero hIndep
            (Ne.symm h12) h23 (Ne.symm h12)
      · simp only [h12, h13, h14, false_and, ↓reduceIte, zero_add]
        exact integral_prod_three_eq_zero_of_indep hmeas hzero hIndep h12 h13 h14

private lemma sq_sum_sq_eq {m N : ℕ} (f : Fin m → Fin N → ℝ) :
    (∑ k : Fin m, (∑ j : Fin N, f k j) ^ 2) ^ 2 =
      ∑ k₁ : Fin m, ∑ k₂ : Fin m, ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
        f k₁ j₁ * f k₁ j₂ * f k₂ j₃ * f k₂ j₄ := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by ring

private lemma integrable_quad_mulVec_and_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P) (v : Fin N → ℝ) :
    let Q : Ω → ℝ := fun x ↦ ∑ k : Fin m, (∑ j : Fin N, A x k j * v j) ^ 2
    Integrable Q P ∧ Integrable (fun x ↦ Q x ^ 2) P := by
  intro Q
  have hQ_eq : Q = fun x ↦ ∑ k : Fin m, ∑ j₁ : Fin N, ∑ j₂ : Fin N,
      A x k j₁ * A x k j₂ * (v j₁ * v j₂) := funext fun x ↦ by
    simp only [Q, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun j₂ _ ↦ by ring
  have hQ2_eq : (fun x ↦ Q x ^ 2) = fun x ↦ ∑ k₁ : Fin m, ∑ k₂ : Fin m,
      ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
        (A x k₁ j₁ * A x k₁ j₂ * A x k₂ j₃ * A x k₂ j₄) * (v j₁ * v j₂ * v j₃ * v j₄) :=
    funext fun x ↦ by
      dsimp [Q]
      rw [sq_sum_sq_eq]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [hQ_eq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun j₁ _ ↦
      integrable_finsetSum Finset.univ fun j₂ _ ↦
        (integrable_entry_mul A hLaw hIndep k k j₁ j₂).mul_const _
  · rw [hQ2_eq]
    exact integrable_finsetSum Finset.univ fun k₁ _ ↦
      integrable_finsetSum Finset.univ fun k₂ _ ↦
      integrable_finsetSum Finset.univ fun j₁ _ ↦ integrable_finsetSum Finset.univ fun j₂ _ ↦
      integrable_finsetSum Finset.univ fun j₃ _ ↦ integrable_finsetSum Finset.univ fun j₄ _ ↦
        (integrable_four_prod_of_hasLaw_stdGaussian
          (hLaw k₁ j₁) (hLaw k₁ j₂) (hLaw k₂ j₃) (hLaw k₂ j₄)).mul_const _

/-- Second-moment `L²` concentration of the normalized Gaussian quadratic form (`m > 0`):
`𝔼[((1 / m) ‖A v‖² - ‖v‖²)²] = 2 ‖v‖⁴ / m`. -/
theorem integral_sq_sub_norm_sq_mulVec_normalized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (hm : 0 < m) (A : Ω → Matrix (Fin m) (Fin N) ℝ)
    (hLaw : ∀ k i, HasLaw (fun x ↦ A x k i) (gaussianReal 0 1) P)
    (hIndep : iIndepFun (fun p : Fin m × Fin N ↦ fun x ↦ A x p.1 p.2) P)
    (v : Fin N → ℝ) :
    ∫ x, ((m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : Fin N, A x k j * v j) ^ 2 -
        ∑ j : Fin N, v j ^ 2) ^ 2 ∂P =
      2 * (∑ j : Fin N, v j ^ 2) ^ 2 / (m : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have _ : IsProbabilityMeasure P :=
    (hLaw ⟨0, hm⟩ ⟨0, Nat.pos_of_ne_zero hN0⟩).isProbabilityMeasure
  set S2 : ℝ := ∑ j : Fin N, v j ^ 2
  set Q : Ω → ℝ := fun x ↦ ∑ k : Fin m, (∑ j : Fin N, A x k j * v j) ^ 2
  obtain ⟨hQ_int, hQ2_int⟩ := integrable_quad_mulVec_and_sq A hLaw hIndep v
  have hQ_val : ∫ x, Q x ∂P = (m : ℝ) * S2 := integral_norm_sq_mulVec A hLaw hIndep v
  have hQ2_eq (x : Ω) : Q x ^ 2 = ∑ k₁ : Fin m, ∑ k₂ : Fin m,
      ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
        (A x k₁ j₁ * A x k₁ j₂ * A x k₂ j₃ * A x k₂ j₄) * (v j₁ * v j₂ * v j₃ * v j₄) := by
    dsimp [Q]
    rw [sq_sum_sq_eq]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
      Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by ring
  have hint4 (k₁ k₂ : Fin m) (j₁ j₂ j₃ j₄ : Fin N) :
      Integrable (fun x ↦ (A x k₁ j₁ * A x k₁ j₂ * A x k₂ j₃ * A x k₂ j₄) *
        (v j₁ * v j₂ * v j₃ * v j₄)) P :=
    (integrable_four_prod_of_hasLaw_stdGaussian
      (hLaw k₁ j₁) (hLaw k₁ j₂) (hLaw k₂ j₃) (hLaw k₂ j₄)).mul_const _
  have hinner_int (k₁ k₂ : Fin m) (j₁ j₂ j₃ j₄ : Fin N) :
      ∫ x, (A x k₁ j₁ * A x k₁ j₂ * A x k₂ j₃ * A x k₂ j₄) * (v j₁ * v j₂ * v j₃ * v j₄) ∂P =
        ((if (k₁, j₁) = (k₁, j₂) ∧ (k₂, j₃) = (k₂, j₄) then (1 : ℝ) else 0) +
         (if (k₁, j₁) = (k₂, j₃) ∧ (k₁, j₂) = (k₂, j₄) then (1 : ℝ) else 0) +
         (if (k₁, j₁) = (k₂, j₄) ∧ (k₁, j₂) = (k₂, j₃) then (1 : ℝ) else 0)) *
          (v j₁ * v j₂ * v j₃ * v j₄) := by
    rw [integral_mul_const,
      integral_four_entry_prod_isserlis A hLaw hIndep (k₁, j₁) (k₁, j₂) (k₂, j₃) (k₂, j₄)]
  have hQ2_val : ∫ x, Q x ^ 2 ∂P = ((m : ℝ) ^ 2 + 2 * (m : ℝ)) * S2 ^ 2 := by
    simp_rw [hQ2_eq]
    rw [integral_finsetSum Finset.univ fun k₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
      integrable_finsetSum Finset.univ fun j₁ _ ↦ integrable_finsetSum Finset.univ fun j₂ _ ↦
      integrable_finsetSum Finset.univ fun j₃ _ ↦ integrable_finsetSum Finset.univ fun j₄ _ ↦
        hint4 k₁ k₂ j₁ j₂ j₃ j₄]
    simp_rw [integral_finsetSum Finset.univ fun k₂ _ ↦
      integrable_finsetSum Finset.univ fun j₁ _ ↦ integrable_finsetSum Finset.univ fun j₂ _ ↦
      integrable_finsetSum Finset.univ fun j₃ _ ↦ integrable_finsetSum Finset.univ fun j₄ _ ↦
        hint4 _ k₂ j₁ j₂ j₃ j₄,
      integral_finsetSum Finset.univ fun j₁ _ ↦ integrable_finsetSum Finset.univ fun j₂ _ ↦
      integrable_finsetSum Finset.univ fun j₃ _ ↦ integrable_finsetSum Finset.univ fun j₄ _ ↦
        hint4 _ _ j₁ j₂ j₃ j₄,
      integral_finsetSum Finset.univ fun j₂ _ ↦ integrable_finsetSum Finset.univ fun j₃ _ ↦
      integrable_finsetSum Finset.univ fun j₄ _ ↦ hint4 _ _ _ j₂ j₃ j₄,
      integral_finsetSum Finset.univ fun j₃ _ ↦ integrable_finsetSum Finset.univ fun j₄ _ ↦
        hint4 _ _ _ _ j₃ j₄,
      integral_finsetSum Finset.univ fun j₄ _ ↦ hint4 _ _ _ _ _ j₄,
      hinner_int]
    have hsplit (k₁ k₂ : Fin m) (j₁ j₂ j₃ j₄ : Fin N) :
        ((if (k₁, j₁) = (k₁, j₂) ∧ (k₂, j₃) = (k₂, j₄) then (1 : ℝ) else 0) +
         (if (k₁, j₁) = (k₂, j₃) ∧ (k₁, j₂) = (k₂, j₄) then (1 : ℝ) else 0) +
         (if (k₁, j₁) = (k₂, j₄) ∧ (k₁, j₂) = (k₂, j₃) then (1 : ℝ) else 0)) *
          (v j₁ * v j₂ * v j₃ * v j₄) =
        (if j₁ = j₂ ∧ j₃ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) +
        (if k₁ = k₂ ∧ j₁ = j₃ ∧ j₂ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) +
        (if k₁ = k₂ ∧ j₁ = j₄ ∧ j₂ = j₃ then v j₁ * v j₂ * v j₃ * v j₄ else 0) := by
      by_cases hk : k₁ = k₂
      · subst hk; simp only [Prod.mk.injEq, true_and]; split_ifs <;> ring
      · simp [hk]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsum_pair (a b : Fin N) (f : Fin N → Fin N → ℝ) :
        (∑ x : Fin N, ∑ y : Fin N, if a = x ∧ b = y then f x y else 0) = f a b := by
      have hinner (x : Fin N) :
          (∑ y : Fin N, if a = x ∧ b = y then f x y else 0) = if a = x then f x b else 0 := by
        by_cases hx : a = x <;> simp [hx]
      simp [hinner]
    have hS1 : (∑ _k₁ : Fin m, ∑ _k₂ : Fin m, ∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N,
        ∑ j₄ : Fin N, if j₁ = j₂ ∧ j₃ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
        (m : ℝ) ^ 2 * S2 ^ 2 := by
      have hinner : (∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
          if j₁ = j₂ ∧ j₃ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) = S2 ^ 2 := by
        have hstep (j₁ j₃ : Fin N) :
            (∑ j₂ : Fin N, ∑ j₄ : Fin N,
              if j₁ = j₂ ∧ j₃ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
              v j₁ ^ 2 * v j₃ ^ 2 :=
          (hsum_pair j₁ j₃ (fun j₂ j₄ ↦ v j₁ * v j₂ * v j₃ * v j₄)).trans (by ring)
        have hswap (j₁ : Fin N) :
            (∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
              if j₁ = j₂ ∧ j₃ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
              ∑ j₃ : Fin N, ∑ j₂ : Fin N, ∑ j₄ : Fin N,
                if j₁ = j₂ ∧ j₃ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0 :=
          Finset.sum_comm
        simp_rw [hswap, hstep, ← Finset.mul_sum, ← Finset.sum_mul, S2, sq]
      simp [hinner, sq]; ring
    have hdiag (k₁ k₂ : Fin m) : (∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
        if k₁ = k₂ ∧ j₁ = j₃ ∧ j₂ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
        if k₁ = k₂ then S2 ^ 2 else 0 := by
      by_cases hk : k₁ = k₂
      · simp only [hk, true_and, ite_true]
        have hpair (j₁ j₂ : Fin N) :
            (∑ j₃ : Fin N, ∑ j₄ : Fin N,
              if j₁ = j₃ ∧ j₂ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
              v j₁ ^ 2 * v j₂ ^ 2 :=
          (hsum_pair j₁ j₂ (fun j₃ j₄ ↦ v j₁ * v j₂ * v j₃ * v j₄)).trans (by ring)
        simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul, S2, sq]
      · simp [hk]
    have hdiag' (k₁ k₂ : Fin m) : (∑ j₁ : Fin N, ∑ j₂ : Fin N, ∑ j₃ : Fin N, ∑ j₄ : Fin N,
        if k₁ = k₂ ∧ j₁ = j₄ ∧ j₂ = j₃ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
        if k₁ = k₂ then S2 ^ 2 else 0 := by
      by_cases hk : k₁ = k₂
      · simp only [hk, true_and, ite_true]
        have hpair (j₁ j₂ : Fin N) :
            (∑ j₃ : Fin N, ∑ j₄ : Fin N,
              if j₁ = j₄ ∧ j₂ = j₃ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
              v j₁ ^ 2 * v j₂ ^ 2 := by
          have heq : (∑ j₃ : Fin N, ∑ j₄ : Fin N,
              if j₁ = j₄ ∧ j₂ = j₃ then v j₁ * v j₂ * v j₃ * v j₄ else 0) =
              ∑ j₃ : Fin N, ∑ j₄ : Fin N,
                if j₂ = j₃ ∧ j₁ = j₄ then v j₁ * v j₂ * v j₃ * v j₄ else 0 :=
            Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
              simp only [and_comm]
          rw [heq]
          exact (hsum_pair j₂ j₁ (fun j₃ j₄ ↦ v j₁ * v j₂ * v j₃ * v j₄)).trans (by ring)
        simp_rw [hpair, ← Finset.mul_sum, ← Finset.sum_mul, S2, sq]
      · simp [hk]
    simp_rw [hS1, hdiag, hdiag', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change ∫ x, ((m : ℝ)⁻¹ * Q x - S2) ^ 2 ∂P = 2 * S2 ^ 2 / (m : ℝ)
  have hexpand : (fun x ↦ ((m : ℝ)⁻¹ * Q x - S2) ^ 2) =
      fun x ↦ (m : ℝ)⁻¹ ^ 2 * Q x ^ 2 + (-(2 * (m : ℝ)⁻¹ * S2)) * Q x + S2 ^ 2 :=
    funext fun x ↦ by ring
  have hf1 : Integrable
      (fun x ↦ (m : ℝ)⁻¹ ^ 2 * Q x ^ 2 + (-(2 * (m : ℝ)⁻¹ * S2)) * Q x) P :=
    (hQ2_int.const_mul _).add (hQ_int.const_mul _)
  have hf2 : Integrable (fun x ↦ (m : ℝ)⁻¹ ^ 2 * Q x ^ 2) P := hQ2_int.const_mul _
  have hf3 : Integrable (fun x ↦ (-(2 * (m : ℝ)⁻¹ * S2)) * Q x) P := hQ_int.const_mul _
  rw [hexpand, integral_add hf1 (integrable_const _), integral_add hf2 hf3,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hQ2_val, hQ_val]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]; ring

/-- Canonical `m`-dimensional coordinate subspace `H_m ≤ ℝ^N` spanned by the first `m` standard
basis vectors (`m ≤ N`). -/
noncomputable def gaussianCoordSubspace (m N : ℕ) (hmN : m ≤ N) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (Set.range fun k : Fin m ↦
    EuclideanSpace.basisFun (Fin N) ℝ ⟨k.1, lt_of_lt_of_le k.2 hmN⟩)

lemma finrank_gaussianCoordSubspace (m N : ℕ) (hmN : m ≤ N) :
    Module.finrank ℝ (gaussianCoordSubspace m N hmN) = m := by
  let emb : Fin m ↪ Fin N :=
    ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hmN⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hb : Orthonormal ℝ (fun k : Fin m ↦ EuclideanSpace.basisFun (Fin N) ℝ (emb k)) :=
    (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.comp emb emb.injective
  change Module.finrank ℝ (Submodule.span ℝ
    (Set.range fun k : Fin m ↦ EuclideanSpace.basisFun (Fin N) ℝ (emb k))) = m
  rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]

/-- Normalized Gaussian compression map `x ↦ ι (1 / √m) A x` mapping `ℝ^N` into the
`m`-dimensional coordinate subspace `gaussianCoordSubspace m N hmN`. -/
noncomputable def gaussianCompressionProj (m N : ℕ) (hmN : m ≤ N)
    (A : Matrix (Fin m) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] gaussianCoordSubspace m N hmN :=
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (gaussianCoordSubspace m N hmN) := by
    rw [finrank_euclideanSpace_fin, finrank_gaussianCoordSubspace m N hmN]
  let ι : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] gaussianCoordSubspace m N hmN :=
    linearIsometryEquivOfFinrankEq hdim
  let lin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] gaussianCoordSubspace m N hmN :=
    ι.toLinearEquiv.toLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
        (((Real.sqrt m)⁻¹ • A).mulVecLin.comp
          (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap))
  lin.toContinuousLinearMap

private lemma norm_gaussianCompressionProj (m N : ℕ) (hmN : m ≤ N)
    (A : Matrix (Fin m) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖gaussianCompressionProj m N hmN A v‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : Fin N, A k j * v j) ^ 2 := by
  let hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (gaussianCoordSubspace m N hmN) := by
    rw [finrank_euclideanSpace_fin, finrank_gaussianCoordSubspace m N hmN]
  let ι : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] gaussianCoordSubspace m N hmN :=
    linearIsometryEquivOfFinrankEq hdim
  change ‖ι (WithLp.toLp 2 (((Real.sqrt m)⁻¹ • A) *ᵥ v.ofLp))‖ ^ 2 = _
  rw [ι.norm_map, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  have hterm (k : Fin m) :
      (∑ j : Fin N, (Real.sqrt m)⁻¹ * A k j * v.ofLp j) ^ 2 =
        (m : ℝ)⁻¹ * (∑ j : Fin N, A k j * v.ofLp j) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Asymptotic restricted isometry of Gaussian projections (`Remark 2.4`)**: for any fixed
dataset cardinality `n`, ambient dimensions `N m ≥ m`, datasets `pts m : Fin n → ℝ^(N m)`,
distortion `0 < δ < 1`, and i.i.d. `𝒩(0, 1)` compression matrices `A m`, the normalized Gaussian
compression `gaussianCompressionProj m (N m) _ (A m ω)` satisfies
`HasRestrictedIsometricProjection m (pts m) (gaussianCoordSubspace m (N m) _) _ δ` with
probability tending to `1` as `m → ∞`. -/
theorem tendsto_prob_hasRestrictedIsometricProjection_gaussian
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (P : ∀ m, Measure (Ω m))
    (n : ℕ) (N : ℕ → ℕ) (hN : ∀ᶠ m in Filter.atTop, m ≤ N m)
    (pts : ∀ m, Fin n → EuclideanSpace ℝ (Fin (N m))) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : ∀ m, Ω m → Matrix (Fin m) (Fin (N m)) ℝ)
    (hLaw : ∀ m k i, HasLaw (fun ω ↦ A m ω k i) (gaussianReal 0 1) (P m))
    (hIndep : ∀ m, iIndepFun (fun p : Fin m × Fin (N m) ↦ fun ω ↦ A m ω p.1 p.2) (P m)) :
    Filter.Tendsto
      (fun m ↦ if hmN : m ≤ N m then
        (P m).real {ω : Ω m | ¬ HasRestrictedIsometricProjection m (pts m)
          (gaussianCoordSubspace m (N m) hmN) (gaussianCompressionProj m (N m) hmN (A m ω)) δ}
      else 0)
      Filter.atTop (nhds 0) := by
  have hbound_top : Filter.Tendsto (fun m : ℕ ↦ (2 * (n : ℝ) ^ 2 / δ ^ 2) / (m : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_top
    (Filter.Eventually.of_forall fun m ↦ by split_ifs <;> positivity) ?_
  filter_upwards [hN, Filter.eventually_ge_atTop 1] with m hmN hm1
  rw [dite_eq_left hmN]
  by_cases hn0 : n = 0
  · subst hn0
    have hsub : {ω : Ω m | ¬ HasRestrictedIsometricProjection m (pts m)
        (gaussianCoordSubspace m (N m) hmN)
        (gaussianCompressionProj m (N m) hmN (A m ω)) δ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ hω <|
        (hasRestrictedIsometricProjection_iff m (pts m)
          (gaussianCoordSubspace m (N m) hmN)
          (gaussianCompressionProj m (N m) hmN (A m ω)) δ).mpr
          ⟨finrank_gaussianCoordSubspace m (N m) hmN, hδ0, hδ1, fun i ↦ Fin.elim0 i⟩
    rw [hsub, measureReal_empty]; positivity
  have hm_pos : 0 < m := hm1
  have _ : IsProbabilityMeasure (P m) :=
    (hLaw m ⟨0, hm_pos⟩ ⟨0, lt_of_lt_of_le hm_pos hmN⟩).isProbabilityMeasure
  let bad : Fin n × Fin n → Set (Ω m) := fun p ↦
    {ω : Ω m | ¬ ((1 - δ) * dist (pts m p.1) (pts m p.2) ≤
        dist (gaussianCompressionProj m (N m) hmN (A m ω) (pts m p.1))
          (gaussianCompressionProj m (N m) hmN (A m ω) (pts m p.2)) ∧
      dist (gaussianCompressionProj m (N m) hmN (A m ω) (pts m p.1))
          (gaussianCompressionProj m (N m) hmN (A m ω) (pts m p.2)) ≤
        (1 + δ) * dist (pts m p.1) (pts m p.2))}
  have hsub : {ω : Ω m | ¬ HasRestrictedIsometricProjection m (pts m)
      (gaussianCoordSubspace m (N m) hmN) (gaussianCompressionProj m (N m) hmN (A m ω)) δ} ⊆
      ⋃ p : Fin n × Fin n, bad p := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, bad, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    exact hω <| (hasRestrictedIsometricProjection_iff m (pts m)
      (gaussianCoordSubspace m (N m) hmN) (gaussianCompressionProj m (N m) hmN (A m ω)) δ).mpr
      ⟨finrank_gaussianCoordSubspace m (N m) hmN, hδ0, hδ1, fun i j ↦ hnot (i, j)⟩
  have hbad_le (p : Fin n × Fin n) : (P m).real (bad p) ≤ (2 / δ ^ 2) / (m : ℝ) := by
    by_cases hdist0 : pts m p.1 = pts m p.2
    · have hbe : bad p = ∅ := by ext ω; simp [bad, hdist0]
      rw [hbe, measureReal_empty]; positivity
    · let v : EuclideanSpace ℝ (Fin (N m)) := pts m p.1 - pts m p.2
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdist0)
      let f : Ω m → ℝ := fun ω ↦ ((m : ℝ)⁻¹ * ∑ k : Fin m,
        (∑ j : Fin (N m), A m ω k j * v j) ^ 2 - ∑ j : Fin (N m), v j ^ 2) ^ 2
      have hbad_sub : bad p ⊆ {ω : Ω m | (δ * ‖v‖ ^ 2) ^ 2 ≤ f ω} := by
        intro ω hω; simp only [bad, Set.mem_ofPred_eq] at hω ⊢
        by_contra hlt; push Not at hlt
        have hf_lt : -(δ * ‖v‖ ^ 2) < ((m : ℝ)⁻¹ * ∑ k : Fin m,
            (∑ j : Fin (N m), A m ω k j * v j) ^ 2 - ∑ j : Fin (N m), v j ^ 2) ∧
            ((m : ℝ)⁻¹ * ∑ k : Fin m, (∑ j : Fin (N m), A m ω k j * v j) ^ 2 -
              ∑ j : Fin (N m), v j ^ 2) < δ * ‖v‖ ^ 2 :=
          abs_lt_of_sq_lt_sq' hlt (mul_nonneg hδ0.le (sq_nonneg _))
        have hv_sq : ∑ j : Fin (N m), v j ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hv_sq, ← norm_gaussianCompressionProj m (N m) hmN (A m ω) v] at hf_lt
        have hlo : (1 - δ) * ‖v‖ ≤ ‖gaussianCompressionProj m (N m) hmN (A m ω) v‖ := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
          have : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith
          nlinarith [sq_nonneg ‖v‖, hf_lt.1]
        have hhi : ‖gaussianCompressionProj m (N m) hmN (A m ω) v‖ ≤ (1 + δ) * ‖v‖ := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) (norm_nonneg _)) ?_
          have : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖v‖, hf_lt.2]
        exact hω (by simpa only [dist_eq_norm, ← map_sub, v] using ⟨hlo, hhi⟩)
      obtain ⟨hQ_int, hQ2_int⟩ := integrable_quad_mulVec_and_sq (A m) (hLaw m) (hIndep m) v
      have hf_int : Integrable f (P m) := by
        have hf_eq : f = fun ω ↦ (m : ℝ)⁻¹ ^ 2 *
            (∑ k : Fin m, (∑ j : Fin (N m), A m ω k j * v j) ^ 2) ^ 2 +
            (-(2 * (m : ℝ)⁻¹ * (∑ j : Fin (N m), v j ^ 2))) *
              (∑ k : Fin m, (∑ j : Fin (N m), A m ω k j * v j) ^ 2) +
            (∑ j : Fin (N m), v j ^ 2) ^ 2 := by ext ω; dsimp [f]; ring
        rw [hf_eq]
        exact ((hQ2_int.const_mul _).add (hQ_int.const_mul _)).add (integrable_const _)
      have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ sq_nonneg _) hf_int ((δ * ‖v‖ ^ 2) ^ 2)
      have hv_sq : ∑ j : Fin (N m), v j ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      have h_int_val : ∫ ω, f ω ∂(P m) = 2 * ‖v‖ ^ 4 / (m : ℝ) := by
        simpa only [f, hv_sq, show (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 by ring] using
          integral_sq_sub_norm_sq_mulVec_normalized hm_pos (A m) (hLaw m) (hIndep m) v
      have hmeas_le :
          (P m).real {ω : Ω m | (δ * ‖v‖ ^ 2) ^ 2 ≤ f ω} ≤ (2 / δ ^ 2) / (m : ℝ) := by
        have hdiv : (P m).real {ω : Ω m | (δ * ‖v‖ ^ 2) ^ 2 ≤ f ω} ≤
            (2 * ‖v‖ ^ 4 / (m : ℝ)) / (δ * ‖v‖ ^ 2) ^ 2 :=
          (le_div_iff₀' (by positivity)).mpr (h_int_val ▸ hmark)
        refine hdiv.trans_eq ?_
        have hv0 : ‖v‖ ≠ 0 := hv_pos.ne'
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        field_simp [hv0, hm0, hδ0.ne']
      exact (measureReal_mono hbad_sub).trans hmeas_le
  calc (P m).real {ω : Ω m | ¬ HasRestrictedIsometricProjection m (pts m)
        (gaussianCoordSubspace m (N m) hmN) (gaussianCompressionProj m (N m) hmN (A m ω)) δ}
      ≤ (P m).real (⋃ p : Fin n × Fin n, bad p) := measureReal_mono hsub
    _ ≤ ∑ p : Fin n × Fin n, (P m).real (bad p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin n × Fin n, (2 / δ ^ 2) / (m : ℝ) := Finset.sum_le_sum fun p _ ↦ hbad_le p
    _ = (2 * (n : ℝ) ^ 2 / δ ^ 2) / (m : ℝ) := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]; ring

/-- **Asymptotic extended restricted isometry property into `ℝ^m` (`Remark 2.4`)**: under the
same hypotheses as `tendsto_prob_hasRestrictedIsometricProjection_gaussian`, the normalized
Gaussian compression admits an extended restricted isometric embedding into flat Euclidean space
`ℝ^m` with distortion multiplier `C = 1` with probability tending to `1` as `m → ∞`. -/
theorem tendsto_prob_hasExtendedRestrictedIsometricProperty_euclideanSpace_gaussian
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (P : ∀ m, Measure (Ω m))
    (n : ℕ) (N : ℕ → ℕ) (hN : ∀ᶠ m in Filter.atTop, m ≤ N m)
    (pts : ∀ m, Fin n → EuclideanSpace ℝ (Fin (N m))) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : ∀ m, Ω m → Matrix (Fin m) (Fin (N m)) ℝ)
    (hLaw : ∀ m k i, HasLaw (fun ω ↦ A m ω k i) (gaussianReal 0 1) (P m))
    (hIndep : ∀ m, iIndepFun (fun p : Fin m × Fin (N m) ↦ fun ω ↦ A m ω p.1 p.2) (P m)) :
    Filter.Tendsto
      (fun m ↦ if hmN : m ≤ N m then
        (P m).real {ω : Ω m | ¬ HasExtendedRestrictedIsometricProperty (𝓡 m)
          (EuclideanSpace ℝ (Fin m)) (pts m) (gaussianCoordSubspace m (N m) hmN)
          (gaussianCompressionProj m (N m) hmN (A m ω)) 1 δ}
      else 0)
      Filter.atTop (nhds 0) := by
  have hrip := tendsto_prob_hasRestrictedIsometricProjection_gaussian P n N hN pts hδ0 hδ1 A
    hLaw hIndep
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrip
    (Filter.Eventually.of_forall fun m ↦ by split_ifs <;> positivity) ?_
  filter_upwards [hN, Filter.eventually_ge_atTop 1] with m hmN hm1
  have _ : IsProbabilityMeasure (P m) :=
    (hLaw m ⟨0, hm1⟩ ⟨0, lt_of_lt_of_le hm1 hmN⟩).isProbabilityMeasure
  rw [dite_eq_left hmN, dite_eq_left hmN]
  refine measureReal_mono fun ω hω hrip' ↦ hω ?_
  exact euclideanSpace_satisfies_extendedRIP m n (N m) (pts m)
    (gaussianCoordSubspace m (N m) hmN) (gaussianCompressionProj m (N m) hmN (A m ω)) δ hrip'

end GaussianAsymptotics

end Papers.arxiv_2405_06200
