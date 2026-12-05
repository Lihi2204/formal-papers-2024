module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Ram Iyer, A. Alexandre
   Trindade, "On the use of the M-quantiles for outlier detection in multivariate data",
   arXiv:2401.01628, https://arxiv.org/abs/2401.01628. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Multivariate.GaussianMixtureMode.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Multivariate M-Quantiles and the K-Transform

Canonical definitions and basic properties for Sajal Chakroborty, Ram Iyer, and A. Alexandre
Trindade, *On the use of the M-quantiles for outlier detection in multivariate data*
(`arXiv:2401.01628`), formalized on `EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`,
`ProbabilityTheory.genInvCdf`, `TauCeti.fenchelConjugate`, and
`TauCeti.Probability.multivariateGaussianPDFReal`.

## Main declarations

- `Papers.arxiv_2401_01628.signedCdf`, `Papers.arxiv_2401_01628.symmetricQuantile`:
  signed cumulative distribution function `F̄(x) = 2 F(x) - 1` and center-outward quantile
  function via `ProbabilityTheory.genInvCdf`.
- `Papers.arxiv_2401_01628.kFunction`, `Papers.arxiv_2401_01628.kTransform`,
  `Papers.arxiv_2401_01628.kConjugate`: Koltchinskii's K-function, K-transform, and
  `EReal`-valued Fenchel conjugate via `TauCeti.fenchelConjugate` on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2401_01628.geomQuantileObj`,
  `Papers.arxiv_2401_01628.empiricalGeomQuantileObj`: population and empirical geometric
  quantile objective functions.
- `Papers.arxiv_2401_01628.IsBoundedPdf`, `Papers.arxiv_2401_01628.pdfMeasure`:
  essentially bounded probability density functions on `EuclideanSpace ℝ (Fin d)` and their
  associated probability measures.
- `Papers.arxiv_2401_01628.singularKernelIntegral`, `Papers.arxiv_2401_01628.polyLaplacian`,
  `Papers.arxiv_2401_01628.polyLaplacianCoeff`,
  `Papers.arxiv_2401_01628.truePolyLaplacianCoeff`,
  `Papers.arxiv_2401_01628.paperAlphaCoeff`, `Papers.arxiv_2401_01628.trueAlphaCoeff`:
  Riesz-type singular kernel integrals, iterated poly-Laplacians, and the dimensional constants
  in the poly-Laplacian identities.
- `Papers.arxiv_2401_01628.mmSurrogate`, `Papers.arxiv_2401_01628.mmUpdate`: MM algorithm
  surrogate objective and iterative update step, with majorization inequalities.
- `Papers.arxiv_2401_01628.unitDiskUniformDensity`, `Papers.arxiv_2401_01628.bananaDensity`:
  two-dimensional benchmark densities from the zoom-in analysis (using
  `TauCeti.Probability.weightedGaussianMixtureReal` / `multivariateGaussianPDFReal`).

## Source correspondence

- `Main.tex` (`arXiv:2401.01628`), Section 1 (eqs. `1.1`–`1.4`),
  Section 2 (eqs. `eq: Integral transform`–`eq:M-quantile`), Section 3 (`eq: F(s)`,
  `eqn: Theorem`, `eqn: Corollary 1.1`), Section 4 (`eq:main equation` and banana mixture), and
  Appendix A (`eqn: MM 1.2` and iterative update).

## Formalization notes

None in the definitions below; see `README.md#formalization-notes` and `PolyLaplacian.lean`
regarding the omitted `(2j - 3)!!` double factorial in `polyLaplacianCoeff` (`Main.tex:684`)
and both the `(-1)^(N-1)` vs `(-1)^N` sign and omitted `(d - 4)!!` factor in `paperAlphaCoeff`
(`Main.tex:698`).
-/

public section

namespace Papers.arxiv_2401_01628

open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace BigOperators Laplacian

/-- Univariate signed cumulative distribution function `F̄(x) = 2 F(x) - 1` associated with a
cumulative distribution function `F : ℝ → ℝ`. -/
def signedCdf (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * F x - 1

/-- Unfolding lemma for `signedCdf`. -/
theorem signedCdf_def (F : ℝ → ℝ) (x : ℝ) : signedCdf F x = 2 * F x - 1 := by
  rfl

/-- Univariate center-outward quantile `Q̄(s) = inf {x : F̄(x) ≥ s}` for `s ∈ [-1, 1]`
(`Main.tex:213`, eq. (2)), expressed via `ProbabilityTheory.genInvCdf`. -/
noncomputable def symmetricQuantile (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf (signedCdf F) s

/-- Unfolding lemma for `symmetricQuantile`. -/
theorem symmetricQuantile_def (F : ℝ → ℝ) (s : ℝ) :
    symmetricQuantile F s = ProbabilityTheory.genInvCdf (signedCdf F) s := by
  rfl

/-- The Koltchinskii function (K-function) `f_μ(s) = ∫ x, (‖x - s‖ - ‖x‖) ∂μ` of a measure `μ`
on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def kFunction {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, (‖x - s‖ - ‖x‖) ∂μ

/-- Unfolding lemma for `kFunction`. -/
theorem kFunction_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) :
    kFunction μ s = ∫ x, (‖x - s‖ - ‖x‖) ∂μ := by
  rfl

/-- The K-function integrand `x ↦ ‖x - s‖ - ‖x‖` is bounded in norm by `‖s‖`. -/
private lemma norm_norm_sub_norm_le {E : Type*} [SeminormedAddCommGroup E] (x s : E) :
    ‖‖x - s‖ - ‖x‖‖ ≤ ‖s‖ := by
  rw [Real.norm_eq_abs]
  simpa only [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - s) x

/-- For any probability measure `μ`, the K-function integrand is `μ`-integrable. -/
theorem integrable_kFunction_integrand {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - s‖ - ‖x‖) μ := by
  refine Integrable.mono' (integrable_const ‖s‖) ?_
    (ae_of_all _ (fun x ↦ norm_norm_sub_norm_le x s))
  exact ((continuous_id.sub continuous_const).norm.sub continuous_norm).aestronglyMeasurable

/-- The K-function vanishes at the origin: `f_μ(0) = 0`. -/
@[simp]
theorem kFunction_zero {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    kFunction μ 0 = 0 := by
  simp [kFunction_def]

/-- For any probability measure `μ`, the K-function `f_μ` is convex on `ℝ^d`. -/
theorem convexOn_kFunction {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    ConvexOn ℝ Set.univ (kFunction μ) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x - (a • s + b • t)‖ - ‖x‖ ≤ a * (‖x - s‖ - ‖x‖) + b * (‖x - t‖ - ‖x‖) := by
    intro x
    have hx : x - (a • s + b • t) = a • (x - s) + b • (x - t) := by
      calc
        x - (a • s + b • t) = (1 : ℝ) • x - (a • s + b • t) := by rw [one_smul]
        _ = (a + b) • x - (a • s + b • t) := by rw [hab]
        _ = a • (x - s) + b • (x - t) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    calc
      ‖x - (a • s + b • t)‖ - ‖x‖ = ‖a • (x - s) + b • (x - t)‖ - (a + b) * ‖x‖ := by
        rw [hx, hab, one_mul]
      _ ≤ ‖a • (x - s)‖ + ‖b • (x - t)‖ - (a + b) * ‖x‖ := by
        gcongr
        exact norm_add_le _ _
      _ = a * ‖x - s‖ + b * ‖x - t‖ - (a + b) * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * (‖x - s‖ - ‖x‖) + b * (‖x - t‖ - ‖x‖) := by ring
  have hint1 := integrable_kFunction_integrand μ (a • s + b • t)
  have hint2 := ((integrable_kFunction_integrand μ s).const_mul a).add
    ((integrable_kFunction_integrand μ t).const_mul b)
  calc
    kFunction μ (a • s + b • t) = ∫ x, (‖x - (a • s + b • t)‖ - ‖x‖) ∂μ := rfl
    _ ≤ ∫ x, (a * (‖x - s‖ - ‖x‖) + b * (‖x - t‖ - ‖x‖)) ∂μ :=
      integral_mono hint1 hint2 hpt
    _ = a * kFunction μ s + b * kFunction μ t := by
      rw [integral_add ((integrable_kFunction_integrand μ s).const_mul a)
        ((integrable_kFunction_integrand μ t).const_mul b),
        integral_const_mul, integral_const_mul]
      rfl

/-- The Koltchinskii transform (K-transform) `T_μ(s) = ∫ x, ‖s - x‖⁻¹ • (s - x) ∂μ`. -/
noncomputable def kTransform {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, ‖s - x‖⁻¹ • (s - x) ∂μ

/-- Unfolding lemma for `kTransform`. -/
theorem kTransform_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d)) :
    kTransform μ s = ∫ x, ‖s - x‖⁻¹ • (s - x) ∂μ := by
  rfl

/-- The K-transform always maps into the closed unit ball `‖T_μ(s)‖ ≤ 1`. -/
theorem norm_kTransform_le_one {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (s : EuclideanSpace ℝ (Fin d)) :
    ‖kTransform μ s‖ ≤ 1 := by
  rw [kTransform_def]
  calc
    ‖∫ x, ‖s - x‖⁻¹ • (s - x) ∂μ‖ ≤ ∫ x, ‖‖s - x‖⁻¹ • (s - x)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const 1)
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      by_cases h : ‖s - x‖ = 0
      · simp [h]
      · rw [inv_mul_cancel₀ h]
    _ = 1 := by simp

/-- The Fenchel conjugate `f_μ^*(v) = sup_{s ∈ ℝ^d} (⟪s, v⟫ - f_μ(s))` of the K-function,
defined in `EReal` via `TauCeti.fenchelConjugate` (`Main.tex:314, 461`, eq. (10)).
-/
noncomputable def kConjugate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fun s ↦ (kFunction μ s : EReal)) v

/-- Unfolding lemma for `kConjugate`. -/
theorem kConjugate_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    kConjugate μ v = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun s ↦ (kFunction μ s : EReal)) v := by
  rfl

/-- Population geometric quantile objective function `E[‖X - s‖ + ⟪v, X - s⟫ - ‖X‖ - ⟪v, X⟫]`. -/
noncomputable def geomQuantileObj {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, (‖x - s‖ + ⟪v, x - s⟫_ℝ - ‖x‖ - ⟪v, x⟫_ℝ) ∂μ

/-- Unfolding lemma for `geomQuantileObj`. -/
theorem geomQuantileObj_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v s : EuclideanSpace ℝ (Fin d)) :
    geomQuantileObj μ v s = ∫ x, (‖x - s‖ + ⟪v, x - s⟫_ℝ - ‖x‖ - ⟪v, x⟫_ℝ) ∂μ := by
  rfl

/-- For any probability measure `μ`, `geomQuantileObj μ v s = kFunction μ s - ⟪v, s⟫`. -/
theorem geomQuantileObj_eq_kFunction_sub {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s : EuclideanSpace ℝ (Fin d)) :
    geomQuantileObj μ v s = kFunction μ s - ⟪v, s⟫_ℝ := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x - s‖ + ⟪v, x - s⟫_ℝ - ‖x‖ - ⟪v, x⟫_ℝ = (‖x - s‖ - ‖x‖) - ⟪v, s⟫_ℝ := by
    intro x
    rw [inner_sub_right]
    ring
  simp_rw [geomQuantileObj_def, hpt]
  rw [integral_sub (integrable_kFunction_integrand μ s) (integrable_const _)]
  simp [kFunction_def]

/-- Empirical geometric quantile objective on a finite sample `x : Fin n → ℝ^d`. -/
noncomputable def empiricalGeomQuantileObj {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (v s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (‖x i - s‖ + ⟪v, x i - s⟫_ℝ - ‖x i‖ - ⟪v, x i⟫_ℝ)

/-- Unfolding lemma for `empiricalGeomQuantileObj`. -/
theorem empiricalGeomQuantileObj_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (v s : EuclideanSpace ℝ (Fin d)) :
    empiricalGeomQuantileObj x v s =
      (n : ℝ)⁻¹ * ∑ i, (‖x i - s‖ + ⟪v, x i - s⟫_ℝ - ‖x i‖ - ⟪v, x i⟫_ℝ) := by
  rfl

/-- An essentially bounded probability density function `ρ : EuclideanSpace ℝ (Fin d) → ℝ` with
respect to Lebesgue measure `volume`. -/
structure IsBoundedPdf (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable ρ volume
  nonneg : ∀ᵐ x, 0 ≤ ρ x
  bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x, ρ x ≤ M
  integral_eq_one : ∫ x, ρ x = 1

/-- A bounded PDF is Lebesgue-integrable. -/
theorem IsBoundedPdf.integrable {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) : Integrable ρ volume := by
  by_contra hnot
  have hzero : ∫ x, ρ x = 0 := integral_undef hnot
  linarith [hρ.integral_eq_one]

/-- The probability measure `μ(dx) = ρ(x) dx` induced by a bounded PDF `ρ`. -/
noncomputable def pdfMeasure (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))

/-- Unfolding lemma for `pdfMeasure`. -/
theorem pdfMeasure_def (d : ℕ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdfMeasure d ρ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  rfl

/-- A bounded PDF induces a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsBoundedPdf.isProbabilityMeasure {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) : IsProbabilityMeasure (pdfMeasure d ρ) := by
  refine ⟨?_⟩
  rw [pdfMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : (∫⁻ x, ENNReal.ofReal (ρ x)) = ENNReal.ofReal (∫ x, ρ x) :=
    (ofReal_integral_eq_lintegral_ofReal hρ.integrable hρ.nonneg).symm
  rw [h1, hρ.integral_eq_one, ENNReal.ofReal_one]

/-- Integration against `pdfMeasure d ρ` equals Lebesgue integration against `ρ`. -/
theorem IsBoundedPdf.integral_pdfMeasure {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, g x ∂(pdfMeasure d ρ) = ∫ x, ρ x • g x := by
  rw [pdfMeasure_def]
  have hmeas : AEMeasurable (fun x ↦ Real.toNNReal (ρ x)) volume :=
    hρ.aestronglyMeasurable.aemeasurable.real_toNNReal
  have hwd : (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
      volume.withDensity fun x ↦ ((Real.toNNReal (ρ x) : NNReal) : ENNReal) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hρ.nonneg] with x hx
    rw [ENNReal.ofReal_eq_coe_nnreal hx]
    congr 1
    ext
    simp [Real.coe_toNNReal _ hx]
  rw [hwd, integral_withDensity_eq_integral_smul₀ hmeas g]
  refine integral_congr_ae ?_
  filter_upwards [hρ.nonneg] with x hx
  rw [NNReal.smul_def, Real.coe_toNNReal _ hx]

/-- The singular kernel integral `G_k(ρ, s) = ∫ x, (‖s - x‖ ^ k)⁻¹ * ρ(x) dx`. -/
noncomputable def singularKernelIntegral {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, (‖s - x‖ ^ k)⁻¹ * ρ x

/-- Unfolding lemma for `singularKernelIntegral`. -/
theorem singularKernelIntegral_def {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (s : EuclideanSpace ℝ (Fin d)) :
    singularKernelIntegral ρ k s = ∫ x, (‖s - x‖ ^ k)⁻¹ * ρ x := by
  rfl

/-- At `k = 0`, `G_0(ρ, s) = 1` for any bounded PDF `ρ`. -/
@[simp]
theorem singularKernelIntegral_zero {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsBoundedPdf d ρ) (s : EuclideanSpace ℝ (Fin d)) :
    singularKernelIntegral ρ 0 s = 1 := by
  simp [singularKernelIntegral_def, hρ.integral_eq_one]

/-- Iterated poly-Laplacian `Δ^j f` defined inductively by `Δ^0 f = f` and
`Δ^(j+1) f = Δ (Δ^j f)`. -/
noncomputable def polyLaplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ℕ → (E → ℝ) → (E → ℝ)
  | 0, f => f
  | j + 1, f => Δ (polyLaplacian j f)

@[simp]
theorem polyLaplacian_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) : polyLaplacian 0 f = f := by
  rfl

@[simp]
theorem polyLaplacian_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) (f : E → ℝ) :
    polyLaplacian (j + 1) f = Δ (polyLaplacian j f) := by
  rfl

/-- Scalar coefficient `(-1)^(j+1) * ∏_{m=1}^j (d - 2m + 1)` as literally written in
Theorem 3.6 (`Main.tex:684`). -/
def polyLaplacianCoeff (d j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j + 1) * ∏ m ∈ Finset.Icc 1 j, ((d : ℝ) - 2 * (m : ℝ) + 1)

/-- Unfolding lemma for `polyLaplacianCoeff`. -/
theorem polyLaplacianCoeff_def (d j : ℕ) :
    polyLaplacianCoeff d j =
      (-1 : ℝ) ^ (j + 1) * ∏ m ∈ Finset.Icc 1 j, ((d : ℝ) - 2 * (m : ℝ) + 1) := by
  rfl

/-- Recurrence `polyLaplacianCoeff d (j + 1) = polyLaplacianCoeff d j * (-(d - 2j - 1))`. -/
theorem polyLaplacianCoeff_succ (d j : ℕ) :
    polyLaplacianCoeff d (j + 1) =
      polyLaplacianCoeff d j * (-((d : ℝ) - 2 * (j : ℝ) - 1)) := by
  simp only [polyLaplacianCoeff_def]
  have hprod : ∏ m ∈ Finset.Icc 1 (j + 1), ((d : ℝ) - 2 * (m : ℝ) + 1) =
      (∏ m ∈ Finset.Icc 1 j, ((d : ℝ) - 2 * (m : ℝ) + 1)) *
        ((d : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) + 1) := by
    have h1 : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, Finset.prod_insert (by simp)]
    ring
  rw [hprod, pow_succ]
  push_cast
  ring

/-- Corrected scalar coefficient `(-1)^(j+1) * (∏_{m=1}^{j-1} (2m - 1)) * ∏_{m=1}^j (d - 2m + 1)`
in the poly-Laplacian identity `Δ^j f_μ(s) = truePolyLaplacianCoeff d j * G_{2j-1}(ρ, s)`.
This includes the `(2j - 3)!!` factor omitted in `Main.tex:684`, which equals `1` for
`j ∈ {1, 2}` (hence all odd `d ∈ {3, 5}`) and exceeds `1` for `j ≥ 3` (`d ≥ 7`). -/
def truePolyLaplacianCoeff (d j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j + 1) * (∏ m ∈ Finset.Icc 1 (j - 1), (2 * (m : ℝ) - 1)) *
    ∏ m ∈ Finset.Icc 1 j, ((d : ℝ) - 2 * (m : ℝ) + 1)

/-- Unfolding lemma for `truePolyLaplacianCoeff`. -/
theorem truePolyLaplacianCoeff_def (d j : ℕ) :
    truePolyLaplacianCoeff d j =
      (-1 : ℝ) ^ (j + 1) * (∏ m ∈ Finset.Icc 1 (j - 1), (2 * (m : ℝ) - 1)) *
        ∏ m ∈ Finset.Icc 1 j, ((d : ℝ) - 2 * (m : ℝ) + 1) := by
  rfl

/-- Relation `truePolyLaplacianCoeff d j = (2j - 3)!! * polyLaplacianCoeff d j`. -/
theorem truePolyLaplacianCoeff_eq_mul_polyLaplacianCoeff (d j : ℕ) :
    truePolyLaplacianCoeff d j =
      (∏ m ∈ Finset.Icc 1 (j - 1), (2 * (m : ℝ) - 1)) * polyLaplacianCoeff d j := by
  simp only [truePolyLaplacianCoeff_def, polyLaplacianCoeff_def]
  ring

/-- Base value `truePolyLaplacianCoeff d 1 = d - 1`. -/
theorem truePolyLaplacianCoeff_one (d : ℕ) :
    truePolyLaplacianCoeff d 1 = (d : ℝ) - 1 := by
  simp [truePolyLaplacianCoeff_def]
  ring

/-- For `j ≤ 2` (in particular for all `1 ≤ j ≤ (d - 1)/2` when `d ∈ {3, 5}`),
`truePolyLaplacianCoeff d j = polyLaplacianCoeff d j`. -/
theorem truePolyLaplacianCoeff_eq_polyLaplacianCoeff_of_le_two (d : ℕ) {j : ℕ} (hj : j ≤ 2) :
    truePolyLaplacianCoeff d j = polyLaplacianCoeff d j := by
  rw [truePolyLaplacianCoeff_eq_mul_polyLaplacianCoeff]
  have hj1 : j - 1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with h0 | h1
  · simp [h0]
  · simp [h1]
    norm_num

/-- Recurrence `truePolyLaplacianCoeff d (j + 1)` from `truePolyLaplacianCoeff d j` (`1 ≤ j`). -/
theorem truePolyLaplacianCoeff_succ (d : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    truePolyLaplacianCoeff d (j + 1) =
      truePolyLaplacianCoeff d j * (-((2 * (j : ℝ) - 1) * ((d : ℝ) - 2 * (j : ℝ) - 1))) := by
  rw [truePolyLaplacianCoeff_eq_mul_polyLaplacianCoeff,
    truePolyLaplacianCoeff_eq_mul_polyLaplacianCoeff, polyLaplacianCoeff_succ]
  have h1 : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : j ∉ Finset.Icc 1 (j - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [Nat.add_sub_cancel, h1, Finset.prod_insert hnot]
  ring

/-- For odd `d` and `j ≤ (d - 1) / 2`, `polyLaplacianCoeff d j` is nonzero. -/
theorem polyLaplacianCoeff_ne_zero {d j : ℕ} (hd : Odd d) (hj : j ≤ (d - 1) / 2) :
    polyLaplacianCoeff d j ≠ 0 := by
  rw [polyLaplacianCoeff_def]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  rw [Finset.mem_Icc] at hm
  rcases hd with ⟨k, rfl⟩
  have hmk : m ≤ k := by omega
  have hpos : (0 : ℝ) < (2 * (k : ℝ) + 1 : ℝ) - 2 * (m : ℝ) + 1 := by
    have hmle : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    linarith
  push_cast
  linarith

/-- For odd `d` and `j ≤ (d - 1) / 2`, `truePolyLaplacianCoeff d j` is nonzero. -/
theorem truePolyLaplacianCoeff_ne_zero {d j : ℕ} (hd : Odd d) (hj : j ≤ (d - 1) / 2) :
    truePolyLaplacianCoeff d j ≠ 0 := by
  rw [truePolyLaplacianCoeff_eq_mul_polyLaplacianCoeff]
  refine mul_ne_zero ?_ (polyLaplacianCoeff_ne_zero hd hj)
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
  linarith

/-- Explicit discrepancy at `d = 7, j = 3`: `truePolyLaplacianCoeff 7 3 = 144`. -/
theorem truePolyLaplacianCoeff_seven_three : truePolyLaplacianCoeff 7 3 = 144 := by
  norm_num [truePolyLaplacianCoeff_def, Finset.prod_Icc_succ_top]

/-- Explicit literal formula value at `d = 7, j = 3`: `polyLaplacianCoeff 7 3 = 48`. -/
theorem polyLaplacianCoeff_seven_three : polyLaplacianCoeff 7 3 = 48 := by
  norm_num [polyLaplacianCoeff_def, Finset.prod_Icc_succ_top]

/-- Constant `α` stated in Corollary 1 (`corollary 1`, `Main.tex:698`), combining the sign
`(-1)^(N-1)` with the incomplete product from Theorem 3.6. -/
noncomputable def paperAlphaCoeff (d : ℕ) : ℝ :=
  let N := (d - 1) / 2
  (-1 : ℝ) ^ (N - 1) * (∏ m ∈ Finset.Icc 1 N, ((d : ℝ) - 2 * (m : ℝ) + 1)) *
    (d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Unfolding lemma for `paperAlphaCoeff`. -/
theorem paperAlphaCoeff_def (d : ℕ) :
    paperAlphaCoeff d =
      let N := (d - 1) / 2
      (-1 : ℝ) ^ (N - 1) * (∏ m ∈ Finset.Icc 1 N, ((d : ℝ) - 2 * (m : ℝ) + 1)) *
        (d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rfl

/-- Corrected constant `α_true` in Corollary 1 (`corollary 1`, `Main.tex:695`), with both the
true sign `(-1)^N` (from `Δ (G_d ⋆ ρ) = -ρ` for the positive fundamental solution `G_d`) and the
missing double factorial `(d - 4)!! = ∏_{m=1}^{N-1} (2m - 1)` from Theorem 3.6. -/
noncomputable def trueAlphaCoeff (d : ℕ) : ℝ :=
  let N := (d - 1) / 2
  (-1 : ℝ) ^ N * (∏ m ∈ Finset.Icc 1 (N - 1), (2 * (m : ℝ) - 1)) *
    (∏ m ∈ Finset.Icc 1 N, ((d : ℝ) - 2 * (m : ℝ) + 1)) *
    (d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Unfolding lemma for `trueAlphaCoeff`. -/
theorem trueAlphaCoeff_def (d : ℕ) :
    trueAlphaCoeff d =
      let N := (d - 1) / 2
      (-1 : ℝ) ^ N * (∏ m ∈ Finset.Icc 1 (N - 1), (2 * (m : ℝ) - 1)) *
        (∏ m ∈ Finset.Icc 1 N, ((d : ℝ) - 2 * (m : ℝ) + 1)) *
        (d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  rfl

/-- General relation between `trueAlphaCoeff d` and `paperAlphaCoeff d` for `d ≥ 3`:
`trueAlphaCoeff d = -((d - 4)!!) * paperAlphaCoeff d`. -/
theorem trueAlphaCoeff_eq_neg_mul_paperAlphaCoeff {d : ℕ} (hd : 3 ≤ d) :
    trueAlphaCoeff d =
      -(∏ m ∈ Finset.Icc 1 ((d - 1) / 2 - 1), (2 * (m : ℝ) - 1)) * paperAlphaCoeff d := by
  have hN : 1 ≤ (d - 1) / 2 := by omega
  have hpow : (-1 : ℝ) ^ ((d - 1) / 2) = -((-1 : ℝ) ^ ((d - 1) / 2 - 1)) := by
    have hsplit : (d - 1) / 2 = ((d - 1) / 2 - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    ring
  simp only [trueAlphaCoeff_def, paperAlphaCoeff_def]
  rw [hpow]
  ring

/-- For `d ∈ {3, 4, 5}`, `(d - 4)!! = 1` so `trueAlphaCoeff d = -paperAlphaCoeff d`. -/
theorem trueAlphaCoeff_eq_neg_paperAlphaCoeff_of_le_five {d : ℕ} (hd3 : 3 ≤ d) (hd5 : d ≤ 5) :
    trueAlphaCoeff d = -paperAlphaCoeff d := by
  rw [trueAlphaCoeff_eq_neg_mul_paperAlphaCoeff hd3]
  have hN1 : (d - 1) / 2 - 1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN1 with h0 | h1
  · simp [h0]
  · simp [h1]
    ring

/-- Factorization of `trueAlphaCoeff d` through `truePolyLaplacianCoeff d ((d - 1) / 2)` and the
inverse Newtonian kernel normalization constant. -/
theorem trueAlphaCoeff_eq_neg_truePolyLaplacianCoeff_mul (d : ℕ) :
    trueAlphaCoeff d =
      -(truePolyLaplacianCoeff d ((d - 1) / 2)) *
        ((d : ℝ) * ((d : ℝ) - 2) * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  have hpow : (-1 : ℝ) ^ ((d - 1) / 2) = -((-1 : ℝ) ^ ((d - 1) / 2 + 1)) := by
    rw [pow_succ]
    ring
  simp only [trueAlphaCoeff_def, truePolyLaplacianCoeff_def]
  rw [hpow]
  ring

/-- For every odd `d ≥ 3`, `paperAlphaCoeff d` is nonzero. -/
theorem paperAlphaCoeff_ne_zero {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d) :
    paperAlphaCoeff d ≠ 0 := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hprod : ∏ m ∈ Finset.Icc 1 ((d - 1) / 2), ((d : ℝ) - 2 * (m : ℝ) + 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    rw [Finset.mem_Icc] at hm
    rcases hd_odd with ⟨k, rfl⟩
    have hmk : m ≤ k := by omega
    have hm_real : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    push_cast
    linarith
  have hgam : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  simp only [paperAlphaCoeff_def]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by norm_num)) hprod) (by linarith)) (by linarith)) hpi) hgam

/-- For every odd `d ≥ 3`, `trueAlphaCoeff d` is nonzero. -/
theorem trueAlphaCoeff_ne_zero {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d) :
    trueAlphaCoeff d ≠ 0 := by
  rw [trueAlphaCoeff_eq_neg_mul_paperAlphaCoeff hd]
  refine mul_ne_zero (neg_ne_zero.mpr ?_) (paperAlphaCoeff_ne_zero hd_odd hd)
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
  linarith

/-- For every odd `d ≥ 3`, `trueAlphaCoeff d ≠ paperAlphaCoeff d` (in fact they have opposite
nonzero signs). -/
theorem trueAlphaCoeff_ne_paperAlphaCoeff {d : ℕ} (hd_odd : Odd d) (hd : 3 ≤ d) :
    trueAlphaCoeff d ≠ paperAlphaCoeff d := by
  have hprod_pos : 0 < ∏ m ∈ Finset.Icc 1 ((d - 1) / 2 - 1), (2 * (m : ℝ) - 1) := by
    refine Finset.prod_pos fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    linarith
  have hpa := paperAlphaCoeff_ne_zero hd_odd hd
  rw [trueAlphaCoeff_eq_neg_mul_paperAlphaCoeff hd]
  intro heq
  rcases lt_or_gt_of_ne hpa with hneg | hpos
  · linarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr hprod_pos) hneg]
  · linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hprod_pos) hpos]

/-- Explicit value of `paperAlphaCoeff 3 = 8 * Real.pi`. -/
theorem paperAlphaCoeff_three : paperAlphaCoeff 3 = 8 * Real.pi := by
  have hgam : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (5 / 2 : ℝ) = ((1 / 2 : ℝ) + 1) + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  simp only [paperAlphaCoeff_def]
  norm_num [Finset.prod_Icc_succ_top]
  rw [hgam, hpi]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt]
  ring

/-- Explicit value of `trueAlphaCoeff 3 = -(8 * Real.pi)`. -/
theorem trueAlphaCoeff_three : trueAlphaCoeff 3 = -(8 * Real.pi) := by
  rw [trueAlphaCoeff_eq_neg_paperAlphaCoeff_of_le_five (by omega) (by omega),
    paperAlphaCoeff_three]

/-- MM algorithm surrogate objective `g(s | s₀)` for geometric quantile computation. -/
noncomputable def mmSurrogate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v s₀ s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, (‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) ∂μ - ⟪s, v⟫_ℝ

/-- Unfolding lemma for `mmSurrogate`. -/
theorem mmSurrogate_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v s₀ s : EuclideanSpace ℝ (Fin d)) :
    mmSurrogate μ v s₀ s =
      (1 / 2 : ℝ) * ∫ x, (‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) ∂μ - ⟪s, v⟫_ℝ := by
  rfl

/-- Single MM algorithm update `s_k` from `s_{k-1}` for geometric quantile computation. -/
noncomputable def mmUpdate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v sPrev : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ x, ‖sPrev - x‖⁻¹ ∂μ)⁻¹ • (v + ∫ x, ‖sPrev - x‖⁻¹ • x ∂μ)

/-- Unfolding lemma for `mmUpdate`. -/
theorem mmUpdate_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v sPrev : EuclideanSpace ℝ (Fin d)) :
    mmUpdate μ v sPrev = (∫ x, ‖sPrev - x‖⁻¹ ∂μ)⁻¹ • (v + ∫ x, ‖sPrev - x‖⁻¹ • x ∂μ) := by
  rfl

/-- At `s = s₀`, the MM surrogate equals `f_μ(s₀) - ⟪s₀, v⟫` whenever `μ({s₀}) = 0`. -/
theorem mmSurrogate_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (v s₀ : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀) :
    mmSurrogate μ v s₀ s₀ = kFunction μ s₀ - ⟪s₀, v⟫_ℝ := by
  have hae : (fun x ↦ ‖s₀ - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) =ᵐ[μ]
      (fun x ↦ 2 * (‖x - s₀‖ - ‖x‖)) := by
    filter_upwards [hne] with x hx
    have hpos : ‖s₀ - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm)
    rw [sq, mul_div_cancel_right₀ _ hpos, norm_sub_rev]
    ring
  simp only [mmSurrogate_def, kFunction_def]
  rw [integral_congr_ae hae, integral_const_mul]
  ring

/-- Majorization inequality: `f_μ(s) - ⟪s, v⟫ ≤ mmSurrogate μ v s₀ s` whenever `μ({s₀}) = 0` and
the surrogate integrand is integrable. -/
theorem kFunction_sub_inner_le_mmSurrogate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (v s₀ s : EuclideanSpace ℝ (Fin d)) (hne : ∀ᵐ x ∂μ, x ≠ s₀)
    (hint : Integrable (fun x ↦ ‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) μ) :
    kFunction μ s - ⟪s, v⟫_ℝ ≤ mmSurrogate μ v s₀ s := by
  have hae : (fun x ↦ 2 * (‖x - s‖ - ‖x‖)) ≤ᵐ[μ]
      (fun x ↦ ‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) := by
    filter_upwards [hne] with x hx
    have hpos : 0 < ‖s₀ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
    have hsq : 0 ≤ (‖s - x‖ - ‖s₀ - x‖) ^ 2 := sq_nonneg _
    have hdiv : 2 * ‖s - x‖ ≤ ‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ := by
      calc
        2 * ‖s - x‖ = (2 * ‖s - x‖ * ‖s₀ - x‖) / ‖s₀ - x‖ := by
          rw [mul_div_cancel_right₀ _ hpos.ne']
        _ ≤ (‖s - x‖ ^ 2 + ‖s₀ - x‖ ^ 2) / ‖s₀ - x‖ :=
          div_le_div_of_nonneg_right (by nlinarith) hpos.le
        _ = ‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ := by
          rw [add_div, sq ‖s₀ - x‖, mul_div_cancel_right₀ _ hpos.ne']
    rw [norm_sub_rev x s]
    linarith
  have h1 : kFunction μ s = (1 / 2 : ℝ) * ∫ x, 2 * (‖x - s‖ - ‖x‖) ∂μ := by
    rw [kFunction_def, integral_const_mul]
    ring
  rw [h1, mmSurrogate_def]
  have hint' : Integrable (fun x ↦ 2 * (‖x - s‖ - ‖x‖)) μ :=
    (integrable_kFunction_integrand μ s).const_mul 2
  have hmono : ∫ x, 2 * (‖x - s‖ - ‖x‖) ∂μ ≤
      ∫ x, (‖s - x‖ ^ 2 / ‖s₀ - x‖ + ‖s₀ - x‖ - 2 * ‖x‖) ∂μ :=
    integral_mono_ae hint' hint hae
  linarith

/-- Uniform probability density `π⁻¹ 𝟏_{B_1(0)}` on the unit disk in `ℝ^2`. -/
noncomputable def unitDiskUniformDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Set.indicator (Metric.ball 0 1) (fun _ ↦ Real.pi⁻¹) x

/-- Unfolding lemma for `unitDiskUniformDensity`. -/
theorem unitDiskUniformDensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskUniformDensity x =
      Set.indicator (Metric.ball 0 1) (fun _ ↦ Real.pi⁻¹) x := by
  rfl

/-- Three-component bivariate Gaussian mixture banana-shaped density from Section 4
(`3/8 N(-3τ₁, Σ₁) + 3/8 N(3τ₁, Σ₂) + 1/4 N(-5/2 τ₂, Σ₃)`), expressed via
`TauCeti.Probability.weightedGaussianMixtureReal` and `multivariateGaussianPDFReal`. -/
noncomputable def bananaDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let m₁ : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
  let m₂ : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let m₃ : EuclideanSpace ℝ (Fin 2) := !₂[0, -(5 / 2 : ℝ)]
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (5 : ℝ) else (-4 : ℝ)
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (5 : ℝ) else (4 : ℝ)
  let S₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (4 : ℝ) else if i = 1 ∧ j = 1 then (1 : ℝ) else 0
  PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal
    ![3 / 8, 3 / 8, 1 / 4] ![m₁, m₂, m₃] ![S₁, S₂, S₃] x

/-- Unfolding lemma for `bananaDensity`. -/
theorem bananaDensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    bananaDensity x =
      let m₁ : EuclideanSpace ℝ (Fin 2) := !₂[-3, 0]
      let m₂ : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
      let m₃ : EuclideanSpace ℝ (Fin 2) := !₂[0, -(5 / 2 : ℝ)]
      let S₁ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i = j then (5 : ℝ) else (-4 : ℝ)
      let S₂ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i = j then (5 : ℝ) else (4 : ℝ)
      let S₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (4 : ℝ) else if i = 1 ∧ j = 1 then (1 : ℝ) else 0
      PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal
        ![3 / 8, 3 / 8, 1 / 4] ![m₁, m₂, m₃] ![S₁, S₂, S₃] x := by
  rfl

end Papers.arxiv_2401_01628
