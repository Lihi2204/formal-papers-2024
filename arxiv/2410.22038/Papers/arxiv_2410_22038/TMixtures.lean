module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Fraiman, Leonardo Moreno, Thomas
   Ransford, "A Cramér–Wold theorem for mixtures", arXiv:2410.22038 (arXiv:2410.22038v2),
   https://arxiv.org/abs/2410.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Elliptical
public import Papers.arxiv_2410_22038.Identifiability
public import Papers.arxiv_2410_22038.SMUniqueness

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Cramér–Wold Theorem for Mixtures of Multivariate Student-$t$ Distributions

This module formalizes under standard Lean axioms multivariate Student-$t$ distributions on
`EuclideanSpace ℝ (Fin d)`, their normalization, spherical and elliptical symmetry, affine
elliptical representation via matrix square roots, one-dimensional directional marginals, parameter
identifiability, linear independence, and the Cramér–Wold theorem for finite mixtures of
multivariate Student-$t$ distributions over strong symmetric-matrix uniqueness sets.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2410.22038»`:
* `multivariateTNormConst`, `multivariateTDensity`, `stdMultivariateTDensity`: normalizing
  constant, general positive-definite multivariate Student-$t$ density, and standard isotropic
  multivariate Student-$t$ density on `EuclideanSpace ℝ (Fin d)`.
* `integrable_one_add_norm_sq_div_rpow`, `integral_one_add_norm_sq_div_rpow`,
  `integral_stdMultivariateTDensity_eq_one`, `integral_multivariateTDensity_eq_one`: Lebesgue
  integrability, closed-form Gamma-function evaluation of the isotropic Student-$t$ kernel integral,
  and unit-mass normalization of multivariate Student-$t$ densities.
* `multivariateTMeasure`, `stdMultivariateTMeasure`,
  `isProbabilityMeasure_stdMultivariateTMeasure`, `isSphericallySymmetric_stdMultivariateTMeasure`,
  `multivariateTMeasure_eq_map_ellipticalTransform`, `isProbabilityMeasure_multivariateTMeasure`,
  `isEllipticallySymmetric_multivariateTMeasure`: multivariate Student-$t$ Borel probability
  measures and their spherical and elliptical symmetry.
* `map_coord_stdMultivariateTMeasure`, `map_inner_multivariateTMeasure_of_ne_zero`: exact
  one-dimensional coordinate and directional marginals of multivariate Student-$t$ measures.
* `multivariateTMeasureFamily`, `IsTMixtureOfCard`, `IsTMixture`,
  `multivariateTMeasure_injective`, `isCramerWoldSystem_multivariateTMeasureFamily_iff`,
  `isMeasureLinearIndependent_projMeasure_multivariateTMeasureFamily`,
  `cramerWold_tMixture`, `isMeasureLinearIndependent_multivariateTMeasureFamily`,
  `isIdentifiable_multivariateTMeasureFamily`: family of multivariate Student-$t$ laws,
  Cramér–Wold characterization via sm-uniqueness sets, Cramér–Wold theorem for $m$-component
  $t$-mixtures, and linear independence and mixture identifiability of the ambient multivariate
  $t$-family.
* `explicitStrongSMSetSeven`, `nonvacuity_tMixture_two_two`: explicit concrete intended-domain
  joint non-vacuity verification for `d = 2, m = 2` with `7` explicit lines and non-diagonal
  positive-definite covariance matrices.

## Source correspondence

Corresponds to Section 4.3 (lines 513–550) of `arXiv_R1.tex`
(`arXiv:2410.22038v2`):
* Multivariate Student-$t$ density and normalization (lines 518–527):
  `multivariateTNormConst`, `multivariateTDensity`, `stdMultivariateTDensity`,
  `integral_one_add_norm_sq_div_rpow`, `integral_stdMultivariateTDensity_eq_one`,
  `integral_multivariateTDensity_eq_one`, `multivariateTMeasure`, `stdMultivariateTMeasure`.
* Elliptical representation, directional projections, and single-distribution Cramér–Wold systems
  (lines 541–548, citing `[FMR23a, Theorem 1]` and Theorem 3.2 `\label{T:tlindep}`):
  `multivariateTMeasure_eq_map_ellipticalTransform`,
  `isEllipticallySymmetric_multivariateTMeasure`, `map_coord_stdMultivariateTMeasure`,
  `map_inner_multivariateTMeasure_of_ne_zero`,
  `isCramerWoldSystem_multivariateTMeasureFamily_iff`,
  `isMeasureLinearIndependent_projMeasure_multivariateTMeasureFamily`.
* Theorem 4.2 (`\label{T:tmixture}`, lines 528–549):
  `IsTMixtureOfCard`, `IsTMixture`, `cramerWold_tMixture`,
  `isMeasureLinearIndependent_multivariateTMeasureFamily`,
  `isIdentifiable_multivariateTMeasureFamily`, `nonvacuity_tMixture_two_two`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_22038

/-! ### 1. Multivariate Student-$t$ density and standard isotropic density -/

/-- Normalizing constant
$\Gamma((\nu + d)/2) / (\Gamma(\nu/2) (\nu\pi)^{d/2} \sqrt{\det \Sigma})$ of the $d$-dimensional
multivariate Student-$t$ distribution with `ν` degrees of freedom and scale matrix `cov`. -/
noncomputable def multivariateTNormConst (d ν : ℕ) (cov : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) /
    (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt cov.det)

/-- Explicit formula for `multivariateTNormConst`. -/
theorem multivariateTNormConst_def (d ν : ℕ) (cov : Matrix (Fin d) (Fin d) ℝ) :
    multivariateTNormConst d ν cov =
      Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) /
        (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) *
          Real.sqrt cov.det) := by
  rfl

/-- For `1 ≤ ν` and positive-definite `cov`, `multivariateTNormConst d ν cov` is strictly
positive. -/
theorem multivariateTNormConst_pos {d ν : ℕ} (hν : 1 ≤ ν)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    0 < multivariateTNormConst d ν cov := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdet_pos : 0 < cov.det := hcov.det_pos
  rw [multivariateTNormConst_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.rpow_pos_of_pos (mul_pos hν_pos Real.pi_pos) _))
      (Real.sqrt_pos.mpr hdet_pos))

/-- Multivariate Student-$t$ density function
$c_{\nu,\Sigma} (1 + (x - \mu)^\top \Sigma^{-1} (x - \mu) / \nu)^{-(\nu + d)/2}$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def multivariateTDensity {d : ℕ} (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateTNormConst d ν cov *
    (1 + dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp) / (ν : ℝ)) ^
      (-(((ν : ℝ) + (d : ℝ)) / 2))

/-- Explicit formula for `multivariateTDensity`. -/
theorem multivariateTDensity_def {d : ℕ} (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateTDensity ν μ cov x =
      multivariateTNormConst d ν cov *
        (1 + dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp) / (ν : ℝ)) ^
          (-(((ν : ℝ) + (d : ℝ)) / 2)) := by
  rfl

private lemma one_add_quad_inv_pos {d ν : ℕ} (hν : 1 ≤ ν)
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    0 < 1 + dotProduct v.ofLp (cov⁻¹.mulVec v.ofLp) / (ν : ℝ) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hquad_nn : 0 ≤ dotProduct v.ofLp (cov⁻¹.mulVec v.ofLp) := by
    simpa using hcov.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  positivity

/-- For `1 ≤ ν` and positive-definite `cov`, `multivariateTDensity ν μ cov` is strictly positive
everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem multivariateTDensity_pos {d ν : ℕ} (hν : 1 ≤ ν) (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateTDensity ν μ cov x := by
  rw [multivariateTDensity_def]
  exact mul_pos (multivariateTNormConst_pos hν hcov)
    (Real.rpow_pos_of_pos (one_add_quad_inv_pos hν hcov (x - μ)) _)

/-- For `1 ≤ ν` and positive-definite `cov`, `multivariateTDensity ν μ cov` is continuous on
`EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_multivariateTDensity {d ν : ℕ} (hν : 1 ≤ ν) (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    Continuous (multivariateTDensity ν μ cov) := by
  have hquad_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp)) := by
    simp_rw [← inner_toEuclideanLin_eq_dotProduct]
    exact (continuous_id.sub continuous_const).inner
      (cov⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))
  have hbase_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      1 + dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp) / (ν : ℝ)) :=
    continuous_const.add (hquad_cont.div_const (ν : ℝ))
  rw [funext (multivariateTDensity_def ν μ cov)]
  exact continuous_const.mul
    (hbase_cont.rpow_const fun x ↦ Or.inl (one_add_quad_inv_pos hν hcov (x - μ)).ne')

/-- Measurability of `multivariateTDensity ν μ cov` for `1 ≤ ν` and positive-definite `cov`. -/
theorem measurable_multivariateTDensity {d ν : ℕ} (hν : 1 ≤ ν) (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    Measurable (multivariateTDensity ν μ cov) :=
  (continuous_multivariateTDensity hν μ hcov).measurable

/-- Standard isotropic multivariate Student-$t$ density on `EuclideanSpace ℝ (Fin d)` with location
`0` and dispersion matrix `1`. -/
noncomputable def stdMultivariateTDensity (d ν : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateTDensity ν 0 (1 : Matrix (Fin d) (Fin d) ℝ) x

/-- Unfolding of `stdMultivariateTDensity` as `multivariateTDensity ν 0 1`. -/
theorem stdMultivariateTDensity_def (d ν : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdMultivariateTDensity d ν x =
      multivariateTDensity ν 0 (1 : Matrix (Fin d) (Fin d) ℝ) x := by
  rfl

/-- Closed-form Euclidean-norm expression for `stdMultivariateTDensity d ν x`. -/
theorem stdMultivariateTDensity_eq (d ν : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdMultivariateTDensity d ν x =
      (Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) /
        (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2))) *
        (1 + ‖x‖ ^ 2 / (ν : ℝ)) ^ (-(((ν : ℝ) + (d : ℝ)) / 2)) := by
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (one_mul 1)
  have hquad : dotProduct x.ofLp ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec x.ofLp) = ‖x‖ ^ 2 := by
    rw [← inner_toEuclideanLin_eq_dotProduct]
    simp
  rw [stdMultivariateTDensity_def, multivariateTDensity_def, multivariateTNormConst_def,
    Matrix.det_one, Real.sqrt_one, mul_one, sub_zero, hinv1, hquad]

/-- Strict positivity of `stdMultivariateTDensity d ν` for `1 ≤ ν`. -/
theorem stdMultivariateTDensity_pos {d ν : ℕ} (hν : 1 ≤ ν) (x : EuclideanSpace ℝ (Fin d)) :
    0 < stdMultivariateTDensity d ν x :=
  multivariateTDensity_pos hν 0 Matrix.PosDef.one x

/-- Continuity of `stdMultivariateTDensity d ν` for `1 ≤ ν`. -/
theorem continuous_stdMultivariateTDensity {d ν : ℕ} (hν : 1 ≤ ν) :
    Continuous (stdMultivariateTDensity d ν) :=
  continuous_multivariateTDensity hν 0 Matrix.PosDef.one

/-- Measurability of `stdMultivariateTDensity d ν` for `1 ≤ ν`. -/
theorem measurable_stdMultivariateTDensity {d ν : ℕ} (hν : 1 ≤ ν) :
    Measurable (stdMultivariateTDensity d ν) :=
  measurable_multivariateTDensity hν 0 Matrix.PosDef.one

/-! ### 2. Multivariate Student-$t$ measures, Fubini normalization, and elliptical symmetry -/

/-- Multivariate Student-$t$ Borel measure on `EuclideanSpace ℝ (Fin d)` with `ν` degrees of
freedom, location `μ`, and dispersion matrix `cov`. -/
noncomputable def multivariateTMeasure {d : ℕ} (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateTDensity ν μ cov x))

/-- Explicit `withDensity` unfolding of `multivariateTMeasure`. -/
theorem multivariateTMeasure_def {d : ℕ} (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    multivariateTMeasure ν μ cov =
      volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateTDensity ν μ cov x)) := by
  rfl

/-- Standard isotropic multivariate Student-$t$ Borel measure `multivariateTMeasure ν 0 1` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdMultivariateTMeasure (d ν : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateTMeasure ν 0 (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Explicit unfolding of `stdMultivariateTMeasure`. -/
theorem stdMultivariateTMeasure_def (d ν : ℕ) :
    stdMultivariateTMeasure d ν = multivariateTMeasure ν 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Explicit `withDensity` presentation of `stdMultivariateTMeasure` via
`stdMultivariateTDensity`. -/
theorem stdMultivariateTMeasure_eq_withDensity (d ν : ℕ) :
    stdMultivariateTMeasure d ν =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stdMultivariateTDensity d ν x)) := by
  rfl

private lemma norm_sq_toLp_cons {d : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (Fin.cons t y.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      t ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have h1 : (0 : ℝ) ≤ ∑ i : Fin (d + 1), (Fin.cons t y.ofLp i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : (0 : ℝ) ≤ ∑ i : Fin d, (y i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, Fin.sum_univ_succ]
  rfl

/-- Pointwise Fubini factorization of the `(d + 1)`-dimensional isotropic Student-$t$ density into
the `d`-dimensional isotropic Student-$t$ density times a rescaled univariate Student-$t$ density
with `ν + d` degrees of freedom. -/
private lemma stdMultivariateTDensity_cons_eq {d ν : ℕ} (hν : 1 ≤ ν) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    let ν' : ℝ := (ν : ℝ) + (d : ℝ)
    let A : ℝ := 1 + ‖y‖ ^ 2 / (ν : ℝ)
    let c : ℝ := Real.sqrt (ν' / ((ν : ℝ) * A))
    stdMultivariateTDensity (d + 1) ν (WithLp.toLp 2 (Fin.cons t y.ofLp)) =
      stdMultivariateTDensity d ν y *
        (c * TauCeti.Probability.studentTPDFReal ν' (c * t)) := by
  intro ν' A c
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hν'_pos : 0 < ν' := by dsimp [ν']; linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hνπ_pos : 0 < (ν : ℝ) * Real.pi := mul_pos hν_pos Real.pi_pos
  have hc_sq : c ^ 2 = ν' / ((ν : ℝ) * A) :=
    Real.sq_sqrt (div_nonneg hν'_pos.le (mul_pos hν_pos hA_pos).le)
  have hquad : 1 + ‖(WithLp.toLp 2 (Fin.cons t y.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 /
      (ν : ℝ) = A * (1 + (c * t) ^ 2 / ν') := by
    rw [norm_sq_toLp_cons, mul_pow, hc_sq]
    dsimp only [A]
    field_simp [hν_pos.ne', hA_pos.ne', hν'_pos.ne']
    ring
  have hinner_pos : 0 < 1 + (c * t) ^ 2 / ν' := by positivity
  have hνd1 : ((ν : ℝ) + ((d + 1 : ℕ) : ℝ)) / 2 = (ν' + 1) / 2 := by
    dsimp [ν']; push_cast; ring
  have hνd : (ν : ℝ) + (d : ℝ) = ν' := rfl
  have hAy : 1 + ‖y‖ ^ 2 / (ν : ℝ) = A := rfl
  have hA_rpow : A ^ (-((ν' + 1) / 2)) = A ^ (-(ν' / 2)) * (Real.sqrt A)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA_pos.le, ← Real.rpow_add hA_pos]
    congr 1; ring
  have hπ_rpow : ((ν : ℝ) * Real.pi) ^ (((d + 1 : ℕ) : ℝ) / 2) =
      ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt ((ν : ℝ) * Real.pi) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hνπ_pos]
    congr 1; push_cast; ring
  have hc_div : c / Real.sqrt (ν' * Real.pi) =
      (Real.sqrt A)⁻¹ / Real.sqrt ((ν : ℝ) * Real.pi) := by
    dsimp only [c]
    rw [Real.sqrt_div hν'_pos.le, Real.sqrt_mul hν_pos.le, Real.sqrt_mul hν'_pos.le,
      Real.sqrt_mul hν_pos.le]
    have h1 : Real.sqrt ν' ≠ 0 := (Real.sqrt_pos.mpr hν'_pos).ne'
    have h2 : Real.sqrt (ν : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hν_pos).ne'
    have h3 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    have h4 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h1, h2, h3, h4]
  have hGν' : Real.Gamma (ν' / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGν : Real.Gamma ((ν : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [stdMultivariateTDensity_eq (d + 1) ν, stdMultivariateTDensity_eq d ν,
    TauCeti.Probability.studentTPDFReal_of_pos hν'_pos, hquad, hνd1, hνd, hAy,
    Real.mul_rpow hA_pos.le hinner_pos.le, hA_rpow, hπ_rpow]
  have hconst :
      Real.Gamma ((ν' + 1) / 2) /
          (Real.Gamma ((ν : ℝ) / 2) *
            (((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt ((ν : ℝ) * Real.pi))) *
          (A ^ (-(ν' / 2)) * (Real.sqrt A)⁻¹) =
        Real.Gamma (ν' / 2) /
            (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2)) *
            A ^ (-(ν' / 2)) *
          ((c / Real.sqrt (ν' * Real.pi)) *
            (Real.Gamma ((ν' + 1) / 2) / Real.Gamma (ν' / 2))) := by
    rw [hc_div]
    field_simp [hGν', hGν, (Real.rpow_pos_of_pos hνπ_pos ((d : ℝ) / 2)).ne',
      (Real.sqrt_pos.mpr hνπ_pos).ne', (Real.sqrt_pos.mpr hA_pos).ne']
  calc (Real.Gamma ((ν' + 1) / 2) /
          (Real.Gamma ((ν : ℝ) / 2) *
            (((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt ((ν : ℝ) * Real.pi)))) *
          (A ^ (-(ν' / 2)) * (Real.sqrt A)⁻¹ *
            (1 + (c * t) ^ 2 / ν') ^ (-((ν' + 1) / 2)))
      = (Real.Gamma ((ν' + 1) / 2) /
            (Real.Gamma ((ν : ℝ) / 2) *
              (((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt ((ν : ℝ) * Real.pi))) *
            (A ^ (-(ν' / 2)) * (Real.sqrt A)⁻¹)) *
          (1 + (c * t) ^ 2 / ν') ^ (-((ν' + 1) / 2)) := by ring
    _ = (Real.Gamma (ν' / 2) /
            (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2)) *
            A ^ (-(ν' / 2)) *
          ((c / Real.sqrt (ν' * Real.pi)) *
            (Real.Gamma ((ν' + 1) / 2) / Real.Gamma (ν' / 2)))) *
          (1 + (c * t) ^ 2 / ν') ^ (-((ν' + 1) / 2)) := by rw [hconst]
    _ = _ := by ring

private lemma lintegral_stdMultivariateTDensity_cons {d ν : ℕ} (hν : 1 ≤ ν)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ t : ℝ, ENNReal.ofReal
      (stdMultivariateTDensity (d + 1) ν (WithLp.toLp 2 (Fin.cons t y.ofLp)))) =
      ENNReal.ofReal (stdMultivariateTDensity d ν y) := by
  let ν' : ℝ := (ν : ℝ) + (d : ℝ)
  let A : ℝ := 1 + ‖y‖ ^ 2 / (ν : ℝ)
  let c : ℝ := Real.sqrt (ν' / ((ν : ℝ) * A))
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hν'_pos : 0 < ν' := by dsimp [ν']; linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hν'_pos (mul_pos hν_pos hA_pos))
  have hfac : ∀ t : ℝ, ENNReal.ofReal
      (stdMultivariateTDensity (d + 1) ν (WithLp.toLp 2 (Fin.cons t y.ofLp))) =
      ENNReal.ofReal (stdMultivariateTDensity d ν y) *
        ENNReal.ofReal (c * TauCeti.Probability.studentTPDFReal ν' (c * t)) := fun t ↦ by
    rw [stdMultivariateTDensity_cons_eq hν t y,
      ENNReal.ofReal_mul (stdMultivariateTDensity_pos hν y).le]
  simp_rw [hfac]
  have hmeas : Measurable (fun t : ℝ ↦
      ENNReal.ofReal (c * TauCeti.Probability.studentTPDFReal ν' (c * t))) :=
    (measurable_const.mul ((TauCeti.Probability.measurable_studentTPDFReal ν').comp
      (measurable_const_mul c))).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas]
  have hint : Integrable (fun t : ℝ ↦ c * TauCeti.Probability.studentTPDFReal ν' (c * t)) :=
    ((TauCeti.Probability.integrable_studentTPDFReal ν').comp_mul_left' hc_pos.ne').const_mul c
  have hnn : ∀ t : ℝ, 0 ≤ c * TauCeti.Probability.studentTPDFReal ν' (c * t) := fun t ↦
    mul_nonneg hc_pos.le (TauCeti.Probability.studentTPDFReal_nonneg ν' _)
  have hint_eq : (∫ t : ℝ, c * TauCeti.Probability.studentTPDFReal ν' (c * t)) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_mul_left _ c, abs_of_pos (inv_pos.mpr hc_pos),
      smul_eq_mul, TauCeti.Probability.integral_studentTPDFReal hν'_pos, mul_one,
      mul_inv_cancel₀ hc_pos.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hint_eq, ENNReal.ofReal_one,
    mul_one]

private lemma map_snd_prod_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    ((μ.prod ν).withDensity g).map Prod.snd =
      ν.withDensity (fun y ↦ ∫⁻ t, g (t, y) ∂μ) := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB),
    withDensity_apply _ hB, ← lintegral_indicator (measurable_snd hB), ← lintegral_indicator hB,
    lintegral_prod_symm _ (hg.indicator (measurable_snd hB)).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ B
  · have hind : ∀ t : α, (Prod.snd ⁻¹' B).indicator g (t, y) = g (t, y) := fun t ↦
      Set.indicator_of_mem (by exact hy) _
    rw [Set.indicator_of_mem hy]
    exact lintegral_congr hind
  · have hind : ∀ t : α, (Prod.snd ⁻¹' B).indicator g (t, y) = 0 := fun t ↦
      Set.indicator_of_notMem (by exact hy) _
    rw [Set.indicator_of_notMem hy]
    simpa only [hind] using lintegral_zero

/-- Projecting out the initial coordinate `x 0` from `stdMultivariateTMeasure (d + 1) ν` (for
`1 ≤ ν`) yields `stdMultivariateTMeasure d ν`. -/
private theorem map_tail_stdMultivariateTMeasure {d ν : ℕ} (hν : 1 ≤ ν) :
    (stdMultivariateTMeasure (d + 1) ν).map (fun x ↦ WithLp.toLp 2 (Fin.tail x.ofLp)) =
      stdMultivariateTMeasure d ν := by
  let e₁ : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  let e₂ : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  let e₃ : ℝ × (Fin d → ℝ) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin d) :=
    e₁.trans (e₂.trans e₃)
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (d + 1))).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).trans
        ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin d))))
  have he_snd : Prod.snd ∘ (e : EuclideanSpace ℝ (Fin (d + 1)) → _) =
      fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ WithLp.toLp 2 (Fin.tail x.ofLp) := by
    funext x; rfl
  have he_symm : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      e.symm p = WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) := fun p ↦ by
    change WithLp.toLp 2 (e₂.symm (p.1, p.2.ofLp)) = WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
    rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  have hg_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (stdMultivariateTDensity (d + 1) ν (e.symm p))) :=
    ((measurable_stdMultivariateTDensity hν).comp e.symm.measurable).ennreal_ofReal
  rw [← he_snd, ← Measure.map_map measurable_snd e.measurable,
    stdMultivariateTMeasure_eq_withDensity, MeasurableEquiv.map_withDensity e volume, he_mp.map_eq]
  change ((volume.prod volume).withDensity _).map Prod.snd = _
  rw [map_snd_prod_withDensity volume volume hg_meas, stdMultivariateTMeasure_eq_withDensity]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [he_symm]
  exact lintegral_stdMultivariateTDensity_cons hν y

/-- For `1 ≤ ν`, the standard isotropic multivariate Student-$t$ measure
`stdMultivariateTMeasure d ν` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_stdMultivariateTMeasure {d ν : ℕ} (hν : 1 ≤ ν) :
    IsProbabilityMeasure (stdMultivariateTMeasure d ν) := by
  induction d with
  | zero =>
    constructor
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      have hmeas0 : Measurable (WithLp.toLp 2 : (Fin 0 → ℝ) → EuclideanSpace ℝ (Fin 0)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 0 ↦ ℝ)).measurable
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq,
        Measure.map_apply hmeas0 MeasurableSet.univ,
        Set.preimage_univ, volume_pi, Measure.pi_univ]
      simp
    have hdens : ∀ x : EuclideanSpace ℝ (Fin 0), stdMultivariateTDensity 0 ν x = 1 := fun x ↦ by
      have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
      have hG : Real.Gamma ((ν : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, stdMultivariateTDensity_eq]
      simp [hG]
    rw [stdMultivariateTMeasure_eq_withDensity,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hdens, ENNReal.ofReal_one, lintegral_one, hvol]
  | succ d ih =>
    constructor
    have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ)
      (map_tail_stdMultivariateTMeasure (d := d) hν)
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (WithLp.toLp 2 (Fin.tail x.ofLp) : EuclideanSpace ℝ (Fin d))) :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply j.succ).comp (PiLp.continuous_ofLp 2 _).measurable)
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ] at hmap
    exact hmap.trans ih.measure_univ

/-- For `1 ≤ ν`, `stdMultivariateTDensity d ν` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_stdMultivariateTDensity {d ν : ℕ} (hν : 1 ≤ ν) :
    Integrable (stdMultivariateTDensity d ν) := by
  have hprob := isProbabilityMeasure_stdMultivariateTMeasure (d := d) hν
  have huniv : stdMultivariateTMeasure d ν Set.univ = 1 := hprob.measure_univ
  rw [stdMultivariateTMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  refine ⟨(measurable_stdMultivariateTDensity hν).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (stdMultivariateTDensity_pos hν x).le),
    huniv]
  exact ENNReal.one_lt_top

/-- Normalization `∫ x, stdMultivariateTDensity d ν x = 1` on `EuclideanSpace ℝ (Fin d)` for
`1 ≤ ν`. -/
theorem integral_stdMultivariateTDensity_eq_one {d ν : ℕ} (hν : 1 ≤ ν) :
    ∫ x : EuclideanSpace ℝ (Fin d), stdMultivariateTDensity d ν x = 1 := by
  have hprob := isProbabilityMeasure_stdMultivariateTMeasure (d := d) hν
  have huniv : stdMultivariateTMeasure d ν Set.univ = 1 := hprob.measure_univ
  rw [stdMultivariateTMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_stdMultivariateTDensity hν)
      (ae_of_all _ fun x ↦ (stdMultivariateTDensity_pos hν x).le)] at huniv
  have hnn : 0 ≤ ∫ x, stdMultivariateTDensity d ν x :=
    integral_nonneg fun x ↦ (stdMultivariateTDensity_pos hν x).le
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal huniv

/-- Lebesgue integrability of the isotropic multivariate Student-$t$ kernel
`x ↦ (1 + ‖x‖ ^ 2 / ν) ^ (-((ν + d) / 2))` on `EuclideanSpace ℝ (Fin d)` for `1 ≤ ν`. -/
theorem integrable_one_add_norm_sq_div_rpow {d ν : ℕ} (hν : 1 ≤ ν) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ ^ 2 / (ν : ℝ)) ^ (-(((ν : ℝ) + (d : ℝ)) / 2))) := by
  have hc_pos : 0 < multivariateTNormConst d ν (1 : Matrix (Fin d) (Fin d) ℝ) :=
    multivariateTNormConst_pos hν Matrix.PosDef.one
  have hc_eq : multivariateTNormConst d ν (1 : Matrix (Fin d) (Fin d) ℝ) =
      Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) /
        (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2)) := by
    rw [multivariateTNormConst_def, Matrix.det_one, Real.sqrt_one, mul_one]
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ ^ 2 / (ν : ℝ)) ^ (-(((ν : ℝ) + (d : ℝ)) / 2))) =
      fun x ↦ (multivariateTNormConst d ν (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        stdMultivariateTDensity d ν x := by
    funext x
    rw [stdMultivariateTDensity_eq, ← hc_eq, inv_mul_cancel_left₀ hc_pos.ne']
  rw [hfn]
  exact (integrable_stdMultivariateTDensity hν).const_mul _

/-- Exact closed-form Gamma-function evaluation of the isotropic multivariate Student-$t$ kernel
integral on `EuclideanSpace ℝ (Fin d)` for `1 ≤ ν`. -/
theorem integral_one_add_norm_sq_div_rpow {d ν : ℕ} (hν : 1 ≤ ν) :
    (∫ x : EuclideanSpace ℝ (Fin d),
      (1 + ‖x‖ ^ 2 / (ν : ℝ)) ^ (-(((ν : ℝ) + (d : ℝ)) / 2))) =
      ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma ((ν : ℝ) / 2) /
        Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hG1 : Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((ν : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hπ : ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos hν_pos Real.pi_pos) _).ne'
  let c : ℝ := Real.Gamma (((ν : ℝ) + (d : ℝ)) / 2) /
    (Real.Gamma ((ν : ℝ) / 2) * ((ν : ℝ) * Real.pi) ^ ((d : ℝ) / 2))
  have hc_ne : c ≠ 0 := div_ne_zero hG1 (mul_ne_zero hG2 hπ)
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ ^ 2 / (ν : ℝ)) ^ (-(((ν : ℝ) + (d : ℝ)) / 2))) =
      fun x ↦ c⁻¹ * stdMultivariateTDensity d ν x := by
    funext x
    rw [stdMultivariateTDensity_eq]
    exact (inv_mul_cancel_left₀ hc_ne _).symm
  rw [hfn, integral_const_mul, integral_stdMultivariateTDensity_eq_one hν, mul_one]
  dsimp only [c]
  field_simp [hG1, hG2, hπ]

/-- The standard isotropic multivariate Student-$t$ measure `stdMultivariateTMeasure d ν` is
spherically symmetric for every `d` and `ν`. -/
theorem isSphericallySymmetric_stdMultivariateTMeasure (d ν : ℕ) :
    ProbabilityTheory.IsSphericallySymmetric (stdMultivariateTMeasure d ν) := by
  intro U
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map U = volume :=
    U.measurePreserving.map_eq
  rw [stdMultivariateTMeasure_eq_withDensity,
    ← U.coe_toMeasurableEquiv, MeasurableEquiv.map_withDensity, U.coe_toMeasurableEquiv, hvol]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  change ENNReal.ofReal (stdMultivariateTDensity d ν (U.symm y)) =
    ENNReal.ofReal (stdMultivariateTDensity d ν y)
  rw [stdMultivariateTDensity_eq, stdMultivariateTDensity_eq, LinearIsometryEquiv.norm_map]

/-- **Affine elliptical representation of multivariate Student-$t$ measures**: for positive-definite
`cov`, `multivariateTMeasure ν μ cov` is the pushforward of `stdMultivariateTMeasure d ν` along
`ProbabilityTheory.ellipticalTransform μ (CFC.sqrt cov)`. -/
theorem multivariateTMeasure_eq_map_ellipticalTransform {d ν : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    multivariateTMeasure ν μ cov =
      (stdMultivariateTMeasure d ν).map
        (ProbabilityTheory.ellipticalTransform μ (CFC.sqrt cov)) := by
  let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt cov
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg cov)
  have hRR : R * R = cov := CFC.sqrt_mul_sqrt_self cov hcov.posSemidef.nonneg
  have hdet_cov : 0 < cov.det := hcov.det_pos
  have hdetR : R.det = Real.sqrt cov.det := by simpa [R] using hcov.posSemidef.det_sqrt
  have hdetR_pos : 0 < R.det := by rw [hdetR]; positivity
  have hRunit : R.det ≠ 0 := hdetR_pos.ne'
  have haff : ProbabilityTheory.ellipticalTransform μ R =
      fun x ↦ μ + Matrix.toEuclideanCLE R hRunit x := by
    funext x
    rw [ProbabilityTheory.ellipticalTransform_apply, Matrix.toEuclideanCLE_apply, add_comm]
  have hconj : (R⁻¹).conjTranspose * 1 * R⁻¹ = cov⁻¹ := by
    rw [mul_one, hR_psd.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖R⁻¹.toEuclideanLin z‖ ^ 2 = dotProduct z.ofLp (cov⁻¹.mulVec z.ofLp) := fun z ↦ by
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_eq_dotProduct, ← hconj,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ 1 z]
    simp
  rw [haff, stdMultivariateTMeasure_eq_withDensity,
    Measure.map_affine_withDensity, Matrix.det_toEuclideanCLE, multivariateTMeasure_def]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Matrix.toEuclideanCLE_symm_apply, stdMultivariateTDensity_eq, hnorm,
    abs_of_pos (inv_pos.mpr hdetR_pos), hdetR,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg cov.det)),
    multivariateTDensity_def, multivariateTNormConst_def]
  congr 1
  ring

/-- For `1 ≤ ν` and positive-definite `cov`, `multivariateTMeasure ν μ cov` is a Borel probability
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_multivariateTMeasure {d ν : ℕ} (hν : 1 ≤ ν)
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    IsProbabilityMeasure (multivariateTMeasure ν μ cov) := by
  have : IsProbabilityMeasure (stdMultivariateTMeasure d ν) :=
    isProbabilityMeasure_stdMultivariateTMeasure hν
  rw [multivariateTMeasure_eq_map_ellipticalTransform μ hcov]
  exact ⟨by
    rw [Measure.map_apply
      (ProbabilityTheory.measurable_ellipticalTransform μ (CFC.sqrt cov)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Every multivariate Student-$t$ measure (`1 ≤ ν`, `cov.PosDef`) is elliptically symmetric on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isEllipticallySymmetric_multivariateTMeasure {d ν : ℕ} (hν : 1 ≤ ν)
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    ProbabilityTheory.IsEllipticallySymmetric (multivariateTMeasure ν μ cov) :=
  ⟨μ, CFC.sqrt cov, stdMultivariateTMeasure d ν,
    isProbabilityMeasure_stdMultivariateTMeasure hν,
    isSphericallySymmetric_stdMultivariateTMeasure d ν,
    multivariateTMeasure_eq_map_ellipticalTransform μ hcov⟩

/-- For `1 ≤ ν` and positive-definite `cov`, `multivariateTDensity ν μ cov` is Lebesgue integrable
on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_multivariateTDensity {d ν : ℕ} (hν : 1 ≤ ν) (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    Integrable (multivariateTDensity ν μ cov) := by
  have hprob := isProbabilityMeasure_multivariateTMeasure hν μ hcov
  have huniv : multivariateTMeasure ν μ cov Set.univ = 1 := hprob.measure_univ
  rw [multivariateTMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  refine ⟨(measurable_multivariateTDensity hν μ hcov).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x ↦ (multivariateTDensity_pos hν μ hcov x).le), huniv]
  exact ENNReal.one_lt_top

/-- Normalization `∫ x, multivariateTDensity ν μ cov x = 1` for `1 ≤ ν` and positive-definite
`cov`. -/
theorem integral_multivariateTDensity_eq_one {d ν : ℕ} (hν : 1 ≤ ν)
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin d), multivariateTDensity ν μ cov x = 1 := by
  have hprob := isProbabilityMeasure_multivariateTMeasure hν μ hcov
  have huniv : multivariateTMeasure ν μ cov Set.univ = 1 := hprob.measure_univ
  rw [multivariateTMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_multivariateTDensity hν μ hcov)
      (ae_of_all _ fun x ↦ (multivariateTDensity_pos hν μ hcov x).le)] at huniv
  have hnn : 0 ≤ ∫ x, multivariateTDensity ν μ cov x :=
    integral_nonneg fun x ↦ (multivariateTDensity_pos hν μ hcov x).le
  simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal huniv

/-! ### 3. Coordinate and directional marginals of multivariate Student-$t$ measures -/

private theorem map_last_stdMultivariateTMeasure {k ν : ℕ} (hν : 1 ≤ ν) :
    (stdMultivariateTMeasure (k + 1) ν).map (fun z ↦ z (Fin.last k)) =
      TauCeti.Probability.studentTMeasure (ν : ℝ) := by
  induction k with
  | zero =>
    let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he_mp : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_ofLp (Fin 1)).trans (volume_preserving_funUnique (Fin 1) ℝ)
    have he_coe : (e : EuclideanSpace ℝ (Fin 1) → ℝ) = fun z ↦ z (Fin.last 0) := rfl
    have he_symm : ∀ t : ℝ, e.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := fun _ ↦ rfl
    rw [← he_coe, stdMultivariateTMeasure_eq_withDensity,
      MeasurableEquiv.map_withDensity, he_mp.map_eq, TauCeti.Probability.studentTMeasure_def]
    refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
    have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = t ^ 2 := by
      simp [EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg t)]
    have hsqrt : ((ν : ℝ) * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt ((ν : ℝ) * Real.pi) := by
      rw [Real.sqrt_eq_rpow]; push_cast; rfl
    rw [he_symm, stdMultivariateTDensity_eq, hnorm, hsqrt,
      TauCeti.Probability.studentTPDF_eq_ofReal,
      TauCeti.Probability.studentTPDFReal_of_pos hν_pos]
    congr 1; push_cast; ring
  | succ k ih =>
    have hmeas_tail : Measurable (fun x : EuclideanSpace ℝ (Fin (k + 2)) ↦
        (WithLp.toLp 2 (Fin.tail x.ofLp) : EuclideanSpace ℝ (Fin (k + 1)))) :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply j.succ).comp (PiLp.continuous_ofLp 2 _).measurable)
    have hmeas_last : Measurable (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦ y (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp (PiLp.continuous_ofLp 2 _).measurable
    have hcomp : (fun z : EuclideanSpace ℝ (Fin (k + 2)) ↦ z (Fin.last (k + 1))) =
        (fun y : EuclideanSpace ℝ (Fin (k + 1)) ↦ y (Fin.last k)) ∘
          (fun x ↦ WithLp.toLp 2 (Fin.tail x.ofLp)) := by
      funext z; rfl
    rw [hcomp, ← Measure.map_map hmeas_last hmeas_tail, map_tail_stdMultivariateTMeasure hν, ih]

/-- Every coordinate projection `z ↦ z i₀` of `stdMultivariateTMeasure d ν` (`1 ≤ ν`) has the
univariate Student-$t$ law `TauCeti.Probability.studentTMeasure (ν : ℝ)`. -/
theorem map_coord_stdMultivariateTMeasure {d ν : ℕ} (hν : 1 ≤ ν) (i₀ : Fin d) :
    (stdMultivariateTMeasure d ν).map (fun z ↦ z i₀) =
      TauCeti.Probability.studentTMeasure (ν : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  have h1 := (isSphericallySymmetric_stdMultivariateTMeasure (k + 1) ν).map_inner_eq
    (e := EuclideanSpace.single (Fin.last k) (1 : ℝ)) (by simp [PiLp.norm_single])
    (EuclideanSpace.single i₀ (1 : ℝ))
  have hnorm_i₀ : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
    simp [PiLp.norm_single]
  have hinner_i₀ : (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦
      ⟪EuclideanSpace.single i₀ (1 : ℝ), z⟫) = fun z ↦ z i₀ := by
    funext z; simp [EuclideanSpace.inner_single_left]
  have hinner_last : (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦
      ⟪EuclideanSpace.single (Fin.last k) (1 : ℝ), z⟫) = fun z ↦ z (Fin.last k) := by
    funext z; simp [EuclideanSpace.inner_single_left]
  have hid : (fun t : ℝ ↦ (1 : ℝ) * t) = id := by funext t; exact one_mul t
  rw [hinner_i₀, hinner_last, hnorm_i₀, hid, Measure.map_id] at h1
  exact h1.trans (map_last_stdMultivariateTMeasure hν)

/-- **One-dimensional directional marginal of a multivariate Student-$t$ distribution**: for
`1 ≤ ν`, positive-definite `cov`, and any nonzero direction `x ≠ 0`, the pushforward of
`multivariateTMeasure ν μ cov` along `y ↦ ⟪y, x⟫` is the univariate Student-$t$ measure
`univariateTMeasure ν ⟪μ, x⟫ (Real.sqrt (xᵀ cov x))`. -/
theorem map_inner_multivariateTMeasure_of_ne_zero {d ν : ℕ} (hν : 1 ≤ ν)
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (multivariateTMeasure ν μ cov).map (fun y ↦ ⟪y, x⟫) =
      univariateTMeasure ν ⟪μ, x⟫ (Real.sqrt (dotProduct x.ofLp (cov.mulVec x.ofLp))) := by
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    exact hx (Subsingleton.elim x 0)
  let i₀ : Fin d := ⟨0, hd⟩
  let R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt cov
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg cov)
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR_psd.isHermitian.eq
  have hRR : R * R = cov := CFC.sqrt_mul_sqrt_self cov hcov.posSemidef.nonneg
  have hnorm_sq : ‖Rᵀ.toEuclideanLin x‖ ^ 2 = dotProduct x.ofLp (cov.mulVec x.ofLp) := by
    have hR1R : Rᴴ * 1 * R = cov := by rw [mul_one, hR_psd.isHermitian.eq, hRR]
    rw [hR_tr, ← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_eq_dotProduct, ← hR1R,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin R 1 x]
    simp
  have hnorm_eq : ‖Rᵀ.toEuclideanLin x‖ = Real.sqrt (dotProduct x.ofLp (cov.mulVec x.ofLp)) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
  have hquad_pos : 0 < dotProduct x.ofLp (cov.mulVec x.ofLp) := by
    simpa using hcov.dotProduct_mulVec_pos hx_ofLp
  have hσ_pos : 0 < Real.sqrt (dotProduct x.ofLp (cov.mulVec x.ofLp)) :=
    Real.sqrt_pos.mpr hquad_pos
  have hinner_comm : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x⟫) = fun y ↦ ⟪x, y⟫ := by
    funext y; exact real_inner_comm x y
  rw [hinner_comm, multivariateTMeasure_eq_map_ellipticalTransform μ hcov,
    (isSphericallySymmetric_stdMultivariateTMeasure d ν).map_inner_ellipticalTransform_single
      μ R i₀ x,
    map_coord_stdMultivariateTMeasure hν i₀, hnorm_eq, real_inner_comm μ x,
    univariateTMeasure_eq_map_studentTMeasure hν ⟪μ, x⟫ hσ_pos]
  congr 1; funext t; exact add_comm _ _

/-! ### 4. Multivariate Student-$t$ family, Cramér–Wold systems, and $t$-mixtures -/

/-- The family of nondegenerate multivariate Student-$t$ distributions
`{multivariateTMeasure ν μ cov | ν ≥ 1, μ ∈ ℝ^d, cov.PosDef}` on `EuclideanSpace ℝ (Fin d)`. -/
def multivariateTMeasureFamily (d : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {P | ∃ (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
    1 ≤ ν ∧ cov.PosDef ∧ P = multivariateTMeasure ν μ cov}

/-- Explicit definition of `multivariateTMeasureFamily`. -/
theorem multivariateTMeasureFamily_def (d : ℕ) :
    multivariateTMeasureFamily d =
      {P | ∃ (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
        1 ≤ ν ∧ cov.PosDef ∧ P = multivariateTMeasure ν μ cov} := by
  rfl

/-- Logical characterization of membership in `multivariateTMeasureFamily d`. -/
@[grind =]
theorem mem_multivariateTMeasureFamily_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    P ∈ multivariateTMeasureFamily d ↔
      ∃ (ν : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
        1 ≤ ν ∧ cov.PosDef ∧ P = multivariateTMeasure ν μ cov := by
  rfl

/-- Every measure in `multivariateTMeasureFamily d` is a Borel probability measure. -/
theorem isProbabilityMeasure_of_mem_multivariateTMeasureFamily {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ multivariateTMeasureFamily d) :
    IsProbabilityMeasure P := by
  rcases hP with ⟨ν, μ, cov, hν, hcov, rfl⟩
  exact isProbabilityMeasure_multivariateTMeasure hν μ hcov

/-- Membership constructor for `multivariateTMeasure ν μ cov` in `multivariateTMeasureFamily d`. -/
theorem multivariateTMeasure_mem_multivariateTMeasureFamily {d ν : ℕ} (hν : 1 ≤ ν)
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    multivariateTMeasure ν μ cov ∈ multivariateTMeasureFamily d :=
  ⟨ν, μ, cov, hν, hcov, rfl⟩

/-- A Borel measure `P` on `EuclideanSpace ℝ (Fin d)` is an `m`-component multivariate Student-$t$
mixture if it is an `m`-component convex mixture from `multivariateTMeasureFamily d`. -/
def IsTMixtureOfCard (d m : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMixtureOfCard (multivariateTMeasureFamily d) m P

/-- Explicit definition of `IsTMixtureOfCard`. -/
theorem isTMixtureOfCard_def (d m : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsTMixtureOfCard d m P = IsMixtureOfCard (multivariateTMeasureFamily d) m P := by
  rfl

/-- Logical characterization of `IsTMixtureOfCard`. -/
@[grind =]
theorem isTMixtureOfCard_iff {d m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsTMixtureOfCard d m P ↔ IsMixtureOfCard (multivariateTMeasureFamily d) m P := by
  rfl

/-- Every `m`-component multivariate Student-$t$ mixture is a Borel probability measure. -/
theorem IsTMixtureOfCard.isProbabilityMeasure {d m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsTMixtureOfCard d m P) : IsProbabilityMeasure P :=
  IsMixtureOfCard.isProbabilityMeasure
    (fun _ hQ ↦ isProbabilityMeasure_of_mem_multivariateTMeasureFamily hQ) hP

/-- A Borel measure `P` on `EuclideanSpace ℝ (Fin d)` is a finite multivariate Student-$t$ mixture
if it is an `m`-component $t$-mixture for some `m ≥ 1`. -/
def IsTMixture (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMixture (multivariateTMeasureFamily d) P

/-- Explicit definition of `IsTMixture`. -/
theorem isTMixture_def (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsTMixture d P = IsMixture (multivariateTMeasureFamily d) P := by
  rfl

/-- Logical characterization of `IsTMixture`. -/
@[grind =]
theorem isTMixture_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsTMixture d P ↔ IsMixture (multivariateTMeasureFamily d) P := by
  rfl

/-- Every `m`-component $t$-mixture is a finite $t$-mixture. -/
theorem IsTMixtureOfCard.isTMixture {d m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsTMixtureOfCard d m P) : IsTMixture d P :=
  IsMixtureOfCard.isMixture hP

/-- Every finite multivariate Student-$t$ mixture is a Borel probability measure. -/
theorem IsTMixture.isProbabilityMeasure {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsTMixture d P) : IsProbabilityMeasure P :=
  IsMixture.isProbabilityMeasure
    (fun _ hQ ↦ isProbabilityMeasure_of_mem_multivariateTMeasureFamily hQ) hP

private lemma eq_of_isProbabilityMeasure_fin_zero
    (P Q : Measure (EuclideanSpace ℝ (Fin 0)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    P = Q := by
  ext B _
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ B
  · have hB : B = Set.univ := Set.eq_univ_of_forall fun x ↦ (Subsingleton.elim x 0) ▸ h0
    rw [hB, measure_univ, measure_univ]
  · have hB : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ h0 ((Subsingleton.elim x 0) ▸ hx)
    rw [hB, measure_empty, measure_empty]

private lemma posDef_isSymm {d : ℕ} {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    cov.IsSymm := by
  have h := hcov.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.IsSymm.ext fun i j ↦ congrFun (congrFun h i) j

private lemma dotProduct_one_add_smul_mulVec {d : ℕ} (ε : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    dotProduct x ((1 + ε • A).mulVec x) =
      dotProduct x ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec x) + ε * dotProduct x (A.mulVec x) := by
  have hsmul : (ε • A).mulVec x = ε • A.mulVec x := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [Matrix.add_mulVec, dotProduct_add, hsmul, dotProduct_smul, smul_eq_mul]

private lemma exists_pos_one_add_smul_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε • A).PosDef := by
  let M : ℝ := ∑ i : Fin d, ∑ j : Fin d, |A i j|
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := 1 / (2 * (M + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε_pos, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_one.add (hA.smul ε)
  · simp only [star_trivial]
    have hx_sq_pos : 0 < ∑ k : Fin d, x k ^ 2 := by
      by_contra hle
      push Not at hle
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k)).mp
        (le_antisymm hle (Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)))
      exact hx (funext fun k ↦ sq_eq_zero_iff.mp (hall k (Finset.mem_univ k)))
    have hcoord_le : ∀ i j : Fin d, |x i * x j| ≤ ∑ k : Fin d, x k ^ 2 := fun i j ↦ by
      have hij : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have hi : x i ^ 2 ≤ ∑ k : Fin d, x k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
      have hj : x j ^ 2 ≤ ∑ k : Fin d, x k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
      linarith
    have hquad_bound : |dotProduct x (A.mulVec x)| ≤ M * ∑ k : Fin d, x k ^ 2 := by
      have hexp : dotProduct x (A.mulVec x) = ∑ i : Fin d, ∑ j : Fin d, A i j * (x i * x j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      calc |∑ i : Fin d, ∑ j : Fin d, A i j * (x i * x j)|
          ≤ ∑ i : Fin d, |∑ j : Fin d, A i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * (x i * x j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, |A i j| * |x i * x j| := by
            simp_rw [abs_mul]
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j| * ∑ k : Fin d, x k ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hcoord_le i j) (abs_nonneg _)
        _ = M * ∑ k : Fin d, x k ^ 2 := by
            dsimp only [M]
            simp_rw [← Finset.sum_mul]
    have h1_quad : dotProduct x ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec x) =
        ∑ k : Fin d, x k ^ 2 := by
      simp [dotProduct, sq]
    have hlin : dotProduct x ((1 + ε • A).mulVec x) =
        (∑ k : Fin d, x k ^ 2) + ε * dotProduct x (A.mulVec x) := by
      rw [dotProduct_one_add_smul_mulVec, h1_quad]
    have hεM_lt : ε * M ≤ 1 / 2 := by
      dsimp only [ε]
      rw [one_div_mul_eq_div]
      exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hlower : -(M * ∑ k : Fin d, x k ^ 2) ≤ dotProduct x (A.mulVec x) :=
      (abs_le.mp hquad_bound).1
    rw [hlin]
    nlinarith

private lemma params_eq_of_isSMUniquenessSet_of_proj_eq {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSMUniquenessSet S)
    {ν₁ ν₂ : ℕ} {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    {cov₁ cov₂ : Matrix (Fin d) (Fin d) ℝ}
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hcov₁ : cov₁.PosDef) (hcov₂ : cov₂.PosDef)
    (hproj : ∀ x ∈ S, projMeasure (multivariateTMeasure ν₁ μ₁ cov₁) (lineSubspace x) =
      projMeasure (multivariateTMeasure ν₂ μ₂ cov₂) (lineSubspace x)) :
    ν₁ = ν₂ ∧ μ₁ = μ₂ ∧ cov₁ = cov₂ := by
  have hspan : Submodule.span ℝ S = ⊤ := span_eq_top_of_isSMUniquenessSet hS
  have hex_nz : ∃ x₀ ∈ S, x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : Submodule.span ℝ S = ⊥ :=
      (Submodule.span_eq_bot).mpr fun x hx ↦ hall x hx
    have e0_ne : (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      intro h0
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
    have hmem_bot : (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
      rw [← hbot, hspan]; trivial
    exact e0_ne ((Submodule.mem_bot ℝ).mp hmem_bot)
  have h_on_nz : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ S → x ≠ 0 →
      ν₁ = ν₂ ∧ ⟪μ₁, x⟫ = ⟪μ₂, x⟫ ∧
        dotProduct x.ofLp (cov₁.mulVec x.ofLp) = dotProduct x.ofLp (cov₂.mulVec x.ofLp) := by
    intro x hxS hx0
    have hmap_eq : (multivariateTMeasure ν₁ μ₁ cov₁).map (fun y ↦ ⟪y, x⟫) =
        (multivariateTMeasure ν₂ μ₂ cov₂).map (fun y ↦ ⟪y, x⟫) :=
      (projMeasure_lineSubspace_eq_iff_map_inner_eq_of_ne_zero _ _ hx0).mp (hproj x hxS)
    rw [map_inner_multivariateTMeasure_of_ne_zero hν₁ μ₁ hcov₁ hx0,
      map_inner_multivariateTMeasure_of_ne_zero hν₂ μ₂ hcov₂ hx0] at hmap_eq
    have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx0 (WithLp.ofLp_injective 2 h0)
    have hq₁ : 0 < dotProduct x.ofLp (cov₁.mulVec x.ofLp) := by
      simpa using hcov₁.dotProduct_mulVec_pos hx_ofLp
    have hq₂ : 0 < dotProduct x.ofLp (cov₂.mulVec x.ofLp) := by
      simpa using hcov₂.dotProduct_mulVec_pos hx_ofLp
    obtain ⟨hν_eq, hμ_eq, hσ_eq⟩ := univariateTMeasure_injective hν₁ hν₂
      (Real.sqrt_pos.mpr hq₁) (Real.sqrt_pos.mpr hq₂) hmap_eq
    refine ⟨hν_eq, hμ_eq, ?_⟩
    rw [← Real.sq_sqrt hq₁.le, ← Real.sq_sqrt hq₂.le, hσ_eq]
  obtain ⟨x₀, hx₀S, hx₀_ne⟩ := hex_nz
  have hν_eq : ν₁ = ν₂ := (h_on_nz hx₀S hx₀_ne).1
  have hcov_eq : cov₁ = cov₂ := by
    have hdiff_symm : (cov₁ - cov₂).IsSymm := (posDef_isSymm hcov₁).sub (posDef_isSymm hcov₂)
    refine sub_eq_zero.mp ((isSMUniquenessSet_iff.mp hS) (cov₁ - cov₂) hdiff_symm fun x hxS ↦ ?_)
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero]
      exact (h_on_nz hxS hx0).2.2
  have hμ_eq : μ₁ = μ₂ := by
    have horth : μ₁ - μ₂ ∈ (Submodule.span ℝ S)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction (fun x hxS ↦ ?_) (by simp)
        (fun u w _ _ hu hw ↦ by rw [inner_add_left, hu, hw, add_zero])
        (fun c u _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero]) hv
      by_cases hx0 : x = 0
      · subst hx0; simp
      · rw [inner_sub_right, sub_eq_zero, real_inner_comm μ₁ x, real_inner_comm μ₂ x]
        exact (h_on_nz hxS hx0).2.1
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
  exact ⟨hν_eq, hμ_eq, hcov_eq⟩

/-- **Parameter identifiability of multivariate Student-$t$ distributions**: in dimension `1 ≤ d`,
if `1 ≤ ν₁`, `1 ≤ ν₂`, `cov₁.PosDef`, `cov₂.PosDef`, and
`multivariateTMeasure ν₁ μ₁ cov₁ = multivariateTMeasure ν₂ μ₂ cov₂`, then
`ν₁ = ν₂ ∧ μ₁ = μ₂ ∧ cov₁ = cov₂`. -/
theorem multivariateTMeasure_injective {d : ℕ} (hd : 1 ≤ d)
    {ν₁ ν₂ : ℕ} {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)}
    {cov₁ cov₂ : Matrix (Fin d) (Fin d) ℝ}
    (hν₁ : 1 ≤ ν₁) (hν₂ : 1 ≤ ν₂) (hcov₁ : cov₁.PosDef) (hcov₂ : cov₂.PosDef)
    (heq : multivariateTMeasure ν₁ μ₁ cov₁ = multivariateTMeasure ν₂ μ₂ cov₂) :
    ν₁ = ν₂ ∧ μ₁ = μ₂ ∧ cov₁ = cov₂ :=
  params_eq_of_isSMUniquenessSet_of_proj_eq hd (isSMUniquenessSet_stdSMUniquenessSet d)
    hν₁ hν₂ hcov₁ hcov₂ fun x _ ↦ by rw [heq]

/-- **Cramér–Wold characterization for multivariate Student-$t$ distributions**: the family of
lines `lineSubspace '' S` is a Cramér–Wold system for `multivariateTMeasureFamily d` if and only if
`S` is a symmetric-matrix uniqueness set (`IsSMUniquenessSet S`). -/
theorem isCramerWoldSystem_multivariateTMeasureFamily_iff {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsCramerWoldSystem (multivariateTMeasureFamily d) (lineSubspace '' S) ↔
      IsSMUniquenessSet S := by
  rw [isCramerWoldSystem_iff, isSMUniquenessSet_iff]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ A _ _ ↦ Subsingleton.elim A 0, fun _ P Q hP hQ _ ↦ ?_⟩
    have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_multivariateTMeasureFamily hP
    have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_multivariateTMeasureFamily hQ
    exact eq_of_isProbabilityMeasure_fin_zero P Q
  · constructor
    · intro hcw A hA hzero
      obtain ⟨ε, hε_pos, hB_pd⟩ := exists_pos_one_add_smul_posDef hA
      have hP_mem : multivariateTMeasure 1 0 (1 : Matrix (Fin d) (Fin d) ℝ) ∈
          multivariateTMeasureFamily d :=
        multivariateTMeasure_mem_multivariateTMeasureFamily le_rfl 0 Matrix.PosDef.one
      have hQ_mem : multivariateTMeasure 1 0 (1 + ε • A) ∈ multivariateTMeasureFamily d :=
        multivariateTMeasure_mem_multivariateTMeasureFamily le_rfl 0 hB_pd
      have hPQ : multivariateTMeasure 1 0 (1 : Matrix (Fin d) (Fin d) ℝ) =
          multivariateTMeasure 1 0 (1 + ε • A) := by
        refine hcw hP_mem hQ_mem ?_
        rintro _ ⟨x, hxS, rfl⟩
        by_cases hx0 : x = 0
        · subst hx0
          have : IsProbabilityMeasure
              (multivariateTMeasure 1 (0 : EuclideanSpace ℝ (Fin d)) 1) :=
            isProbabilityMeasure_of_mem_multivariateTMeasureFamily hP_mem
          have : IsProbabilityMeasure
              (multivariateTMeasure 1 (0 : EuclideanSpace ℝ (Fin d)) (1 + ε • A)) :=
            isProbabilityMeasure_of_mem_multivariateTMeasureFamily hQ_mem
          rw [lineSubspace_zero]
          exact projMeasure_bot _ _
        · rw [projMeasure_lineSubspace_eq_iff_map_inner_eq_of_ne_zero _ _ hx0,
            map_inner_multivariateTMeasure_of_ne_zero le_rfl 0 Matrix.PosDef.one hx0,
            map_inner_multivariateTMeasure_of_ne_zero le_rfl 0 hB_pd hx0]
          congr 2
          rw [dotProduct_one_add_smul_mulVec, hzero x hxS, mul_zero, add_zero]
      have hcov_eq : (1 : Matrix (Fin d) (Fin d) ℝ) = 1 + ε • A :=
        (multivariateTMeasure_injective hd le_rfl le_rfl Matrix.PosDef.one hB_pd hPQ).2.2
      have hsmul0 : ε • A = 0 := add_eq_left.mp hcov_eq.symm
      exact (smul_eq_zero.mp hsmul0).resolve_left hε_pos.ne'
    · intro hS P Q hP hQ hproj
      rcases hP with ⟨ν₁, μ₁, cov₁, hν₁, hcov₁, rfl⟩
      rcases hQ with ⟨ν₂, μ₂, cov₂, hν₂, hcov₂, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := params_eq_of_isSMUniquenessSet_of_proj_eq hd
        (isSMUniquenessSet_iff.mpr hS) hν₁ hν₂ hcov₁ hcov₂
        fun x hxS ↦ hproj (lineSubspace x) ⟨x, hxS, rfl⟩
      rfl

/-- Along every nonzero vector `x ≠ 0`, the projected family of multivariate Student-$t$
distributions onto `lineSubspace x` is linearly independent. -/
theorem isMeasureLinearIndependent_projMeasure_multivariateTMeasureFamily {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    IsMeasureLinearIndependent
      {projMeasure P (lineSubspace x) | P ∈ multivariateTMeasureFamily d} := by
  rw [isMeasureLinearIndependent_projMeasure_lineSubspace_iff hx]
  refine isMeasureLinearIndependent_univariateT.mono ?_
  rintro _ ⟨_, ⟨ν, μ, cov, hν, hcov, rfl⟩, rfl⟩
  rw [univariateTFamily_def]
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
  have hq : 0 < dotProduct x.ofLp (cov.mulVec x.ofLp) := by
    simpa using hcov.dotProduct_mulVec_pos hx_ofLp
  exact ⟨ν, ⟪μ, x⟫, Real.sqrt (dotProduct x.ofLp (cov.mulVec x.ofLp)), hν,
    Real.sqrt_pos.mpr hq, map_inner_multivariateTMeasure_of_ne_zero hν μ hcov hx⟩

private lemma mul_div_two_eq_mul_symMatrixDim_sub_one {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    k * (d ^ 2 + d - 2) / 2 = k * (symMatrixDim d - 1) := by
  have htwo := two_mul_symMatrixDim d
  have hpos := symMatrixDim_pos hd
  have heven : d ^ 2 + d - 2 = 2 * (symMatrixDim d - 1) := by omega
  have hprod : k * (d ^ 2 + d - 2) = 2 * (k * (symMatrixDim d - 1)) := by
    rw [heven]; ring
  rw [hprod, Nat.mul_div_right _ (by omega)]

/-- **Cramér–Wold theorem for mixtures of multivariate Student-$t$ distributions**: let `P, Q` each
be convex combinations of `m` multivariate Student-$t$ distributions on `EuclideanSpace ℝ (Fin d)`,
and let `S` be a strong symmetric-matrix uniqueness set containing at least
`(2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1` vectors. If `projMeasure P (lineSubspace x) =
projMeasure Q (lineSubspace x)` for all `x ∈ S`, then `P = Q`. -/
theorem cramerWold_tMixture {d m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsTMixtureOfCard d m P) (hQ : IsTMixtureOfCard d m Q)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsStrongSMUniquenessSet S)
    (hcard : (((2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1 : ℕ) : ENat) ≤ S.encard)
    (hproj : ∀ x ∈ S, projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)) :
    P = Q := by
  have hm : 1 ≤ m := IsMixtureOfCard.one_le hP
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    exact eq_of_isProbabilityMeasure_fin_zero P Q
  · have hcard_eq : (2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1 =
        (2 * m - 1) * (symMatrixDim d - 1) + 1 := by
      rw [mul_div_two_eq_mul_symMatrixDim_sub_one hd (2 * m - 1)]
    have hcard' : (((2 * m - 1) * (symMatrixDim d - 1) + 1 : ℕ) : ENat) ≤ S.encard :=
      hcard_eq ▸ hcard
    have hD_le : (symMatrixDim d : ENat) ≤ S.encard := by
      refine le_trans (Nat.cast_le.mpr ?_) hcard'
      have hD_pos : 1 ≤ symMatrixDim d := symMatrixDim_pos hd
      have h2m : 1 ≤ 2 * m - 1 := by omega
      have hmul : 1 * (symMatrixDim d - 1) ≤ (2 * m - 1) * (symMatrixDim d - 1) :=
        Nat.mul_le_mul_right _ h2m
      omega
    have h0_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ S :=
      zero_notMem_of_isStrongSMUniquenessSet hd hS hD_le
    refine cramerWold_mixture
      (calP := multivariateTMeasureFamily d)
      (calH := lineSubspace '' S)
      (fun _ hR ↦ isProbabilityMeasure_of_mem_multivariateTMeasureFamily hR)
      hm
      (fun H hH ↦ ?_)
      (fun C hC ↦ ?_)
      hP hQ
      (fun H hH ↦ ?_)
    · rcases hH with ⟨x, hxS, rfl⟩
      exact isMeasureLinearIndependent_projMeasure_multivariateTMeasureFamily
        (fun hx0 ↦ h0_notMem (hx0 ▸ hxS))
    · let preC : Fin (2 * m - 1) → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i ↦ lineSubspace ⁻¹' (C i)
      have hcov : S ⊆ ⋃ i : Fin (2 * m - 1), preC i := fun x hxS ↦ by
        have hxH : lineSubspace x ∈ ⋃ i, C i := by
          rw [(isIndexedPartition_iff.mp hC).2]; exact ⟨x, hxS, rfl⟩
        rcases Set.mem_iUnion.mp hxH with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      obtain ⟨i, hi_sm⟩ := hS.exists_inter_isSMUniquenessSet hd hcard' hcov
      refine ⟨i, ((isCramerWoldSystem_multivariateTMeasureFamily_iff
        (S ∩ preC i)).mpr hi_sm).mono Subset.rfl ?_⟩
      rintro _ ⟨y, ⟨_, hyC⟩, rfl⟩
      exact hyC
    · rcases hH with ⟨x, hxS, rfl⟩
      exact hproj x hxS

/-- **Linear independence of multivariate Student-$t$ distributions**: for every dimension `d`, the
family `multivariateTMeasureFamily d` is linearly independent. -/
theorem isMeasureLinearIndependent_multivariateTMeasureFamily (d : ℕ) :
    IsMeasureLinearIndependent (multivariateTMeasureFamily d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let P₀ : Measure (EuclideanSpace ℝ (Fin 0)) := stdMultivariateTMeasure 0 1
    have hP₀_prob : IsProbabilityMeasure P₀ := isProbabilityMeasure_stdMultivariateTMeasure le_rfl
    refine (isMeasureLinearIndependent_singleton P₀).mono fun Q hQ ↦ ?_
    have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_multivariateTMeasureFamily hQ
    exact Set.mem_singleton_iff.mpr (eq_of_isProbabilityMeasure_fin_zero Q P₀)
  · rw [isMeasureLinearIndependent_iff, isMeasureLinearDependent_iff]
    rintro ⟨n, hn, R, lam, hR_inj, hR_mem, hlam_ne, hsum⟩
    let PairType := {p : Fin n × Fin n // p.1 ≠ p.2}
    let N : ℕ := Fintype.card PairType
    let ePair : Fin N ≃ PairType := (Fintype.equivFin PairType).symm
    let k : ℕ := N * (symMatrixDim d - 1) + symMatrixDim d
    have hD_pos : 1 ≤ symMatrixDim d := symMatrixDim_pos hd
    have hk_ge_D : symMatrixDim d ≤ k := by dsimp [k]; omega
    obtain ⟨S, _, hS_card, hS_strong⟩ := exists_strongSMUniquenessSet_encard_eq hd hk_ge_D
    have hD_le_S : (symMatrixDim d : ENat) ≤ S.encard := by
      rw [hS_card]; exact Nat.cast_le.mpr hk_ge_D
    have h0_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ S :=
      zero_notMem_of_isStrongSMUniquenessSet hd hS_strong hD_le_S
    have hex_dir : ∃ x₀ ∈ S,
        Function.Injective (fun j : Fin n ↦ (R j).map (fun y ↦ ⟪y, x₀⟫)) := by
      by_contra hall
      push Not at hall
      let bad : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun idx ↦
        {x : EuclideanSpace ℝ (Fin d) |
          projMeasure (R (ePair idx).1.1) (lineSubspace x) =
            projMeasure (R (ePair idx).1.2) (lineSubspace x)}
      have hcov : S ⊆ ⋃ idx : Fin N, bad idx := fun x hxS ↦ by
        obtain ⟨i, j, hij_eq, hij_ne⟩ : ∃ i j : Fin n,
            (R i).map (fun y ↦ ⟪y, x⟫) = (R j).map (fun y ↦ ⟪y, x⟫) ∧ i ≠ j := by
          simpa [Function.Injective] using hall x hxS
        have hx0 : x ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hxS)
        have hproj_eq : projMeasure (R i) (lineSubspace x) =
            projMeasure (R j) (lineSubspace x) :=
          (projMeasure_lineSubspace_eq_iff_map_inner_eq_of_ne_zero _ _ hx0).mpr hij_eq
        let p : PairType := ⟨(i, j), hij_ne⟩
        refine Set.mem_iUnion.mpr ⟨ePair.symm p, ?_⟩
        simpa [bad] using hproj_eq
      have hcard_pigeon : ((N * (symMatrixDim d - 1) + 1 : ℕ) : ENat) ≤ S.encard := by
        rw [hS_card]; exact Nat.cast_le.mpr (by dsimp [k]; omega)
      obtain ⟨idx, hsm⟩ := hS_strong.exists_inter_isSMUniquenessSet hd hcard_pigeon hcov
      have hcw := (isCramerWoldSystem_multivariateTMeasureFamily_iff (S ∩ bad idx)).mpr hsm
      have hReq : R (ePair idx).1.1 = R (ePair idx).1.2 := by
        refine (isCramerWoldSystem_iff.mp hcw) (hR_mem _) (hR_mem _) ?_
        rintro _ ⟨x, ⟨_, hx_bad⟩, rfl⟩
        exact hx_bad
      exact (ePair idx).2 (hR_inj hReq)
    obtain ⟨x₀, hx₀S, hinj_proj⟩ := hex_dir
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ h0_notMem (h0 ▸ hx₀S)
    have hinner_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x₀⟫) :=
      (continuous_id.inner continuous_const).measurable
    refine (isMeasureLinearIndependent_iff.mp isMeasureLinearIndependent_univariateT)
      (isMeasureLinearDependent_iff.mpr ⟨n, hn,
        fun j ↦ (R j).map (fun y ↦ ⟪y, x₀⟫), lam, hinj_proj, ?_, hlam_ne, ?_⟩)
    · intro j
      rw [univariateTFamily_def]
      rcases hR_mem j with ⟨ν, μ, cov, hν, hcov, hRj⟩
      have hx₀_ofLp : x₀.ofLp ≠ 0 := fun h0 ↦ hx₀_ne (WithLp.ofLp_injective 2 h0)
      have hq : 0 < dotProduct x₀.ofLp (cov.mulVec x₀.ofLp) := by
        simpa using hcov.dotProduct_mulVec_pos hx₀_ofLp
      exact ⟨ν, ⟪μ, x₀⟫, Real.sqrt (dotProduct x₀.ofLp (cov.mulVec x₀.ofLp)),
        hν, Real.sqrt_pos.mpr hq,
        by dsimp only; rw [hRj, map_inner_multivariateTMeasure_of_ne_zero hν μ hcov hx₀_ne]⟩
    · intro B hB
      have hreal : ∀ j : Fin n,
          ((R j).map (fun y ↦ ⟪y, x₀⟫)).real B =
            (R j).real ((fun y ↦ ⟪y, x₀⟫) ⁻¹' B) := fun j ↦ by
        simp [Measure.real, Measure.map_apply hinner_meas hB]
      simp_rw [hreal]
      exact hsum ((fun y ↦ ⟪y, x₀⟫) ⁻¹' B) (hinner_meas hB)

/-- **Mixture identifiability of multivariate Student-$t$ distributions**: for every dimension `d`,
`multivariateTMeasureFamily d` is identifiable. -/
theorem isIdentifiable_multivariateTMeasureFamily (d : ℕ) :
    IsIdentifiable (multivariateTMeasureFamily d) :=
  (isIdentifiable_iff_isMeasureLinearIndependent
    (fun _ hP ↦ isProbabilityMeasure_of_mem_multivariateTMeasureFamily hP)).mpr
    (isMeasureLinearIndependent_multivariateTMeasureFamily d)

/-! ### 5. Concrete intended-domain joint non-vacuity (`d = 2`, `m = 2`) -/

/-- Explicit `7`-element strong symmetric-matrix uniqueness set
`{(1, k) | k ∈ {0, 1, 2, 3, 4, 5, 6}}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def explicitStrongSMSetSeven : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (fun k : Fin 7 ↦ WithLp.toLp 2 ![(1 : ℝ), (k.1 : ℝ)])

/-- Explicit unfolding of `explicitStrongSMSetSeven`. -/
theorem explicitStrongSMSetSeven_def :
    explicitStrongSMSetSeven =
      Set.range (fun k : Fin 7 ↦ WithLp.toLp 2 ![(1 : ℝ), (k.1 : ℝ)]) := by
  rfl

/-- `explicitStrongSMSetSeven` has exact cardinality `7` and is a strong sm-uniqueness set in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem encard_and_isStrongSMUniquenessSet_explicitStrongSMSetSeven :
    explicitStrongSMSetSeven.encard = 7 ∧
      IsStrongSMUniquenessSet explicitStrongSMSetSeven := by
  let v : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(1 : ℝ), (k.1 : ℝ)]
  have hvinj : Function.Injective v := by
    intro k₁ k₂ hk
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hk
    change (k₁.1 : ℝ) = (k₂.1 : ℝ) at h1
    exact Fin.ext (Nat.cast_injective h1)
  constructor
  · rw [explicitStrongSMSetSeven_def, hvinj.encard_range, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    rfl
  · refine isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear ?_ ?_
    · rintro ⟨k, hk⟩
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hk
      norm_num at h0
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      have hk_ne : (k₂.1 : ℝ) ≠ (k₁.1 : ℝ) := by
        intro heq
        exact hne (congrArg v (Fin.ext (Nat.cast_injective heq)).symm)
      change (1 : ℝ) * (k₂.1 : ℝ) - (k₁.1 : ℝ) * (1 : ℝ) ≠ 0
      intro hzero
      apply hk_ne
      linarith

private lemma posDef_witnessCovOne :
    (Matrix.of ![![(2 : ℝ), 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    rcases hnz with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private lemma posDef_witnessCovTwo :
    (Matrix.of ![![(3 : ℝ), -1], ![-1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    rcases hnz with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]

/-- **Concrete intended-domain joint non-vacuity for `cramerWold_tMixture` (`d = 2`, `m = 2`)**:
exhibits two genuinely distinct `2`-component mixtures `P` and `R` of bivariate Student-$t$
distributions with distinct degrees of freedom (`ν₁ = 1`, `ν₂ = 3`), distinct nonzero means, and
non-diagonal positive-definite covariance matrices, together with the explicit `7`-line strong
sm-uniqueness set `explicitStrongSMSetSeven`, verifying that all hypotheses of
`cramerWold_tMixture` hold jointly and force projection separation on `explicitStrongSMSetSeven`
whenever mixture weights differ. -/
theorem nonvacuity_tMixture_two_two :
    let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 3]
    let cov₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let cov₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), -1], ![-1, 2]]
    let P₁ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateTMeasure 1 μ₁ cov₁
    let P₂ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateTMeasure 3 μ₂ cov₂
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / 3 : ℝ) • P₁ + ENNReal.ofReal (2 / 3 : ℝ) • P₂
    let Q : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (2 / 3 : ℝ) • P₂ + ENNReal.ofReal (1 / 3 : ℝ) • P₁
    let R : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / 2 : ℝ) • P₁ + ENNReal.ofReal (1 / 2 : ℝ) • P₂
    cov₁.PosDef ∧ cov₁ 0 1 ≠ 0 ∧ cov₂.PosDef ∧ cov₂ 0 1 ≠ 0 ∧
      P₁ ∈ multivariateTMeasureFamily 2 ∧ P₂ ∈ multivariateTMeasureFamily 2 ∧ P₁ ≠ P₂ ∧
      IsTMixtureOfCard 2 2 P ∧ IsTMixtureOfCard 2 2 Q ∧ IsTMixtureOfCard 2 2 R ∧
      IsStrongSMUniquenessSet explicitStrongSMSetSeven ∧
      (((2 * 2 - 1) * (2 ^ 2 + 2 - 2) / 2 + 1 : ℕ) : ENat) ≤ explicitStrongSMSetSeven.encard ∧
      (∀ x ∈ explicitStrongSMSetSeven,
        projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)) ∧
      P ≠ R ∧
      ∃ x ∈ explicitStrongSMSetSeven,
        projMeasure P (lineSubspace x) ≠ projMeasure R (lineSubspace x) := by
  intro μ₁ μ₂ cov₁ cov₂ P₁ P₂ P Q R
  have hcov₁ : cov₁.PosDef := posDef_witnessCovOne
  have hcov₂ : cov₂.PosDef := posDef_witnessCovTwo
  have hP₁_mem : P₁ ∈ multivariateTMeasureFamily 2 :=
    multivariateTMeasure_mem_multivariateTMeasureFamily (by omega) μ₁ hcov₁
  have hP₂_mem : P₂ ∈ multivariateTMeasureFamily 2 :=
    multivariateTMeasure_mem_multivariateTMeasureFamily (by omega) μ₂ hcov₂
  have hP₁_ne_P₂ : P₁ ≠ P₂ := fun heq ↦ by
    have hν := (multivariateTMeasure_injective (by omega) (by omega) (by omega) hcov₁ hcov₂ heq).1
    omega
  have hP_mix : IsTMixtureOfCard 2 2 P := by
    rw [isTMixtureOfCard_iff, isMixtureOfCard_iff]
    refine ⟨![P₁, P₂], ![(1 / 3 : ℝ), 2 / 3], fun j ↦ by fin_cases j <;> assumption,
      fun j ↦ by fin_cases j <;> norm_num, by rw [Fin.sum_univ_two]; norm_num, ?_⟩
    rw [Fin.sum_univ_two]; rfl
  have hQ_mix : IsTMixtureOfCard 2 2 Q := by
    rw [isTMixtureOfCard_iff, isMixtureOfCard_iff]
    refine ⟨![P₂, P₁], ![(2 / 3 : ℝ), 1 / 3], fun j ↦ by fin_cases j <;> assumption,
      fun j ↦ by fin_cases j <;> norm_num, by rw [Fin.sum_univ_two]; norm_num, ?_⟩
    rw [Fin.sum_univ_two]; rfl
  have hR_mix : IsTMixtureOfCard 2 2 R := by
    rw [isTMixtureOfCard_iff, isMixtureOfCard_iff]
    refine ⟨![P₁, P₂], ![(1 / 2 : ℝ), 1 / 2], fun j ↦ by fin_cases j <;> assumption,
      fun j ↦ by fin_cases j <;> norm_num, by rw [Fin.sum_univ_two]; norm_num, ?_⟩
    rw [Fin.sum_univ_two]; rfl
  obtain ⟨hencard, hstrong⟩ := encard_and_isStrongSMUniquenessSet_explicitStrongSMSetSeven
  have hcard : (((2 * 2 - 1) * (2 ^ 2 + 2 - 2) / 2 + 1 : ℕ) : ENat) ≤
      explicitStrongSMSetSeven.encard := by
    rw [hencard]; norm_num
  have hPQ_eq : P = Q := add_comm _ _
  have hP_ne_R : P ≠ R := by
    intro hPR
    have hP₁_prob : IsProbabilityMeasure P₁ :=
      isProbabilityMeasure_of_mem_multivariateTMeasureFamily hP₁_mem
    have hP₂_prob : IsProbabilityMeasure P₂ :=
      isProbabilityMeasure_of_mem_multivariateTMeasureFamily hP₂_mem
    have hpair_fin : ∀ j ∈ (Finset.univ : Finset (Fin 2)), IsFiniteMeasure (![P₁, P₂] j) :=
      fun j _ ↦ by fin_cases j <;> dsimp <;> infer_instance
    refine (isMeasureLinearIndependent_iff.mp
      (isMeasureLinearIndependent_multivariateTMeasureFamily 2))
      (isMeasureLinearDependent_iff.mpr
        ⟨2, by omega, ![P₁, P₂], ![(-1 / 6 : ℝ), 1 / 6], ?_, ?_, ?_, ?_⟩)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [hP₁_ne_P₂, hP₁_ne_P₂.symm] at hij ⊢
    · intro j; fin_cases j <;> assumption
    · intro j; fin_cases j <;> norm_num
    · intro B _
      have hP_B : P.real B = (1 / 3 : ℝ) * P₁.real B + (2 / 3 : ℝ) * P₂.real B := by
        have hsum_eq : P = ∑ j : Fin 2,
            ENNReal.ofReal (![(1 / 3 : ℝ), 2 / 3] j) • (![P₁, P₂] j) := by
          rw [Fin.sum_univ_two]; rfl
        rw [hsum_eq, measureReal_sum_ofReal_smul Finset.univ ![P₁, P₂] ![(1 / 3 : ℝ), 2 / 3]
          hpair_fin (fun j _ ↦ by fin_cases j <;> norm_num) B, Fin.sum_univ_two]
        rfl
      have hR_B : R.real B = (1 / 2 : ℝ) * P₁.real B + (1 / 2 : ℝ) * P₂.real B := by
        have hsum_eq : R = ∑ j : Fin 2,
            ENNReal.ofReal (![(1 / 2 : ℝ), 1 / 2] j) • (![P₁, P₂] j) := by
          rw [Fin.sum_univ_two]; rfl
        rw [hsum_eq, measureReal_sum_ofReal_smul Finset.univ ![P₁, P₂] ![(1 / 2 : ℝ), 1 / 2]
          hpair_fin (fun j _ ↦ by fin_cases j <;> norm_num) B, Fin.sum_univ_two]
        rfl
      have hB_eq : P.real B = R.real B := congrArg (fun μ : Measure _ ↦ μ.real B) hPR
      rw [hP_B, hR_B] at hB_eq
      rw [Fin.sum_univ_two]
      change (-1 / 6 : ℝ) * P₁.real B + (1 / 6 : ℝ) * P₂.real B = 0
      linarith
  have hsep : ∃ x ∈ explicitStrongSMSetSeven,
      projMeasure P (lineSubspace x) ≠ projMeasure R (lineSubspace x) := by
    by_contra hall
    push Not at hall
    exact hP_ne_R (cramerWold_tMixture hP_mix hR_mix hstrong hcard hall)
  exact ⟨hcov₁, by simp [cov₁], hcov₂, by simp [cov₂], hP₁_mem, hP₂_mem, hP₁_ne_P₂,
    hP_mix, hQ_mix, hR_mix, hstrong, hcard, fun x _ ↦ by rw [hPQ_eq], hP_ne_R, hsep⟩

end Papers.arxiv_2410_22038
