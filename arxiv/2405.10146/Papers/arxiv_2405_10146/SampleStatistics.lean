module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2405_10146/README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2405_10146.LpTools
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sample Mean and (Cross-)Covariance Statistics and Gaussian $L^{\ge 2}$ Moments

Formalization of the concrete statistical parameters and sample estimators used in Appendix A of
Arne Bouillon, Toon Ingelaere, and Giovanni Samaey,
*Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods*
(`arXiv:2405.10146v1`, `ms.tex`):

1. **Gaussian $L^{\ge 2}$ membership**: any random vector with law `multivariateGaussian m S` or
   `stdGaussian E` belongs to `MemLpGeTwo` via Fernique's theorem.
2. **Population and sample mean (`meanVec`, `sampleMeanVec`)**: definition, linearity, $L^{\ge 2}$
   closure, and all four concrete bounds matching Assumption 3
   in `\label{lmm:apdx-proofs:theta:E}`.
3. **Population and sample (cross-)covariance (`ProbabilityTheory.crossCovMatrix`, `sampleCrossCov`,
   `sampleCov`)**: bridges to `TauCeti.covMatrix`, symmetry and positive semidefiniteness,
   operator-norm and Lipschitz bounds, algebraic centering decomposition for $J \ge 2$, and all
   four concrete bounds matching Assumption 3 for the unnamed
   covariance lemma in Appendix A.

## Main declarations

* **Gaussian moments**: `memLpGeTwo_of_hasLaw_isGaussian`,
  `memLpGeTwo_of_hasLaw_multivariateGaussian`, `memLpGeTwo_of_hasLaw_stdGaussian`.
* **Means**: `meanVec`, `meanVec_def`, `sampleMeanVec`, `sampleMeanVec_def`, `sampleMeanVec_apply`,
  `memLpGeTwo_sampleMeanVec`, `rvLpNorm_sampleMeanVec_sub_le`,
  `rvLpNorm_sampleMeanVec_sub_sub_meanVec_le`, `rvLpNorm_sampleMeanVec_sub_meanVec_le`,
  `norm_meanVec_le`, `rvLpNorm_sampleMeanVec_le`.
* **(Cross-)covariances**: `crossCovMatrix_zero_left`, `crossCovMatrix_zero_right`,
  `isHermitian_crossCovMatrix_self`, `posSemidef_crossCovMatrix_self`, `norm_crossCovMatrix_le`,
  `norm_crossCovMatrix_sub_le`, `sampleCrossCov`, `sampleCrossCov_def`, `sampleCrossCov_apply`,
  `sampleCrossCov_of_le_one`, `sampleCov`, `isHermitian_sampleCov`, `posSemidef_sampleCov`,
  `memLpGeTwo_sampleCrossCov`, `sampleCrossCov_eq_sub_outer_mean`,
  `rvLpNorm_sampleCrossCov_sub_le`, `rvLpNorm_sampleCrossCov_sub_sub_crossCovMatrix_le`,
  `rvLpNorm_sampleCrossCov_sub_crossCovMatrix_le`, `rvLpNorm_sampleCrossCov_le`.

## Source correspondence

Anchored to `ms.tex`, Appendix A:
* `\label{lmm:apdx-proofs:theta:E}` (and `\label{ass:frame:def:theta}`(i)--(iv) for sample means):
  `rvLpNorm_sampleMeanVec_sub_le`, `rvLpNorm_sampleMeanVec_sub_sub_meanVec_le`,
  `rvLpNorm_sampleMeanVec_sub_meanVec_le`, `norm_meanVec_le`, `rvLpNorm_sampleMeanVec_le`.
* Unnamed covariance lemma in Appendix A (`\label{ass:frame:def:theta}`(i)--(iv) for sample
  (cross-)covariances): `rvLpNorm_sampleCrossCov_sub_le`,
  `rvLpNorm_sampleCrossCov_sub_sub_crossCovMatrix_le`,
  `rvLpNorm_sampleCrossCov_sub_crossCovMatrix_le`, `norm_crossCovMatrix_le`,
  `rvLpNorm_sampleCrossCov_le`.
* `\label{rem:apdx-proofs:ipm:cov}` (PSD of population and single-level sample covariances):
  `posSemidef_crossCovMatrix_self`, `posSemidef_sampleCov`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

/-! ### 1. Gaussian $L^{\ge 2}$ Membership -/

section GaussianMemLpGeTwo

/-- Any random vector whose law is a Gaussian measure on a second-countable Banach space belongs
to `MemLpGeTwo`. -/
theorem memLpGeTwo_of_hasLaw_isGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ] {ξ : Ω → E}
    (hξ : HasLaw ξ μ P) : MemLpGeTwo P ξ :=
  fun _ _ ↦ hξ.memLp (IsGaussian.memLp_id μ _ ENNReal.ofReal_ne_top)

/-- A random vector distributed as `multivariateGaussian m S` belongs to `MemLpGeTwo`. -/
theorem memLpGeTwo_of_hasLaw_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : HasLaw ξ (multivariateGaussian m S) P) : MemLpGeTwo P ξ :=
  memLpGeTwo_of_hasLaw_isGaussian hξ

/-- A random vector distributed as `stdGaussian E` on a finite-dimensional real inner product
space belongs to `MemLpGeTwo`. -/
theorem memLpGeTwo_of_hasLaw_stdGaussian {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ξ : Ω → E}
    (hξ : HasLaw ξ (stdGaussian E) P) : MemLpGeTwo P ξ :=
  memLpGeTwo_of_hasLaw_isGaussian hξ

end GaussianMemLpGeTwo

/-! ### 2. Population Mean and Sample Mean -/

section MeanVec

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- Population mean $\mathbb{E}[u] = \int_\Omega u(\omega)\,\mathrm{d}P(\omega)$ of a
`EuclideanSpace ℝ (Fin d)`-valued random vector. -/
def meanVec (P : Measure Ω) (u : Ω → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, u ω ∂P

/-- Definitional expansion of `meanVec`. -/
theorem meanVec_def (P : Measure Ω) (u : Ω → EuclideanSpace ℝ (Fin d)) :
    meanVec P u = ∫ ω, u ω ∂P := rfl

/-- The population mean of the zero random vector is zero. -/
@[simp]
theorem meanVec_zero (P : Measure Ω) :
    meanVec P (0 : Ω → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [meanVec_def]

/-- On a probability space, the population mean of a constant vector equals that constant. -/
@[simp]
theorem meanVec_const [IsProbabilityMeasure P] (c : EuclideanSpace ℝ (Fin d)) :
    meanVec P (fun _ ↦ c) = c := by
  simp [meanVec_def]

/-- Linearity of `meanVec` under addition of integrable random vectors. -/
theorem meanVec_add {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : Integrable u P)
    (hv : Integrable v P) :
    meanVec P (fun ω ↦ u ω + v ω) = meanVec P u + meanVec P v := by
  simpa only [meanVec_def] using integral_add hu hv

/-- Linearity of `meanVec` under subtraction of integrable random vectors. -/
theorem meanVec_sub {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : Integrable u P)
    (hv : Integrable v P) :
    meanVec P (fun ω ↦ u ω - v ω) = meanVec P u - meanVec P v := by
  simpa only [meanVec_def] using integral_sub hu hv

/-- Scalar homogeneity of `meanVec`. -/
theorem meanVec_smul (c : ℝ) (u : Ω → EuclideanSpace ℝ (Fin d)) :
    meanVec P (fun ω ↦ c • u ω) = c • meanVec P u := by
  simpa only [meanVec_def] using integral_smul c u

/-- Coordinate evaluation commutes with `meanVec` for integrable vectors. -/
theorem meanVec_eval {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : Integrable u P) (i : Fin d) :
    meanVec P u i = ∫ ω, u ω i ∂P := by
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hu
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, meanVec_def] using h.symm

/-- Pulling back along a measure-preserving map preserves `meanVec`. -/
theorem meanVec_comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {f : Ω' → Ω} {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : AEStronglyMeasurable u P)
    (hf : MeasurePreserving f P' P) :
    meanVec P' (u ∘ f) = meanVec P u := by
  rw [meanVec_def, meanVec_def, ← hf.map_eq, integral_map hf.aemeasurable (hf.map_eq.symm ▸ hu)]
  rfl

end MeanVec

section SampleMeanVec

variable {Ω : Type*} {J d : ℕ}

/-- Sample mean $E(\bm u)(\omega) = J^{-1} \sum_{j=1}^J u_j(\omega)$ of an ensemble of
`EuclideanSpace ℝ (Fin d)`-valued random vectors. -/
def sampleMeanVec {J d : ℕ} (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω

/-- Definitional expansion of `sampleMeanVec`. -/
theorem sampleMeanVec_def (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) :
    sampleMeanVec u = fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω := rfl

/-- Pointwise evaluation formula for `sampleMeanVec`. -/
@[simp, grind =]
theorem sampleMeanVec_apply (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec u ω = (J : ℝ)⁻¹ • ∑ j : Fin J, u j ω := rfl

/-- Over an empty ensemble (`J = 0`), `sampleMeanVec` vanishes. -/
theorem sampleMeanVec_zero (u : Fin 0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec u ω = 0 := by
  simp [sampleMeanVec_apply]

/-- Coordinate evaluation of `sampleMeanVec`. -/
theorem sampleMeanVec_eval (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin d) :
    sampleMeanVec u ω i = (J : ℝ)⁻¹ * ∑ j : Fin J, u j ω i := by
  simp [sampleMeanVec_apply, Finset.sum_apply, smul_eq_mul]

/-- Additivity of `sampleMeanVec`. -/
theorem sampleMeanVec_add (u₁ u₂ : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec (fun j ω' ↦ u₁ j ω' + u₂ j ω') ω =
      sampleMeanVec u₁ ω + sampleMeanVec u₂ ω := by
  simp [sampleMeanVec_apply, Finset.sum_add_distrib, smul_add]

/-- Subtractiveness of `sampleMeanVec`. -/
theorem sampleMeanVec_sub (u₁ u₂ : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec (fun j ω' ↦ u₁ j ω' - u₂ j ω') ω =
      sampleMeanVec u₁ ω - sampleMeanVec u₂ ω := by
  simp [sampleMeanVec_apply, Finset.sum_sub_distrib, smul_sub]

/-- Negation equivariance of `sampleMeanVec`. -/
theorem sampleMeanVec_neg (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec (fun j ω' ↦ -u j ω') ω = -sampleMeanVec u ω := by
  simp [sampleMeanVec_apply, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `sampleMeanVec`. -/
theorem sampleMeanVec_smul (c : ℝ) (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec (fun j ω' ↦ c • u j ω') ω = c • sampleMeanVec u ω := by
  simp [sampleMeanVec_apply, ← Finset.smul_sum, smul_comm (J : ℝ)⁻¹ c]

/-- On a nonempty ensemble (`J > 0`), `sampleMeanVec` preserves constants. -/
theorem sampleMeanVec_const (hJ : 0 < J) (c : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleMeanVec (fun (_ : Fin J) (_ : Ω) ↦ c) ω = c := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [sampleMeanVec_apply, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hJ0, one_smul]

/-- Centered ensemble deviations sum to zero when `J > 0`. -/
theorem sum_sub_sampleMeanVec (hJ : 0 < J) (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ∑ j : Fin J, (u j ω - sampleMeanVec u ω) = 0 := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    sampleMeanVec_apply, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hJ0, one_smul, sub_self]

/-- `MeasureTheory.MemLp` closure for `sampleMeanVec`. -/
theorem memLp_sampleMeanVec [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {u : Fin J → Ω → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, MemLp (u j) p P) :
    MemLp (sampleMeanVec u) p P := by
  have hsum : MemLp (fun ω ↦ ∑ j : Fin J, u j ω) p P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hu j
  exact hsum.const_smul (J : ℝ)⁻¹

/-- `MemLpGeTwo` closure for `sampleMeanVec`. -/
theorem memLpGeTwo_sampleMeanVec [MeasurableSpace Ω] {P : Measure Ω}
    {u : Fin J → Ω → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, MemLpGeTwo P (u j)) :
    MemLpGeTwo P (sampleMeanVec u) :=
  fun p hp ↦ memLp_sampleMeanVec fun j ↦ (hu j).memLp p hp

end SampleMeanVec

section MeanBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J d : ℕ}

private lemma iIndepFun_comp_mp {Ω' E : Type*} [MeasurableSpace Ω'] [MeasurableSpace E]
    {P' : Measure Ω'} {π : Fin J → Ω' → Ω}
    (hπ_mp : ∀ j, MeasurePreserving (π j) P' P) (hπ_indep : iIndepFun π P')
    {f : Ω → E} (hf : AEMeasurable f P) :
    iIndepFun (fun j ω' ↦ f (π j ω')) P' :=
  hπ_indep.comp₀ (fun _ ↦ f) (fun j ↦ (hπ_mp j).aemeasurable)
    (fun j ↦ by rw [(hπ_mp j).map_eq]; exact hf)

private lemma rvLpNorm_sub_meanVec_le_two_mul [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p)
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u (ENNReal.ofReal p) P) :
    rvLpNorm P p (fun ω ↦ u ω - meanVec P u) ≤ 2 * rvLpNorm P p u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc rvLpNorm P p (fun ω ↦ u ω - meanVec P u)
      ≤ rvLpNorm P p u + rvLpNorm P p (fun _ ↦ meanVec P u) :=
        rvLpNorm_sub_le hp hu (memLp_const _)
    _ = rvLpNorm P p u + ‖meanVec P u‖ := by rw [rvLpNorm_const hp0]
    _ ≤ rvLpNorm P p u + rvLpNorm P p u :=
        add_le_add le_rfl (norm_integral_le_rvLpNorm hp hu)
    _ = 2 * rvLpNorm P p u := (two_mul _).symm

private lemma rvLpNorm_sub_meanVec_two_le [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 P) :
    rvLpNorm P 2 (fun ω ↦ u ω - meanVec P u) ≤ rvLpNorm P 2 u := by
  set μ := meanVec P u
  have hu_int : Integrable u P := hu.integrable one_le_two
  have hsq_u : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hlin : Integrable (fun ω ↦ 2 * ⟪u ω, μ⟫) P := (hu_int.inner_const μ).const_mul 2
  have hinner : ∫ ω, ⟪u ω, μ⟫ ∂P = ‖μ‖ ^ 2 := by
    rw [show (fun ω ↦ ⟪u ω, μ⟫) = fun ω ↦ ⟪μ, u ω⟫ from funext fun ω ↦ real_inner_comm _ _,
      integral_inner hu_int, ← meanVec_def, real_inner_self_eq_norm_sq]
  have hid : ∫ ω, ‖u ω - μ‖ ^ 2 ∂P = ∫ ω, ‖u ω‖ ^ 2 ∂P - ‖μ‖ ^ 2 := by
    calc ∫ ω, ‖u ω - μ‖ ^ 2 ∂P
        = ∫ ω, (‖u ω‖ ^ 2 - 2 * ⟪u ω, μ⟫) + ‖μ‖ ^ 2 ∂P := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [norm_sub_sq_real]
      _ = (∫ ω, ‖u ω‖ ^ 2 ∂P - 2 * ∫ ω, ⟪u ω, μ⟫ ∂P) + ∫ _ω : Ω, ‖μ‖ ^ 2 ∂P := by
          rw [integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 - 2 * ⟪u ω, μ⟫)
            (hsq_u.sub hlin) (integrable_const _), integral_sub hsq_u hlin, integral_const_mul]
      _ = ∫ ω, ‖u ω‖ ^ 2 ∂P - ‖μ‖ ^ 2 := by
          rw [hinner, integral_const, probReal_univ, one_smul]; ring
  have hle : ∫ ω, ‖u ω - μ‖ ^ (2 : ℝ) ∂P ≤ ∫ ω, ‖u ω‖ ^ (2 : ℝ) ∂P := by
    simp only [Real.rpow_two, hid, sub_le_self_iff]
    exact sq_nonneg _
  rw [rvLpNorm_def, rvLpNorm_def]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
    (by positivity)

/-- **Assumption 3(iv) for `meanVec`**: on a probability space, for `p ≥ 1` and `u ∈ L^p(P)`,
`‖meanVec P u‖ ≤ rvLpNorm P p u`. -/
theorem norm_meanVec_le [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p)
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLp u (ENNReal.ofReal p) P) :
    ‖meanVec P u‖ ≤ rvLpNorm P p u :=
  norm_integral_le_rvLpNorm hp hu

/-- Average-norm upper bound for `sampleMeanVec` when `p ≥ 1`. -/
theorem rvLpNorm_sampleMeanVec_le_avg {p : ℝ} (hp : 1 ≤ p)
    {u : Fin J → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j, MemLp (u j) (ENNReal.ofReal p) P) :
    rvLpNorm P p (sampleMeanVec u) ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, rvLpNorm P p (u j) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [sampleMeanVec_def, rvLpNorm_smul hp0, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (rvLpNorm_sum_le Finset.univ hp fun j _ ↦ hu j) (by positivity)

/-- **Assumption 3(iv) for `sampleMeanVec`**: for `J > 0`, `p ≥ 1`, and a uniform `L^p` bound
`rvLpNorm P p (u j) ≤ C`, `rvLpNorm P p (sampleMeanVec u) ≤ C`. -/
theorem rvLpNorm_sampleMeanVec_le (hJ : 0 < J) {p C : ℝ} (hp : 1 ≤ p)
    {u : Fin J → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j, MemLp (u j) (ENNReal.ofReal p) P) (hbound : ∀ j, rvLpNorm P p (u j) ≤ C) :
    rvLpNorm P p (sampleMeanVec u) ≤ C := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  calc rvLpNorm P p (sampleMeanVec u)
      ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, rvLpNorm P p (u j) := rvLpNorm_sampleMeanVec_le_avg hp hu
    _ ≤ (J : ℝ)⁻¹ * ∑ _j : Fin J, C := by
        gcongr with j; exact hbound j
    _ = C := by simp [hJ0]

/-- **Assumption 3(i) for `sampleMeanVec`**: for `J > 0`, `p ≥ 1`, and ensembles `u₁, u₂` with
`rvLpNorm P p (u₁ j - u₂ j) ≤ C`, `rvLpNorm P p (sampleMeanVec u₁ - sampleMeanVec u₂) ≤ C`. -/
theorem rvLpNorm_sampleMeanVec_sub_le (hJ : 0 < J) {p C : ℝ} (hp : 1 ≤ p)
    {u₁ u₂ : Fin J → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j, MemLp (fun ω ↦ u₁ j ω - u₂ j ω) (ENNReal.ofReal p) P)
    (hbound : ∀ j, rvLpNorm P p (fun ω ↦ u₁ j ω - u₂ j ω) ≤ C) :
    rvLpNorm P p (fun ω ↦ sampleMeanVec u₁ ω - sampleMeanVec u₂ ω) ≤ C := by
  have heq : (fun ω ↦ sampleMeanVec u₁ ω - sampleMeanVec u₂ ω) =
      sampleMeanVec (fun j ω ↦ u₁ j ω - u₂ j ω) :=
    funext fun ω ↦ (sampleMeanVec_sub u₁ u₂ ω).symm
  rw [heq]
  exact rvLpNorm_sampleMeanVec_le hJ hp hu hbound

/-- **Assumption 3(ii) for `sampleMeanVec`**: for i.i.d. sample maps `π : Fin J → Ω' → Ω`
(`J > 0`), `p ≥ 2`, and `u₁, u₂ ∈ MemLpGeTwo P`,
`‖(E(u₁ ∘ π) - E(u₂ ∘ π)) - (𝔼[u₁] - 𝔼[u₂])‖_p ≤ 2 * max d 1 * √(p - 1) * J^(-1/2) * ‖u₁ - u₂‖_p`.
-/
theorem rvLpNorm_sampleMeanVec_sub_sub_meanVec_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 0 < J) {π : Fin J → Ω' → Ω}
    (hπ_mp : ∀ j, MeasurePreserving (π j) P' P) (hπ_indep : iIndepFun π P')
    {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin d)} (hu₁ : MemLpGeTwo P u₁) (hu₂ : MemLpGeTwo P u₂)
    {p : ℝ} (hp : 2 ≤ p) :
    rvLpNorm P' p (fun ω' ↦
        (sampleMeanVec (fun j ω'' ↦ u₁ (π j ω'')) ω' -
          sampleMeanVec (fun j ω'' ↦ u₂ (π j ω'')) ω') -
        (meanVec P u₁ - meanVec P u₂)) ≤
      2 * max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        rvLpNorm P p (fun ω ↦ u₁ ω - u₂ ω) := by
  have hp1 : 1 ≤ p := by linarith
  let w : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ u₁ ω - u₂ ω
  let w0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ w ω - meanVec P w
  have hw : MemLpGeTwo P w := hu₁.sub hu₂
  have hw0 : MemLpGeTwo P w0 := hw.sub (MemLpGeTwo.const (meanVec P w))
  have hmean_sub : meanVec P u₁ - meanVec P u₂ = meanVec P w :=
    (meanVec_sub hu₁.integrable hu₂.integrable).symm
  have hmean0 : ∫ ω, w0 ω ∂P = 0 := by
    rw [integral_sub hw.integrable (integrable_const _), integral_const, probReal_univ, one_smul,
      ← meanVec_def, sub_self]
  have hrew : (fun ω' ↦
      (sampleMeanVec (fun j ω'' ↦ u₁ (π j ω'')) ω' -
        sampleMeanVec (fun j ω'' ↦ u₂ (π j ω'')) ω') -
      (meanVec P u₁ - meanVec P u₂)) =
      fun ω' ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, w0 (π j ω') := by
    ext ω'
    rw [← sampleMeanVec_sub, hmean_sub, ← sampleMeanVec_const hJ (meanVec P w) ω',
      ← sampleMeanVec_sub, sampleMeanVec_apply]
  rw [hrew]
  have hmz := rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_euc hJ (C := 2 * rvLpNorm P p w) hp
    (fun j ↦ hw0.comp_measurePreserving (hπ_mp j))
    (iIndepFun_comp_mp hπ_mp hπ_indep hw0.aemeasurable)
    (fun j ↦ by
      rw [← meanVec_def, meanVec_comp_measurePreserving hw0.aestronglyMeasurable (hπ_mp j),
        meanVec_def, hmean0])
    (fun j ↦ by
      rw [rvLpNorm_comp_measurePreserving hw0.aestronglyMeasurable (hπ_mp j)]
      exact rvLpNorm_sub_meanVec_le_two_mul hp1 (hw.memLp p hp))
  calc rvLpNorm P' p (fun ω' ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, w0 (π j ω'))
      ≤ max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * rvLpNorm P p w) := hmz
    _ = 2 * max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
          rvLpNorm P p (fun ω ↦ u₁ ω - u₂ ω) := by ring

/-- **Assumption 3(iii) for `sampleMeanVec`**: for i.i.d. sample maps `π : Fin J → Ω' → Ω`
(`J > 0`), `p ≥ 2`, and `u ∈ MemLpGeTwo P`,
`‖E(u ∘ π) - 𝔼[u]‖_p ≤ 2 * max d 1 * √(p - 1) * J^(-1/2) * ‖u‖_p`. -/
theorem rvLpNorm_sampleMeanVec_sub_meanVec_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 0 < J) {π : Fin J → Ω' → Ω}
    (hπ_mp : ∀ j, MeasurePreserving (π j) P' P) (hπ_indep : iIndepFun π P')
    {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLpGeTwo P u)
    {p : ℝ} (hp : 2 ≤ p) :
    rvLpNorm P' p (fun ω' ↦
        sampleMeanVec (fun j ω'' ↦ u (π j ω'')) ω' - meanVec P u) ≤
      2 * max (d : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * rvLpNorm P p u := by
  have h := rvLpNorm_sampleMeanVec_sub_sub_meanVec_le hJ hπ_mp hπ_indep hu
    (MemLpGeTwo.zero (P := P)) hp
  simpa using h

end MeanBounds

/-! ### 3. Population and Sample (Cross-)Covariance -/

section OuterHelpers

private def outerCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ Matrix.of fun a b ↦ x a * y b
          map_add' := fun y₁ y₂ ↦ by ext a b; simp [mul_add]
          map_smul' := fun c y ↦ by ext a b; simp [mul_left_comm] }
      map_add' := fun x₁ x₂ ↦ by ext y a b; simp [add_mul]
      map_smul' := fun c x ↦ by ext y a b; simp [mul_assoc] }
    1
    fun x y ↦ by
      rw [one_mul, Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
        fun z ↦ ?_
      have hvec : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.of fun a b ↦ x a * y b)) z = ⟪y, z⟫ • x := by
        ext a
        simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.trans_apply,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      change ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.of fun a b ↦ x a * y b)) z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖
      rw [hvec, norm_smul, Real.norm_eq_abs]
      calc |⟪y, z⟫| * ‖x‖
          ≤ (‖y‖ * ‖z‖) * ‖x‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y z)
            (norm_nonneg x)
        _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

private lemma opNorm_outerCLM_le_one (m n : ℕ) : ‖outerCLM m n‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

private lemma outerCLM_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    outerCLM m n x y = Matrix.of fun a b ↦ x a * y b := rfl

private lemma outer_sub_outer {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun a b ↦ x₁ a * y₁ b) - (Matrix.of fun a b ↦ x₂ a * y₂ b) =
      (Matrix.of fun a b ↦ (x₁ - x₂) a * y₁ b) + (Matrix.of fun a b ↦ x₂ a * (y₁ - y₂) b) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, PiLp.sub_apply]
  ring

private lemma memLpGeTwo_outer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {u : Ω → EuclideanSpace ℝ (Fin m)} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLpGeTwo P u) (hv : MemLpGeTwo P v) :
    MemLpGeTwo P (fun ω ↦ Matrix.of fun a b ↦ u ω a * v ω b) := by
  simpa only [outerCLM_apply] using hu.bilin (outerCLM m n) hv

private lemma rvLpNorm_outer_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {p : ℝ} (hp : 0 < p) {u : Ω → EuclideanSpace ℝ (Fin m)} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u (ENNReal.ofReal (2 * p)) P) (hv : MemLp v (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ Matrix.of fun a b ↦ u ω a * v ω b) ≤
      rvLpNorm P (2 * p) u * rvLpNorm P (2 * p) v := by
  have h := rvLpNorm_bilin_le_two_mul (outerCLM m n) hp hu hv
  have h1 : ‖outerCLM m n‖ * rvLpNorm P (2 * p) u ≤ 1 * rvLpNorm P (2 * p) u :=
    mul_le_mul_of_nonneg_right (opNorm_outerCLM_le_one m n) (rvLpNorm_nonneg P (2 * p) u)
  rw [one_mul] at h1
  exact h.trans (mul_le_mul_of_nonneg_right h1 (rvLpNorm_nonneg P (2 * p) v))

private lemma rvLpNorm_outer_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {p : ℝ} (hp : 1 ≤ p)
    {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemLp u₁ (ENNReal.ofReal (2 * p)) P) (hu₂ : MemLp u₂ (ENNReal.ofReal (2 * p)) P)
    (hv₁ : MemLp v₁ (ENNReal.ofReal (2 * p)) P) (hv₂ : MemLp v₂ (ENNReal.ofReal (2 * p)) P) :
    rvLpNorm P p (fun ω ↦ outerCLM m n (u₁ ω) (v₁ ω) - outerCLM m n (u₂ ω) (v₂ ω)) ≤
      rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
        rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 0 < 2 * p := by linarith
  have hm1 := memLp_bilin_of_holder (outerCLM m n) hp0 h2p h2p (by ring) (hu₁.sub hu₂) hv₁
  have hm2 := memLp_bilin_of_holder (outerCLM m n) hp0 h2p h2p (by ring) hu₂ (hv₁.sub hv₂)
  rw [show (fun ω ↦ outerCLM m n (u₁ ω) (v₁ ω) - outerCLM m n (u₂ ω) (v₂ ω)) =
      fun ω ↦ outerCLM m n (u₁ ω - u₂ ω) (v₁ ω) + outerCLM m n (u₂ ω) (v₁ ω - v₂ ω) from
    funext fun ω ↦ outer_sub_outer (u₁ ω) (u₂ ω) (v₁ ω) (v₂ ω)]
  have ha := rvLpNorm_outer_le hp0 (hu₁.sub hu₂) hv₁
  have hb := rvLpNorm_outer_le hp0 hu₂ (hv₁.sub hv₂)
  change rvLpNorm P p (fun ω ↦ outerCLM m n (u₁ ω - u₂ ω) (v₁ ω)) ≤ _ at ha
  change rvLpNorm P p (fun ω ↦ outerCLM m n (u₂ ω) (v₁ ω - v₂ ω)) ≤ _ at hb
  exact (rvLpNorm_add_le hp hm1 hm2).trans (add_le_add ha hb)

private lemma memLp_ofReal_two_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {u : Ω → E} (hu : MemLp u 2 P) :
    MemLp u (ENNReal.ofReal 2) P := by
  simpa only [ENNReal.ofReal_ofNat] using hu

private lemma memLp_two_of_memLpGeTwo {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {u : Ω → E} (hu : MemLpGeTwo P u) :
    MemLp u 2 P := by
  simpa only [ENNReal.ofReal_ofNat] using hu.memLp 2 le_rfl

private lemma matrixEntry_integral_comm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {F : Ω → Matrix (Fin m) (Fin n) ℝ} (hF : Integrable F P)
    (a : Fin m) (b : Fin n) :
    (∫ ω, F ω ∂P) a b = ∫ ω, F ω a b ∂P := by
  let L : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun M ↦ by
        rw [one_mul]
        exact Matrix.norm_apply_le_l2_opNorm M a b
  exact (L.integral_comp_comm hF).symm

end OuterHelpers

section CrossCovMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}

/-- The cross-covariance matrix with zero on the left vanishes. -/
theorem crossCovMatrix_zero_left (P : Measure Ω) (v : Ω → EuclideanSpace ℝ (Fin n)) :
    crossCovMatrix P (0 : Ω → EuclideanSpace ℝ (Fin m)) v = 0 := by
  ext i j
  simp [crossCovMatrix_apply, show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl]

/-- The cross-covariance matrix with zero on the right vanishes. -/
theorem crossCovMatrix_zero_right (P : Measure Ω) (u : Ω → EuclideanSpace ℝ (Fin m)) :
    crossCovMatrix P u (0 : Ω → EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j
  simp [crossCovMatrix_apply, show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl]

/-- Self cross-covariance matrices `ProbabilityTheory.crossCovMatrix P u u` are Hermitian
(symmetric over `ℝ`). -/
theorem isHermitian_crossCovMatrix_self (P : Measure Ω) (u : Ω → EuclideanSpace ℝ (Fin m)) :
    (crossCovMatrix P u u).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (crossCovMatrix_transpose P u u)

/-- On a probability space, `ProbabilityTheory.crossCovMatrix P u u` is positive semidefinite
whenever `MemLpGeTwo P u`. -/
theorem posSemidef_crossCovMatrix_self (P : Measure Ω) [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ (Fin m)} (hu : MemLpGeTwo P u) :
    (crossCovMatrix P u u).PosSemidef := by
  rw [crossCovMatrix_self_eq_covMatrix_map hu.aemeasurable]
  have hmap : MemLp id 2 (P.map u) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hu.aemeasurable).2 (memLp_two_of_memLpGeTwo hu)
  exact TauCeti.posSemidef_covMatrix (P.map u) hmap

/-- Bochner integral representation of `ProbabilityTheory.crossCovMatrix` as the expectation of
centered outer products. -/
theorem crossCovMatrix_eq_integral_outer [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ (Fin m)} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    crossCovMatrix P u v =
      ∫ ω, Matrix.of (fun a b ↦ (u ω a - meanVec P u a) * (v ω b - meanVec P v b)) ∂P := by
  have hcu : MemLp (fun ω ↦ u ω - meanVec P u) (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hu).sub (memLp_const _)
  have hcv : MemLp (fun ω ↦ v ω - meanVec P v) (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hv).sub (memLp_const _)
  have hint : Integrable
      (fun ω ↦ Matrix.of fun a b ↦ (u ω a - meanVec P u a) * (v ω b - meanVec P v b)) P := by
    have hm := memLp_bilin_of_holder (outerCLM m n) one_pos two_pos two_pos (by norm_num) hcu hcv
    rw [ENNReal.ofReal_one] at hm
    exact hm.integrable le_rfl
  ext a b
  rw [crossCovMatrix_apply, covariance, matrixEntry_integral_comm hint a b,
    ← meanVec_eval (hu.integrable one_le_two) a, ← meanVec_eval (hv.integrable one_le_two) b]
  rfl

/-- Centered $L^2$ operator-norm bound on `ProbabilityTheory.crossCovMatrix`. -/
theorem norm_crossCovMatrix_le_centered [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ (Fin m)} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ‖crossCovMatrix P u v‖ ≤
      rvLpNorm P 2 (fun ω ↦ u ω - meanVec P u) * rvLpNorm P 2 (fun ω ↦ v ω - meanVec P v) := by
  have hcu : MemLp (fun ω ↦ u ω - meanVec P u) (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hu).sub (memLp_const _)
  have hcv : MemLp (fun ω ↦ v ω - meanVec P v) (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hv).sub (memLp_const _)
  have hmem := memLp_bilin_of_holder (outerCLM m n) one_pos two_pos two_pos (by norm_num) hcu hcv
  rw [crossCovMatrix_eq_integral_outer hu hv]
  change ‖∫ ω, outerCLM m n (u ω - meanVec P u) (v ω - meanVec P v) ∂P‖ ≤ _
  calc ‖∫ ω, outerCLM m n (u ω - meanVec P u) (v ω - meanVec P v) ∂P‖
      ≤ rvLpNorm P 1 (fun ω ↦ outerCLM m n (u ω - meanVec P u) (v ω - meanVec P v)) :=
        norm_integral_le_rvLpNorm le_rfl hmem
    _ ≤ rvLpNorm P (2 * 1) (fun ω ↦ u ω - meanVec P u) *
          rvLpNorm P (2 * 1) (fun ω ↦ v ω - meanVec P v) :=
        rvLpNorm_outer_le one_pos (by simpa only [mul_one] using hcu)
          (by simpa only [mul_one] using hcv)
    _ = rvLpNorm P 2 (fun ω ↦ u ω - meanVec P u) * rvLpNorm P 2 (fun ω ↦ v ω - meanVec P v) := by
        simp only [mul_one]

/-- Uncentered $L^2$ operator-norm bound on `ProbabilityTheory.crossCovMatrix`:
`‖crossCovMatrix P u v‖ ≤ rvLpNorm P 2 u * rvLpNorm P 2 v`. -/
theorem norm_crossCovMatrix_le [IsProbabilityMeasure P]
    {u : Ω → EuclideanSpace ℝ (Fin m)} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ‖crossCovMatrix P u v‖ ≤ rvLpNorm P 2 u * rvLpNorm P 2 v :=
  (norm_crossCovMatrix_le_centered hu hv).trans
    (mul_le_mul (rvLpNorm_sub_meanVec_two_le hu) (rvLpNorm_sub_meanVec_two_le hv)
      (rvLpNorm_nonneg P 2 _) (rvLpNorm_nonneg P 2 _))

/-- $L^2$ Lipschitz bound for `ProbabilityTheory.crossCovMatrix`:
`‖crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂‖ ≤ ‖u₁ - u₂‖_2 * ‖v₁‖_2 + ‖u₂‖_2 * ‖v₁ - v₂‖_2`.
-/
theorem norm_crossCovMatrix_sub_le [IsProbabilityMeasure P]
    {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemLp u₁ 2 P) (hu₂ : MemLp u₂ 2 P) (hv₁ : MemLp v₁ 2 P) (hv₂ : MemLp v₂ 2 P) :
    ‖crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂‖ ≤
      rvLpNorm P 2 (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P 2 v₁ +
        rvLpNorm P 2 u₂ * rvLpNorm P 2 (fun ω ↦ v₁ ω - v₂ ω) := by
  let u₁c : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ u₁ ω - meanVec P u₁
  let u₂c : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ u₂ ω - meanVec P u₂
  let v₁c : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ v₁ ω - meanVec P v₁
  let v₂c : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ v₂ ω - meanVec P v₂
  have hu₁c : MemLp u₁c (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hu₁).sub (memLp_const _)
  have hu₂c : MemLp u₂c (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hu₂).sub (memLp_const _)
  have hv₁c : MemLp v₁c (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hv₁).sub (memLp_const _)
  have hv₂c : MemLp v₂c (ENNReal.ofReal 2) P :=
    (memLp_ofReal_two_of_memLp_two hv₂).sub (memLp_const _)
  have hint1 : Integrable (fun ω ↦ outerCLM m n (u₁c ω) (v₁c ω)) P := by
    have hm := memLp_bilin_of_holder (outerCLM m n) one_pos two_pos two_pos (by norm_num) hu₁c hv₁c
    rw [ENNReal.ofReal_one] at hm
    exact hm.integrable le_rfl
  have hint2 : Integrable (fun ω ↦ outerCLM m n (u₂c ω) (v₂c ω)) P := by
    have hm := memLp_bilin_of_holder (outerCLM m n) one_pos two_pos two_pos (by norm_num) hu₂c hv₂c
    rw [ENNReal.ofReal_one] at hm
    exact hm.integrable le_rfl
  have hsub_u : (fun ω ↦ u₁c ω - u₂c ω) =
      fun ω ↦ (u₁ ω - u₂ ω) - meanVec P (fun ω' ↦ u₁ ω' - u₂ ω') := by
    ext ω a; simp only [u₁c, u₂c, PiLp.sub_apply]
    rw [meanVec_sub (hu₁.integrable one_le_two) (hu₂.integrable one_le_two), PiLp.sub_apply]; ring
  have hsub_v : (fun ω ↦ v₁c ω - v₂c ω) =
      fun ω ↦ (v₁ ω - v₂ ω) - meanVec P (fun ω' ↦ v₁ ω' - v₂ ω') := by
    ext ω b; simp only [v₁c, v₂c, PiLp.sub_apply]
    rw [meanVec_sub (hv₁.integrable one_le_two) (hv₂.integrable one_le_two), PiLp.sub_apply]; ring
  have hsub_mem :=
    (memLp_bilin_of_holder (outerCLM m n) one_pos two_pos two_pos (by norm_num) hu₁c hv₁c).sub
    (memLp_bilin_of_holder (outerCLM m n) one_pos two_pos two_pos (by norm_num) hu₂c hv₂c)
  rw [crossCovMatrix_eq_integral_outer hu₁ hv₁, crossCovMatrix_eq_integral_outer hu₂ hv₂]
  change ‖∫ ω, outerCLM m n (u₁c ω) (v₁c ω) ∂P -
      ∫ ω, outerCLM m n (u₂c ω) (v₂c ω) ∂P‖ ≤ _
  rw [← integral_sub hint1 hint2]
  calc ‖∫ ω, outerCLM m n (u₁c ω) (v₁c ω) - outerCLM m n (u₂c ω) (v₂c ω) ∂P‖
      ≤ rvLpNorm P 1 (fun ω ↦ outerCLM m n (u₁c ω) (v₁c ω) - outerCLM m n (u₂c ω) (v₂c ω)) :=
        norm_integral_le_rvLpNorm le_rfl hsub_mem
    _ ≤ rvLpNorm P 2 (fun ω ↦ u₁c ω - u₂c ω) * rvLpNorm P 2 v₁c +
          rvLpNorm P 2 u₂c * rvLpNorm P 2 (fun ω ↦ v₁c ω - v₂c ω) := by
        simpa only [mul_one] using rvLpNorm_outer_sub_le le_rfl
          (by simpa only [mul_one] using hu₁c) (by simpa only [mul_one] using hu₂c)
          (by simpa only [mul_one] using hv₁c) (by simpa only [mul_one] using hv₂c)
    _ ≤ rvLpNorm P 2 (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P 2 v₁ +
          rvLpNorm P 2 u₂ * rvLpNorm P 2 (fun ω ↦ v₁ ω - v₂ ω) := by
        have hdu : rvLpNorm P 2 (fun ω ↦ u₁c ω - u₂c ω) ≤ rvLpNorm P 2 (fun ω ↦ u₁ ω - u₂ ω) := by
          rw [hsub_u]; exact rvLpNorm_sub_meanVec_two_le (hu₁.sub hu₂)
        have hdv : rvLpNorm P 2 (fun ω ↦ v₁c ω - v₂c ω) ≤ rvLpNorm P 2 (fun ω ↦ v₁ ω - v₂ ω) := by
          rw [hsub_v]; exact rvLpNorm_sub_meanVec_two_le (hv₁.sub hv₂)
        exact add_le_add
          (mul_le_mul hdu (rvLpNorm_sub_meanVec_two_le hv₁) (rvLpNorm_nonneg P 2 _)
            (rvLpNorm_nonneg P 2 _))
          (mul_le_mul (rvLpNorm_sub_meanVec_two_le hu₂) hdv (rvLpNorm_nonneg P 2 _)
            (rvLpNorm_nonneg P 2 _))

end CrossCovMatrix

section SampleCrossCov

variable {Ω : Type*} {J m n : ℕ}

/-- Unbiased sample cross-covariance matrix
$C(\bm u, \bm v)(\omega) = (J - 1)^{-1} \sum_{j=1}^J (u_j(\omega) - E(\bm u)(\omega))
(v_j(\omega) - E(\bm v)(\omega))^{\mathsf{T}}$ (vanishing for $J \le 1$). -/
def sampleCrossCov {J m n : ℕ} (u : Fin J → Ω → EuclideanSpace ℝ (Fin m))
    (v : Fin J → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) : Matrix (Fin m) (Fin n) ℝ :=
  ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
    Matrix.of fun a b ↦ (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b)

/-- Definitional expansion of `sampleCrossCov`. -/
theorem sampleCrossCov_def (u : Fin J → Ω → EuclideanSpace ℝ (Fin m))
    (v : Fin J → Ω → EuclideanSpace ℝ (Fin n)) :
    sampleCrossCov u v = fun ω ↦ ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
      Matrix.of fun a b ↦ (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b) :=
  rfl

/-- Pointwise evaluation formula for `sampleCrossCov`. -/
@[simp, grind =]
theorem sampleCrossCov_apply (u : Fin J → Ω → EuclideanSpace ℝ (Fin m))
    (v : Fin J → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    sampleCrossCov u v ω = ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
      Matrix.of fun a b ↦ (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b) :=
  rfl

/-- For ensemble size `J ≤ 1`, `sampleCrossCov` vanishes. -/
theorem sampleCrossCov_of_le_one (hJ : J ≤ 1) (u : Fin J → Ω → EuclideanSpace ℝ (Fin m))
    (v : Fin J → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    sampleCrossCov u v ω = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJ with rfl | rfl <;> simp [sampleCrossCov_apply]

/-- `sampleCrossCov` vanishes when the first ensemble is identically zero. -/
theorem sampleCrossCov_zero_left (v : Fin J → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    sampleCrossCov (fun (_ : Fin J) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin m))) v ω = 0 := by
  ext a b
  simp [sampleCrossCov_apply, sampleMeanVec_apply]

/-- `sampleCrossCov` vanishes when the second ensemble is identically zero. -/
theorem sampleCrossCov_zero_right (u : Fin J → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    sampleCrossCov u (fun (_ : Fin J) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin n))) ω = 0 := by
  ext a b
  simp [sampleCrossCov_apply, sampleMeanVec_apply]

/-- Sample covariance matrix $C(\bm u)(\omega) = C(\bm u, \bm u)(\omega)$ of an ensemble. -/
abbrev sampleCov {J m : ℕ} (u : Fin J → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  sampleCrossCov u u ω

/-- Every sample covariance matrix `sampleCov u ω` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_sampleCov (u : Fin J → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    (sampleCov u ω).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j
  simp [sampleCrossCov_apply, Matrix.sum_apply, mul_comm]

/-- Every sample covariance matrix `sampleCov u ω` is positive semidefinite for all `J : ℕ`. -/
theorem posSemidef_sampleCov (u : Fin J → Ω → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    (sampleCov u ω).PosSemidef := by
  by_cases hJ : J ≤ 1
  · rw [sampleCov, sampleCrossCov_of_le_one hJ]
    exact Matrix.PosSemidef.zero
  · have hJ_gt : 1 < J := Nat.lt_of_not_ge hJ
    have hcoeff : 0 ≤ ((J : ℝ) - 1)⁻¹ := by
      have : (1 : ℝ) < J := Nat.one_lt_cast.mpr hJ_gt
      positivity
    have hterm : ∀ j : Fin J,
        (Matrix.of fun a b ↦
          (u j ω a - sampleMeanVec u ω a) * (u j ω b - sampleMeanVec u ω b)).PosSemidef := by
      intro j
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
        intro a b; simp [mul_comm]
      · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        have hsq : ∑ a : Fin m, ∑ b : Fin m,
            x a * ((u j ω a - sampleMeanVec u ω a) *
              (u j ω b - sampleMeanVec u ω b) * x b) =
            (∑ a : Fin m, x a * (u j ω a - sampleMeanVec u ω a)) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        rw [hsq]
        exact sq_nonneg _
    rw [sampleCov, sampleCrossCov_apply]
    refine Matrix.PosSemidef.smul ?_ hcoeff
    induction (Finset.univ : Finset (Fin J)) using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact (hterm j).add ih

/-- `MemLpGeTwo` closure for `sampleCrossCov`. -/
theorem memLpGeTwo_sampleCrossCov [MeasurableSpace Ω] {P : Measure Ω}
    {u : Fin J → Ω → EuclideanSpace ℝ (Fin m)} {v : Fin J → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemLpGeTwo P (u j)) (hv : ∀ j, MemLpGeTwo P (v j)) :
    MemLpGeTwo P (sampleCrossCov u v) := by
  have hmu := memLpGeTwo_sampleMeanVec hu
  have hmv := memLpGeTwo_sampleMeanVec hv
  have hsum : MemLpGeTwo P (fun ω ↦ ∑ j : Fin J,
      Matrix.of fun a b ↦ (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b)) :=
    MemLpGeTwo.sum Finset.univ fun j _ ↦
      memLpGeTwo_outer ((hu j).sub hmu) ((hv j).sub hmv)
  simpa only [sampleCrossCov_def] using hsum.smul ((J : ℝ) - 1)⁻¹

/-- **Algebraic centering identity** for `sampleCrossCov` (`J ≥ 2`): decomposes the sample
cross-covariance around arbitrary reference vectors `μu, μv` into the centered sum minus the
rank-one correction of sample means. -/
theorem sampleCrossCov_eq_sub_outer_mean (hJ : 2 ≤ J)
    (u : Fin J → Ω → EuclideanSpace ℝ (Fin m)) (v : Fin J → Ω → EuclideanSpace ℝ (Fin n))
    (μu : EuclideanSpace ℝ (Fin m)) (μv : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    sampleCrossCov u v ω =
      ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
        Matrix.of (fun a b ↦ (u j ω a - μu a) * (v j ω b - μv b)) -
      ((J : ℝ) / ((J : ℝ) - 1)) •
        Matrix.of (fun a b ↦ (sampleMeanVec u ω a - μu a) * (sampleMeanVec v ω b - μv b)) := by
  have hJ_pos : 0 < J := by omega
  have hJ1 : (J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ
    linarith
  have hsum_u : ∀ a : Fin m, ∑ j : Fin J, (u j ω a - sampleMeanVec u ω a) = 0 := fun a ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x a)
      (sum_sub_sampleMeanVec hJ_pos u ω)
    simpa [Finset.sum_apply] using h
  have hsum_v : ∀ b : Fin n, ∑ j : Fin J, (v j ω b - sampleMeanVec v ω b) = 0 := fun b ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x b)
      (sum_sub_sampleMeanVec hJ_pos v ω)
    simpa [Finset.sum_apply] using h
  ext a b
  simp only [sampleCrossCov_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.of_apply, smul_eq_mul]
  have hid : ∑ j : Fin J, (u j ω a - μu a) * (v j ω b - μv b) =
      (∑ j : Fin J, (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b)) +
        (J : ℝ) * ((sampleMeanVec u ω a - μu a) * (sampleMeanVec v ω b - μv b)) := by
    have hterm : ∀ j : Fin J, (u j ω a - μu a) * (v j ω b - μv b) =
        (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b) +
        (u j ω a - sampleMeanVec u ω a) * (sampleMeanVec v ω b - μv b) +
        (sampleMeanVec u ω a - μu a) * (v j ω b - sampleMeanVec v ω b) +
        (sampleMeanVec u ω a - μu a) * (sampleMeanVec v ω b - μv b) := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hsum_u a, hsum_v b, zero_mul, mul_zero, add_zero, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [hid]
  field_simp [hJ1]
  ring

end SampleCrossCov

section SampleCrossCovBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J m n : ℕ}

private lemma div_sub_one_le_two (hJ : 2 ≤ J) : (J : ℝ) / ((J : ℝ) - 1) ≤ 2 := by
  have h2 : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma inv_sub_one_le_two_mul_rpow (hJ : 2 ≤ J) :
    ((J : ℝ) - 1)⁻¹ ≤ 2 * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h2 : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hrpow_le : (J : ℝ) ^ (1 / 2 : ℝ) ≤ J := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hJ0.le, by nlinarith⟩
  have hrpow_pos : 0 < (J : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  rw [Real.rpow_neg hJ0.le]
  calc ((J : ℝ) - 1)⁻¹
      ≤ ((J : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 * (J : ℝ)⁻¹ := by ring
    _ ≤ 2 * ((J : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        gcongr

/-- **Assumption 3(iv) for `sampleCrossCov`**: for `J > 0`, `p ≥ 1`, and uniform `L^{2p}` bounds
`‖u j‖_{2p} ≤ Cu`, `‖v j‖_{2p} ≤ Cv`, `‖sampleCrossCov u v‖_p ≤ 8 * Cu * Cv`. -/
theorem rvLpNorm_sampleCrossCov_le (hJ : 0 < J) {p Cu Cv : ℝ} (hp : 1 ≤ p)
    {u : Fin J → Ω → EuclideanSpace ℝ (Fin m)} {v : Fin J → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemLp (u j) (ENNReal.ofReal (2 * p)) P)
    (hv : ∀ j, MemLp (v j) (ENNReal.ofReal (2 * p)) P)
    (hCu : ∀ j, rvLpNorm P (2 * p) (u j) ≤ Cu)
    (hCv : ∀ j, rvLpNorm P (2 * p) (v j) ≤ Cv) :
    rvLpNorm P p (sampleCrossCov u v) ≤ 8 * Cu * Cv := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 1 ≤ 2 * p := by linarith
  have hCu0 : 0 ≤ Cu := (rvLpNorm_nonneg P (2 * p) (u ⟨0, hJ⟩)).trans (hCu ⟨0, hJ⟩)
  have hCv0 : 0 ≤ Cv := (rvLpNorm_nonneg P (2 * p) (v ⟨0, hJ⟩)).trans (hCv ⟨0, hJ⟩)
  by_cases hJ1 : J ≤ 1
  · have h0 : sampleCrossCov u v = 0 := funext fun ω ↦ sampleCrossCov_of_le_one hJ1 u v ω
    rw [h0, rvLpNorm_zero hp0]
    positivity
  · have hJ2 : 2 ≤ J := Nat.lt_of_not_ge hJ1
    have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
      have : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ2
      linarith
    have hmu : MemLp (sampleMeanVec u) (ENNReal.ofReal (2 * p)) P := memLp_sampleMeanVec hu
    have hmv : MemLp (sampleMeanVec v) (ENNReal.ofReal (2 * p)) P := memLp_sampleMeanVec hv
    have hmu_le : rvLpNorm P (2 * p) (sampleMeanVec u) ≤ Cu :=
      rvLpNorm_sampleMeanVec_le hJ h2p hu hCu
    have hmv_le : rvLpNorm P (2 * p) (sampleMeanVec v) ≤ Cv :=
      rvLpNorm_sampleMeanVec_le hJ h2p hv hCv
    have hterm_mem := fun j : Fin J ↦
      memLp_bilin_of_holder (outerCLM m n) hp0 (by positivity) (by positivity) (by ring)
        ((hu j).sub hmu) ((hv j).sub hmv)
    change ∀ j : Fin J, MemLp
      (fun ω ↦ Matrix.of fun a b ↦
        (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b))
      (ENNReal.ofReal p) P at hterm_mem
    have hterm_le : ∀ j : Fin J, rvLpNorm P p (fun ω ↦ Matrix.of fun a b ↦
          (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b)) ≤
        4 * Cu * Cv := fun j ↦ by
      have hdu : rvLpNorm P (2 * p) (fun ω ↦ u j ω - sampleMeanVec u ω) ≤ 2 * Cu :=
        (rvLpNorm_sub_le h2p (hu j) hmu).trans (by linarith [hCu j, hmu_le])
      have hdv : rvLpNorm P (2 * p) (fun ω ↦ v j ω - sampleMeanVec v ω) ≤ 2 * Cv :=
        (rvLpNorm_sub_le h2p (hv j) hmv).trans (by linarith [hCv j, hmv_le])
      have hprod := rvLpNorm_outer_le hp0 ((hu j).sub hmu) ((hv j).sub hmv)
      calc rvLpNorm P p (fun ω ↦ Matrix.of fun a b ↦
              (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b))
          ≤ rvLpNorm P (2 * p) (fun ω ↦ u j ω - sampleMeanVec u ω) *
              rvLpNorm P (2 * p) (fun ω ↦ v j ω - sampleMeanVec v ω) := hprod
        _ ≤ (2 * Cu) * (2 * Cv) := mul_le_mul hdu hdv (rvLpNorm_nonneg P _ _) (by positivity)
        _ = 4 * Cu * Cv := by ring
    rw [sampleCrossCov_def, rvLpNorm_smul hp0, Real.norm_of_nonneg (inv_nonneg.mpr hJ1_pos.le)]
    calc ((J : ℝ) - 1)⁻¹ * rvLpNorm P p (fun ω ↦ ∑ j : Fin J, Matrix.of fun a b ↦
            (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b))
        ≤ ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, rvLpNorm P p (fun ω ↦ Matrix.of fun a b ↦
            (u j ω a - sampleMeanVec u ω a) * (v j ω b - sampleMeanVec v ω b)) :=
          mul_le_mul_of_nonneg_left
            (rvLpNorm_sum_le Finset.univ hp fun j _ ↦ hterm_mem j) (inv_nonneg.mpr hJ1_pos.le)
      _ ≤ ((J : ℝ) - 1)⁻¹ * ∑ _j : Fin J, (4 * Cu * Cv) := by
          gcongr with j; exact hterm_le j
      _ = ((J : ℝ) / ((J : ℝ) - 1)) * (4 * Cu * Cv) := by
          simp [div_eq_mul_inv]; ring
      _ ≤ 2 * (4 * Cu * Cv) :=
          mul_le_mul_of_nonneg_right (div_sub_one_le_two hJ2) (by positivity)
      _ = 8 * Cu * Cv := by ring

/-- **Assumption 3(i) for `sampleCrossCov`**: for `J > 0`, `p ≥ 1`, and ensembles `u₁, u₂` and
`v₁, v₂` in `L^{2p}(P)` with uniform `L^{2p}` bounds `Du, Dv, Cv₁, Cu₂`,
`‖sampleCrossCov u₁ v₁ - sampleCrossCov u₂ v₂‖_p ≤ 8 * (Cv₁ * Du + Cu₂ * Dv)`. -/
theorem rvLpNorm_sampleCrossCov_sub_le (hJ : 0 < J) {p Du Dv Cv₁ Cu₂ : ℝ} (hp : 1 ≤ p)
    {u₁ u₂ : Fin J → Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ : Fin J → Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : ∀ j, MemLp (u₁ j) (ENNReal.ofReal (2 * p)) P)
    (hu₂ : ∀ j, MemLp (u₂ j) (ENNReal.ofReal (2 * p)) P)
    (hv₁ : ∀ j, MemLp (v₁ j) (ENNReal.ofReal (2 * p)) P)
    (hv₂ : ∀ j, MemLp (v₂ j) (ENNReal.ofReal (2 * p)) P)
    (hDu : ∀ j, rvLpNorm P (2 * p) (fun ω ↦ u₁ j ω - u₂ j ω) ≤ Du)
    (hDv : ∀ j, rvLpNorm P (2 * p) (fun ω ↦ v₁ j ω - v₂ j ω) ≤ Dv)
    (hCv₁ : ∀ j, rvLpNorm P (2 * p) (v₁ j) ≤ Cv₁)
    (hCu₂ : ∀ j, rvLpNorm P (2 * p) (u₂ j) ≤ Cu₂) :
    rvLpNorm P p (fun ω ↦ sampleCrossCov u₁ v₁ ω - sampleCrossCov u₂ v₂ ω) ≤
      8 * (Cv₁ * Du + Cu₂ * Dv) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2p : 1 ≤ 2 * p := by linarith
  have hDu0 : 0 ≤ Du := (rvLpNorm_nonneg P (2 * p) _).trans (hDu ⟨0, hJ⟩)
  have hDv0 : 0 ≤ Dv := (rvLpNorm_nonneg P (2 * p) _).trans (hDv ⟨0, hJ⟩)
  have hCv₁0 : 0 ≤ Cv₁ := (rvLpNorm_nonneg P (2 * p) _).trans (hCv₁ ⟨0, hJ⟩)
  have hCu₂0 : 0 ≤ Cu₂ := (rvLpNorm_nonneg P (2 * p) _).trans (hCu₂ ⟨0, hJ⟩)
  by_cases hJ1 : J ≤ 1
  · have h0 : (fun ω ↦ sampleCrossCov u₁ v₁ ω - sampleCrossCov u₂ v₂ ω) = 0 := by
      ext ω
      rw [sampleCrossCov_of_le_one hJ1, sampleCrossCov_of_le_one hJ1, sub_self, Pi.zero_apply]
    rw [h0, rvLpNorm_zero hp0]
    positivity
  · have hJ2 : 2 ≤ J := Nat.lt_of_not_ge hJ1
    have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
      have : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ2
      linarith
    let d₁ : Fin J → Ω → EuclideanSpace ℝ (Fin m) := fun j ω ↦ u₁ j ω - sampleMeanVec u₁ ω
    let d₂ : Fin J → Ω → EuclideanSpace ℝ (Fin m) := fun j ω ↦ u₂ j ω - sampleMeanVec u₂ ω
    let e₁ : Fin J → Ω → EuclideanSpace ℝ (Fin n) := fun j ω ↦ v₁ j ω - sampleMeanVec v₁ ω
    let e₂ : Fin J → Ω → EuclideanSpace ℝ (Fin n) := fun j ω ↦ v₂ j ω - sampleMeanVec v₂ ω
    have hd₁ : ∀ j, MemLp (d₁ j) (ENNReal.ofReal (2 * p)) P :=
      fun j ↦ (hu₁ j).sub (memLp_sampleMeanVec hu₁)
    have hd₂ : ∀ j, MemLp (d₂ j) (ENNReal.ofReal (2 * p)) P :=
      fun j ↦ (hu₂ j).sub (memLp_sampleMeanVec hu₂)
    have he₁ : ∀ j, MemLp (e₁ j) (ENNReal.ofReal (2 * p)) P :=
      fun j ↦ (hv₁ j).sub (memLp_sampleMeanVec hv₁)
    have he₂ : ∀ j, MemLp (e₂ j) (ENNReal.ofReal (2 * p)) P :=
      fun j ↦ (hv₂ j).sub (memLp_sampleMeanVec hv₂)
    have hmean_u : rvLpNorm P (2 * p) (fun ω ↦ sampleMeanVec u₁ ω - sampleMeanVec u₂ ω) ≤ Du :=
      rvLpNorm_sampleMeanVec_sub_le hJ h2p (fun j ↦ (hu₁ j).sub (hu₂ j)) hDu
    have hmean_v : rvLpNorm P (2 * p) (fun ω ↦ sampleMeanVec v₁ ω - sampleMeanVec v₂ ω) ≤ Dv :=
      rvLpNorm_sampleMeanVec_sub_le hJ h2p (fun j ↦ (hv₁ j).sub (hv₂ j)) hDv
    have hmean_v₁ : rvLpNorm P (2 * p) (sampleMeanVec v₁) ≤ Cv₁ :=
      rvLpNorm_sampleMeanVec_le hJ h2p hv₁ hCv₁
    have hmean_u₂ : rvLpNorm P (2 * p) (sampleMeanVec u₂) ≤ Cu₂ :=
      rvLpNorm_sampleMeanVec_le hJ h2p hu₂ hCu₂
    have hrew : (fun ω ↦ sampleCrossCov u₁ v₁ ω - sampleCrossCov u₂ v₂ ω) =
        fun ω ↦ ((J : ℝ) - 1)⁻¹ • ∑ j : Fin J,
          (outerCLM m n (d₁ j ω) (e₁ j ω) - outerCLM m n (d₂ j ω) (e₂ j ω)) := by
      ext ω a b
      simp only [sampleCrossCov_apply, outerCLM_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.of_apply, d₁, d₂, e₁, e₂, PiLp.sub_apply, smul_eq_mul]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm_mem : ∀ j : Fin J, _ := fun j ↦
      (memLp_bilin_of_holder (outerCLM m n) hp0 (by positivity) (by positivity) (by ring)
        (hd₁ j) (he₁ j)).sub
      (memLp_bilin_of_holder (outerCLM m n) hp0 (by positivity) (by positivity) (by ring)
        (hd₂ j) (he₂ j))
    have hterm_le : ∀ j : Fin J, rvLpNorm P p (fun ω ↦
        outerCLM m n (d₁ j ω) (e₁ j ω) - outerCLM m n (d₂ j ω) (e₂ j ω)) ≤
        4 * (Cv₁ * Du + Cu₂ * Dv) := fun j ↦ by
      have hd_diff : rvLpNorm P (2 * p) (fun ω ↦ d₁ j ω - d₂ j ω) ≤ 2 * Du := by
        rw [show (fun ω ↦ d₁ j ω - d₂ j ω) =
            fun ω ↦ (u₁ j ω - u₂ j ω) - (sampleMeanVec u₁ ω - sampleMeanVec u₂ ω) by
          ext ω a; simp only [d₁, d₂, PiLp.sub_apply]; ring]
        exact (rvLpNorm_sub_le h2p ((hu₁ j).sub (hu₂ j))
          ((memLp_sampleMeanVec hu₁).sub (memLp_sampleMeanVec hu₂))).trans
          ((add_le_add (hDu j) hmean_u).trans_eq (two_mul Du).symm)
      have he_diff : rvLpNorm P (2 * p) (fun ω ↦ e₁ j ω - e₂ j ω) ≤ 2 * Dv := by
        rw [show (fun ω ↦ e₁ j ω - e₂ j ω) =
            fun ω ↦ (v₁ j ω - v₂ j ω) - (sampleMeanVec v₁ ω - sampleMeanVec v₂ ω) by
          ext ω b; simp only [e₁, e₂, PiLp.sub_apply]; ring]
        exact (rvLpNorm_sub_le h2p ((hv₁ j).sub (hv₂ j))
          ((memLp_sampleMeanVec hv₁).sub (memLp_sampleMeanVec hv₂))).trans
          ((add_le_add (hDv j) hmean_v).trans_eq (two_mul Dv).symm)
      have he₁_le : rvLpNorm P (2 * p) (e₁ j) ≤ 2 * Cv₁ :=
        (rvLpNorm_sub_le h2p (hv₁ j) (memLp_sampleMeanVec hv₁)).trans
          ((add_le_add (hCv₁ j) hmean_v₁).trans_eq (two_mul Cv₁).symm)
      have hd₂_le : rvLpNorm P (2 * p) (d₂ j) ≤ 2 * Cu₂ :=
        (rvLpNorm_sub_le h2p (hu₂ j) (memLp_sampleMeanVec hu₂)).trans
          ((add_le_add (hCu₂ j) hmean_u₂).trans_eq (two_mul Cu₂).symm)
      calc rvLpNorm P p (fun ω ↦ outerCLM m n (d₁ j ω) (e₁ j ω) - outerCLM m n (d₂ j ω) (e₂ j ω))
          ≤ rvLpNorm P (2 * p) (fun ω ↦ d₁ j ω - d₂ j ω) * rvLpNorm P (2 * p) (e₁ j) +
              rvLpNorm P (2 * p) (d₂ j) * rvLpNorm P (2 * p) (fun ω ↦ e₁ j ω - e₂ j ω) :=
            rvLpNorm_outer_sub_le hp (hd₁ j) (hd₂ j) (he₁ j) (he₂ j)
        _ ≤ (2 * Du) * (2 * Cv₁) + (2 * Cu₂) * (2 * Dv) := add_le_add
            (mul_le_mul hd_diff he₁_le (rvLpNorm_nonneg P _ _) (mul_nonneg zero_le_two hDu0))
            (mul_le_mul hd₂_le he_diff (rvLpNorm_nonneg P _ _) (mul_nonneg zero_le_two hCu₂0))
        _ = 4 * (Cv₁ * Du + Cu₂ * Dv) := by ring
    rw [hrew, rvLpNorm_smul hp0, Real.norm_of_nonneg (inv_nonneg.mpr hJ1_pos.le)]
    calc ((J : ℝ) - 1)⁻¹ * rvLpNorm P p (fun ω ↦ ∑ j : Fin J,
            (outerCLM m n (d₁ j ω) (e₁ j ω) - outerCLM m n (d₂ j ω) (e₂ j ω)))
        ≤ ((J : ℝ) - 1)⁻¹ * ∑ j : Fin J, rvLpNorm P p (fun ω ↦
            outerCLM m n (d₁ j ω) (e₁ j ω) - outerCLM m n (d₂ j ω) (e₂ j ω)) :=
          mul_le_mul_of_nonneg_left
            (rvLpNorm_sum_le Finset.univ hp fun j _ ↦ hterm_mem j) (inv_nonneg.mpr hJ1_pos.le)
      _ ≤ ((J : ℝ) - 1)⁻¹ * ∑ _j : Fin J, (4 * (Cv₁ * Du + Cu₂ * Dv)) := by
          gcongr with j; exact hterm_le j
      _ = ((J : ℝ) / ((J : ℝ) - 1)) * (4 * (Cv₁ * Du + Cu₂ * Dv)) := by
          simp [div_eq_mul_inv]; ring
      _ ≤ 2 * (4 * (Cv₁ * Du + Cu₂ * Dv)) :=
          mul_le_mul_of_nonneg_right (div_sub_one_le_two hJ2) (by positivity)
      _ = 8 * (Cv₁ * Du + Cu₂ * Dv) := by ring

private lemma rvLpNorm_centered_sampleMeanVec_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 0 < J) {π : Fin J → Ω' → Ω} (hπ_mp : ∀ j, MeasurePreserving (π j) P' P)
    {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLpGeTwo P u) {p : ℝ} (hp : 1 ≤ p) :
    rvLpNorm P' p (fun ω' ↦ sampleMeanVec (fun j ω'' ↦ u (π j ω'')) ω' - meanVec P u) ≤
      2 * rvLpNorm P p u := by
  let uc : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ u ω - meanVec P u
  have huc : MemLpGeTwo P uc := hu.sub (MemLpGeTwo.const (meanVec P u))
  have hrew : (fun ω' ↦ sampleMeanVec (fun j ω'' ↦ u (π j ω'')) ω' - meanVec P u) =
      sampleMeanVec (fun j ω' ↦ uc (π j ω')) := by
    ext ω' a
    rw [PiLp.sub_apply, sampleMeanVec_eval, sampleMeanVec_eval]
    simp only [uc, PiLp.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hJ0 : (J : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ).ne'
    field_simp [hJ0]
  rw [hrew]
  refine rvLpNorm_sampleMeanVec_le hJ hp
    (fun j ↦ (huc.comp_measurePreserving (hπ_mp j)).memLp_of_one_le p hp) fun j ↦ ?_
  rw [show (fun ω' ↦ uc (π j ω')) = uc ∘ π j from rfl,
    rvLpNorm_comp_measurePreserving huc.aestronglyMeasurable (hπ_mp j)]
  exact rvLpNorm_sub_meanVec_le_two_mul hp (hu.memLp_of_one_le p hp)

-- helper moved to OuterHelpers

private lemma rvLpNorm_sampleCrossCov_piece1_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 2 ≤ J) {π : Fin J → Ω' → Ω} (hπ_mp : ∀ j, MeasurePreserving (π j) P' P)
    (hπ_indep : iIndepFun π P')
    {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemLpGeTwo P u₁) (hu₂ : MemLpGeTwo P u₂)
    (hv₁ : MemLpGeTwo P v₁) (hv₂ : MemLpGeTwo P v₂) {p : ℝ} (hp : 2 ≤ p) :
    let μu₁ := meanVec P u₁; let μu₂ := meanVec P u₂
    let μv₁ := meanVec P v₁; let μv₂ := meanVec P v₂
    let C := crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂
    let Z : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
      outerCLM m n (u₁ ω - μu₁) (v₁ ω - μv₁) - outerCLM m n (u₂ ω - μu₂) (v₂ ω - μv₂)
    rvLpNorm P' p (fun ω' ↦ ((J : ℝ) / ((J : ℝ) - 1)) •
        ((J : ℝ)⁻¹ • ∑ j : Fin J, (Z (π j ω') - C))) ≤
      10 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
          rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by
  intro μu₁ μu₂ μv₁ μv₂ C Z
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p1 : 1 ≤ 2 * p := by linarith
  have hJ_pos : 0 < J := by omega
  let E := rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
    rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)
  have hE0 : 0 ≤ E := add_nonneg
    (mul_nonneg (rvLpNorm_nonneg P _ _) (rvLpNorm_nonneg P _ _))
    (mul_nonneg (rvLpNorm_nonneg P _ _) (rvLpNorm_nonneg P _ _))
  let u₁c : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ u₁ ω - μu₁
  let u₂c : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ u₂ ω - μu₂
  let v₁c : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ v₁ ω - μv₁
  let v₂c : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ v₂ ω - μv₂
  have hu₁c : MemLpGeTwo P u₁c := hu₁.sub (MemLpGeTwo.const μu₁)
  have hu₂c : MemLpGeTwo P u₂c := hu₂.sub (MemLpGeTwo.const μu₂)
  have hv₁c : MemLpGeTwo P v₁c := hv₁.sub (MemLpGeTwo.const μv₁)
  have hv₂c : MemLpGeTwo P v₂c := hv₂.sub (MemLpGeTwo.const μv₂)
  let Z₀ : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ Z ω - C
  have hZ : MemLpGeTwo P Z := (hu₁c.bilin (outerCLM m n) hv₁c).sub (hu₂c.bilin (outerCLM m n) hv₂c)
  have hZ₀ : MemLpGeTwo P Z₀ := hZ.sub (MemLpGeTwo.const C)
  have hZ_int : ∫ ω, Z ω ∂P = C := by
    have hm1' := hu₁c.bilin (outerCLM m n) hv₁c
    have hm2' := hu₂c.bilin (outerCLM m n) hv₂c
    rw [show Z = fun ω ↦ outerCLM m n (u₁c ω) (v₁c ω) - outerCLM m n (u₂c ω) (v₂c ω) from rfl,
      integral_sub hm1'.integrable hm2'.integrable]
    dsimp only [C, u₁c, u₂c, v₁c, v₂c, μu₁, μu₂, μv₁, μv₂]
    simp only [outerCLM_apply, PiLp.sub_apply]
    rw [← crossCovMatrix_eq_integral_outer (memLp_two_of_memLpGeTwo hu₁)
        (memLp_two_of_memLpGeTwo hv₁),
      ← crossCovMatrix_eq_integral_outer (memLp_two_of_memLpGeTwo hu₂)
        (memLp_two_of_memLpGeTwo hv₂)]
  have hZ₀_mean : ∫ ω, Z₀ ω ∂P = 0 := by
    rw [show Z₀ = fun ω ↦ Z ω - C from rfl, integral_sub hZ.integrable (integrable_const _),
      integral_const, probReal_univ, one_smul, hZ_int, sub_self]
  have hZ_norm : rvLpNorm P p Z ≤ 4 * E := by
    have h1 : rvLpNorm P (2 * p) (fun ω ↦ u₁c ω - u₂c ω) ≤
        2 * rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) := by
      rw [show (fun ω ↦ u₁c ω - u₂c ω) =
          fun ω ↦ (u₁ ω - u₂ ω) - meanVec P (fun ω' ↦ u₁ ω' - u₂ ω') by
        ext ω a; simp only [u₁c, u₂c, μu₁, μu₂, PiLp.sub_apply]
        rw [meanVec_sub hu₁.integrable hu₂.integrable, PiLp.sub_apply]; ring]
      exact rvLpNorm_sub_meanVec_le_two_mul h2p1 ((hu₁.sub hu₂).memLp (2 * p) h2p)
    have h4 : rvLpNorm P (2 * p) (fun ω ↦ v₁c ω - v₂c ω) ≤
        2 * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω) := by
      rw [show (fun ω ↦ v₁c ω - v₂c ω) =
          fun ω ↦ (v₁ ω - v₂ ω) - meanVec P (fun ω' ↦ v₁ ω' - v₂ ω') by
        ext ω b; simp only [v₁c, v₂c, μv₁, μv₂, PiLp.sub_apply]
        rw [meanVec_sub hv₁.integrable hv₂.integrable, PiLp.sub_apply]; ring]
      exact rvLpNorm_sub_meanVec_le_two_mul h2p1 ((hv₁.sub hv₂).memLp (2 * p) h2p)
    have h2 := rvLpNorm_sub_meanVec_le_two_mul h2p1 (hv₁.memLp (2 * p) h2p)
    have h3 := rvLpNorm_sub_meanVec_le_two_mul h2p1 (hu₂.memLp (2 * p) h2p)
    calc rvLpNorm P p Z
        ≤ rvLpNorm P (2 * p) (fun ω ↦ u₁c ω - u₂c ω) * rvLpNorm P (2 * p) v₁c +
            rvLpNorm P (2 * p) u₂c * rvLpNorm P (2 * p) (fun ω ↦ v₁c ω - v₂c ω) :=
          rvLpNorm_outer_sub_le hp1 (hu₁c.memLp (2 * p) h2p) (hu₂c.memLp (2 * p) h2p)
            (hv₁c.memLp (2 * p) h2p) (hv₂c.memLp (2 * p) h2p)
      _ ≤ (2 * rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω)) * (2 * rvLpNorm P (2 * p) v₁) +
            (2 * rvLpNorm P (2 * p) u₂) * (2 * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) :=
          add_le_add
            (mul_le_mul h1 h2 (rvLpNorm_nonneg P _ _)
              (mul_nonneg zero_le_two (rvLpNorm_nonneg P _ _)))
            (mul_le_mul h3 h4 (rvLpNorm_nonneg P _ _)
              (mul_nonneg zero_le_two (rvLpNorm_nonneg P _ _)))
      _ = 4 * E := by dsimp [E]; ring
  have hZ₀_norm : rvLpNorm P p Z₀ ≤ 5 * E := by
    have hC_norm : ‖C‖ ≤ E :=
      (norm_crossCovMatrix_sub_le (memLp_two_of_memLpGeTwo hu₁) (memLp_two_of_memLpGeTwo hu₂)
        (memLp_two_of_memLpGeTwo hv₁) (memLp_two_of_memLpGeTwo hv₂)).trans (add_le_add
        (mul_le_mul (rvLpNorm_le_of_le two_pos h2p ((hu₁.sub hu₂).memLp (2 * p) h2p))
          (rvLpNorm_le_of_le two_pos h2p (hv₁.memLp (2 * p) h2p))
          (rvLpNorm_nonneg P 2 _) (rvLpNorm_nonneg P (2 * p) _))
        (mul_le_mul (rvLpNorm_le_of_le two_pos h2p (hu₂.memLp (2 * p) h2p))
          (rvLpNorm_le_of_le two_pos h2p ((hv₁.sub hv₂).memLp (2 * p) h2p))
          (rvLpNorm_nonneg P 2 _) (rvLpNorm_nonneg P (2 * p) _)))
    exact (rvLpNorm_sub_le hp1 (hZ.memLp p hp) (memLp_const C)).trans
      (by rw [rvLpNorm_const hp0]; linarith)
  have hmz := rvLpNorm_sampleMean_le_of_iIndepFun_mean_zero_matrix hJ_pos (C := 5 * E) hp
    (fun j ↦ hZ₀.comp_measurePreserving (hπ_mp j))
    (iIndepFun_comp_mp hπ_mp hπ_indep hZ₀.aemeasurable)
    (fun j ↦ by
      rw [show ∫ ω, (Z₀ ∘ π j) ω ∂P' = ∫ x, Z₀ x ∂P from by
        rw [← (hπ_mp j).map_eq, integral_map (hπ_mp j).aemeasurable
          ((hπ_mp j).map_eq.symm ▸ hZ₀.aestronglyMeasurable)]
        rfl]
      exact hZ₀_mean)
    (fun j ↦ by
      rw [rvLpNorm_comp_measurePreserving hZ₀.aestronglyMeasurable (hπ_mp j)]
      exact hZ₀_norm)
  have hmn : max ((m * n : ℕ) : ℝ) 1 ≤ max (m : ℝ) 1 * max (n : ℝ) 1 := by
    rw [Nat.cast_mul]
    exact max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) (Nat.cast_nonneg n)
      (by positivity)) (by nlinarith [le_max_right (m : ℝ) 1, le_max_right (n : ℝ) 1])
  have hsqrt_le : √(p - 1) ≤ √(2 * p - 1) := Real.sqrt_le_sqrt (by linarith)
  have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ; linarith
  rw [rvLpNorm_smul hp0, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg J) hJ1_pos.le)]
  calc ((J : ℝ) / ((J : ℝ) - 1)) * rvLpNorm P' p (fun ω' ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, Z₀ (π j ω'))
      ≤ 2 * (max ((m * n : ℕ) : ℝ) 1 * √(p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * (5 * E)) :=
        mul_le_mul (div_sub_one_le_two hJ) hmz (rvLpNorm_nonneg P' _ _) (by positivity)
    _ ≤ 2 * ((max (m : ℝ) 1 * max (n : ℝ) 1) * √(2 * p - 1) *
          (J : ℝ) ^ (-(1 / 2 : ℝ)) * (5 * E)) := by gcongr
    _ = 10 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E := by
        ring

private lemma rvLpNorm_sampleCrossCov_piece3_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 2 ≤ J) {π : Fin J → Ω' → Ω} (hπ_mp : ∀ j, MeasurePreserving (π j) P' P)
    (hπ_indep : iIndepFun π P')
    {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemLpGeTwo P u₁) (hu₂ : MemLpGeTwo P u₂)
    (hv₁ : MemLpGeTwo P v₁) (hv₂ : MemLpGeTwo P v₂) {p : ℝ} (hp : 2 ≤ p) :
    let δu₁ : Ω' → EuclideanSpace ℝ (Fin m) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ u₁ (π j ω'')) ω' - meanVec P u₁
    let δu₂ : Ω' → EuclideanSpace ℝ (Fin m) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ u₂ (π j ω'')) ω' - meanVec P u₂
    let δv₁ : Ω' → EuclideanSpace ℝ (Fin n) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ v₁ (π j ω'')) ω' - meanVec P v₁
    let δv₂ : Ω' → EuclideanSpace ℝ (Fin n) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ v₂ (π j ω'')) ω' - meanVec P v₂
    rvLpNorm P' p (fun ω' ↦ ((J : ℝ) / ((J : ℝ) - 1)) •
        (outerCLM m n (δu₁ ω' - δu₂ ω') (δv₁ ω') +
          outerCLM m n (δu₂ ω') (δv₁ ω' - δv₂ ω'))) ≤
      8 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
          rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by
  intro δu₁ δu₂ δv₁ δv₂
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p1 : 1 ≤ 2 * p := by linarith
  have hJ_pos : 0 < J := by omega
  have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ; linarith
  have hm1 : (1 : ℝ) ≤ max (m : ℝ) 1 := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ max (n : ℝ) 1 := le_max_right _ _
  have hδu₁ : MemLpGeTwo P' δu₁ :=
    (memLpGeTwo_sampleMeanVec fun j ↦ hu₁.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const (meanVec P u₁))
  have hδu₂ : MemLpGeTwo P' δu₂ :=
    (memLpGeTwo_sampleMeanVec fun j ↦ hu₂.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const (meanVec P u₂))
  have hδv₁ : MemLpGeTwo P' δv₁ :=
    (memLpGeTwo_sampleMeanVec fun j ↦ hv₁.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const (meanVec P v₁))
  have hδv₂ : MemLpGeTwo P' δv₂ :=
    (memLpGeTwo_sampleMeanVec fun j ↦ hv₂.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const (meanVec P v₂))
  have hδu_diff : rvLpNorm P' (2 * p) (fun ω' ↦ δu₁ ω' - δu₂ ω') ≤
      2 * max (m : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) := by
    simpa only [δu₁, δu₂, sub_sub_sub_comm] using
      rvLpNorm_sampleMeanVec_sub_sub_meanVec_le hJ_pos hπ_mp hπ_indep hu₁ hu₂ h2p
  have hδv_diff : rvLpNorm P' (2 * p) (fun ω' ↦ δv₁ ω' - δv₂ ω') ≤
      2 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω) := by
    simpa only [δv₁, δv₂, sub_sub_sub_comm] using
      rvLpNorm_sampleMeanVec_sub_sub_meanVec_le hJ_pos hπ_mp hπ_indep hv₁ hv₂ h2p
  have hδv₁_le := rvLpNorm_centered_sampleMeanVec_le hJ_pos hπ_mp hv₁ h2p1
  have hδu₂_le := rvLpNorm_centered_sampleMeanVec_le hJ_pos hπ_mp hu₂ h2p1
  have hsub := rvLpNorm_outer_sub_le hp1 (hδu₁.memLp (2 * p) h2p) (hδu₂.memLp (2 * p) h2p)
    (hδv₁.memLp (2 * p) h2p) (hδv₂.memLp (2 * p) h2p)
  rw [show (fun ω' ↦ outerCLM m n (δu₁ ω') (δv₁ ω') - outerCLM m n (δu₂ ω') (δv₂ ω')) =
      fun ω' ↦ outerCLM m n (δu₁ ω' - δu₂ ω') (δv₁ ω') +
        outerCLM m n (δu₂ ω') (δv₁ ω' - δv₂ ω') from
    funext fun ω' ↦ outer_sub_outer (δu₁ ω') (δu₂ ω') (δv₁ ω') (δv₂ ω')] at hsub
  have hprod1 := mul_le_mul hδu_diff hδv₁_le (rvLpNorm_nonneg P' _ _)
    (mul_nonneg (by positivity) (rvLpNorm_nonneg P _ _))
  have hprod2 := mul_le_mul hδu₂_le hδv_diff (rvLpNorm_nonneg P' _ _)
    (mul_nonneg zero_le_two (rvLpNorm_nonneg P _ _))
  have hadd : rvLpNorm P' p (fun ω' ↦
        outerCLM m n (δu₁ ω' - δu₂ ω') (δv₁ ω') +
          outerCLM m n (δu₂ ω') (δv₁ ω' - δv₂ ω')) ≤
      4 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
          rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by
    calc rvLpNorm P' p (fun ω' ↦ outerCLM m n (δu₁ ω' - δu₂ ω') (δv₁ ω') +
            outerCLM m n (δu₂ ω') (δv₁ ω' - δv₂ ω'))
        ≤ (2 * max (m : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
              rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω)) * (2 * rvLpNorm P (2 * p) v₁) +
            (2 * rvLpNorm P (2 * p) u₂) * (2 * max (n : ℝ) 1 * √(2 * p - 1) *
              (J : ℝ) ^ (-(1 / 2 : ℝ)) * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) :=
          hsub.trans (add_le_add hprod1 hprod2)
      _ ≤ 4 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
            (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁) +
            4 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
              (rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by
          apply add_le_add
          · calc _ = 4 * max (m : ℝ) 1 * 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁) := by ring
              _ ≤ _ := by
                  gcongr; exact mul_nonneg (rvLpNorm_nonneg P _ _) (rvLpNorm_nonneg P _ _)
          · calc _ = 4 * 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by ring
              _ ≤ _ := by
                  gcongr; exact mul_nonneg (rvLpNorm_nonneg P _ _) (rvLpNorm_nonneg P _ _)
      _ = _ := by ring
  rw [rvLpNorm_smul hp0, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg J) hJ1_pos.le)]
  calc ((J : ℝ) / ((J : ℝ) - 1)) * rvLpNorm P' p (fun ω' ↦
          outerCLM m n (δu₁ ω' - δu₂ ω') (δv₁ ω') +
            outerCLM m n (δu₂ ω') (δv₁ ω' - δv₂ ω'))
      ≤ 2 * (4 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
          (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
            rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω))) :=
        mul_le_mul (div_sub_one_le_two hJ) hadd (rvLpNorm_nonneg P' _ _) (by positivity)
    _ = 8 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
          (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
            rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by ring

/-- **Assumption 3(ii) for `sampleCrossCov`**: for i.i.d. sample maps `π : Fin J → Ω' → Ω`
(`J > 0`), `p ≥ 2`, and `u₁, u₂, v₁, v₂ ∈ MemLpGeTwo P` (covering both `J = 1` and `J ≥ 2`),
`‖(C(u₁ ∘ π, v₁ ∘ π) - C(u₂ ∘ π, v₂ ∘ π)) - (ℂ[u₁, v₁] - ℂ[u₂, v₂])‖_p ≤
  20 * max m 1 * max n 1 * √(2 * p - 1) * J^(-1/2) *
    (‖u₁ - u₂‖_{2p} * ‖v₁‖_{2p} + ‖u₂‖_{2p} * ‖v₁ - v₂‖_{2p})`. -/
theorem rvLpNorm_sampleCrossCov_sub_sub_crossCovMatrix_le
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 0 < J) {π : Fin J → Ω' → Ω}
    (hπ_mp : ∀ j, MeasurePreserving (π j) P' P) (hπ_indep : iIndepFun π P')
    {u₁ u₂ : Ω → EuclideanSpace ℝ (Fin m)} {v₁ v₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hu₁ : MemLpGeTwo P u₁) (hu₂ : MemLpGeTwo P u₂)
    (hv₁ : MemLpGeTwo P v₁) (hv₂ : MemLpGeTwo P v₂)
    {p : ℝ} (hp : 2 ≤ p) :
    rvLpNorm P' p (fun ω' ↦
        (sampleCrossCov (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ v₁ (π j ω'')) ω' -
          sampleCrossCov (fun j ω'' ↦ u₂ (π j ω'')) (fun j ω'' ↦ v₂ (π j ω'')) ω') -
        (crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂)) ≤
      20 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        (rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
          rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  let E := rvLpNorm P (2 * p) (fun ω ↦ u₁ ω - u₂ ω) * rvLpNorm P (2 * p) v₁ +
    rvLpNorm P (2 * p) u₂ * rvLpNorm P (2 * p) (fun ω ↦ v₁ ω - v₂ ω)
  have hE0 : 0 ≤ E := add_nonneg
    (mul_nonneg (rvLpNorm_nonneg P _ _) (rvLpNorm_nonneg P _ _))
    (mul_nonneg (rvLpNorm_nonneg P _ _) (rvLpNorm_nonneg P _ _))
  have hC_norm : ‖crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂‖ ≤ E :=
    (norm_crossCovMatrix_sub_le (memLp_two_of_memLpGeTwo hu₁) (memLp_two_of_memLpGeTwo hu₂)
      (memLp_two_of_memLpGeTwo hv₁) (memLp_two_of_memLpGeTwo hv₂)).trans (add_le_add
      (mul_le_mul (rvLpNorm_le_of_le two_pos h2p ((hu₁.sub hu₂).memLp (2 * p) h2p))
        (rvLpNorm_le_of_le two_pos h2p (hv₁.memLp (2 * p) h2p))
        (rvLpNorm_nonneg P 2 _) (rvLpNorm_nonneg P (2 * p) _))
      (mul_le_mul (rvLpNorm_le_of_le two_pos h2p (hu₂.memLp (2 * p) h2p))
        (rvLpNorm_le_of_le two_pos h2p ((hv₁.sub hv₂).memLp (2 * p) h2p))
        (rvLpNorm_nonneg P 2 _) (rvLpNorm_nonneg P (2 * p) _)))
  have hm1 : (1 : ℝ) ≤ max (m : ℝ) 1 := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ max (n : ℝ) 1 := le_max_right _ _
  have hsqrt_ge : 1 ≤ √(2 * p - 1) := Real.one_le_sqrt.mpr (by linarith)
  by_cases hJ1 : J ≤ 1
  · have hJeq : J = 1 := le_antisymm hJ1 hJ
    subst hJeq
    have hrew : (fun ω' ↦
        (sampleCrossCov (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ v₁ (π j ω'')) ω' -
          sampleCrossCov (fun j ω'' ↦ u₂ (π j ω'')) (fun j ω'' ↦ v₂ (π j ω'')) ω') -
        (crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂)) =
        fun _ ↦ -(crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂) := by
      ext ω'
      rw [sampleCrossCov_of_le_one (le_refl 1), sampleCrossCov_of_le_one (le_refl 1),
        sub_self, zero_sub]
    rw [hrew, rvLpNorm_const hp0, norm_neg]
    have hcoef : 1 ≤ 20 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) *
        ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      nlinarith [mul_le_mul hm1 hn1 zero_le_one (by positivity), hsqrt_ge]
    exact hC_norm.trans ((one_mul E).symm.trans_le (mul_le_mul_of_nonneg_right hcoef hE0))
  · have hJ2 : 2 ≤ J := Nat.lt_of_not_ge hJ1
    have hJ1_pos : (0 : ℝ) < (J : ℝ) - 1 := by
      have : (2 : ℝ) ≤ J := Nat.ofNat_le_cast.mpr hJ2; linarith
    have hJ0 : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    let μu₁ := meanVec P u₁; let μu₂ := meanVec P u₂
    let μv₁ := meanVec P v₁; let μv₂ := meanVec P v₂
    let C := crossCovMatrix P u₁ v₁ - crossCovMatrix P u₂ v₂
    let Z : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
      outerCLM m n (u₁ ω - μu₁) (v₁ ω - μv₁) - outerCLM m n (u₂ ω - μu₂) (v₂ ω - μv₂)
    let δu₁ : Ω' → EuclideanSpace ℝ (Fin m) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ u₁ (π j ω'')) ω' - μu₁
    let δu₂ : Ω' → EuclideanSpace ℝ (Fin m) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ u₂ (π j ω'')) ω' - μu₂
    let δv₁ : Ω' → EuclideanSpace ℝ (Fin n) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ v₁ (π j ω'')) ω' - μv₁
    let δv₂ : Ω' → EuclideanSpace ℝ (Fin n) :=
      fun ω' ↦ sampleMeanVec (fun j ω'' ↦ v₂ (π j ω'')) ω' - μv₂
    let T₁ : Ω' → Matrix (Fin m) (Fin n) ℝ :=
      fun ω' ↦ ((J : ℝ) / ((J : ℝ) - 1)) • ((J : ℝ)⁻¹ • ∑ j : Fin J, (Z (π j ω') - C))
    let T₂ : Ω' → Matrix (Fin m) (Fin n) ℝ := fun _ ↦ ((1 : ℝ) / ((J : ℝ) - 1)) • C
    let T₃ : Ω' → Matrix (Fin m) (Fin n) ℝ := fun ω' ↦ ((J : ℝ) / ((J : ℝ) - 1)) •
      (outerCLM m n (δu₁ ω' - δu₂ ω') (δv₁ ω') + outerCLM m n (δu₂ ω') (δv₁ ω' - δv₂ ω'))
    have hZ : MemLpGeTwo P Z :=
      ((hu₁.sub (MemLpGeTwo.const μu₁)).bilin (outerCLM m n) (hv₁.sub (MemLpGeTwo.const μv₁))).sub
        ((hu₂.sub (MemLpGeTwo.const μu₂)).bilin (outerCLM m n) (hv₂.sub (MemLpGeTwo.const μv₂)))
    have hT₁_mem := ((MemLpGeTwo.sum Finset.univ fun j _ ↦
      (hZ.sub (MemLpGeTwo.const C)).comp_measurePreserving (hπ_mp j)).smul (J : ℝ)⁻¹ |>.smul
      ((J : ℝ) / ((J : ℝ) - 1))).memLp p hp
    have hT₂_mem := (MemLpGeTwo.const (P := P') (((1 : ℝ) / ((J : ℝ) - 1)) • C)).memLp p hp
    have hδu₁ := (memLpGeTwo_sampleMeanVec fun j ↦ hu₁.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const μu₁)
    have hδu₂ := (memLpGeTwo_sampleMeanVec fun j ↦ hu₂.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const μu₂)
    have hδv₁ := (memLpGeTwo_sampleMeanVec fun j ↦ hv₁.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const μv₁)
    have hδv₂ := (memLpGeTwo_sampleMeanVec fun j ↦ hv₂.comp_measurePreserving (hπ_mp j)).sub
      (MemLpGeTwo.const μv₂)
    have hT₃_mem := ((((hδu₁.sub hδu₂).bilin (outerCLM m n) hδv₁).add
      (hδu₂.bilin (outerCLM m n) (hδv₁.sub hδv₂))).smul ((J : ℝ) / ((J : ℝ) - 1))).memLp p hp
    have hsplit_all : (fun ω' ↦
        (sampleCrossCov (fun j ω'' ↦ u₁ (π j ω'')) (fun j ω'' ↦ v₁ (π j ω'')) ω' -
          sampleCrossCov (fun j ω'' ↦ u₂ (π j ω'')) (fun j ω'' ↦ v₂ (π j ω'')) ω') - C) =
        fun ω' ↦ (T₁ ω' + T₂ ω') - T₃ ω' := by
      ext ω' a b
      rw [sampleCrossCov_eq_sub_outer_mean hJ2 _ _ μu₁ μv₁ ω',
        sampleCrossCov_eq_sub_outer_mean hJ2 _ _ μu₂ μv₂ ω']
      simp only [T₁, T₂, T₃, Z, C, δu₁, δu₂, δv₁, δv₂, outerCLM_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, PiLp.sub_apply,
        smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hJ0.ne', hJ1_pos.ne']
      ring
    have hT₁_le := rvLpNorm_sampleCrossCov_piece1_le hJ2 hπ_mp hπ_indep hu₁ hu₂ hv₁ hv₂ hp
    have hT₂_le : rvLpNorm P' p T₂ ≤
        2 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E := by
      rw [show T₂ = fun _ ↦ ((1 : ℝ) / ((J : ℝ) - 1)) • C from rfl,
        rvLpNorm_const hp0, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
      have hmn_ge : 1 ≤ max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) := by
        nlinarith [mul_le_mul hm1 hn1 zero_le_one (by positivity), hsqrt_ge]
      calc ((J : ℝ) - 1)⁻¹ * ‖C‖
          ≤ (2 * (J : ℝ) ^ (-(1 / 2 : ℝ))) * E :=
            mul_le_mul (inv_sub_one_le_two_mul_rpow hJ2) hC_norm (norm_nonneg C) (by positivity)
        _ = 2 * 1 * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E := by ring
        _ ≤ 2 * (max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1)) *
              (J : ℝ) ^ (-(1 / 2 : ℝ)) * E := by gcongr
        _ = 2 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E := by
            ring
    have hT₃_le := rvLpNorm_sampleCrossCov_piece3_le hJ2 hπ_mp hπ_indep hu₁ hu₂ hv₁ hv₂ hp
    rw [hsplit_all]
    calc rvLpNorm P' p (fun ω' ↦ (T₁ ω' + T₂ ω') - T₃ ω')
        ≤ rvLpNorm P' p T₁ + rvLpNorm P' p T₂ + rvLpNorm P' p T₃ :=
          (rvLpNorm_sub_le hp1 (hT₁_mem.add hT₂_mem) hT₃_mem).trans
            (add_le_add (rvLpNorm_add_le hp1 hT₁_mem hT₂_mem) le_rfl)
      _ ≤ 10 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E +
            2 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E +
            8 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E :=
          add_le_add (add_le_add hT₁_le hT₂_le) hT₃_le
      _ = 20 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * E := by
          ring

/-- **Assumption 3(iii) for `sampleCrossCov`**: for i.i.d. sample maps `π : Fin J → Ω' → Ω`
(`J > 0`), `p ≥ 2`, and `u, v ∈ MemLpGeTwo P`,
`‖C(u ∘ π, v ∘ π) - ℂ[u, v]‖_p ≤
  20 * max m 1 * max n 1 * √(2 * p - 1) * J^(-1/2) * (‖u‖_{2p} * ‖v‖_{2p})`. -/
theorem rvLpNorm_sampleCrossCov_sub_crossCovMatrix_le
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hJ : 0 < J) {π : Fin J → Ω' → Ω}
    (hπ_mp : ∀ j, MeasurePreserving (π j) P' P) (hπ_indep : iIndepFun π P')
    {u : Ω → EuclideanSpace ℝ (Fin m)} {v : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLpGeTwo P u) (hv : MemLpGeTwo P v)
    {p : ℝ} (hp : 2 ≤ p) :
    rvLpNorm P' p (fun ω' ↦
        sampleCrossCov (fun j ω'' ↦ u (π j ω'')) (fun j ω'' ↦ v (π j ω'')) ω' -
          crossCovMatrix P u v) ≤
      20 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1) * (J : ℝ) ^ (-(1 / 2 : ℝ)) *
        (rvLpNorm P (2 * p) u * rvLpNorm P (2 * p) v) := by
  have h := rvLpNorm_sampleCrossCov_sub_sub_crossCovMatrix_le hJ hπ_mp hπ_indep hu
    (MemLpGeTwo.zero (P := P)) hv (MemLpGeTwo.zero (P := P)) hp
  simpa only [Pi.zero_apply, sub_zero, sampleCrossCov_zero_right, crossCovMatrix_zero_right,
    rvLpNorm_zero (by linarith : 0 < 2 * p), mul_zero, zero_mul, add_zero] using h

end SampleCrossCovBounds

end Papers.arxiv_2405_10146

