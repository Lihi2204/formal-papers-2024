module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2402_06005.AlmostSureTransitivity.Core
public import Papers.arxiv_2402_06005.Defs
public import Papers.arxiv_2402_06005.Examples.GamesAndFourier
public import Papers.arxiv_2402_06005.Expectation.Theorem1
public import Papers.arxiv_2402_06005.GraphReduction.TriangleReduction
public import Papers.arxiv_2402_06005.Replicator.SteadyState
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.CurveDeriv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilinDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Isotropic Gaussian Concentration, Supplementary Corollary 3.1 Erratum, and Witnesses

This module establishes:

1. **Isotropic Gaussian Concentration Family** (`main.tex:1330`): exact covariance, quadratic
   covariance bound, `L^4` integrability, fourth-moment decay, tail-concentration rates, and
   `ConcentratesAtRate (fun κ ↦ multivariateGaussian z ((κ ^ 2) • 1)) z id`.
2. **Supplementary Corollary 3.1 Erratum Counterexample** (`main.tex:1333-1337`): `cubicCyclePerf`,
   a skew-symmetric bounded measurable function that vanishes to third order along the diagonal
   (hence is quadratically approximable with `g = 0, Hxx = 0, Hxy = 0` at every centroid `z`), is
   nonconstant on every nonempty open set, yet fails almost-sure transitivity everywhere under
   isotropic Gaussian concentration.
3. **Unconditional Joint-Hypothesis Non-Vacuity Witnesses**: concrete, non-degenerate parameter and
   distribution instantiations for `theorem1_exact_rates_grad_nonzero`,
   `theorem1_exact_rates_grad_zero`, `theorem2_almost_sure_transitivity`,
   `theorem3_almost_sure_transitivity`, `supp_corollary1_1`, `supp_corollary3_1_of_ae_grad_nonzero`,
   and the replicator/OU PDE theorems.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal

/-! ### Part 1: Isotropic Gaussian Concentration Family -/

section IsotropicGaussian

open scoped Nat Matrix.Norms.Frobenius

private lemma isotropic_posSemidef {T : ℕ} (κ : ℝ) :
    ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg κ)

private lemma isotropic_posDef {T : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hκ)

private lemma tendsto_rpow_pos_nhdsGT {p : ℝ} (hp : 0 < p) :
    Tendsto (fun κ : ℝ ↦ κ ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds

/-- Exact covariance matrix of the isotropic Gaussian `N(z, κ^2 I_T)` (`main.tex:1330`). -/
theorem gaussianIsotropic_covMatrix {T : ℕ} (z : EuclideanSpace ℝ (Fin T))
    {κ : ℝ} (hκ : 0 < κ) :
    TauCeti.covMatrix (multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))) =
      (κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ) := by
  have hS : ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_pos_of_pos hκ).le
  ext i j
  rw [TauCeti.covMatrix_apply, ProbabilityTheory.covariance_eval_multivariateGaussian hS i j]

/-- Quadratic covariance bound `‖Cov(N(z, κ^2 I_T))‖ = O_≤(κ^2)` (`main.tex:1330`). -/
theorem gaussianIsotropic_hasQuadraticCovBound {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    HasQuadraticCovBound
      (fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))) := by
  rw [hasQuadraticCovBound_def]
  have hp2 := decaysAtLeastAs_pow (by decide : (2 : ℕ) ≠ 0)
  rw [decaysAtLeastAs_def] at hp2 ⊢
  refine ⟨hp2.1, hp2.2.1, ‖(1 : Matrix (Fin T) (Fin T) ℝ)‖ + 1, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
  rw [gaussianIsotropic_covMatrix z hκ, norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hκ),
    abs_of_nonneg (mul_nonneg (sq_nonneg κ) (norm_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg κ)

/-- `L^4` integrability of the identity under `N(z, κ^2 I_T)`. -/
theorem gaussianIsotropic_memLp_four {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    ∀ κ : ℝ, 0 < κ →
      MemLp id 4 (multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))) :=
  fun _ _ ↦ IsGaussian.memLp_id _ 4 (by simp)

private lemma integral_norm_sub_pow_two_mul_le {T : ℕ} (z : EuclideanSpace ℝ (Fin T))
    (m : ℕ) (hm : 1 ≤ m) {κ : ℝ} (_hκ : 0 < κ) :
    ∫ x, ‖x - z‖ ^ (2 * m) ∂(multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))) ≤
      (T : ℝ) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) * κ ^ (2 * m) := by
  let S : Matrix (Fin T) (Fin T) ℝ := (κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)
  let μ := multivariateGaussian z S
  have hS : S.PosSemidef := isotropic_posSemidef κ
  have hmean_id : μ[id] = z := ProbabilityTheory.integral_id_multivariateGaussian'
  have hcoord_int : ∀ i : Fin T,
      ∫ x : EuclideanSpace ℝ (Fin T), (x i - z i) ^ (2 * m) ∂μ =
        ((2 * m - 1 : ℕ)‼ : ℝ) * κ ^ (2 * m) := fun i ↦ by
    have hdual := ProbabilityTheory.IsGaussian.integral_pow_two_mul_sub_dual
      μ (EuclideanSpace.proj (𝕜 := ℝ) i) m
    have hcov : covarianceBilinDual μ (EuclideanSpace.proj (𝕜 := ℝ) i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) = κ ^ 2 := by
      rw [ProbabilityTheory.covarianceBilinDual_eq_covariance
        (IsGaussian.memLp_id μ 2 (by simp))]
      change cov[fun x : EuclideanSpace ℝ (Fin T) ↦ x i,
        fun x : EuclideanSpace ℝ (Fin T) ↦ x i; μ] = κ ^ 2
      rw [ProbabilityTheory.covariance_eval_multivariateGaussian hS i i]
      simp [S]
    have hev : (fun x : EuclideanSpace ℝ (Fin T) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i) (x - ∫ y, id y ∂μ) ^ (2 * m)) =
        fun x ↦ (x i - z i) ^ (2 * m) := funext fun x ↦ by
      rw [hmean_id]
      rfl
    rw [hev] at hdual
    rw [hdual, hcov, ← pow_mul, mul_comm 2 m, mul_comm]
  have hint_coord : ∀ i : Fin T,
      Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ (x i - z i) ^ (2 * m)) μ := fun i ↦ by
    have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin T) ↦ x i - z i) ((2 * m : ℕ) : ℝ≥0∞) μ :=
      (IsGaussian.memLp_dual μ (EuclideanSpace.proj (𝕜 := ℝ) i)
        ((2 * m : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).sub (memLp_const (z i))
    refine hmem.integrable_norm_pow'.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ (2 * m)) μ := by
    have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin T) ↦ x - z) ((2 * m : ℕ) : ℝ≥0∞) μ :=
      (IsGaussian.memLp_id μ ((2 * m : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).sub
        (memLp_const z)
    exact hmem.integrable_norm_pow'
  have hpt : ∀ x : EuclideanSpace ℝ (Fin T),
      ‖x - z‖ ^ (2 * m) ≤ (T : ℝ) ^ (m - 1) * ∑ i : Fin T, (x i - z i) ^ (2 * m) := fun x ↦ by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hnsq : ‖x - z‖ ^ 2 = ∑ i : Fin T, (x i - z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [pow_mul, hnsq]
    conv_lhs => rw [hm_eq]
    refine (pow_sum_le_card_mul_sum_pow (fun _ _ ↦ sq_nonneg _) (m - 1)).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← hm_eq]
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦
      (T : ℝ) ^ (m - 1) * ∑ i : Fin T, (x i - z i) ^ (2 * m)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hint_coord i).const_mul _
  refine (integral_mono hint_norm hint_rhs hpt).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
  simp_rw [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hTp : (T : ℝ) ^ (m - 1) * (T : ℝ) = (T : ℝ) ^ m := by
    have h1 : (T : ℝ) ^ (m - 1) * (T : ℝ) ^ 1 = (T : ℝ) ^ ((m - 1) + 1) := (pow_add _ _ _).symm
    rwa [pow_one, Nat.sub_add_cancel hm] at h1
  calc (T : ℝ) ^ (m - 1) * ((T : ℝ) * (((2 * m - 1 : ℕ)‼ : ℝ) * κ ^ (2 * m)))
      = ((T : ℝ) ^ (m - 1) * (T : ℝ)) * ((2 * m - 1 : ℕ)‼ : ℝ) * κ ^ (2 * m) := by ring
    _ = (T : ℝ) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) * κ ^ (2 * m) := by rw [hTp]

/-- Fourth-moment decay `E[‖X - z‖^4] = O_≤(κ^4)` for `N(z, κ^2 I_T)` (`main.tex:1330`). -/
theorem gaussianIsotropic_fourthMoment_bound {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    DecaysAtLeastAs
      (fun κ ↦ ∫ x, ‖x - z‖ ^ 4
        ∂(multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
  have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0)
  rw [decaysAtLeastAs_def] at hp4 ⊢
  let C : ℝ := (T : ℝ) ^ 2 * ((3 : ℕ)‼ : ℝ) + 1
  refine ⟨hp4.1, hp4.2.1, C, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have hle := integral_norm_sub_pow_two_mul_le z 2 (by decide) hκ
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4)]
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hκ.le 4))
  dsimp only [C]
  linarith

/-- Tail-probability and fourth-moment tail-integral decay for `N(z, κ^2 I_T)` with radius
`R(κ) = κ^(9/10) = O_<(κ^(4/5))` (`main.tex:1330`). -/
theorem gaussianIsotropic_tail4 {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    ∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
      DecaysFasterThan
        (fun κ ↦ (multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))
          {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan
        (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4
          ∂(multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))))
        (fun κ ↦ κ ^ (4 : ℕ)) := by
  let R : ℝ → ℝ := fun κ ↦ κ ^ ((9 : ℝ) / 10)
  have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0)
  rw [decaysAtLeastAs_def] at hp4
  have hR45 : DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) := by
    rw [decaysFasterThan_def]
    refine ⟨tendsto_rpow_pos_nhdsGT (by norm_num),
      eventually_mem_nhdsWithin.mono fun _ hκ ↦ Real.rpow_pos_of_pos hκ _,
      (tendsto_rpow_pos_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)).congr'
        (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)⟩
    dsimp only [R]
    rw [abs_of_pos (Real.rpow_pos_of_pos hκ _), eq_div_iff (Real.rpow_pos_of_pos hκ _).ne',
      ← Real.rpow_add hκ]
    norm_num
  let C₅₀ : ℝ := (T : ℝ) ^ 25 * ((49 : ℕ)‼ : ℝ)
  have hC₅₀ : 0 ≤ C₅₀ := by positivity
  have hp_tail : DecaysFasterThan
      (fun κ ↦ (multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))
        {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) := by
    rw [decaysFasterThan_def]
    refine ⟨hp4.1, hp4.2.1, squeeze_zero'
      (Eventually.of_forall fun κ ↦ div_nonneg (abs_nonneg _)
        (pow_nonneg (sq_nonneg κ) 2 |>.trans_eq
        (by ring)))
      ?_ (by simpa using (tendsto_rpow_pos_nhdsGT one_pos).const_mul C₅₀)⟩
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    let μ := multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))
    have hint50 : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 50) μ :=
      ((IsGaussian.memLp_id μ ((50 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).sub
        (memLp_const z)).integrable_norm_pow'
    have hR_pos : 0 < R κ := Real.rpow_pos_of_pos hκ _
    have hR50_pos : 0 < R κ ^ 50 := pow_pos hR_pos 50
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x : EuclideanSpace ℝ (Fin T) ↦ pow_nonneg (norm_nonneg (x - z)) 50)
      hint50 (R κ ^ 50)
    rw [measureReal_def] at hmarkov
    have hset_sub : {x : EuclideanSpace ℝ (Fin T) | R κ < ‖x - z‖} ⊆
        {x : EuclideanSpace ℝ (Fin T) | R κ ^ 50 ≤ ‖x - z‖ ^ 50} := fun x hx ↦
      pow_le_pow_left₀ hR_pos.le (le_of_lt hx) 50
    have hm_le : (μ {x | R κ < ‖x - z‖}).toReal ≤ C₅₀ * κ ^ 5 := by
      have h1 : R κ ^ 50 * (μ {x | R κ < ‖x - z‖}).toReal ≤ C₅₀ * κ ^ 50 := by
        calc R κ ^ 50 * (μ {x | R κ < ‖x - z‖}).toReal
            ≤ R κ ^ 50 * (μ {x | R κ ^ 50 ≤ ‖x - z‖ ^ 50}).toReal :=
              mul_le_mul_of_nonneg_left
                (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset_sub)) hR50_pos.le
          _ ≤ ∫ x, ‖x - z‖ ^ 50 ∂μ := hmarkov
          _ ≤ C₅₀ * κ ^ 50 := by
              simpa [C₅₀] using integral_norm_sub_pow_two_mul_le z 25 (by decide) hκ
      have hR50_eq : R κ ^ 50 = κ ^ 45 := by
        dsimp only [R]
        rw [← Real.rpow_natCast _ 50, ← Real.rpow_mul hκ.le]
        norm_num [Real.rpow_natCast]
      rw [hR50_eq] at h1
      have h45 : 0 < κ ^ 45 := pow_pos hκ 45
      nlinarith [show C₅₀ * κ ^ 50 = κ ^ 45 * (C₅₀ * κ ^ 5) by ring]
    rw [abs_of_nonneg ENNReal.toReal_nonneg, div_le_iff₀ (pow_pos hκ 4)]
    calc (μ {x | R κ < ‖x - z‖}).toReal
        ≤ C₅₀ * κ ^ 5 := hm_le
      _ = (C₅₀ * κ) * κ ^ 4 := by ring
  have hint_tail : DecaysFasterThan
      (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4
        ∂(multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))))
      (fun κ ↦ κ ^ (4 : ℕ)) := by
    rw [decaysFasterThan_def]
    refine ⟨hp4.1, hp4.2.1, squeeze_zero'
      (Eventually.of_forall fun κ ↦ div_nonneg (abs_nonneg _)
        (pow_nonneg (sq_nonneg κ) 2 |>.trans_eq
        (by ring)))
      ?_ (by simpa using (tendsto_rpow_pos_nhdsGT (by norm_num : (0 : ℝ) < 23 / 5)).const_mul C₅₀)⟩
    filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    let μ := multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))
    let A : Set (EuclideanSpace ℝ (Fin T)) := {x | R κ < ‖x - z‖}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const (by fun_prop)
    have hint50 : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 50) μ :=
      ((IsGaussian.memLp_id μ ((50 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).sub
        (memLp_const z)).integrable_norm_pow'
    have hint4 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 4) A μ :=
      ((IsGaussian.memLp_id μ ((4 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).sub
        (memLp_const z)).integrable_norm_pow'.integrableOn
    have hR_pos : 0 < R κ := Real.rpow_pos_of_pos hκ _
    have hpt : ∀ x, A.indicator (fun x : EuclideanSpace ℝ (Fin T) ↦ R κ ^ 46 * ‖x - z‖ ^ 4) x ≤
        ‖x - z‖ ^ 50 := fun x ↦ by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have hlt : R κ < ‖x - z‖ := hx
        have h46 : R κ ^ 46 ≤ ‖x - z‖ ^ 46 := pow_le_pow_left₀ hR_pos.le hlt.le 46
        calc R κ ^ 46 * ‖x - z‖ ^ 4
            ≤ ‖x - z‖ ^ 46 * ‖x - z‖ ^ 4 :=
              mul_le_mul_of_nonneg_right h46 (pow_nonneg (norm_nonneg _) 4)
          _ = ‖x - z‖ ^ 50 := by ring
      · rw [Set.indicator_of_notMem hx]
        exact pow_nonneg (norm_nonneg _) 50
    have hint_ind : Integrable
        (A.indicator (fun x : EuclideanSpace ℝ (Fin T) ↦ R κ ^ 46 * ‖x - z‖ ^ 4)) μ :=
      IntegrableOn.integrable_indicator (hint4.const_mul (R κ ^ 46)) hA_meas
    have hle50 : R κ ^ 46 * ∫ x in A, ‖x - z‖ ^ 4 ∂μ ≤ C₅₀ * κ ^ 50 := by
      calc R κ ^ 46 * ∫ x in A, ‖x - z‖ ^ 4 ∂μ
          = ∫ x in A, R κ ^ 46 * ‖x - z‖ ^ 4 ∂μ := (integral_const_mul _ _).symm
        _ = ∫ x, A.indicator (fun x : EuclideanSpace ℝ (Fin T) ↦ R κ ^ 46 * ‖x - z‖ ^ 4) x ∂μ :=
            (integral_indicator hA_meas).symm
        _ ≤ ∫ x, ‖x - z‖ ^ 50 ∂μ := integral_mono hint_ind hint50 hpt
        _ ≤ C₅₀ * κ ^ 50 := by
            simpa [C₅₀] using integral_norm_sub_pow_two_mul_le z 25 (by decide) hκ
    have hR46_eq : R κ ^ 46 = κ ^ ((207 : ℝ) / 5) := by
      dsimp only [R]
      rw [← Real.rpow_natCast _ 46, ← Real.rpow_mul hκ.le]
      norm_num
    rw [hR46_eq] at hle50
    have hint_nn : 0 ≤ ∫ x in A, ‖x - z‖ ^ 4 ∂μ :=
      setIntegral_nonneg hA_meas fun x _ ↦ pow_nonneg (norm_nonneg (x - z)) 4
    rw [abs_of_nonneg hint_nn, div_le_iff₀ (pow_pos hκ 4)]
    have hpow_id : κ ^ (50 : ℕ) = κ ^ ((207 : ℝ) / 5) * (κ ^ ((23 : ℝ) / 5) * κ ^ (4 : ℕ)) := by
      rw [← Real.rpow_natCast κ 50, ← Real.rpow_natCast κ 4, ← Real.rpow_add hκ,
        ← Real.rpow_add hκ]
      norm_num
    rw [hpow_id] at hle50
    have hpos207 : 0 < κ ^ ((207 : ℝ) / 5) := Real.rpow_pos_of_pos hκ _
    nlinarith only [hle50, hpos207]
  exact ⟨R, hR45, hp_tail, hint_tail⟩

/-- Tail concentration `HasTailConcentration` for `N(z, κ^2 I_T)` (`main.tex:1330`). -/
theorem gaussianIsotropic_hasTailConcentration {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    HasTailConcentration
      (fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))) z := by
  rw [hasTailConcentration_def]
  obtain ⟨R, hR, hp, _⟩ := gaussianIsotropic_tail4 z
  exact ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ IsGaussian.memLp_id _ 2 (by simp),
    fun _ _ ↦ ProbabilityTheory.integral_id_multivariateGaussian, R, hR, hp⟩

lemma multivariateGaussianPDF_isotropic_le {T : ℕ} (z : EuclideanSpace ℝ (Fin T))
    {κ : ℝ} (hκ : 0 < κ) (x : EuclideanSpace ℝ (Fin T)) :
    TauCeti.Probability.multivariateGaussianPDF z
        ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)) x ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(T : ℝ) / 2) * (κ ^ T)⁻¹) := by
  let S : Matrix (Fin T) (Fin T) ℝ := (κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdet : S.det = (κ ^ 2) ^ T := by
    simp [S, Fintype.card_fin]
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = (κ ^ T)⁻¹ := by
    rw [hdet, ← Real.rpow_natCast (κ ^ 2) T, ← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ.le,
      ← Real.rpow_mul hκ.le]
    have hexp : ((2 : ℕ) : ℝ) * (T : ℝ) * (-(1 : ℝ) / 2) = -(T : ℝ) := by ring
    rw [hexp, Real.rpow_neg hκ.le, Real.rpow_natCast]
  have hS_inv : S⁻¹ = (κ ^ 2)⁻¹ • (1 : Matrix (Fin T) (Fin T) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
        mul_inv_cancel₀ (sq_pos_of_pos hκ).ne', one_smul])
  have hquad_nn : 0 ≤ ⟪x - z, S⁻¹.toEuclideanLin (x - z)⟫_ℝ := by
    rw [hS_inv, map_smul, LinearMap.smul_apply, real_inner_smul_right, Matrix.toLpLin_apply,
      Matrix.one_mulVec, real_inner_self_eq_norm_sq]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg κ)) (sq_nonneg _)
  have hexp_le : Real.exp (-⟪x - z, S⁻¹.toEuclideanLin (x - z)⟫_ℝ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  simp only [Fintype.card_fin]
  rw [hdet_rpow]
  calc (2 * Real.pi) ^ (-(T : ℝ) / 2) * (κ ^ T)⁻¹ *
        Real.exp (-⟪x - z, S⁻¹.toEuclideanLin (x - z)⟫_ℝ / 2)
      ≤ (2 * Real.pi) ^ (-(T : ℝ) / 2) * (κ ^ T)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (2 * Real.pi) ^ (-(T : ℝ) / 2) * (κ ^ T)⁻¹ := mul_one _

/-- Concentration at rate `O_=(κ)` (`Definition 1`) for `N(z, κ^2 I_T)` (`main.tex:1330`). -/
theorem gaussianIsotropic_concentratesAtRate {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    ConcentratesAtRate
      (fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))) z id := by
  rw [concentratesAtRate_def]
  refine ⟨fun _ _ ↦ inferInstance, continuous_id.continuousWithinAt,
    eventually_mem_nhdsWithin, fun R hR ↦ ?_, fun S hS_meas _ hS_fin hS_fast ↦ ?_⟩
  · rw [decaysSlowerThan_def, decaysFasterThan_def] at hR
    rcases hR with ⟨_, hR_pos, _, _, hdiv_zero⟩
    have hsq_zero : Tendsto (fun κ ↦ (T : ℝ) * (|id κ| / R κ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hdiv_zero.pow 2).const_mul (T : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hsq_zero
    filter_upwards [eventually_mem_nhdsWithin, hR_pos] with κ (hκ : 0 < κ) hRp
    let μ := multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ))
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin T) ↦ ‖x - z‖ ^ 2) μ :=
      ((IsGaussian.memLp_id μ 2 (by simp)).sub (memLp_const z)).integrable_norm_pow'
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x : EuclideanSpace ℝ (Fin T) ↦ sq_nonneg ‖x - z‖)
      hint2 (R κ ^ 2)
    rw [measureReal_def] at hmarkov
    have hset_sub : {x : EuclideanSpace ℝ (Fin T) | R κ < ‖x - z‖} ⊆
        {x : EuclideanSpace ℝ (Fin T) | R κ ^ 2 ≤ ‖x - z‖ ^ 2} := fun x hx ↦
      pow_le_pow_left₀ hRp.le (le_of_lt hx) 2
    have hm_le : R κ ^ 2 * (μ {x | R κ < ‖x - z‖}).toReal ≤ (T : ℝ) * κ ^ 2 := by
      calc R κ ^ 2 * (μ {x | R κ < ‖x - z‖}).toReal
          ≤ R κ ^ 2 * (μ {x | R κ ^ 2 ≤ ‖x - z‖ ^ 2}).toReal :=
            mul_le_mul_of_nonneg_left
              (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset_sub)) (sq_nonneg _)
        _ ≤ ∫ x, ‖x - z‖ ^ 2 ∂μ := hmarkov
        _ ≤ (T : ℝ) * κ ^ 2 := by
            simpa using integral_norm_sub_pow_two_mul_le z 1 le_rfl hκ
    dsimp only [id]
    rw [abs_of_pos hκ, div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hRp)]
    exact (mul_comm _ _).trans_le hm_le
  · rw [decaysFasterThan_def] at hS_fast
    rcases hS_fast with ⟨_, hpow_pos, hvol_zero⟩
    let c0 : ℝ := (2 * Real.pi) ^ (-(T : ℝ) / 2)
    have hlim0 : Tendsto (fun κ ↦ c0 * (|(volume (S κ)).toReal| / id κ ^ T))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hvol_zero.const_mul c0
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hlim0
    filter_upwards [eventually_mem_nhdsWithin, hS_fin, hpow_pos] with
      κ (hκ : 0 < κ) hfin hκT_pos
    let covS : Matrix (Fin T) (Fin T) ℝ := (κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)
    have hcovS_pd : covS.PosDef := isotropic_posDef hκ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hcovS_pd z,
      withDensity_apply _ (hS_meas κ hκ)]
    have hlint : ∫⁻ x in S κ, TauCeti.Probability.multivariateGaussianPDF z covS x ∂volume ≤
        ENNReal.ofReal (c0 * (κ ^ T)⁻¹) * volume (S κ) := by
      calc ∫⁻ x in S κ, TauCeti.Probability.multivariateGaussianPDF z covS x ∂volume
          ≤ ∫⁻ _ in S κ, ENNReal.ofReal (c0 * (κ ^ T)⁻¹) ∂volume :=
            setLIntegral_mono' (hS_meas κ hκ) fun x _ ↦
              multivariateGaussianPDF_isotropic_le z hκ x
        _ = ENNReal.ofReal (c0 * (κ ^ T)⁻¹) * volume (S κ) := setLIntegral_const _ _
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hlint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
    refine hr.trans_eq ?_
    dsimp only [id] at hκT_pos ⊢
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    ring

end IsotropicGaussian

/-! ### Part 2: Supplementary Corollary 3.1 Erratum Counterexample -/

section SuppCorollary3_1Counterexample

/-- Nonconstant skew-symmetric performance function witnessing the Supplementary Corollary 3.1
erratum (`main.tex:1333-1337`): `f(x, y) = (3 a^2 b - b^3) / (1 + (a^2 + b^2)^2)` where
`a = x 0 - y 0` and `b = x 1 - y 1`. -/
noncomputable def cubicCyclePerf (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 * (x 0 - y 0) ^ 2 * (x 1 - y 1) - (x 1 - y 1) ^ 3) /
    (1 + ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ^ 2)

lemma cubicCyclePerf_def :
    cubicCyclePerf = fun x y : EuclideanSpace ℝ (Fin 2) ↦
      (3 * (x 0 - y 0) ^ 2 * (x 1 - y 1) - (x 1 - y 1) ^ 3) /
        (1 + ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ^ 2) := by
  unfold cubicCyclePerf
  rfl

@[simp]
theorem cubicCyclePerf_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    cubicCyclePerf x y =
      (3 * (x 0 - y 0) ^ 2 * (x 1 - y 1) - (x 1 - y 1) ^ 3) /
        (1 + ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ^ 2) := by
  rw [cubicCyclePerf_def]

private lemma cubicCyclePerf_nonconstant_on_open
    (U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ p ∈ U, ∃ q ∈ U, cubicCyclePerf p.1 p.2 ≠ cubicCyclePerf q.1 q.2 := by
  by_contra hconst
  push Not at hconst
  rcases hU_ne with ⟨⟨x, y⟩, hxy⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (x, y) hxy
  let c : ℝ := cubicCyclePerf x y
  let h : ℝ := δ / 5
  have hh_pos : 0 < h := by positivity
  have hmem : ∀ k : ℕ, k ≤ 4 →
      (x + EuclideanSpace.single (1 : Fin 2) ((k : ℝ) * h), y) ∈ U := fun k hk ↦ by
    refine hball (Metric.mem_ball.mpr ?_)
    have hdist : dist (x + EuclideanSpace.single (1 : Fin 2) ((k : ℝ) * h), y) (x, y) =
        |(k : ℝ) * h| := by
      have h1 : dist (x + EuclideanSpace.single (1 : Fin 2) ((k : ℝ) * h)) x = |(k : ℝ) * h| := by
        rw [dist_eq_norm, add_sub_cancel_left]
        simp [EuclideanSpace.single]
      rw [Prod.dist_eq, h1, _root_.dist_self, max_eq_left (abs_nonneg _)]
    rw [hdist, abs_of_nonneg (by positivity)]
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have h5 : (k : ℝ) * h ≤ (4 : ℝ) * (δ / 5) := by
      dsimp only [h]
      gcongr
    linarith
  let a : ℝ := x 0 - y 0
  let b₀ : ℝ := x 1 - y 1
  let Q : ℝ → ℝ := fun t ↦
    (3 * a ^ 2 * (b₀ + t) - (b₀ + t) ^ 3) - c * (1 + (a ^ 2 + (b₀ + t) ^ 2) ^ 2)
  have hQ_zero : ∀ k : ℕ, k ≤ 4 → Q ((k : ℝ) * h) = 0 := fun k hk ↦ by
    have hfc : cubicCyclePerf (x + EuclideanSpace.single (1 : Fin 2) ((k : ℝ) * h)) y = c :=
      hconst _ (hmem k hk) (x, y) hxy
    rw [cubicCyclePerf_apply] at hfc
    have hx0 : (x + EuclideanSpace.single (1 : Fin 2) ((k : ℝ) * h)) 0 - y 0 = a := by
      simp [a, EuclideanSpace.single]
    have hx1 : (x + EuclideanSpace.single (1 : Fin 2) ((k : ℝ) * h)) 1 - y 1 =
        b₀ + (k : ℝ) * h := by
      simp [b₀, EuclideanSpace.single]
      ring
    rw [hx0, hx1] at hfc
    have hden : 0 < 1 + (a ^ 2 + (b₀ + (k : ℝ) * h) ^ 2) ^ 2 := by positivity
    rw [div_eq_iff hden.ne'] at hfc
    dsimp only [Q]
    linarith
  have hdiff4 : Q (4 * h) - 4 * Q (3 * h) + 6 * Q (2 * h) - 4 * Q (1 * h) + Q (0 * h) =
      -24 * c * h ^ 4 := by
    dsimp only [Q]
    ring
  have hq0 := hQ_zero 0 (by decide)
  have hq1 := hQ_zero 1 (by decide)
  have hq2 := hQ_zero 2 (by decide)
  have hq3 := hQ_zero 3 (by decide)
  have hq4 := hQ_zero 4 (by decide)
  norm_num at hq0 hq1 hq2 hq3 hq4
  have hc0 : c = 0 := by
    have h4 : -24 * c * h ^ 4 = 0 := by linarith only [hdiff4, hq0, hq1, hq2, hq3, hq4]
    have hh4 : h ^ 4 ≠ 0 := (pow_pos hh_pos 4).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hh4)).resolve_left (by norm_num)
  have hdiff3 : Q (3 * h) - 3 * Q (2 * h) + 3 * Q (1 * h) - Q (0 * h) =
      -6 * h ^ 3 - 24 * c * (b₀ + 3 / 2 * h) * h ^ 3 := by
    dsimp only [Q]
    ring
  have hh3 : -6 * h ^ 3 = 0 := by
    simp only [hc0, mul_zero, zero_mul, sub_zero] at hdiff3
    linarith only [hdiff3, hq0, hq1, hq2, hq3]
  linarith [pow_pos hh_pos 3]

private lemma cubicCyclePoly_pos_case1 {a b : ℝ} (ha : (7 / 8 : ℝ) < a)
    (hb0 : (3 / 8 : ℝ) < b) (hb1 : b < (5 / 8 : ℝ)) :
    0 < 3 * a ^ 2 * b - b ^ 3 := by
  have ha2 : (49 / 64 : ℝ) < a ^ 2 := by nlinarith
  have hb2 : b ^ 2 < (25 / 64 : ℝ) := by nlinarith
  have hfac : 3 * a ^ 2 * b - b ^ 3 = b * (3 * a ^ 2 - b ^ 2) := by ring
  rw [hfac]
  nlinarith

private lemma cubicCyclePoly_pos_case2 {a b : ℝ} (ha0 : -(1 / 8 : ℝ) < a)
    (ha1 : a < (1 / 8 : ℝ)) (hb0 : -(9 / 8 : ℝ) < b) (hb1 : b < -(7 / 8 : ℝ)) :
    0 < 3 * a ^ 2 * b - b ^ 3 := by
  have ha2 : a ^ 2 < (1 / 64 : ℝ) := by nlinarith
  have hb2 : (49 / 64 : ℝ) < b ^ 2 := by nlinarith
  have hfac : 3 * a ^ 2 * b - b ^ 3 = 3 * a ^ 2 * b + (-b) * b ^ 2 := by ring
  rw [hfac]
  nlinarith

private lemma cubicCyclePerf_three_cycle_of_balls (z : EuclideanSpace ℝ (Fin 2))
    {κ : ℝ} (hκ : 0 < κ)
    {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h0 : X 0 ∈ Metric.ball
      (z + κ • (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))) (κ / 16))
    (h1 : X 1 ∈ Metric.ball
      (z + κ • (WithLp.toLp 2 ![1, 1 / 2] : EuclideanSpace ℝ (Fin 2))) (κ / 16))
    (h2 : X 2 ∈ Metric.ball
      (z + κ • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) (κ / 16)) :
    ¬ IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) X cubicCyclePerf := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ κ⁻¹ • (X i - z)
  have hu_ball : ∀ i : Fin 3, ∀ v : EuclideanSpace ℝ (Fin 2),
      X i ∈ Metric.ball (z + κ • v) (κ / 16) → ‖u i - v‖ < 1 / 16 := fun i v hi ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hi
    have heq : u i - v = κ⁻¹ • (X i - (z + κ • v)) := by
      ext k
      simp only [u, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hκ.ne']
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
    calc κ⁻¹ * ‖X i - (z + κ • v)‖
        < κ⁻¹ * (κ / 16) := mul_lt_mul_of_pos_left hi (inv_pos.mpr hκ)
      _ = 1 / 16 := by field_simp [hκ.ne']
  have hu0 := hu_ball 0 v₀ h0
  have hu1 := hu_ball 1 v₁ h1
  have hu2 := hu_ball 2 v₂ h2
  have hcoord : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      ‖u i - v‖ < 1 / 16 → |u i k - v k| < 1 / 16 := fun i v k hlt ↦ by
    have hle : ‖(u i - v) k‖ ≤ ‖u i - v‖ := PiLp.norm_apply_le (u i - v) k
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hle
    exact hle.trans_lt hlt
  have h00 := abs_lt.mp (hcoord 0 v₀ 0 hu0)
  have h01 := abs_lt.mp (hcoord 0 v₀ 1 hu0)
  have h10 := abs_lt.mp (hcoord 1 v₁ 0 hu1)
  have h11 := abs_lt.mp (hcoord 1 v₁ 1 hu1)
  have h20 := abs_lt.mp (hcoord 2 v₂ 0 hu2)
  have h21 := abs_lt.mp (hcoord 2 v₂ 1 hu2)
  simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
  simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h20 h21
  have hp10 : 0 < 3 * (u 1 0 - u 0 0) ^ 2 * (u 1 1 - u 0 1) - (u 1 1 - u 0 1) ^ 3 :=
    cubicCyclePoly_pos_case1 (by linarith) (by linarith) (by linarith)
  have hp21 : 0 < 3 * (-(u 2 0 - u 1 0)) ^ 2 * (u 2 1 - u 1 1) - (u 2 1 - u 1 1) ^ 3 :=
    cubicCyclePoly_pos_case1 (by linarith) (by linarith) (by linarith)
  have hp21' : 0 < 3 * (u 2 0 - u 1 0) ^ 2 * (u 2 1 - u 1 1) - (u 2 1 - u 1 1) ^ 3 := by
    linarith [show (-(u 2 0 - u 1 0)) ^ 2 = (u 2 0 - u 1 0) ^ 2 by ring]
  have hp02 : 0 < 3 * (u 0 0 - u 2 0) ^ 2 * (u 0 1 - u 2 1) - (u 0 1 - u 2 1) ^ 3 :=
    cubicCyclePoly_pos_case2 (by linarith) (by linarith) (by linarith) (by linarith)
  have hf_pos : ∀ i j : Fin 3,
      0 < 3 * (u i 0 - u j 0) ^ 2 * (u i 1 - u j 1) - (u i 1 - u j 1) ^ 3 →
      0 < cubicCyclePerf (X i) (X j) := fun i j hp ↦ by
    rw [cubicCyclePerf_apply]
    have hX_eq : ∀ k : Fin 2, X i k - X j k = κ * (u i k - u j k) := fun k ↦ by
      simp only [u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hκ.ne']
      ring
    rw [hX_eq 0, hX_eq 1]
    have hnum : 3 * (κ * (u i 0 - u j 0)) ^ 2 * (κ * (u i 1 - u j 1)) -
        (κ * (u i 1 - u j 1)) ^ 3 =
        κ ^ 3 * (3 * (u i 0 - u j 0) ^ 2 * (u i 1 - u j 1) - (u i 1 - u j 1) ^ 3) := by ring
    rw [hnum]
    exact div_pos (mul_pos (pow_pos hκ 3) hp) (by positivity)
  rw [isTransitiveNetwork_iff]
  intro hacyc
  have hadj01 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) X cubicCyclePerf).Adj 0 1 :=
    (competitiveDigraph_adj _ _ _ _ _).mpr ⟨by decide, (hf_pos 1 0 hp10).le⟩
  have hadj12 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) X cubicCyclePerf).Adj 1 2 :=
    (competitiveDigraph_adj _ _ _ _ _).mpr ⟨by decide, (hf_pos 2 1 hp21').le⟩
  have hadj20 : (competitiveDigraph (⊤ : SimpleGraph (Fin 3)) X cubicCyclePerf).Adj 2 0 :=
    (competitiveDigraph_adj _ _ _ _ _).mpr ⟨by decide, (hf_pos 0 2 hp02).le⟩
  exact absurd (hacyc.eq_of_reflTransGen (Relation.ReflTransGen.single hadj01)
    ((Relation.ReflTransGen.single hadj12).trans (Relation.ReflTransGen.single hadj20)))
    (by decide)

private lemma isotropic_fin2_ball_measure_ge (z v : EuclideanSpace ℝ (Fin 2))
    (hv : ‖v‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(9 / 2))) *
        ENNReal.ofReal ((1 / 16 : ℝ) ^ 2 * (Real.sqrt Real.pi ^ 2 / Real.Gamma (2 / 2 + 1))) ≤
      multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Metric.ball (z + κ • v) (κ / 16)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS_pd : S.PosDef := isotropic_posDef hκ
  let B := Metric.ball (z + κ • v) (κ / 16)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd z,
    withDensity_apply _ measurableSet_ball]
  have hS_inv : S⁻¹ = (κ ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
        mul_inv_cancel₀ (sq_pos_of_pos hκ).ne', one_smul])
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = (κ ^ 2)⁻¹ := by
    have hdet : S.det = κ ^ 4 := by
      simp only [S, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      ring
    have hexp : ((4 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(2 : ℝ) := by norm_num
    rw [hdet, ← Real.rpow_natCast κ 4, ← Real.rpow_mul hκ.le, hexp, Real.rpow_neg hκ.le]
    norm_num
  have hpdf_lb : ∀ x ∈ B,
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (κ ^ 2)⁻¹ * Real.exp (-(9 / 2))) ≤
        TauCeti.Probability.multivariateGaussianPDF z S x := fun x hx ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Fintype.card_fin]
    have h2pi : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      have hexp : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [h2pi, hdet_rpow]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hnx : ‖x - z‖ ≤ 3 * κ := by
      have htri : ‖x - z‖ ≤ ‖x - (z + κ • v)‖ + ‖κ • v‖ := by
        calc ‖x - z‖ = ‖(x - (z + κ • v)) + κ • v‖ := by congr 1; abel
          _ ≤ ‖x - (z + κ • v)‖ + ‖κ • v‖ := norm_add_le _ _
      have hkv : ‖κ • v‖ ≤ 2 * κ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
        nlinarith
      linarith
    have hquad : ⟪x - z, S⁻¹.toEuclideanLin (x - z)⟫_ℝ ≤ 9 := by
      rw [hS_inv, map_smul, LinearMap.smul_apply, real_inner_smul_right, Matrix.toLpLin_apply,
        Matrix.one_mulVec, real_inner_self_eq_norm_sq]
      have hsq : ‖x - z‖ ^ 2 ≤ 9 * κ ^ 2 := by nlinarith [norm_nonneg (x - z)]
      calc (κ ^ 2)⁻¹ * ‖x - z‖ ^ 2
          ≤ (κ ^ 2)⁻¹ * (9 * κ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 9 := by field_simp [hκ.ne']
    linarith
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  let C_vol : ℝ := (1 / 16 : ℝ) ^ 2 *
    (Real.sqrt Real.pi ^ 2 / Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1))
  have hvol_eq : volume B = ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal C_vol := by
    dsimp only [B, C_vol]
    rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    have h1 : ENNReal.ofReal (κ / 16) ^ 2 =
        ENNReal.ofReal (κ ^ 2) * ENNReal.ofReal ((1 / 16 : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity) 2, ← ENNReal.ofReal_mul (sq_nonneg κ)]
      congr 1; ring
    rw [h1, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ * (κ ^ 2)⁻¹ * Real.exp (-(9 / 2)) := by positivity
  calc ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(9 / 2))) *
        ENNReal.ofReal ((1 / 16 : ℝ) ^ 2 *
          (Real.sqrt Real.pi ^ 2 / Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1)))
      = ENNReal.ofReal ((2 * Real.pi)⁻¹ * (κ ^ 2)⁻¹ * Real.exp (-(9 / 2))) * volume B := by
        dsimp only [C_vol] at hvol_eq
        rw [hvol_eq, ← mul_assoc, ← ENNReal.ofReal_mul hnn]
        congr 2
        field_simp [hκ.ne']
    _ = ∫⁻ _ in B, ENNReal.ofReal ((2 * Real.pi)⁻¹ * (κ ^ 2)⁻¹ * Real.exp (-(9 / 2))) ∂volume :=
        (setLIntegral_const B _).symm
    _ ≤ ∫⁻ x in B, TauCeti.Probability.multivariateGaussianPDF z S x ∂volume :=
        setLIntegral_mono' measurableSet_ball hpdf_lb

/-- **Supplementary Corollary 3.1 Erratum Counterexample** (`main.tex:1333-1337`): `cubicCyclePerf`
is skew-symmetric, bounded, measurable, quadratically approximable with `g = 0, Hxx = 0, Hxy = 0`
at every centroid `z`, and nonconstant on every nonempty open set, yet under isotropic Gaussian
concentration `N(z, κ^2 I_2)` (which satisfies `HasTailConcentration`, `HasQuadraticCovBound`, and
`ConcentratesAtRate ... id`), the transitivity probability fails to converge to `1` at every `z`. -/
theorem supp_corollary3_1_nonconstant_counterexample :
    let f := cubicCyclePerf
    let π : EuclideanSpace ℝ (Fin 2) → ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun z κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    IsSkewSymmetric f ∧
    Measurable (Function.uncurry f) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
    (∀ z, IsQuadraticallyApproximableAt f z 0 0 0) ∧
    (∀ U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      IsOpen U → U.Nonempty → ∃ p ∈ U, ∃ q ∈ U, f p.1 p.2 ≠ f q.1 q.2) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2),
      HasTailConcentration (π z) z ∧ HasQuadraticCovBound (π z) ∧
        ConcentratesAtRate (π z) z id) ∧
    (∀ z : EuclideanSpace ℝ (Fin 2),
      ¬ Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π z κ)
        {X | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) X f}).toReal)
        (𝓝[>] 0) (𝓝 1)) := by
  intro f π
  refine ⟨?_, ?_, ?_, ?_, cubicCyclePerf_nonconstant_on_open, ?_, ?_⟩
  · rw [isSkewSymmetric_iff]
    intro x y
    simp only [f, cubicCyclePerf_apply]
    ring
  · have hcont : Continuous (Function.uncurry f) := by
      simp only [Function.uncurry_def, f, cubicCyclePerf_def]
      fun_prop (disch := intro p; positivity)
    exact hcont.measurable
  · refine ⟨4, by norm_num, fun x y ↦ ?_⟩
    dsimp only [f]
    rw [cubicCyclePerf_apply, abs_div]
    set a : ℝ := x 0 - y 0
    set b : ℝ := x 1 - y 1
    set s : ℝ := a ^ 2 + b ^ 2
    have hs : 0 ≤ s := by positivity
    have hden : 0 < 1 + s ^ 2 := by positivity
    rw [abs_of_pos hden, div_le_iff₀ hden]
    have hsq_num : (3 * a ^ 2 * b - b ^ 3) ^ 2 ≤ (4 * (1 + s ^ 2)) ^ 2 := by
      have h1 : (3 * a ^ 2 * b - b ^ 3) ^ 2 ≤ 16 * s ^ 3 := by
        have ha2 : a ^ 2 ≤ s := le_add_of_nonneg_right (sq_nonneg b)
        have hb2 : b ^ 2 ≤ s := le_add_of_nonneg_left (sq_nonneg a)
        have h3ab : (3 * a ^ 2 * b - b ^ 3) ^ 2 = b ^ 2 * (3 * a ^ 2 - b ^ 2) ^ 2 := by ring
        have hmid : (3 * a ^ 2 - b ^ 2) ^ 2 ≤ (4 * s) ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg (mul_nonneg (by norm_num) hs)]
          exact abs_le.mpr
            ⟨by linarith [sq_nonneg a, sq_nonneg b], by linarith [sq_nonneg a, sq_nonneg b]⟩
        rw [h3ab]
        calc b ^ 2 * (3 * a ^ 2 - b ^ 2) ^ 2
            ≤ s * (4 * s) ^ 2 := mul_le_mul hb2 hmid (sq_nonneg _) hs
          _ = 16 * s ^ 3 := by ring
      have h2 : s ^ 3 ≤ (1 + s ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (s ^ 2 - s), sq_nonneg s]
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_num (by positivity))
  · intro z
    rw [isQuadraticallyApproximableAt_def]
    refine ⟨Matrix.isSymm_zero, by simp, 1, 4, one_pos, by norm_num, fun x _ y _ ↦ ?_⟩
    dsimp only [f]
    simp only [localQuadraticModel_def, inner_zero_left, map_zero, LinearMap.zero_apply,
      inner_zero_right, mul_zero, sub_zero, add_zero, cubicCyclePerf_apply]
    have hden : (1 : ℝ) ≤ 1 + ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ^ 2 := by
      linarith [sq_nonneg ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)]
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ^ 2)]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    have ha : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hb : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
    have hxy : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (x - z) (y - z)
    have ha' : |x 0 - y 0| ≤ ‖x - z‖ + ‖y - z‖ := ha.trans hxy
    have hb' : |x 1 - y 1| ≤ ‖x - z‖ + ‖y - z‖ := hb.trans hxy
    have hd : 0 ≤ ‖x - z‖ + ‖y - z‖ := by positivity
    calc |3 * (x 0 - y 0) ^ 2 * (x 1 - y 1) - (x 1 - y 1) ^ 3|
        ≤ |3 * (x 0 - y 0) ^ 2 * (x 1 - y 1)| + |(x 1 - y 1) ^ 3| := abs_sub _ _
      _ = 3 * |x 0 - y 0| ^ 2 * |x 1 - y 1| + |x 1 - y 1| ^ 3 := by
          simp [abs_mul, abs_pow]
      _ ≤ 3 * (‖x - z‖ + ‖y - z‖) ^ 2 * (‖x - z‖ + ‖y - z‖) + (‖x - z‖ + ‖y - z‖) ^ 3 := by
          gcongr
      _ = 4 * (‖x - z‖ + ‖y - z‖) ^ 3 := by ring
  · intro z
    exact ⟨gaussianIsotropic_hasTailConcentration z, gaussianIsotropic_hasQuadraticCovBound z,
      gaussianIsotropic_concentratesAtRate z⟩
  · intro z htend
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![0, 1]]
    have hv_norm : ∀ i : Fin 3, ‖v i‖ ≤ 2 := fun i ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      fin_cases i <;>
        simp only [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] <;>
        norm_num
    let c₀ : ℝ≥0∞ :=
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(9 / 2))) *
        ENNReal.ofReal ((1 / 16 : ℝ) ^ 2 *
          (Real.sqrt Real.pi ^ 2 / Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1)))
    have hc₀_pos : 0 < c₀ := by
      have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
      have h1 : 0 < (2 * Real.pi)⁻¹ * Real.exp (-(9 / 2)) := by positivity
      have h2 : 0 < (1 / 16 : ℝ) ^ 2 *
          (Real.sqrt Real.pi ^ 2 / Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1)) := by
        have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
        have hgam : 0 < Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
        positivity
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne' (ENNReal.ofReal_pos.mpr h2).ne'
    have hupper : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        (Measure.pi (fun _ : Fin 3 ↦ π z κ)
          {X | IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) X f}).toReal ≤
          (1 - c₀ ^ 3).toReal := by
      filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      let B : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
        fun i ↦ Metric.ball (z + κ • v i) (κ / 16)
      let Box : Set (Fin 3 → EuclideanSpace ℝ (Fin 2)) := Set.pi Set.univ B
      have hsub : {X : Fin 3 → EuclideanSpace ℝ (Fin 2) |
          IsTransitiveNetwork (⊤ : SimpleGraph (Fin 3)) X f} ⊆ Boxᶜ := fun X htr hbox ↦ by
        simp only [Box, Set.mem_pi, Set.mem_univ, forall_true_left] at hbox
        exact cubicCyclePerf_three_cycle_of_balls z hκ (hbox 0) (hbox 1) (hbox 2) htr
      have hbox_meas : MeasurableSet Box :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
      have hbox_ge : c₀ ^ 3 ≤ Measure.pi (fun _ : Fin 3 ↦ π z κ) Box := by
        rw [Measure.pi_pi, Fin.prod_univ_three]
        have h0 : c₀ ≤ π z κ (B 0) := isotropic_fin2_ball_measure_ge z (v 0) (hv_norm 0) hκ
        have h1 : c₀ ≤ π z κ (B 1) := isotropic_fin2_ball_measure_ge z (v 1) (hv_norm 1) hκ
        have h2 : c₀ ≤ π z κ (B 2) := isotropic_fin2_ball_measure_ge z (v 2) (hv_norm 2) hκ
        calc c₀ ^ 3 = c₀ * c₀ * c₀ := by ring
          _ ≤ π z κ (B 0) * π z κ (B 1) * π z κ (B 2) := by gcongr
      have hcompl_le : Measure.pi (fun _ : Fin 3 ↦ π z κ) Boxᶜ ≤ 1 - c₀ ^ 3 := by
        rw [measure_compl hbox_meas (measure_ne_top _ _), measure_univ]
        exact tsub_le_tsub_left hbox_ge 1
      exact ENNReal.toReal_mono (by simp) ((measure_mono hsub).trans hcompl_le)
    have h1_le : (1 : ℝ) ≤ (1 - c₀ ^ 3).toReal := le_of_tendsto htend hupper
    have hc₀3_pos : 0 < c₀ ^ 3 := pos_iff_ne_zero.mpr (pow_ne_zero 3 hc₀_pos.ne')
    have hle1 : c₀ ^ 3 ≤ 1 := by
      have h1 : c₀ ≤ π z 1 (Metric.ball (z + (1 : ℝ) • v 0) (1 / 16)) :=
        isotropic_fin2_ball_measure_ge z (v 0) (hv_norm 0) one_pos
      have h1' : c₀ ≤ 1 := h1.trans prob_le_one
      exact (pow_le_pow_left' h1' 3).trans_eq (one_pow 3)
    have hlt1 : (1 - c₀ ^ 3).toReal < 1 := by
      rw [ENNReal.toReal_sub_of_le hle1 (by simp), ENNReal.toReal_one]
      have hpos_real : 0 < (c₀ ^ 3).toReal :=
        ENNReal.toReal_pos hc₀3_pos.ne' (ne_top_of_le_ne_top (by simp) hle1)
      linarith
    linarith

end SuppCorollary3_1Counterexample

/-! ### Part 3: Unconditional Non-Degenerate Joint-Hypothesis Witness Theorems -/

section NonVacuityWitnesses

section Theorem1Witnesses

open scoped Matrix.Norms.Frobenius

private lemma isotropic_cov_lower_bound {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin T),
      1 * κ ^ 2 * ‖v‖ ^ 2 ≤
        ⟪v, (TauCeti.covMatrix (multivariateGaussian z
          ((κ ^ 2) • (1 : Matrix (Fin T) (Fin T) ℝ)))).toEuclideanLin v⟫_ℝ :=
  eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) v ↦ by
    rw [gaussianIsotropic_covMatrix z hκ, map_smul, LinearMap.smul_apply, inner_smul_right,
      Matrix.toLpLin_apply, Matrix.one_mulVec, real_inner_self_eq_norm_sq]
    ring_nf
    rfl

/-- Unconditional non-degenerate joint-hypothesis witness theorem for
`theorem1_exact_rates_grad_nonzero` (`main.tex:196-213`). -/
theorem theorem1_grad_nonzero_nonvacuity :
    let G : SimpleGraph (Fin 3) := ⊤
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      randomFourierMode 1 1 (1 / 8) 0 1
    let z : EuclideanSpace ℝ (Fin 2) := 0
    let g := randomFourierModeGrad 1 1 (1 / 8) 0 1 z
    let Hxx := randomFourierModeHessXX 1 1 (1 / 8) 0 1 z
    let Hxy := randomFourierModeHessXY 1 1 (1 / 8) 0 1 z
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let r₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ⟪g, x - z⟫_ℝ + (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      IsQuadraticallyApproximableAt f z g Hxx Hxy ∧ g ≠ 0 ∧ Hxx ≠ 0 ∧ Hxy ≠ 0 ∧
      HasTailConcentration π z ∧ (∀ κ, 0 < κ → MemLp id 4 (π κ)) ∧
      (∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
        DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
        DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4 ∂(π κ))
          (fun κ ↦ κ ^ (4 : ℕ))) ∧
      HasQuadraticCovBound π ∧
      (∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
        c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ) ∧
      DecaysExactRate (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) ∧
      DecaysExactRate (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (2 : ℕ)) ∧
      DecaysExactRate (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (2 : ℕ)) ∧
      DecaysAtLeastAs (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysExactRate (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
        ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) - 2 * variance r₂ (π κ))
        (fun κ ↦ κ ^ (2 : ℕ)) ∧
      Tendsto (fun κ ↦ (momentRatioEpsilon (π κ) f -
        momentRatioEpsilon (π κ) (localQuadraticModel z g Hxx Hxy)) / κ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  intro G f z g Hxx Hxy π r₂
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hf_skew : IsSkewSymmetric f := randomFourierMode_isSkewSymmetric 1 1 (1 / 8) 0 1
  have hf_meas : Measurable (Function.uncurry f) :=
    (randomFourierMode_continuous 1 1 (1 / 8) 0 1).measurable
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B :=
    ⟨2, by norm_num, fun x y ↦ (randomFourierMode_abs_le 1 1 (1 / 8) 0 1 x y).trans (by norm_num)⟩
  have hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy :=
    randomFourierMode_isQuadraticallyApproximableAt 1 1 (1 / 8) 0 1 z
  have harg : 2 * Real.pi * (1 : ℕ) * ((0 : ℝ) - 1 / 8) = -(Real.pi / 4) := by ring
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [g, randomFourierModeGrad_apply, z, PiLp.zero_apply, ↓reduceIte, zero_ne_one,
      add_zero, harg, Real.cos_neg, Real.cos_pi_div_four] at hval
    have hpi : Real.pi = 0 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.pi_ne_zero hpi
  have hHxx_ne : Hxx ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 0
    dsimp only [Hxx] at hval
    simp only [randomFourierModeHessXX_apply, PiLp.zero_apply, z] at hval
    rw [harg] at hval
    simp [Real.sin_pi_div_four, Real.cos_pi_div_four] at hval
  have hHxy_ne : Hxy ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 1
    dsimp only [Hxy] at hval
    simp only [randomFourierModeHessXY_apply, PiLp.zero_apply, z] at hval
    rw [harg] at hval
    simp [Real.sin_pi_div_four, Real.cos_pi_div_four] at hval
  have hconc := gaussianIsotropic_hasTailConcentration z
  have hπ4 := gaussianIsotropic_memLp_four z
  have htail4 := gaussianIsotropic_tail4 z
  have hcov := gaussianIsotropic_hasQuadraticCovBound z
  have hc_cov : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ :=
    ⟨1, one_pos, isotropic_cov_lower_bound z⟩
  have hthm1 := theorem1_exact_rates_grad_nonzero G hG hf_skew hf_meas hB hf_quad hg_ne
    hconc hπ4 htail4 hcov hc_cov
  exact ⟨hG, hf_skew, hf_meas, hB, hf_quad, hg_ne, hHxx_ne, hHxy_ne, hconc, hπ4, htail4,
    hcov, hc_cov, hthm1.1, hthm1.2.1, hthm1.2.2.1, hthm1.2.2.2.1,
    (hthm1.2.2.2.2.1 rfl (by decide)).mpr hHxy_ne,
    hthm1.2.2.2.2.2.1, hthm1.2.2.2.2.2.2.1, hthm1.2.2.2.2.2.2.2⟩

/-- Unconditional non-degenerate joint-hypothesis witness theorem for
`theorem1_exact_rates_grad_zero` (`main.tex:214-224`). -/
theorem theorem1_grad_zero_nonvacuity :
    let G : SimpleGraph (Fin 3) := ⊤
    let P : ℕ → Finset (Fin 2 × Fin 2) := fun _ ↦ {(0, 1), (0, 0), (1, 1)}
    let amp : ℕ → Fin 2 → Fin 2 → ℝ := fun _ i j ↦ if i = 0 ∧ j = 1 then 1 else -(1 / 2)
    let φ : ℕ → Fin 2 → Fin 2 → ℝ := fun _ i j ↦ if i = 0 ∧ j = 1 then 1 / 8 else 0
    let f := randomFourierPerformance 1 P amp φ
    let z : EuclideanSpace ℝ (Fin 2) := 0
    let Hxx := randomFourierHessXX 1 P amp φ z
    let Hxy := randomFourierHessXY 1 P amp φ z
    let π : ℝ → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun κ ↦ multivariateGaussian z ((κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let r₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ
    G ≠ ⊥ ∧ IsSkewSymmetric f ∧ Measurable (Function.uncurry f) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B) ∧
      randomFourierGrad 1 P amp φ z = 0 ∧
      IsQuadraticallyApproximableAt f z 0 Hxx Hxy ∧ Hxx ≠ 0 ∧ Hxy ≠ 0 ∧
      HasTailConcentration π z ∧ (∀ κ, 0 < κ → MemLp id 4 (π κ)) ∧
      DecaysAtLeastAs (fun κ ↦ ∫ x, ‖x - z‖ ^ 4 ∂(π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      (∃ R : ℝ → ℝ, DecaysFasterThan R (fun κ ↦ κ ^ ((4 : ℝ) / 5)) ∧
        DecaysFasterThan (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (fun κ ↦ κ ^ (4 : ℕ)) ∧
        DecaysFasterThan (fun κ ↦ ∫ x in {x | R κ < ‖x - z‖}, ‖x - z‖ ^ 4 ∂(π κ))
          (fun κ ↦ κ ^ (4 : ℕ))) ∧
      HasQuadraticCovBound π ∧
      (∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
        c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ) ∧
      (∃ c_r > 0, ∀ᶠ κ in 𝓝[>] 0, c_r * κ ^ 4 ≤
        variance (fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) (π κ)) ∧
      DecaysExactRate (fun κ ↦ ∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysExactRate (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖competitiveEdgeFlow G X f‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ)) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysExactRate (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowTransitive (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysAtLeastAs (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysExactRate (fun κ ↦ ∫ X : Fin 3 → EuclideanSpace ℝ (Fin 2),
        ‖G.edgeFlowCyclic (competitiveEdgeFlow G X f)‖ ^ 2 ∂(Measure.pi fun _ ↦ π κ))
        (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        hhdCyclicResidual (π κ) f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
        ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ) (fun κ ↦ κ ^ (4 : ℕ)) ∧
      DecaysFasterThan (fun κ ↦ (∫ p : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f (p 0) (p 1) ^ 2 ∂(Measure.pi fun _ ↦ π κ)) -
        (2 * variance r₂ (π κ) + ⟪Hxy * TauCeti.covMatrix (π κ), TauCeti.covMatrix (π κ) * Hxy⟫_ℝ))
        (fun κ ↦ κ ^ (4 : ℕ)) ∧
      Tendsto (fun κ ↦ momentRatioEpsilon (π κ) f -
        momentRatioEpsilon (π κ) (localQuadraticModel z 0 Hxx Hxy)) (𝓝[>] 0) (𝓝 0) := by
  intro G P α φ f z Hxx Hxy π r₂
  have hG : G ≠ ⊥ := SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩
  have hf_skew : IsSkewSymmetric f := randomFourierPerformance_isSkewSymmetric 1 P α φ
  have hf_meas : Measurable (Function.uncurry f) := randomFourierPerformance_measurable 1 P α φ
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B := randomFourierPerformance_bounded 1 P α φ
  have harg : 2 * Real.pi * (1 : ℕ) * ((0 : ℝ) - 1 / 8) = -(Real.pi / 4) := by ring
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∉
      ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by decide
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∉
      ({(1, 1)} : Finset (Fin 2 × Fin 2)) := by decide
  have hg_zero : randomFourierGrad 1 P α φ z = 0 := by
    ext t
    rw [randomFourierGrad_def]
    simp only [Finset.Icc_self, Finset.sum_singleton, P]
    rw [Finset.sum_insert h01, Finset.sum_insert h00, Finset.sum_singleton]
    fin_cases t <;>
      · simp only [PiLp.add_apply, PiLp.zero_apply, randomFourierModeGrad_apply, z, α, φ,
          ↓reduceIte, and_self, and_false, false_and, zero_ne_one, one_ne_zero]
        rw [harg]
        simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
        ring
  have hf_quad : IsQuadraticallyApproximableAt f z 0 Hxx Hxy := by
    have hq := randomFourierPerformance_isQuadraticallyApproximableAt 1 P α φ z
    rwa [hg_zero] at hq
  have hHxx_ne : Hxx ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 0
    dsimp only [Hxx, z] at hval
    rw [randomFourierHessXX_def, Finset.Icc_self, Finset.sum_singleton] at hval
    dsimp only [P] at hval
    simp only [Matrix.sum_apply] at hval
    rw [Finset.sum_insert h01, Finset.sum_insert h00, Finset.sum_singleton] at hval
    simp only [randomFourierModeHessXX_apply, PiLp.zero_apply, α, φ, ↓reduceIte, and_self,
      and_false, false_and, zero_ne_one, one_ne_zero] at hval
    rw [harg] at hval
    simp [Real.sin_pi_div_four, Real.cos_pi_div_four] at hval
  have hHxy_ne : Hxy ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 1
    dsimp only [Hxy, z] at hval
    rw [randomFourierHessXY_def, Finset.Icc_self, Finset.sum_singleton] at hval
    dsimp only [P] at hval
    simp only [Matrix.sum_apply] at hval
    rw [Finset.sum_insert h01, Finset.sum_insert h00, Finset.sum_singleton] at hval
    simp only [randomFourierModeHessXY_apply, PiLp.zero_apply, α, φ, ↓reduceIte, and_self,
      and_false, false_and, zero_ne_one, one_ne_zero] at hval
    rw [harg] at hval
    simp [Real.sin_pi_div_four, Real.cos_pi_div_four] at hval
  have hconc := gaussianIsotropic_hasTailConcentration z
  have hπ4 := gaussianIsotropic_memLp_four z
  have h4_bd := gaussianIsotropic_fourthMoment_bound z
  have htail4 := gaussianIsotropic_tail4 z
  have hcov := gaussianIsotropic_hasQuadraticCovBound z
  have hc_cov : ∃ c > 0, ∀ᶠ κ in 𝓝[>] 0, ∀ v,
      c * κ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (TauCeti.covMatrix (π κ)).toEuclideanLin v⟫_ℝ :=
    ⟨1, one_pos, isotropic_cov_lower_bound z⟩
  have hr2_lb : ∃ c_r > 0, ∀ᶠ κ in 𝓝[>] 0, c_r * κ ^ 4 ≤
      variance (fun x ↦ (1 / 2 : ℝ) * ⟪x - z, Hxx.toEuclideanLin (x - z)⟫_ℝ) (π κ) :=
    gaussian_grad_zero_var_r2_lower_bound z (randomFourierHessXX_isSymm 1 P α φ z) hHxx_ne
      (eventually_mem_nhdsWithin.mono fun κ _ ↦ isotropic_posSemidef κ) one_pos
      (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) v ↦ by
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, Matrix.toLpLin_apply,
          Matrix.one_mulVec, real_inner_self_eq_norm_sq]
        ring_nf
        rfl)
  have hthm1 := theorem1_exact_rates_grad_zero G hG hf_skew hf_meas hB hf_quad hconc hπ4 h4_bd
    htail4 hcov hc_cov hr2_lb
  exact ⟨hG, hf_skew, hf_meas, hB, hg_zero, hf_quad, hHxx_ne, hHxy_ne, hconc, hπ4, h4_bd, htail4,
    hcov, hc_cov, hr2_lb, hthm1.1, hthm1.2.1, hthm1.2.2.1, hthm1.2.2.2.1,
    (hthm1.2.2.2.2.1 rfl (by decide)).mpr hHxy_ne,
    hthm1.2.2.2.2.2.1, hthm1.2.2.2.2.2.2.1, hthm1.2.2.2.2.2.2.2⟩

end Theorem1Witnesses

private lemma replicator_pde_witness :
    let Hxx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let Hxy : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let μ_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, -1 / 3]
    let S_curve : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ 1 + s • (2 • D + Hxx)
    ∀ x : EuclideanSpace ℝ (Fin 2),
      SatisfiesReplicatorDiffusionPDE
        (fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal μ_star (S_curve s) y)
        (fun s ↦ multivariateGaussian μ_star (S_curve s))
        (quadraticPerformance g Hxx Hxy) D 1 0 x := by
  intro Hxx Hxy D g μ_star S_curve
  have hHxx : Hxx.IsSymm := Matrix.isSymm_diagonal _
  have hHxy : Hxyᵀ = -Hxy := by ext i j; fin_cases i <;> fin_cases j <;> simp [Hxy]
  have hstat : g + (Hxx + Hxy).toEuclideanLin μ_star = 0 := by
    ext i
    fin_cases i <;>
      simp [g, Hxx, Hxy, μ_star, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hS0 : S_curve 0 = 1 := by simp [S_curve]
  have hS_deriv : HasDerivAt S_curve (2 • D + Hxx) 0 :=
    Matrix.hasDerivAt_iff_forall_entry.mpr fun i j ↦ by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const ((2 • D + Hxx) i j)).const_add
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      rw [one_mul] at h1
      exact h1
  refine lemma3_gaussian_invariance_pde g D hHxx hHxy (hasDerivAt_const 0 μ_star) hS_deriv
    (hS0 ▸ Matrix.PosDef.one) ?_ ?_
  · rw [hstat, map_zero]
  · rw [hS0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      show (2 : ℝ) * 1 = 2 by norm_num, two_smul, two_smul]

open scoped Matrix.Norms.Frobenius in
/-- Unconditional non-degenerate joint-hypothesis witness theorem for the replicator PDE,
no-mutation covariance decay, steady-state covariance existence & spectral-norm bounds, logit
equilibrium, and OU Fokker–Planck steady-state Lyapunov PDE (`main.tex:330-422`). -/
theorem replicator_nonvacuity :
    let Hxx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let Hxy : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let μ_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, -1 / 3]
    let S_curve : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ 1 + s • (2 • D + Hxx)
    let S_ou : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 9, -1 / 18; -1 / 18, 5 / 18]
    (-Hxx).PosDef ∧ D.PosDef ∧ g + (Hxx + Hxy).toEuclideanLin μ_star = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        SatisfiesReplicatorDiffusionPDE
          (fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal μ_star (S_curve s) y)
          (fun s ↦ multivariateGaussian μ_star (S_curve s))
          (quadraticPerformance g Hxx Hxy) D 1 0 x) ∧
      (∀ t : ℝ, 0 ≤ t →
        (1⁻¹ - t • Hxx).PosDef ∧ (covNoMutation 1 Hxx t).PosDef ∧
          HasDerivAt (covNoMutation 1 Hxx)
            ((covNoMutation 1 Hxx t)ᵀ * Hxx * covNoMutation 1 Hxx t) t) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ‖covNoMutation 1 Hxx t‖ ≤ C / t) ∧
        Tendsto (fun t : ℝ ↦ t • covNoMutation 1 Hxx t) atTop (𝓝 (-Hxx⁻¹))) ∧
      (∃ S_star : Matrix (Fin 2) (Fin 2) ℝ, S_star.PosDef ∧ S_starᵀ * Hxx * S_star = -D ∧
        Real.sqrt (D.singularValue 0 / (-Hxx).singularValue 0) ≤ Matrix.spectralNorm S_star ∧
        Matrix.spectralNorm S_star ≤
          Real.sqrt (D.singularValue 0 / (-Hxx).singularValue (2 - 1))) ∧
      (let S_logit : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ)⁻¹ • (-Hxx)⁻¹
       S_logit.PosDef ∧ ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ_star S_logit x) =
          1 * hhdMarginalRating (multivariateGaussian μ_star S_logit)
            (quadraticPerformance g Hxx Hxy) x + C) ∧
      (S_ou.PosDef ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        ouFokkerPlanckRHS g (Hxx + Hxy) D (1 / 2)
          (TauCeti.Probability.multivariateGaussianPDFReal μ_star S_ou) x = 0) := by
  intro Hxx Hxy D g μ_star S_curve S_ou
  have hHxy : Hxyᵀ = -Hxy := by ext i j; fin_cases i <;> fin_cases j <;> simp [Hxy]
  have hneg : (-Hxx).PosDef := by
    have hdiag : -Hxx = Matrix.diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Hxx]
    rw [hdiag]
    exact Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hD : D.PosDef := Matrix.PosDef.one
  have hstat : g + (Hxx + Hxy).toEuclideanLin μ_star = 0 := by
    ext i
    fin_cases i <;>
      simp [g, Hxx, Hxy, μ_star, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  have hpde := replicator_pde_witness
  have hnomut_pd : ∀ t : ℝ, 0 ≤ t →
      (1⁻¹ - t • Hxx).PosDef ∧ (covNoMutation 1 Hxx t).PosDef ∧
        HasDerivAt (covNoMutation 1 Hxx)
          ((covNoMutation 1 Hxx t)ᵀ * Hxx * covNoMutation 1 Hxx t) t :=
    fun t ht ↦ lemma4_covNoMutation_posDef_of_negSemidef
      Matrix.PosDef.one hneg.posSemidef ht
  have hnomut_dec := lemma4_covNoMutation_decay_of_negDef Matrix.PosDef.one hneg
  obtain ⟨S_star, hS_star_pd, hS_star_eq⟩ := replicator_steadyState_exists hneg hD
  have hspec := steadyState_spectralNorm_bounds (by decide : 1 ≤ 2) hS_star_eq hneg
  have hlogit := logit_equilibrium_iff_gaussian g hneg hHxy μ_star hstat one_pos
  have hou_cd := ou_symmetric_lyapunov_counterexample
  have hou_pd : S_ou.PosDef := hou_cd.2.2.2.2.1
  have hou_lyap : (Hxx + Hxy) * S_ou + S_ou * (Hxx + Hxy)ᵀ = -((2 * (1 / 2 : ℝ)) • D) := by
    have h1 := hou_cd.2.2.2.2.2.1
    simpa only [Hxx, Hxy, D, S_ou, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h1
  have hou_pde := (ou_steady_state_lyapunov_pde g Matrix.isSymm_one μ_star hou_pd (1 / 2)
    hstat).mpr hou_lyap
  exact ⟨hneg, hD, hstat, hpde, hnomut_pd, hnomut_dec,
    ⟨S_star, hS_star_pd, hS_star_eq, hspec.1, hspec.2⟩, hlogit, ⟨hou_pd, hou_pde⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_06005
