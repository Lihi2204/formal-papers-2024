module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatrice Bertolotti, Matteo Russo, Chris
   Schwiegelshohn, Sudarshan Shyam, "Simple and Optimal Sublinear Algorithms for Mean
   Estimation", arXiv:2406.05254, https://arxiv.org/abs/2406.05254. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2406_05254.FastGD
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Pi

/-!
# Generalization Bounds for the Geometric Median-of-Means Estimator

Generalization bound (`\label{cor:generalization}`, `main.tex:567-578`) from Section 3 of
Beatrice Bertolotti, Matteo Russo, Chris Schwiegelshohn, and Sudarshan Shyam,
*Simple and Optimal Sublinear Algorithms for Mean Estimation* (`arXiv:2406.05254`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2406_05254.distCost`, `Papers.arxiv_2406_05254.distMean`,
  `Papers.arxiv_2406_05254.distRisk`: squared-distance cost, mean, and optimal risk of an
  arbitrary probability measure `D` on `ℝ^d` (`main.tex:569`).
* `Papers.arxiv_2406_05254.geomMedianOfMeansEstimator`: geometric median-of-means estimator
  operating on `N` i.i.d. samples from `D`.

## Main results

* `Papers.arxiv_2406_05254.distCost_eq_distRisk_add_sq`: continuous mean-variance decomposition
  for distributions supported on the closed unit Euclidean ball.
* `Papers.arxiv_2406_05254.inaba_measure`: continuous Inaba variance identity for i.i.d.
  samples drawn from `D`.
* `Papers.arxiv_2406_05254.geomMedian_mem_closedBall`: any geometric median of points in the
  closed unit ball lies in the closed unit ball.
* `Papers.arxiv_2406_05254.cor_generalization`: for any probability measure `D` supported on
  the closed unit ball `B_2^d`, sample size `N ≥ 1`, and `δ ∈ (0, 1/2]`, the geometric
  median-of-means estimator achieves excess risk at most `104000 * (log δ⁻¹ / N)` with
  probability at least `1 - δ` (`\label{cor:generalization}`, `main.tex:571-576`).
-/

public section

namespace Papers.arxiv_2406_05254

open scoped RealInnerProductSpace BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

section Definitions

variable {d : ℕ}

/-- Population squared-distance cost `cost_D(c) = ∫ ‖p - c‖^2 dD(p)` (`main.tex:569`). -/
@[expose] noncomputable def distCost (D : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, ‖p - c‖ ^ 2 ∂D

/-- Population mean `μ_D = ∫ p dD(p)` of a distribution `D` on `ℝ^d`. -/
@[expose] noncomputable def distMean (D : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ p, p ∂D

/-- Optimal risk `R = cost_D(μ_D) = min_c cost_D(c)` (`main.tex:569`). -/
@[expose] noncomputable def distRisk (D : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  distCost D (distMean D)

/-- Integral characterization of `distCost D c`. -/
theorem distCost_eq_integral (D : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    distCost D c = ∫ p, ‖p - c‖ ^ 2 ∂D :=
  rfl

/-- Integral characterization of `distMean D`. -/
theorem distMean_eq_integral (D : Measure (EuclideanSpace ℝ (Fin d))) :
    distMean D = ∫ p, p ∂D :=
  rfl

/-- Optimal risk equals the population cost evaluated at `distMean D`. -/
theorem distRisk_eq_distCost_distMean (D : Measure (EuclideanSpace ℝ (Fin d))) :
    distRisk D = distCost D (distMean D) :=
  rfl

/-- Sample mean of `s` vectors in `ℝ^d`. -/
@[expose] noncomputable def sampleMean {s : ℕ} (S : Fin s → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (s : ℝ)⁻¹ • ∑ j, S j

/-- Disjoint block extraction: maps `N` samples (`m * s ≤ N`) into `m` blocks of size `s`. -/
@[expose] def extractBlocks {m s N : ℕ} (hms : m * s ≤ N)
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) : Fin m → Fin s → EuclideanSpace ℝ (Fin d) :=
  fun i j => ω ⟨i.val * s + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val < s := j.isLt
    have hmul : (i.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s hi
    nlinarith⟩

/-- Geometric median-of-means estimator on `N` samples with confidence parameter `δ`, parameterized
by any geometric median selector `gmed` (`main.tex:571-576`). -/
@[expose] noncomputable def geomMedianOfMeansEstimator (d N : ℕ) (δ : ℝ)
    (gmed : ∀ k, (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let m := ⌈50 * Real.log δ⁻¹⌉₊
  if m ≤ N then
    let s := N / m
    have hms : m * s ≤ N := Nat.mul_div_le N m
    gmed m (fun i => sampleMean (extractBlocks hms ω i))
  else
    gmed N ω

end Definitions

section UnitBallMeasureHelpers

variable {d : ℕ}

/-- Every geometric median of `m ≥ 1` points in the closed unit ball lies in the unit ball. -/
theorem geomMedian_mem_closedBall {m : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanSpace ℝ (Fin d)} (hP : ∀ i, ‖P i‖ ≤ 1)
    {c : EuclideanSpace ℝ (Fin d)} (hmed : IsGeomMedian P c) :
    ‖c‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hc_pos : 0 < ‖c‖ := by linarith
  set c' : EuclideanSpace ℝ (Fin d) := ‖c‖⁻¹ • c
  have hc'_norm : ‖c'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne']
  have hc_eq : c = ‖c‖ • c' := by
    dsimp only [c']
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hstrict : ∀ i : Fin m, ‖P i - c'‖ < ‖P i - c‖ := by
    intro i
    have hcs : ⟪P i, c'⟫ ≤ 1 := by
      calc ⟪P i, c'⟫ ≤ |⟪P i, c'⟫| := le_abs_self _
        _ ≤ ‖P i‖ * ‖c'‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul (hP i) hc'_norm.le (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hsq : ‖P i - c'‖ ^ 2 < ‖P i - c‖ ^ 2 := by
      have hlhs : ‖P i - c'‖ ^ 2 = ‖P i‖ ^ 2 - 2 * ⟪P i, c'⟫ + 1 := by
        rw [norm_sub_sq_real, hc'_norm]; ring
      have hrhs : ‖P i - c‖ ^ 2 = ‖P i‖ ^ 2 - 2 * (‖c‖ * ⟪P i, c'⟫) + ‖c‖ ^ 2 := by
        conv_lhs => rw [hc_eq]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hc'_norm, mul_one,
          inner_smul_right]
      rw [hlhs, hrhs]
      nlinarith
    nlinarith [norm_nonneg (P i - c'), norm_nonneg (P i - c)]
  have hlt : geomMedianObj P c' < geomMedianObj P c := by
    rw [geomMedianObj_eq_sum_norm, geomMedianObj_eq_sum_norm]
    exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, mem_univ _⟩ fun i _ => hstrict i
  linarith [hmed c']

private theorem integrable_id_unitBall (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) => p) D :=
  Integrable.of_bound aestronglyMeasurable_id 1 hsupp

private theorem integrable_sub_mean_unitBall (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) => p - c) D :=
  (integrable_id_unitBall D hsupp).sub (integrable_const c)

private theorem integrable_norm_sq_sub_unitBall (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) => ‖p - c‖ ^ 2) D := by
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) => ‖p - c‖ ^ 2) D :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine Integrable.of_bound hmeas ((1 + ‖c‖) ^ 2) ?_
  filter_upwards [hsupp] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖p - c‖ ≤ 1 + ‖c‖ := by
    calc ‖p - c‖ ≤ ‖p‖ + ‖c‖ := norm_sub_le p c
      _ ≤ 1 + ‖c‖ := by linarith
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The mean of a probability distribution supported on the closed unit ball lies in the ball. -/
theorem norm_distMean_le_one (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) :
    ‖distMean D‖ ≤ 1 := by
  unfold distMean
  calc ‖∫ p, p ∂D‖ ≤ ∫ p, ‖p‖ ∂D := norm_integral_le_integral_norm _
    _ ≤ ∫ _p, (1 : ℝ) ∂D :=
        integral_mono_ae (integrable_id_unitBall D hsupp).norm (integrable_const 1) hsupp
    _ = 1 := by simp

/-- **Continuous Mean-Variance Decomposition** (`main.tex:569`): for any probability distribution
`D` supported on the closed unit ball, `cost_D(c) = distRisk D + ‖distMean D - c‖^2`. -/
theorem distCost_eq_distRisk_add_sq (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) (c : EuclideanSpace ℝ (Fin d)) :
    distCost D c = distRisk D + ‖distMean D - c‖ ^ 2 := by
  set μ := distMean D
  have hzero : ∫ p, ⟪p - μ, μ - c⟫ ∂D = 0 := by
    have hint := integrable_sub_mean_unitBall D hsupp μ
    have hcomm : ∀ p : EuclideanSpace ℝ (Fin d), ⟪p - μ, μ - c⟫ = ⟪μ - c, p - μ⟫ :=
      fun p => real_inner_comm _ _
    simp_rw [hcomm]
    rw [integral_inner hint (μ - c)]
    have hsub : ∫ p, (p - μ) ∂D = 0 := by
      rw [integral_sub (integrable_id_unitBall D hsupp) (integrable_const μ), integral_const]
      simp [μ, distMean]
    rw [hsub, inner_zero_right]
  have hint_inner : Integrable (fun p : EuclideanSpace ℝ (Fin d) => 2 * ⟪p - μ, μ - c⟫) D := by
    have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) => 2 * ⟪p - μ, μ - c⟫) D :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine Integrable.of_bound hmeas (2 * ((1 + ‖μ‖) * ‖μ - c‖)) ?_
    filter_upwards [hsupp] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have h1 : ‖p - μ‖ ≤ 1 + ‖μ‖ := (norm_sub_le p μ).trans (by linarith)
    have h2 : |⟪p - μ, μ - c⟫| ≤ ‖p - μ‖ * ‖μ - c‖ := abs_real_inner_le_norm _ _
    have h3 : ‖p - μ‖ * ‖μ - c‖ ≤ (1 + ‖μ‖) * ‖μ - c‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    linarith
  have hexp : (fun p : EuclideanSpace ℝ (Fin d) => ‖p - c‖ ^ 2) =
      fun p => (‖p - μ‖ ^ 2 + 2 * ⟪p - μ, μ - c⟫) + ‖μ - c‖ ^ 2 := by
    funext p
    have hsplit : p - c = (p - μ) + (μ - c) := by abel
    rw [hsplit, norm_add_sq_real]
  unfold distCost distRisk
  rw [hexp]
  have h1 : ∫ p, ((‖p - μ‖ ^ 2 + 2 * ⟪p - μ, μ - c⟫) + ‖μ - c‖ ^ 2) ∂D =
      (∫ p, (‖p - μ‖ ^ 2 + 2 * ⟪p - μ, μ - c⟫) ∂D) + ∫ _p, ‖μ - c‖ ^ 2 ∂D :=
    integral_add ((integrable_norm_sq_sub_unitBall D hsupp μ).add hint_inner) (integrable_const _)
  have h2 : ∫ p, (‖p - μ‖ ^ 2 + 2 * ⟪p - μ, μ - c⟫) ∂D =
      (∫ p, ‖p - μ‖ ^ 2 ∂D) + ∫ p, (2 * ⟪p - μ, μ - c⟫) ∂D :=
    integral_add (integrable_norm_sq_sub_unitBall D hsupp μ) hint_inner
  rw [h1, h2, integral_const_mul, hzero, mul_zero, add_zero, integral_const]
  simp [distCost, μ]

/-- Optimal risk is nonnegative. -/
theorem distRisk_nonneg (D : Measure (EuclideanSpace ℝ (Fin d))) : 0 ≤ distRisk D :=
  integral_nonneg fun _ => sq_nonneg _

/-- For any probability distribution supported on the closed unit ball, `distRisk D ≤ 1`
(`main.tex:569`). -/
theorem distRisk_le_one (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) :
    distRisk D ≤ 1 := by
  have h0 : distRisk D ≤ distCost D 0 := by
    rw [distCost_eq_distRisk_add_sq D hsupp 0]
    linarith [sq_nonneg ‖distMean D - 0‖]
  have hcost0 : distCost D 0 ≤ 1 := by
    unfold distCost
    calc ∫ p, ‖p - 0‖ ^ 2 ∂D ≤ ∫ _p, (1 : ℝ) ∂D := by
          refine integral_mono_ae (integrable_norm_sq_sub_unitBall D hsupp 0)
            (integrable_const 1) ?_
          filter_upwards [hsupp] with p hp
          simp only [sub_zero]
          nlinarith [norm_nonneg p]
      _ = 1 := by simp
  exact h0.trans hcost0

/-- **Continuous Inaba identity**: for `s ≥ 1` i.i.d. samples from a distribution `D` supported on
the closed unit ball, `𝔼 [‖μ_D - sampleMean S‖^2] = (1 / s) * distRisk D`. -/
theorem inaba_measure (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1) {s : ℕ} (hs : 0 < s) :
    ∫ S : Fin s → EuclideanSpace ℝ (Fin d), ‖distMean D - sampleMean S‖ ^ 2
      ∂(Measure.pi fun _ : Fin s => D) = (s : ℝ)⁻¹ * distRisk D := by
  set μ := distMean D
  set μs : Measure (Fin s → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin s => D
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hdiff : ∀ S : Fin s → EuclideanSpace ℝ (Fin d),
      μ - sampleMean S = -((s : ℝ)⁻¹ • ∑ j : Fin s, (S j - μ)) := by
    intro S
    rw [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hs', one_smul, neg_sub]
  have hnorm : ∀ S : Fin s → EuclideanSpace ℝ (Fin d),
      ‖μ - sampleMean S‖ ^ 2 =
        (s : ℝ)⁻¹ ^ 2 * ∑ j : Fin s, ∑ l : Fin s, ⟪S j - μ, S l - μ⟫ := by
    intro S
    rw [hdiff S, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
  have hsupp_coord : ∀ j : Fin s, ∀ᵐ S ∂μs, ‖S j‖ ≤ 1 := fun j =>
    (measurePreserving_eval (fun _ : Fin s => D) j).quasiMeasurePreserving.ae hsupp
  have hint_pair : ∀ j l : Fin s,
      Integrable (fun S : Fin s → EuclideanSpace ℝ (Fin d) => ⟪S j - μ, S l - μ⟫) μs := by
    intro j l
    have hmeas : AEStronglyMeasurable
        (fun S : Fin s → EuclideanSpace ℝ (Fin d) => ⟪S j - μ, S l - μ⟫) μs :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine Integrable.of_bound hmeas ((1 + ‖μ‖) ^ 2) ?_
    filter_upwards [hsupp_coord j, hsupp_coord l] with S hj hl
    rw [Real.norm_eq_abs]
    have h1 : ‖S j - μ‖ ≤ 1 + ‖μ‖ := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖S l - μ‖ ≤ 1 + ‖μ‖ := (norm_sub_le _ _).trans (by linarith)
    calc |⟪S j - μ, S l - μ⟫| ≤ ‖S j - μ‖ * ‖S l - μ‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 + ‖μ‖) * (1 + ‖μ‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (1 + ‖μ‖) ^ 2 := (sq _).symm
  simp_rw [hnorm]
  rw [integral_const_mul, integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun l _ => hint_pair j l]
  have hterm : ∀ j : Fin s,
      (∫ S, ∑ l : Fin s, ⟪S j - μ, S l - μ⟫ ∂μs) = distRisk D := by
    intro j
    rw [integral_finsetSum _ fun l _ => hint_pair j l]
    have hdiag : ∫ S, ⟪S j - μ, S j - μ⟫ ∂μs = distRisk D := by
      have hmp := measurePreserving_eval (fun _ : Fin s => D) j
      have heq : ∫ S, ⟪S j - μ, S j - μ⟫ ∂μs = ∫ p, ⟪p - μ, p - μ⟫ ∂D := by
        change ∫ S, (fun p : EuclideanSpace ℝ (Fin d) => ⟪p - μ, p - μ⟫)
          (Function.eval j S) ∂μs = _
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      simpa [real_inner_self_eq_norm_sq, distRisk, distCost, μ] using heq
    have hoff : ∀ l : Fin s, l ≠ j → ∫ S, ⟪S j - μ, S l - μ⟫ ∂μs = 0 := by
      intro l hlj
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin s => D) hlj.symm
      have hint_prod : Integrable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ⟪q.1 - μ, q.2 - μ⟫)
          (D.prod D) := by
        have hmeas : AEStronglyMeasurable
            (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ⟪q.1 - μ, q.2 - μ⟫)
            (D.prod D) := Continuous.aestronglyMeasurable (by fun_prop)
        refine Integrable.of_bound hmeas ((1 + ‖μ‖) ^ 2) ?_
        have h1 : ∀ᵐ q ∂(D.prod D), ‖q.1‖ ≤ 1 := QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_fst hsupp
        have h2 : ∀ᵐ q ∂(D.prod D), ‖q.2‖ ≤ 1 := QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_snd hsupp
        filter_upwards [h1, h2] with q hq1 hq2
        rw [Real.norm_eq_abs]
        have ha : ‖q.1 - μ‖ ≤ 1 + ‖μ‖ := (norm_sub_le _ _).trans (by linarith)
        have hb : ‖q.2 - μ‖ ≤ 1 + ‖μ‖ := (norm_sub_le _ _).trans (by linarith)
        calc |⟪q.1 - μ, q.2 - μ⟫| ≤ ‖q.1 - μ‖ * ‖q.2 - μ‖ := abs_real_inner_le_norm _ _
          _ ≤ (1 + ‖μ‖) * (1 + ‖μ‖) := mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = (1 + ‖μ‖) ^ 2 := (sq _).symm
      have heq : ∫ S, ⟪S j - μ, S l - μ⟫ ∂μs =
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ⟪q.1 - μ, q.2 - μ⟫ ∂(D.prod D) := by
        change ∫ S, (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ⟪q.1 - μ, q.2 - μ⟫) (S j, S l) ∂μs = _
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      rw [heq, integral_prod _ hint_prod]
      have hinner : ∀ a : EuclideanSpace ℝ (Fin d), ∫ b, ⟪a - μ, b - μ⟫ ∂D = 0 := by
        intro a
        rw [integral_inner (integrable_sub_mean_unitBall D hsupp μ) (a - μ)]
        have hsub : ∫ b, (b - μ) ∂D = 0 := by
          rw [integral_sub (integrable_id_unitBall D hsupp) (integrable_const μ), integral_const]
          simp [μ, distMean]
        rw [hsub, inner_zero_right]
      simp [hinner]
    rw [Finset.sum_eq_single j (fun l _ hlj => hoff l hlj) (fun hj => absurd (mem_univ j) hj),
      hdiag]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Continuous Event `E` via Markov's inequality and MGF Chernoff (`TauCeti.mgf_sum_pi`):
for `s ≥ 1`, `m ≥ 50 * log δ⁻¹`, `r = √(10 / s)`, at least `(7 / 10) * m` block empirical means
lie within `r` of `distMean D` with probability at least `1 - δ`. -/
private theorem eventE_measure (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {m s : ℕ} (hs : 0 < s)
    (hm : 50 * Real.log δ⁻¹ ≤ m) :
    let r : ℝ := √(10 / (s : ℝ))
    1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin s => D).real
      {ω | (7 / 10 : ℝ) * m ≤
        (Finset.univ.filter fun i : Fin m => ‖sampleMean (ω i) - distMean D‖ ≤ r).card} := by
  classical
  dsimp only
  set μ := distMean D
  set μs : Measure (Fin s → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin s => D
  set μms : Measure (Fin m → Fin s → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin m => μs
  set r : ℝ := √(10 / (s : ℝ))
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hgood_meas : MeasurableSet
      {S : Fin s → EuclideanSpace ℝ (Fin d) | ‖sampleMean S - μ‖ ≤ r} := by
    have hcont : Continuous (fun S : Fin s → EuclideanSpace ℝ (Fin d) => ‖sampleMean S - μ‖) := by
      unfold sampleMean
      fun_prop
    exact isClosed_le hcont continuous_const |>.measurableSet
  -- Markov on ‖sampleMean S - μ‖^2: P[r < ‖sampleMean S - μ‖] ≤ 1 / 10
  have hint_sq : Integrable (fun S : Fin s → EuclideanSpace ℝ (Fin d) => ‖μ - sampleMean S‖ ^ 2)
      μs := by
    have hmeas : AEStronglyMeasurable
        (fun S : Fin s → EuclideanSpace ℝ (Fin d) => ‖μ - sampleMean S‖ ^ 2) μs := by
      have hcont : Continuous
          (fun S : Fin s → EuclideanSpace ℝ (Fin d) => ‖μ - sampleMean S‖ ^ 2) := by
        unfold sampleMean
        fun_prop
      exact hcont.aestronglyMeasurable
    have hall : ∀ᵐ S ∂μs, ∀ j : Fin s, ‖S j‖ ≤ 1 := by
      rw [ae_all_iff]
      exact fun j =>
        (measurePreserving_eval (fun _ : Fin s => D) j).quasiMeasurePreserving.ae hsupp
    refine Integrable.of_bound hmeas ((‖μ‖ + 1) ^ 2) ?_
    filter_upwards [hall] with S hS
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsm : ‖sampleMean S‖ ≤ 1 := by
      unfold sampleMean
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hsum : ‖∑ j : Fin s, S j‖ ≤ (s : ℝ) := by
        calc ‖∑ j : Fin s, S j‖ ≤ ∑ j : Fin s, ‖S j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin s, (1 : ℝ) := Finset.sum_le_sum fun j _ => hS j
          _ = (s : ℝ) := by simp
      calc (s : ℝ)⁻¹ * ‖∑ j : Fin s, S j‖ ≤ (s : ℝ)⁻¹ * s :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs_pos.le)
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    have hsub : ‖μ - sampleMean S‖ ≤ ‖μ‖ + 1 := (norm_sub_le _ _).trans (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hbad_le : μs.real {S | r < ‖sampleMean S - μ‖} ≤ 1 / 10 := by
    have hsub : {S : Fin s → EuclideanSpace ℝ (Fin d) | r < ‖sampleMean S - μ‖} ⊆
        {S | 10 / (s : ℝ) ≤ ‖μ - sampleMean S‖ ^ 2} := by
      intro S hS
      simp only [Set.mem_ofPred_eq] at hS ⊢
      rw [norm_sub_rev]
      have hsq : r ^ 2 ≤ ‖sampleMean S - μ‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hS.le 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μs) (f := fun S => ‖μ - sampleMean S‖ ^ 2)
      (ae_of_all _ fun _ => sq_nonneg _) hint_sq (10 / (s : ℝ))
    rw [inaba_measure D hsupp hs] at hmk
    have hreal : (10 / (s : ℝ)) * μs.real {S | 10 / (s : ℝ) ≤ ‖μ - sampleMean S‖ ^ 2} ≤
        (s : ℝ)⁻¹ * 1 := by
      have hrisk := distRisk_le_one D hsupp
      have h1 : (s : ℝ)⁻¹ * distRisk D ≤ (s : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hrisk (inv_nonneg.mpr hs_pos.le)
      have h2 := hmk.trans h1
      simpa [measureReal_def] using h2
    have hle1 : μs.real {S | 10 / (s : ℝ) ≤ ‖μ - sampleMean S‖ ^ 2} ≤ 1 / 10 := by
      have hpos : (0 : ℝ) < 10 / (s : ℝ) := by positivity
      have h1 := (le_div_iff₀' hpos).mpr hreal
      refine h1.trans_eq ?_
      field_simp
    exact (measureReal_mono hsub).trans hle1
  -- Score indicator in [0, 1] with mean ≥ 9 / 10
  let score : (Fin s → EuclideanSpace ℝ (Fin d)) → ℝ :=
    Set.indicator {S | ‖sampleMean S - μ‖ ≤ r} (fun _ => 1)
  have hscore_meas : Measurable score := measurable_const.indicator hgood_meas
  have hscore_icc : ∀ S, score S ∈ Set.Icc (0 : ℝ) 1 := by
    intro S
    dsimp only [score]
    by_cases h : S ∈ {S | ‖sampleMean S - μ‖ ≤ r} <;> simp [h]
  have hmean_one : (9 / 10 : ℝ) ≤ ∫ S, score S ∂μs := by
    have hint_ind : ∫ S, score S ∂μs = μs.real {S | ‖sampleMean S - μ‖ ≤ r} := by
      dsimp only [score]
      rw [integral_indicator_const _ hgood_meas, smul_eq_mul, mul_one]
    rw [hint_ind]
    have hcompl : μs.real {S | ‖sampleMean S - μ‖ ≤ r} +
        μs.real ({S | ‖sampleMean S - μ‖ ≤ r}ᶜ) = 1 := by
      have h := measureReal_add_measureReal_compl (μ := μs) hgood_meas
      simpa using h
    have hcompl_eq : ({S : Fin s → EuclideanSpace ℝ (Fin d) | ‖sampleMean S - μ‖ ≤ r})ᶜ =
        {S | r < ‖sampleMean S - μ‖} := by
      ext S; simp [not_le]
    rw [hcompl_eq] at hcompl
    linarith
  -- MGF Chernoff bound at t = -2 / 9
  set t : ℝ := -(2 / 9 : ℝ)
  have ht_le0 : t ≤ 0 := by norm_num [t]
  have hmgf_one : mgf score μs t ≤ Real.exp ((9 / 10 : ℝ) * (Real.exp t - 1)) := by
    have hconv : ∀ S, Real.exp (t * score S) ≤ 1 + score S * (Real.exp t - 1) := by
      intro S
      have hsI := hscore_icc S
      have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hsI.2) hsI.1
        (sub_add_cancel 1 (score S))
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
        mul_comm (score S) t] at h
      linarith
    have hint_exp : Integrable (fun S => Real.exp (t * score S)) μs := by
      refine Integrable.of_bound (Real.continuous_exp.measurable.comp
        (measurable_const.mul hscore_meas)).aestronglyMeasurable 1 (ae_of_all _ fun S => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg ht_le0 (hscore_icc S).1
    have hint_score : Integrable score μs :=
      Integrable.of_bound hscore_meas.aestronglyMeasurable 1 (ae_of_all _ fun S => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hscore_icc S).1]; exact (hscore_icc S).2)
    have hmgf_le : mgf score μs t ≤ 1 + (∫ S, score S ∂μs) * (Real.exp t - 1) := by
      unfold mgf
      calc ∫ S, Real.exp (t * score S) ∂μs
          ≤ ∫ S, (1 + score S * (Real.exp t - 1)) ∂μs :=
            integral_mono hint_exp ((integrable_const 1).add (hint_score.mul_const _)) hconv
        _ = 1 + (∫ S, score S ∂μs) * (Real.exp t - 1) := by
            rw [integral_add (integrable_const 1) (hint_score.mul_const _), integral_const,
              integral_mul_const]
            simp
    have hexp_neg : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht_le0)
    calc mgf score μs t ≤ 1 + (∫ S, score S ∂μs) * (Real.exp t - 1) := hmgf_le
      _ ≤ 1 + (9 / 10 : ℝ) * (Real.exp t - 1) := by
          linarith [mul_le_mul_of_nonpos_right hmean_one hexp_neg]
      _ ≤ Real.exp ((9 / 10 : ℝ) * (Real.exp t - 1)) := by
          linarith [Real.add_one_le_exp ((9 / 10 : ℝ) * (Real.exp t - 1))]
  have hint_sum_exp : Integrable (fun ω : Fin m → Fin s → EuclideanSpace ℝ (Fin d) =>
      Real.exp (t * ∑ i : Fin m, score (ω i))) μms := by
    have hmeas_sum : Measurable (fun ω : Fin m → Fin s → EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin m, score (ω i)) :=
      Finset.measurable_sum Finset.univ fun i _ => hscore_meas.comp (measurable_pi_apply i)
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_const.mul hmeas_sum)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht_le0
      (Finset.sum_nonneg fun i _ => (hscore_icc (ω i)).1)
  have htail : μms.real {ω | ∑ i : Fin m, score (ω i) ≤ (7 / 10 : ℝ) * m} ≤ δ := by
    have h1 := measure_le_le_exp_mul_mgf (μ := μms)
      (X := fun ω : Fin m → Fin s → EuclideanSpace ℝ (Fin d) => ∑ i : Fin m, score (ω i))
      ((7 / 10 : ℝ) * m) ht_le0 hint_sum_exp
    have hmgf_pi := TauCeti.mgf_sum_pi (μ := fun _ : Fin m => μs) (fun _ => score) t
    have hprod_le : ∏ _i : Fin m, mgf score μs t ≤
        Real.exp ((m : ℝ) * ((9 / 10 : ℝ) * (Real.exp t - 1))) := by
      calc ∏ _i : Fin m, mgf score μs t
          ≤ ∏ _i : Fin m, Real.exp ((9 / 10 : ℝ) * (Real.exp t - 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun _ _ => hmgf_one)
        _ = (Real.exp ((9 / 10 : ℝ) * (Real.exp t - 1))) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp ((m : ℝ) * ((9 / 10 : ℝ) * (Real.exp t - 1))) := (Real.exp_nat_mul _ m).symm
    have hquad : Real.exp t ≤ 1 - (2 / 9 : ℝ) + (2 / 9 : ℝ) ^ 2 / 2 :=
      Real.exp_neg_le_one_sub_add_sq_div_two (by norm_num)
    have hexp_comb : Real.exp (-t * ((7 / 10 : ℝ) * m)) *
        Real.exp ((m : ℝ) * ((9 / 10 : ℝ) * (Real.exp t - 1))) ≤ δ := by
      rw [← Real.exp_add]
      have hlog_eq : δ = Real.exp (-Real.log δ⁻¹) := by
        rw [Real.log_inv, neg_neg, Real.exp_log hδ0]
      rw [hlog_eq]
      apply Real.exp_le_exp.mpr
      have hlog_nn : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ0).mpr hδ1.le)
      dsimp only [t]
      nlinarith
    calc μms.real {ω | ∑ i : Fin m, score (ω i) ≤ (7 / 10 : ℝ) * m}
        ≤ Real.exp (-t * ((7 / 10 : ℝ) * m)) *
            mgf (fun ω => ∑ i : Fin m, score (ω i)) μms t := h1
      _ = Real.exp (-t * ((7 / 10 : ℝ) * m)) * ∏ _i : Fin m, mgf score μs t := by rw [hmgf_pi]
      _ ≤ Real.exp (-t * ((7 / 10 : ℝ) * m)) *
            Real.exp ((m : ℝ) * ((9 / 10 : ℝ) * (Real.exp t - 1))) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ ≤ δ := hexp_comb
  -- Relate sum of indicators to card filter and pass to complement
  have hsum_eq : ∀ ω : Fin m → Fin s → EuclideanSpace ℝ (Fin d),
      ∑ i : Fin m, score (ω i) =
        ((Finset.univ.filter fun i : Fin m => ‖sampleMean (ω i) - μ‖ ≤ r).card : ℝ) := by
    intro ω
    dsimp only [score]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
  set E_good : Set (Fin m → Fin s → EuclideanSpace ℝ (Fin d)) :=
    {ω | (7 / 10 : ℝ) * m ≤
      (Finset.univ.filter fun i : Fin m => ‖sampleMean (ω i) - μ‖ ≤ r).card}
  have hE_meas : MeasurableSet E_good := by
    have heq : E_good = {ω | (7 / 10 : ℝ) * m ≤ ∑ i : Fin m, score (ω i)} := by
      ext ω; simp [E_good, hsum_eq ω]
    rw [heq]
    have hmeas_sum : Measurable (fun ω : Fin m → Fin s → EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin m, score (ω i)) :=
      Finset.measurable_sum Finset.univ fun i _ => hscore_meas.comp (measurable_pi_apply i)
    exact measurableSet_le measurable_const hmeas_sum
  have hcompl_sub : E_goodᶜ ⊆ {ω | ∑ i : Fin m, score (ω i) ≤ (7 / 10 : ℝ) * m} := by
    intro ω hω
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_ofPred_eq, hsum_eq ω]
    exact hω.le
  have htot : μms.real E_good + μms.real E_goodᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μms) hE_meas
  have hfail : μms.real E_goodᶜ ≤ δ := (measureReal_mono hcompl_sub).trans htail
  linarith

/-- Disjoint block extraction is measure-preserving from `D^⊗N` to `(D^⊗s)^⊗m`. -/
private theorem measurePreserving_extractBlocks (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] {m s N : ℕ} (hms : m * s ≤ N) :
    MeasurePreserving (extractBlocks hms) (Measure.pi fun _ : Fin N => D)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin s => D) := by
  -- Step 1: split Fin N into {k : Fin N // k.val < m * s} and its complement, take fst
  let p : Fin N → Prop := fun k => k.val < m * s
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin N => EuclideanSpace ℝ (Fin d)) p)
      (Measure.pi fun _ : Fin N => D)
      ((Measure.pi fun _ : {k : Fin N // p k} => D).prod
        (Measure.pi fun _ : {k : Fin N // ¬p k} => D)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => D) p
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {k : Fin N // p k} => D).prod
        (Measure.pi fun _ : {k : Fin N // ¬p k} => D))
      (Measure.pi fun _ : {k : Fin N // p k} => D) :=
    measurePreserving_fst
  -- Step 2: reindex {k : Fin N // k.val < m * s} ≃ (i : Fin m) × Fin s
  let eIdx : ((i : Fin m) × Fin s) ≃ {k : Fin N // p k} :=
    { toFun := fun q => ⟨⟨q.1.val * s + q.2.val, by
        have hi : q.1.val + 1 ≤ m := q.1.isLt
        have hj : q.2.val < s := q.2.isLt
        have hmul : (q.1.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s hi
        nlinarith⟩, by
        have hi : q.1.val + 1 ≤ m := q.1.isLt
        have hj : q.2.val < s := q.2.isLt
        have hmul : (q.1.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s hi
        nlinarith⟩
      invFun := fun k =>
        have hs_pos : 0 < s := by
          by_contra hs0
          have hs_eq : s = 0 := by omega
          have hk := k.2
          simp [p, hs_eq] at hk
        ⟨⟨k.1.val / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr k.2⟩, ⟨k.1.val % s, Nat.mod_lt _ hs_pos⟩⟩
      left_inv := fun ⟨i, j⟩ => by
        have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ j))
        have h1 : (i.val * s + j.val) / s = i.val := by
          rw [mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt j.isLt, add_zero]
        have h2 : (i.val * s + j.val) % s = j.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        exact Sigma.ext (Fin.ext h1) (heq_of_eq (Fin.ext h2))
      right_inv := fun k => by
        have hs_pos : 0 < s := by
          by_contra hs0
          have hs_eq : s = 0 := by omega
          have hk := k.2
          simp [p, hs_eq] at hk
        ext
        change k.1.val / s * s + k.1.val % s = k.1.val
        have := Nat.div_add_mod k.1.val s
        linarith }
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (i : Fin m) × Fin s => EuclideanSpace ℝ (Fin d))
        eIdx.symm)
      (Measure.pi fun _ : {k : Fin N // p k} => D)
      (Measure.pi fun _ : (i : Fin m) × Fin s => D) := by
    simpa using (measurePreserving_piCongrLeft
      (α := fun _ : (i : Fin m) × Fin s => EuclideanSpace ℝ (Fin d))
      (fun _ : (i : Fin m) × Fin s => D) eIdx.symm)
  -- Step 3: curry (i : Fin m) × Fin s → Fin m → Fin s
  have h4 : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin s) => EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : (i : Fin m) × Fin s => D)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin s => D) :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin s) => D)
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have heq : (MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin s) => EuclideanSpace ℝ (Fin d))) ∘
      ((MeasurableEquiv.piCongrLeft (fun _ : (i : Fin m) × Fin s => EuclideanSpace ℝ (Fin d))
        eIdx.symm) ∘
        (Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Fin N => EuclideanSpace ℝ (Fin d)) p))) = extractBlocks hms := by
    funext ω i j
    change (Equiv.piCongrLeft (fun _ : (i : Fin m) × Fin s => EuclideanSpace ℝ (Fin d)) eIdx.symm)
      (fun x : {k : Fin N // p k} => ω x.1) ⟨i, j⟩ = extractBlocks hms ω i j
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    rfl
  rwa [heq] at hcomp

/-- **Corollary `cor:generalization`** (`main.tex:571-576`):
Given `N ≥ 1` independent samples drawn from an arbitrary probability measure `D` supported on the
closed unit Euclidean ball `B_2^d`, and confidence parameter `δ ∈ (0, 1/2]`, the geometric
median-of-means estimator achieves excess risk at most `104000 * (log δ⁻¹ / N)` with probability
at least `1 - δ`. -/
theorem cor_generalization (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, ‖p‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (gmed : ∀ k, (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hgmed : ∀ k P, IsGeomMedian P (gmed k P)) :
    1 - δ ≤ (Measure.pi fun _ : Fin N => D).real
      {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
        104000 * (Real.log δ⁻¹ / N)} := by
  set μN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin N => D
  have hδ1 : δ < 1 := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log δ⁻¹ := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, div_one, zero_add, pow_one, Nat.cast_ofNat] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2 ⊢
      linarith
    have hlog_two : (1 / 2 : ℝ) ≤ Real.log 2 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
    have hinv : (2 : ℝ) ≤ δ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hδ0]; linarith
    exact hlog_two.trans (Real.log_le_log (by norm_num) hinv)
  set m : ℕ := ⌈50 * Real.log δ⁻¹⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_le : (m : ℝ) ≤ 52 * Real.log δ⁻¹ := by
    have h1 : (m : ℝ) < 50 * Real.log δ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  by_cases hN_ge : m ≤ N
  · -- Case 1: N ≥ m. Split into m blocks of size s = N / m ≥ 1.
    set s : ℕ := N / m
    have hs_pos : 0 < s := Nat.div_pos hN_ge hm_pos
    have hms : m * s ≤ N := Nat.mul_div_le N m
    have h2ms : (N : ℝ) ≤ 2 * (m : ℝ) * s := by
      have hlt : N < m * (s + 1) := Nat.lt_mul_div_succ N hm_pos
      have hs1 : 1 ≤ s := hs_pos
      have hle : N ≤ 2 * (m * s) := by nlinarith
      exact_mod_cast (show N ≤ 2 * m * s by nlinarith)
    set r : ℝ := √(10 / (s : ℝ))
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hmp := measurePreserving_extractBlocks D hms
    set E_blocks : Set (Fin m → Fin s → EuclideanSpace ℝ (Fin d)) :=
      {B | (7 / 10 : ℝ) * m ≤
        (Finset.univ.filter fun i : Fin m => ‖sampleMean (B i) - distMean D‖ ≤ r).card}
    have hE_meas : MeasurableSet E_blocks := by
      let ind : (Fin s → EuclideanSpace ℝ (Fin d)) → ℝ :=
        Set.indicator {S | ‖sampleMean S - distMean D‖ ≤ r} (fun _ => 1)
      have hind_meas : Measurable ind := by
        have hcont : Continuous (fun S : Fin s → EuclideanSpace ℝ (Fin d) =>
            ‖sampleMean S - distMean D‖) := by unfold sampleMean; fun_prop
        exact measurable_const.indicator (isClosed_le hcont continuous_const).measurableSet
      have hsum_meas : Measurable (fun B : Fin m → Fin s → EuclideanSpace ℝ (Fin d) =>
          ∑ i : Fin m, ind (B i)) :=
        Finset.measurable_sum Finset.univ fun i _ => hind_meas.comp (measurable_pi_apply i)
      have heq : E_blocks = {B | (7 / 10 : ℝ) * m ≤ ∑ i : Fin m, ind (B i)} := by
        ext B
        simp [E_blocks, ind, Set.indicator_apply, Finset.sum_boole]
      rw [heq]
      exact measurableSet_le measurable_const hsum_meas
    have hprob_pre : 1 - δ ≤ μN.real (extractBlocks hms ⁻¹' E_blocks) := by
      rw [hmp.measureReal_preimage hE_meas.nullMeasurableSet]
      exact eventE_measure D hsupp hδ0 hδ1 hs_pos (Nat.le_ceil _)
    have hsub : extractBlocks hms ⁻¹' E_blocks ⊆
        {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
          104000 * (Real.log δ⁻¹ / N)} := by
      intro ω hω
      simp only [Set.mem_preimage, E_blocks, Set.mem_ofPred_eq] at hω ⊢
      have hest : geomMedianOfMeansEstimator d N δ gmed ω =
          gmed m (fun i => sampleMean (extractBlocks hms ω i)) := by
        unfold geomMedianOfMeansEstimator
        simp only [m, hN_ge, ↓reduceIte, s]
      rw [hest, distCost_eq_distRisk_add_sq D hsupp, add_sub_cancel_left, norm_sub_rev]
      have hdist := geomMedian_dist_le_of_eventE hm_pos hr_nn hω
        (hgmed m (fun i => sampleMean (extractBlocks hms ω i)))
      have hsq : ‖gmed m (fun i => sampleMean (extractBlocks hms ω i)) - distMean D‖ ^ 2 ≤
          1000 / (s : ℝ) := by
        calc ‖gmed m (fun i => sampleMean (extractBlocks hms ω i)) - distMean D‖ ^ 2
            ≤ (10 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
          _ = 100 * r ^ 2 := by ring
          _ = 100 * (10 / (s : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
          _ = 1000 / (s : ℝ) := by ring
      have hs_posR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hinv_s : 1000 / (s : ℝ) ≤ 104000 * (Real.log δ⁻¹ / N) := by
        rw [mul_div_assoc', div_le_div_iff₀ hs_posR hN_pos]
        nlinarith
      exact hsq.trans hinv_s
    exact hprob_pre.trans (measureReal_mono hsub)
  · -- Case 2: N < m. Every sample lies in B_2^d a.s., so the geometric median lies in B_2^d a.s.,
    -- giving excess risk ≤ 4 ≤ 208 * (log δ⁻¹ / N) ≤ 104000 * (log δ⁻¹ / N) with probability 1.
    have hall : ∀ᵐ ω ∂μN, ∀ i : Fin N, ‖ω i‖ ≤ 1 := by
      rw [ae_all_iff]
      exact fun i => (measurePreserving_eval (fun _ : Fin N => D) i).quasiMeasurePreserving.ae hsupp
    have hgood_ae : ∀ᵐ ω ∂μN,
        distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
          104000 * (Real.log δ⁻¹ / N) := by
      filter_upwards [hall] with ω hω
      have hest : geomMedianOfMeansEstimator d N δ gmed ω = gmed N ω := by
        unfold geomMedianOfMeansEstimator
        simp only [m, hN_ge, ↓reduceIte]
      rw [hest, distCost_eq_distRisk_add_sq D hsupp, add_sub_cancel_left]
      have hc1 : ‖gmed N ω‖ ≤ 1 := geomMedian_mem_closedBall (by omega) hω (hgmed N ω)
      have hμ1 : ‖distMean D‖ ≤ 1 := norm_distMean_le_one D hsupp
      have hdist2 : ‖distMean D - gmed N ω‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have hsq4 : ‖distMean D - gmed N ω‖ ^ 2 ≤ 4 := by
        calc ‖distMean D - gmed N ω‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist2 2
          _ = 4 := by norm_num
      have hN_lt_m : (N : ℝ) < (m : ℝ) := by exact_mod_cast (not_le.mp hN_ge)
      have h4_le : (4 : ℝ) ≤ 104000 * (Real.log δ⁻¹ / N) := by
        rw [mul_div_assoc', le_div_iff₀ hN_pos]
        nlinarith
      exact hsq4.trans h4_le
    have hprob1 : μN.real {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
        104000 * (Real.log δ⁻¹ / N)} = 1 := by
      have hcompl0 : μN ({ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
          104000 * (Real.log δ⁻¹ / N)}ᶜ) = 0 := by
        rwa [ae_iff] at hgood_ae
      have h1 : μN {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
          104000 * (Real.log δ⁻¹ / N)} = 1 := by
        have hle : μN {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
            104000 * (Real.log δ⁻¹ / N)} ≤ 1 :=
          (measure_mono (Set.subset_univ _)).trans measure_univ.le
        have hge : 1 ≤ μN {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
            104000 * (Real.log δ⁻¹ / N)} := by
          calc (1 : ℝ≥0∞) = μN Set.univ := measure_univ.symm
            _ = μN ({ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
                  104000 * (Real.log δ⁻¹ / N)} ∪
                {ω | distCost D (geomMedianOfMeansEstimator d N δ gmed ω) - distRisk D ≤
                  104000 * (Real.log δ⁻¹ / N)}ᶜ) := by rw [Set.union_compl_self]
            _ ≤ μN _ + μN _ := measure_union_le _ _
            _ = μN _ := by rw [hcompl0, add_zero]
        exact le_antisymm hle hge
      rw [measureReal_def, h1, ENNReal.toReal_one]
    linarith

end UnitBallMeasureHelpers

end Papers.arxiv_2406_05254
