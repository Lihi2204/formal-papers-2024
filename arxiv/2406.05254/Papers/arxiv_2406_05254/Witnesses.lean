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

public import Papers.arxiv_2406_05254.FastGD
public import Papers.arxiv_2406_05254.Generalization
public import Papers.arxiv_2406_05254.LowerBounds
public import Papers.arxiv_2406_05254.OrderStats
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses on Intended-Domain Objects

Concrete non-degenerate witnesses demonstrating that the hypotheses of the headline theorems of
`Papers.arxiv_2406_05254` are jointly satisfiable on genuine Euclidean point sets (`d = 2`,
non-collinear points with strictly positive optimal cost) and genuine unit-ball probability
measures (`d = 2`, strictly positive optimal risk).

## Main definitions

* `Papers.arxiv_2406_05254.witnessPoints`: the 4 unit-circle vertices `(±1, 0), (0, ±1)` in `ℝ²`.
* `Papers.arxiv_2406_05254.witnessMeasure`: the uniform two-point probability measure on
  `{(1, 0), (-1, 0)} ⊆ B_2^2`.

## Main results

* `Papers.arxiv_2406_05254.nonvacuity_fastGD_and_geomMedian`: instantiates `thm_grad_descent`,
  `fastGDTime_bound`, and `cor_alg2` on `witnessPoints` (`optCost = 4 > 0`).
* `Papers.arxiv_2406_05254.nonvacuity_orderStats`: instantiates `thm_alg1_repaired_accuracy`
  and `thm_alg1_fixed_depth` on `witnessPoints`.
* `Papers.arxiv_2406_05254.nonvacuity_generalization`: instantiates `cor_generalization` on
  `witnessMeasure` (`distRisk = 1 > 0`).
* `Papers.arxiv_2406_05254.nonvacuity_lowerBounds`: instantiates `thm_lower_bound_high_prob`
  (witnessed by `fastGD` itself as a `SublinearEstimator`) and `thm_lower_bound_empirical_mean`.
-/

public section

namespace Papers.arxiv_2406_05254

open scoped BigOperators ENNReal
open MeasureTheory Finset

section ConcreteInstances

/-- Four non-collinear unit-norm points `(1, 0), (-1, 0), (0, 1), (0, -1)` in `ℝ²`. -/
@[expose] noncomputable def witnessPoints : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 (1 : ℝ)
  | 1 => -EuclideanSpace.single 0 (1 : ℝ)
  | 2 => EuclideanSpace.single 1 (1 : ℝ)
  | 3 => -EuclideanSpace.single 1 (1 : ℝ)

private theorem norm_single_fin2 (k : Fin 2) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  fin_cases k <;> simp [EuclideanSpace.single]

/-- Every point of `witnessPoints` has Euclidean norm `1`. -/
theorem witnessPoints_norm (i : Fin 4) : ‖witnessPoints i‖ = 1 := by
  fin_cases i <;> simp [witnessPoints]

/-- The mean of `witnessPoints` is `0`. -/
theorem witnessPoints_mean : pointMean witnessPoints = 0 := by
  rw [pointMean_eq_inv_card_smul_sum, Fin.sum_univ_four]
  simp [witnessPoints]

/-- The optimal squared-distance cost of `witnessPoints` is `4 > 0`. -/
theorem witnessPoints_optCost : optCost witnessPoints = 4 := by
  rw [optCost_eq_sqCost_pointMean, sqCost_eq_sum_norm_sq, witnessPoints_mean, Fin.sum_univ_four]
  simp only [sub_zero, witnessPoints_norm]
  norm_num

/-- Uniform probability measure on `{(1, 0), (-1, 0)}` inside the closed unit ball of `ℝ²`. -/
@[expose] noncomputable def witnessMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (1 : ℝ)) +
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-EuclideanSpace.single 0 (1 : ℝ))

private theorem witnessMeasure_univ : witnessMeasure Set.univ = 1 := by
  unfold witnessMeasure
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- `witnessMeasure` is a genuine probability measure on `ℝ²`. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure :=
  ⟨witnessMeasure_univ⟩

/-- `witnessMeasure` is supported on the closed unit Euclidean ball `B_2^2`. -/
theorem witnessMeasure_unitBall : ∀ᵐ p ∂witnessMeasure, ‖p‖ ≤ 1 := by
  unfold witnessMeasure
  rw [ae_iff]
  simp

/-- The mean of `witnessMeasure` is `0`. -/
theorem witnessMeasure_mean : distMean witnessMeasure = 0 := by
  rw [distMean_eq_integral]
  unfold witnessMeasure
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) => p)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) => p)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-EuclideanSpace.single 0 (1 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_neg]

/-- The optimal risk of `witnessMeasure` is `1 > 0`. -/
theorem witnessMeasure_risk : distRisk witnessMeasure = 1 := by
  rw [distRisk_eq_distCost_distMean, distCost_eq_integral, witnessMeasure_mean]
  unfold witnessMeasure
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) => ‖p - 0‖ ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (1 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) => ‖p - 0‖ ^ 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-EuclideanSpace.single 0 (1 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [sub_zero, norm_neg, norm_single_fin2, one_pow, smul_eq_mul, mul_one,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

end ConcreteInstances

section NonVacuityTheorems

/-- Non-vacuity witness for `thm_grad_descent`, `fastGDTime_bound`, and `cor_alg2` on the
non-degenerate 4-point 2D instance `witnessPoints` (`optCost = 4 > 0`, `ε = 1/2`, `δ = 1/8`). -/
theorem nonvacuity_fastGD_and_geomMedian :
    0 < optCost witnessPoints ∧
    (let m := ⌈50 * Real.log (1 / 8 : ℝ)⁻¹⌉₊
     let s := ⌈(1440 : ℝ) / (1 / 2)⌉₊
     let T := ⌈45 * Real.log (Real.log (1 / 8 : ℝ)⁻¹)⌉₊
     1 - (1 / 8 : ℝ) ≤ ((meanEstimatePMF witnessPoints m s (fastGD T)).toOuterMeasure
       {c | IsApproxMean witnessPoints (1 / 2) c}).toReal ∧
     (fastGDTime m s T 2 : ℝ) ≤
       80000 * ((1 / 2 : ℝ)⁻¹ + Real.log (Real.log (1 / 8 : ℝ)⁻¹)) *
         Real.log (1 / 8 : ℝ)⁻¹ * 2 ∧
     ∃ gmed : (Fin m → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
       (∀ P, IsGeomMedian P (gmed P)) ∧
       1 - (1 / 8 : ℝ) ≤ ((meanEstimatePMF witnessPoints m s gmed).toOuterMeasure
         {c | IsApproxMean witnessPoints (1 / 2) c}).toReal) := by
  refine ⟨by rw [witnessPoints_optCost]; norm_num, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact thm_grad_descent witnessPoints (ε := 1 / 2) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (Nat.le_ceil _)
  · exact fastGDTime_bound (ε := 1 / 2) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (d := 2) (by norm_num)
  · refine ⟨fun P => (exists_geomMedian P).choose, fun P => (exists_geomMedian P).choose_spec, ?_⟩
    exact cor_alg2 witnessPoints (ε := 1 / 2) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (Nat.le_ceil _) (Nat.le_ceil _)
      (fun P => (exists_geomMedian P).choose) (fun P => (exists_geomMedian P).choose_spec)

/-- Non-vacuity witness for `thm_alg1_repaired_accuracy` and `thm_alg1_fixed_depth` on
`witnessPoints` at recursion depth `i = 1`, `ε = 1/2`, `δ = 1/8`. -/
theorem nonvacuity_orderStats :
    0 < optCost witnessPoints ∧
    (let s := ⌈2 * (25 : ℝ) ^ (1 + 1) * (10 / 3 : ℝ) ^ (1 + 1) / (1 / 2)⌉₊
     let M := ⌈6 * (10 / 3 : ℝ) ^ (1 + 1) * Real.log (1 / 8 : ℝ)⁻¹⌉₊
     let dims := balancedDims 1 M
     let hM : 1 ≤ M := Nat.ceil_pos.mpr (by
       have : 0 < Real.log (1 / 8 : ℝ)⁻¹ := Real.log_pos (by norm_num)
       positivity)
     1 - (1 / 8 : ℝ) ≤ ((meanEstimatePMF witnessPoints (∏ k, dims k) s
       (minSumSelectAgg 1 dims (balancedDims_pos 1 hM))).toOuterMeasure
         {c | IsApproxMean witnessPoints (1 / 2) c}).toReal) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ Real.exp (-1) →
        ∀ {d : ℕ}, 1 ≤ d →
          let s := ⌈2 * (25 : ℝ) ^ (1 + 1) * (10 / 3 : ℝ) ^ (1 + 1) / ε⌉₊
          let M := ⌈6 * (10 / 3 : ℝ) ^ (1 + 1) * Real.log δ⁻¹⌉₊
          let dims := balancedDims 1 M
          ((∏ k, dims k) * s : ℝ) ≤ C * ε⁻¹ * Real.log δ⁻¹ ∧
          (alg1TotalTime 1 dims s d : ℝ) ≤
            C * (ε⁻¹ + (Real.log δ⁻¹) ^ ((2 : ℝ)⁻¹ ^ 1)) * Real.log δ⁻¹ * d) := by
  refine ⟨by rw [witnessPoints_optCost]; norm_num, ?_, thm_alg1_fixed_depth 1⟩
  exact thm_alg1_repaired_accuracy witnessPoints 1 (ε := 1 / 2) (δ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for `cor_generalization` on the non-degenerate 2D unit-ball probability
measure `witnessMeasure` (`distRisk = 1 > 0`, `N = 200`, `δ = 1/4`). -/
theorem nonvacuity_generalization :
    0 < distRisk witnessMeasure ∧
    ∃ gmed : ∀ k, (Fin k → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
      (∀ k P, IsGeomMedian P (gmed k P)) ∧
      1 - (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin 200 => witnessMeasure).real
        {ω | distCost witnessMeasure (geomMedianOfMeansEstimator 2 200 (1 / 4) gmed ω) -
          distRisk witnessMeasure ≤ 104000 * (Real.log (1 / 4 : ℝ)⁻¹ / (200 : ℕ))} := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  refine ⟨by rw [witnessMeasure_risk]; norm_num,
    fun _ P => (exists_geomMedian P).choose, fun _ P => (exists_geomMedian P).choose_spec, ?_⟩
  exact cor_generalization witnessMeasure witnessMeasure_unitBall (N := 200) (by norm_num)
    (δ := 1 / 4) (by norm_num) (by norm_num)
    (fun _ P => (exists_geomMedian P).choose) (fun _ P => (exists_geomMedian P).choose_spec)

/-- Reshaping `m * s` flat i.i.d. uniform samples into `m` blocks of `s` samples preserves the
uniform distribution, allowing `meanEstimatePMF` to be viewed directly as a
`SublinearEstimator d (m * s)`. -/
private theorem runSublinearEstimator_of_meanEstimatePMF {d m s : ℕ}
    {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → EuclideanSpace ℝ (Fin d))
    (agg : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    let e : (Fin m × Fin s) ≃ Fin (m * s) := finProdFinEquiv
    let alg : SublinearEstimator d (m * s) := fun X =>
      PMF.pure (agg fun i => (s : ℝ)⁻¹ • ∑ j : Fin s, X (e (i, j)))
    runSublinearEstimator A alg = meanEstimatePMF A m s agg := by
  classical
  dsimp only
  rw [runSublinearEstimator_eq_bind_iid, meanEstimatePMF_eq_map_iid]
  rw [Cslib.Probability.PMF.iid_uniformOfFintype, Cslib.Probability.PMF.iid_uniformOfFintype]
  change ((Cslib.Probability.PMF.uniformOfFintype (Fin (m * s) → ι)).map (fun S j => A (S j))).bind
      (PMF.pure ∘ fun X => agg fun i => (s : ℝ)⁻¹ • ∑ j : Fin s, X (finProdFinEquiv (i, j))) = _
  rw [PMF.bind_pure_comp, PMF.map_comp]
  let φ : (Fin (m * s) → ι) ≃ (Fin m → Fin s → ι) :=
    { toFun := fun S i j => S (finProdFinEquiv (i, j))
      invFun := fun T k => T (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun S => funext fun k =>
        congrArg S (by simpa using finProdFinEquiv.apply_symm_apply k)
      right_inv := fun T => funext fun i => funext fun j => by simp }
  have hmap_unif : (Cslib.Probability.PMF.uniformOfFintype (Fin (m * s) → ι)).map φ =
      Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin s → ι) := by
    ext T
    rw [PMF.map_apply, tsum_eq_single (φ.symm T)]
    · simp only [φ.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_congr φ]
    · intro S hS
      have hne : T ≠ φ S := fun h => hS (by rw [h, φ.symm_apply_apply])
      simp [hne]
  rw [← hmap_unif, PMF.map_comp]
  rfl

/-- Non-vacuity witness for both Section 5 lower bounds (`thm_lower_bound_high_prob` and
`thm_lower_bound_empirical_mean`) on `ℝ²` (`d = 2`, `ε = 1/2`, `δ = 1/8`): the `FastGD` estimator
directly inhabits the hypotheses of `thm_lower_bound_high_prob`, proving the lower bound is
non-vacuous and matched up to constants by Algorithm 1 + Algorithm 2. -/
theorem nonvacuity_lowerBounds :
    (∃ (m : ℕ) (alg : SublinearEstimator 2 m),
      (∀ (N : ℕ) [NeZero N] (A : Fin N → EuclideanSpace ℝ (Fin 2)),
        (∀ i, ‖A i‖ ≤ 1) →
        1 - (1 / 8 : ℝ) ≤ ((runSublinearEstimator A alg).toOuterMeasure
          {c | IsApproxMean A (1 / 2) c}).toReal) ∧
      (1 / 4 : ℝ) * (1 / 2 : ℝ)⁻¹ * Real.log (1 / 8 : ℝ)⁻¹ ≤ m) ∧
    (∃ (N : ℕ) (_ : NeZero N) (A : Fin N → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖A i‖ ≤ 1) ∧
      ((Cslib.Probability.PMF.uniformOfFintype (Fin 1 → Fin N)).toOuterMeasure
        {S | IsApproxMean A (1 / 4) (empiricalMean A S)}).toReal < 1 - (1 / 8 : ℝ)) := by
  constructor
  · set m₀ := ⌈50 * Real.log (1 / 8 : ℝ)⁻¹⌉₊
    set s₀ := ⌈(1440 : ℝ) / (1 / 2)⌉₊
    set T₀ := ⌈45 * Real.log (Real.log (1 / 8 : ℝ)⁻¹)⌉₊
    let alg : SublinearEstimator 2 (m₀ * s₀) := fun X =>
      PMF.pure (fastGD T₀ fun i => (s₀ : ℝ)⁻¹ • ∑ j : Fin s₀, X (finProdFinEquiv (i, j)))
    have hsucc : ∀ (N : ℕ) [NeZero N] (A : Fin N → EuclideanSpace ℝ (Fin 2)),
        (∀ i, ‖A i‖ ≤ 1) →
        1 - (1 / 8 : ℝ) ≤ ((runSublinearEstimator A alg).toOuterMeasure
          {c | IsApproxMean A (1 / 2) c}).toReal := by
      intro N _ A _
      rw [runSublinearEstimator_of_meanEstimatePMF A (fastGD T₀)]
      exact thm_grad_descent A (ε := 1 / 2) (δ := 1 / 8)
        (by norm_num) (by norm_num) (by norm_num) (Nat.le_ceil _)
    refine ⟨m₀ * s₀, alg, hsucc, ?_⟩
    exact thm_lower_bound_high_prob (d := 2) (by norm_num) (ε := 1 / 2) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) alg hsucc
  · exact exists_hard_instance_empirical_mean (d := 2) (by norm_num) (ε := 1 / 4) (δ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (s := 1) (by norm_num) (by norm_num)

end NonVacuityTheorems

end Papers.arxiv_2406_05254
