module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.EllipticalQuadForm

import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Population Moment Ratios, Coordinate Moments, and Covariance Identities

Formalizes population moment-ratio identities, coordinate even moments and uniform bounds,
asymptotic expansions and alternating binomial combinations of the elliptical moment ratios `r_m`,
fourth- and second-power coordinate covariance formulas, and the variance of squared inner
products between independent elliptical observations.

## Main declarations

* `integral_norm_pow_two_mul_obsVec`, `gaussianQuadMoment_pos_of_diag_pos`,
  `ellipticalRatio_eq_integral_norm_pow_div_gaussianQuadMoment`: quadratic-form representation of
  the moment ratios `r_m`.
* `integral_obsVec_coord_pow_two_mul`, `integral_obsVec_coord_sq`,
  `integral_obsVec_coord_pow_four`, `integral_obsVec_coord_pow_six`,
  `integral_obsVec_coord_pow_eight`, `exists_obsVec_coord_even_moment_bound`: exact coordinate
  even moments and uniform boundedness under unit diagonal scatter.
* `tendsto_ellipticalRatio_two_expansion`, `tendsto_mul_ellipticalRatio_two_sub_one`: second-order
  asymptotic expansion `r_2 = 1 + (τ - 2) / p + o(1 / p)`.
* `tendsto_ellipticalRatio_decompose`, `tendsto_ellipticalRatio_sub_one`,
  `tendsto_ellipticalRatio_one`, `tendsto_ellipticalRatio_four_comb_altSum`,
  `tendsto_ellipticalRatio_altSum_four`, `tendsto_ellipticalRatio_four_comb_zero`,
  `tendsto_ellipticalRatio_altSum_eight`: asymptotic expansions and binomial cancellations for
  `r_m` (`m ≤ 8`).
* `cov_obsVec_pow_four_pow_four`, `cov_obsVec_sq_sq`, `cov_obsVec_sq_pow_four`: exact coordinate
  power covariances via bivariate Gaussian orthogonal regression.
* `var_inner_sq_obsVec`: exact variance of `⟪x_i, x_{i'}⟫²` for distinct observations `i ≠ i'`.

## Source correspondence

Formalizes `eq:defofrk`, `eq:relationofr2`, `eq:momentboundofxij`, `lem:moment` (`eq:decomposerk`,
`eqn:firstrk`, `eqn:secondrk`, `eqn:thirdrk`), `lem:covariances`, and the independent
inner-product variance identity citing Wang and Lopes (2022) in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

In `eqn:firstrk` (`JASA_resubmit.tex`, line 1962), the printed right-hand summand writes `r_{l-1}`
in place of `r_l`; the proof on lines 1991–1992 and `eqn:secondrk` use `r_l`.
`tendsto_ellipticalRatio_four_comb_altSum` formalizes the repaired identity with `r_l`.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. General Helpers and Gaussian Quadratic Moment Positivity -/

section GeneralHelpers

private lemma memLp_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop hf_meas, ENNReal.toReal_natCast]
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (k : ℝ) ∂μ < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) := funext fun ω ↦ by
      rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
      pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr hlt

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s')).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_eucl_coord_pow {p : ℕ} (j : Fin p) (r : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ x j ^ r) :=
  ((EuclideanSpace.proj j).continuous.pow r).measurable

private lemma measurable_eucl_coord_prod {p : ℕ} (j l : Fin p) (a b : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ x j ^ a * x l ^ b) :=
  (measurable_eucl_coord_pow j a).mul (measurable_eucl_coord_pow l b)

private lemma integrable_pow_gaussianReal_zero (v : ℝ≥0) (r : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ r) (gaussianReal 0 v) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hmem := IsGaussian.memLp_id (gaussianReal (0 : ℝ) v) r (ENNReal.natCast_ne_top r)
    exact (hmem.integrable_norm_pow hr).mono' ((continuous_pow r).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_pow, id_eq, Real.norm_eq_abs])

private lemma integral_odd_pow_gaussianReal_zero (v : ℝ≥0) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n + 1) ∂gaussianReal 0 v = 0 := by
  have hsym : (gaussianReal (0 : ℝ) v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  have hneg : ∫ x : ℝ, x ^ (2 * n + 1) ∂gaussianReal 0 v =
      -(∫ x : ℝ, x ^ (2 * n + 1) ∂gaussianReal 0 v) := by
    calc ∫ x : ℝ, x ^ (2 * n + 1) ∂gaussianReal 0 v
        = ∫ x : ℝ, x ^ (2 * n + 1) ∂(gaussianReal 0 v).map (fun x : ℝ ↦ -x) := by rw [hsym]
      _ = ∫ x : ℝ, (-x) ^ (2 * n + 1) ∂gaussianReal 0 v :=
          integral_map continuous_neg.measurable.aemeasurable
            ((continuous_pow _).aestronglyMeasurable)
      _ = ∫ x : ℝ, -(x ^ (2 * n + 1)) ∂gaussianReal 0 v :=
          integral_congr_ae (Eventually.of_forall fun x ↦ (odd_two_mul_add_one n).neg_pow x)
      _ = -(∫ x : ℝ, x ^ (2 * n + 1) ∂gaussianReal 0 v) := integral_neg _
  linarith

private lemma gaussianLaw_zero_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z μ) (hmean : ∫ ω, Z ω ∂μ = 0) :
    (∀ r : ℕ, Integrable (fun ω ↦ Z ω ^ r) μ) ∧
      (∀ n : ℕ, ∫ ω, Z ω ^ (2 * n) ∂μ =
        Var[Z; μ] ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ)) ∧
      (∀ n : ℕ, ∫ ω, Z ω ^ (2 * n + 1) ∂μ = 0) := by
  have hmap : μ.map Z = gaussianReal 0 Var[Z; μ].toNNReal := by
    simpa [hmean] using hZ.map_eq_gaussianReal
  have hZ_meas : AEMeasurable Z μ := hZ.integrable.aemeasurable
  refine ⟨fun r ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hg : Integrable (fun x : ℝ ↦ x ^ r) (μ.map Z) :=
      hmap ▸ integrable_pow_gaussianReal_zero _ r
    exact (integrable_map_measure ((continuous_pow r).aestronglyMeasurable) hZ_meas).mp hg
  · rw [← integral_map hZ_meas ((continuous_pow (2 * n)).aestronglyMeasurable), hmap]
    simpa only [sub_zero, Real.coe_toNNReal _ (variance_nonneg Z μ)] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 Var[Z; μ].toNNReal n
  · rw [← integral_map hZ_meas ((continuous_pow (2 * n + 1)).aestronglyMeasurable), hmap]
    exact integral_odd_pow_gaussianReal_zero _ n

private lemma bivariate_multivariateGaussian_even_moments {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {j l : Fin p} (hSj : 0 < S j j) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
    (∫ ζ, ζ j ^ 2 * ζ l ^ 2 ∂μ = S j j * S l l + 2 * S j l ^ 2) ∧
    (∫ ζ, ζ j ^ 4 * ζ l ^ 2 ∂μ = 3 * S j j ^ 2 * S l l + 12 * S j j * S j l ^ 2) ∧
    (∫ ζ, ζ j ^ 4 * ζ l ^ 4 ∂μ =
      9 * S j j ^ 2 * S l l ^ 2 + 72 * S j j * S l l * S j l ^ 2 + 24 * S j l ^ 4) := by
  intro μ
  let β : ℝ := S j l / S j j
  let pj : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj j
  let pl : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := EuclideanSpace.proj l
  let X : EuclideanSpace ℝ (Fin p) → ℝ := fun ζ ↦ ζ j
  let Zl : EuclideanSpace ℝ (Fin p) → ℝ := fun ζ ↦ ζ l
  let W : EuclideanSpace ℝ (Fin p) → ℝ := fun ζ ↦ ζ l - β * ζ j
  have hXW : HasGaussianLaw (fun ζ ↦ (X ζ, W ζ)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (pj.prod (pl - β • pj))
  have hX : HasGaussianLaw X μ := hXW.fst
  have hW : HasGaussianLaw W μ := hXW.snd
  have hZl : HasGaussianLaw Zl μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun pl
  have hind : IndepFun X W μ := hXW.indepFun_of_covariance_eq_zero <| by
    rw [covariance_fun_sub_right hX.memLp_two hZl.memLp_two (hX.memLp_two.const_mul β),
      covariance_const_mul_right, covariance_eval_multivariateGaussian hS j l,
      covariance_eval_multivariateGaussian hS j j]
    dsimp only [β]; field_simp [hSj.ne']; ring
  have hEX : ∫ ζ, X ζ ∂μ = 0 :=
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 S j).trans rfl
  have hEZl : ∫ ζ, Zl ζ ∂μ = 0 :=
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 S l).trans rfl
  have hEW : ∫ ζ, W ζ ∂μ = 0 := by
    change ∫ ζ, (Zl ζ - β * X ζ) ∂μ = 0
    rw [integral_sub hZl.integrable (hX.integrable.const_mul β), integral_const_mul, hEZl, hEX]
    ring
  have hVarX : Var[X; μ] = S j j := variance_eval_multivariateGaussian hS j
  have hVarW : Var[W; μ] = S l l - S j l ^ 2 / S j j := by
    change Var[fun ζ ↦ Zl ζ - β * X ζ; μ] = _
    rw [variance_fun_sub hZl.memLp_two (hX.memLp_two.const_mul β),
      variance_eval_multivariateGaussian hS l, covariance_const_mul_right,
      covariance_eval_multivariateGaussian hS l j, variance_const_mul,
      variance_eval_multivariateGaussian hS j]
    dsimp only [β]
    rw [hS.isHermitian.isSymm.apply l j]
    field_simp [hSj.ne']; ring
  obtain ⟨hXi, hXeven, _⟩ := gaussianLaw_zero_moments hX hEX
  obtain ⟨hWi, hWeven, hWodd⟩ := gaussianLaw_zero_moments hW hEW
  have hprod (a b : ℕ) :
      Integrable (fun ζ ↦ X ζ ^ a * W ζ ^ b) μ ∧
        ∫ ζ, X ζ ^ a * W ζ ^ b ∂μ = (∫ ζ, X ζ ^ a ∂μ) * ∫ ζ, W ζ ^ b ∂μ := by
    have hi := hind.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
    exact ⟨hi.integrable_mul (hXi a) (hWi b),
      hi.integral_fun_mul_eq_mul_integral (hXi a).aestronglyMeasurable
        (hWi b).aestronglyMeasurable⟩
  have hbin (a b : ℕ) : ∫ ζ, ζ j ^ a * ζ l ^ b ∂μ =
      ∑ r ∈ Finset.range (b + 1),
        (Nat.choose b r : ℝ) * β ^ r * ((∫ ζ, X ζ ^ (a + r) ∂μ) * ∫ ζ, W ζ ^ (b - r) ∂μ) := by
    have hpt (ζ : EuclideanSpace ℝ (Fin p)) : ζ j ^ a * ζ l ^ b =
        ∑ r ∈ Finset.range (b + 1),
          ((Nat.choose b r : ℝ) * β ^ r) * (X ζ ^ (a + r) * W ζ ^ (b - r)) := by
      rw [show ζ l = β * X ζ + W ζ by dsimp [X, W]; ring, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [X]; rw [mul_pow, pow_add]; ring
    rw [integral_congr_ae (Eventually.of_forall hpt),
      MeasureTheory.integral_finsetSum (Finset.range (b + 1)) fun r _ ↦
        (hprod (a + r) (b - r)).1.const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, (hprod (a + r) (b - r)).2]
  have hX2 : ∫ ζ, X ζ ^ 2 ∂μ = S j j := by simpa [hVarX] using hXeven 1
  have hX4 : ∫ ζ, X ζ ^ 4 ∂μ = 3 * S j j ^ 2 := by
    simpa [hVarX, show Nat.doubleFactorial 3 = 3 by decide, mul_comm] using hXeven 2
  have hX6 : ∫ ζ, X ζ ^ 6 ∂μ = 15 * S j j ^ 3 := by
    simpa [hVarX, show Nat.doubleFactorial 5 = 15 by decide, mul_comm] using hXeven 3
  have hX8 : ∫ ζ, X ζ ^ 8 ∂μ = 105 * S j j ^ 4 := by
    simpa [hVarX, show Nat.doubleFactorial 7 = 105 by decide, mul_comm] using hXeven 4
  have hW0 : ∫ ζ, W ζ ^ 0 ∂μ = 1 := by simp
  have hW1 : ∫ ζ, W ζ ^ 1 ∂μ = 0 := by simpa using hEW
  have hW2 : ∫ ζ, W ζ ^ 2 ∂μ = S l l - S j l ^ 2 / S j j := by simpa [hVarW] using hWeven 1
  have hW3 : ∫ ζ, W ζ ^ 3 ∂μ = 0 := by simpa using hWodd 1
  have hW4 : ∫ ζ, W ζ ^ 4 ∂μ = 3 * (S l l - S j l ^ 2 / S j j) ^ 2 := by
    simpa [hVarW, show Nat.doubleFactorial 3 = 3 by decide, mul_comm] using hWeven 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hbin 2 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    rw [hW2, hW1, hW0, hX2, hX4]; dsimp only [β]; field_simp [hSj.ne']; ring
  · rw [hbin 4 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    rw [hW2, hW1, hW0, hX4, hX6]; dsimp only [β]; field_simp [hSj.ne']; ring
  · rw [hbin 4 4]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
    rw [hW4, hW3, hW2, hW1, hW0, hX4, hX6, hX8]; dsimp only [β]; field_simp [hSj.ne']; ring

private lemma rankOne_quadForm_traces {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (x : EuclideanSpace ℝ (Fin p)) :
    let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun a b ↦ x a * x b
    Mᵀ = M ∧
    (∀ y : EuclideanSpace ℝ (Fin p), ⟪y, M.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ ^ 2) ∧
    (M * S).trace = ⟪x, S.toEuclideanLin x⟫_ℝ ∧
    (M * S * M * S).trace = ⟪x, S.toEuclideanLin x⟫_ℝ ^ 2 := by
  intro M
  have hMT : Mᵀ = M := by ext a b; simp [M, mul_comm]
  have hquad (y : EuclideanSpace ℝ (Fin p)) : ⟪y, M.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htr1 : (M * S).trace = ⟪x, S.toEuclideanLin x⟫_ℝ := by
    rw [Matrix.trace, PiLp.inner_apply]
    simp only [Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hS.apply b a]; ring
  have htr2 : (M * S * M * S).trace = ⟪x, S.toEuclideanLin x⟫_ℝ ^ 2 := by
    rw [← htr1, sq, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [hS.apply b c]; ring
  exact ⟨hMT, hquad, htr1, htr2⟩

private lemma tendsto_p_div_add_const {p : ℕ → ℕ} (hp_pos : ∀ k, 0 < p k)
    (hp : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun k ↦ (p k : ℝ) / ((p k : ℝ) + c)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k ↦ ((1 : ℝ) + c * ((p k : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hp).const_mul c)).inv₀ (by norm_num)
  refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
  have hp0 : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp_pos k)
  have hden : (p k : ℝ) + c ≠ 0 := by linarith
  dsimp only; field_simp [hp0.ne', hden]

private lemma tendsto_p_pow_div_prod_stdGaussian {p : ℕ → ℕ} (hp_pos : ∀ k, 0 < p k)
    (hp : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (fun k ↦ (p k : ℝ) ^ m / ∏ l ∈ Finset.range m, ((p k : ℝ) + 2 * (l : ℝ)))
      atTop (𝓝 1) ∧
    Tendsto (fun k ↦ (p k : ℝ) *
      ((p k : ℝ) ^ m / (∏ l ∈ Finset.range m, ((p k : ℝ) + 2 * (l : ℝ))) - 1))
      atTop (𝓝 (-((m * (m - 1) : ℕ) : ℝ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := tendsto_p_div_add_const hp_pos hp (2 * (m : ℝ)) (by positivity)
    have h1 : Tendsto (fun k ↦ (p k : ℝ) ^ (m + 1) /
        ∏ l ∈ Finset.range (m + 1), ((p k : ℝ) + 2 * (l : ℝ))) atTop (𝓝 1) := by
      have hm1 := ih.1.mul hstep; rw [mul_one] at hm1
      refine hm1.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [pow_succ, Finset.prod_range_succ, mul_div_mul_comm]
    refine ⟨h1, ?_⟩
    have hcomb := (ih.2.mul hstep).sub (hstep.const_mul (2 * (m : ℝ)))
    have hlim_eq : (-((m * (m - 1) : ℕ) : ℝ)) * 1 - 2 * (m : ℝ) * 1 =
        -(((m + 1) * m : ℕ) : ℝ) := by
      cases m with
      | zero => simp
      | succ _ => push_cast; ring
    rw [hlim_eq] at hcomb
    simpa only [Nat.add_sub_cancel] using hcomb.congr' (Eventually.of_forall fun k ↦ by
      have hden1 : (∏ l ∈ Finset.range m, ((p k : ℝ) + 2 * (l : ℝ))) ≠ 0 := by
        have hp0 : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp_pos k)
        exact (Finset.prod_pos fun l _ ↦ by positivity).ne'
      have hden2 : (p k : ℝ) + 2 * (m : ℝ) ≠ 0 := by
        have hp0 : (0 : ℝ) < p k := Nat.cast_pos.mpr (hp_pos k)
        positivity
      rw [pow_succ, Finset.prod_range_succ]
      field_simp [hden1, hden2]; ring)

/-- For positive semidefinite `S` in positive dimension with strictly positive diagonal entries,
every Gaussian quadratic moment `gaussianQuadMoment S m` is strictly positive. -/
theorem gaussianQuadMoment_pos_of_diag_pos {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, 0 < S j j) (m : ℕ) :
    0 < gaussianQuadMoment S m := by
  have htr : 0 < S.trace := by simpa only [nu_one] using (nu_pos_of_diag_pos hp hS hdiag).1
  exact lt_of_lt_of_le (pow_pos htr m) (trace_pow_le_gaussianQuadMoment hS m)

end GeneralHelpers

/-! ### 2. Null-Array Moment Identities, Ratio Asymptotics, and Covariances -/

section NullArrayMoments

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma aemeasurable_xi_zero (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    AEMeasurable (ξ k ⟨0, h.n_pos k⟩) (P k) :=
  (h.xi_memLp k).aestronglyMeasurable.aemeasurable

private lemma integrable_xi_zero_pow_two_mul (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {m : ℕ} (hm : m ≤ 8) :
    Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m)) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have h2m : ((2 * m : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (by omega : 2 * m ≤ 16)
    refine ((h.xi_memLp k).mono_exponent h2m |>.integrable_norm_pow (by omega)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (h.xi_nonneg k _ ω)]

private lemma ellipticalRatio_one_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 1 = 1 := by
  rw [ellipticalRatio_def, mul_one, h.xi_sq_integral k,
    integral_norm_pow_two_mul_stdGaussian (h.p_pos k) 1]
  simp [(Nat.cast_pos.mpr (h.p_pos k)).ne']

/-- Even Euclidean-norm moment identity `E[‖x_{k,i}‖^(2m)] = r_m * g_m(S_k)` for `m ≤ 8`
(`eq:defofrk`). -/
theorem integral_norm_pow_two_mul_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (m : ℕ) (hm : m ≤ 8) :
    ∫ ω, ‖obsVec S u ξ k i ω‖ ^ (2 * m) ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m * gaussianQuadMoment (S k) m := by
  have hid := ((h.identDistrib_obsVec k i).comp
    (u := fun x : EuclideanSpace ℝ (Fin (p k)) ↦ ‖x‖ ^ (2 * m)) (by fun_prop)).integral_eq
  dsimp only [Function.comp_def] at hid
  rw [hid]; simp_rw [obsVec_apply]
  have hnorm_sqrt (z : EuclideanSpace ℝ (Fin (p k))) :
      ‖(CFC.sqrt (S k)).toEuclideanLin z‖ ^ (2 * m) = ⟪z, (S k).toEuclideanLin z⟫_ℝ ^ m := by
    have hsq : ‖(CFC.sqrt (S k)).toEuclideanLin z‖ ^ 2 = ⟪z, (S k).toEuclideanLin z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪(CFC.sqrt (S k)).toEuclideanLin z, (CFC.sqrt (S k)).toEuclideanLin z⟫_ℝ =
          ⟪(CFC.sqrt (S k)).toEuclideanLin z,
            (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).toEuclideanLin
              ((CFC.sqrt (S k)).toEuclideanLin z)⟫_ℝ := by simp
      rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (S k))).isHermitian.isSymm.eq,
        Matrix.mul_one, CFC.sqrt_mul_sqrt_self (S k) (h.sigma_posSemidef k).nonneg]
    rw [pow_mul, hsq]
  obtain ⟨_, heq⟩ := integral_ellipticalObs_homogeneous (h.p_pos k) (S k) (h.u_hasLaw k)
    (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) m
    (integrable_xi_zero_pow_two_mul h k hm)
    (f := fun x : EuclideanSpace ℝ (Fin (p k)) ↦ ‖x‖ ^ (2 * m)) (by fun_prop)
    (fun c v hc ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow])
    (by simpa only [hnorm_sqrt] using integrable_inner_toEuclideanLin_pow_stdGaussian (S k) m)
  rw [heq, gaussianQuadMoment_def]; simp_rw [hnorm_sqrt]

/-- Ratio representation `r_m = E[‖x_{k,i}‖^(2m)] / g_m(S_k)` for `m ≤ 8` (`eq:defofrk`). -/
theorem ellipticalRatio_eq_integral_norm_pow_div_gaussianQuadMoment
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) (i : Fin (n k)) (m : ℕ) (hm : m ≤ 8) :
    ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m =
      (∫ ω, ‖obsVec S u ξ k i ω‖ ^ (2 * m) ∂P k) / gaussianQuadMoment (S k) m := by
  have hg := gaussianQuadMoment_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k)
    (h.sigma_diag_pos k) m
  rw [integral_norm_pow_two_mul_obsVec h k i m hm, mul_div_cancel_right₀ _ hg.ne']

/-- Exact marginal `2m`-th coordinate moment `E[x_{k,i,j}^(2m)] = (2m - 1)!! * r_m * S_{k,jj}^m`
for `m ≤ 8`. -/
theorem integral_obsVec_coord_pow_two_mul (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) (m : ℕ) (hm : m ≤ 8) :
    ∫ ω, obsVec S u ξ k i ω j ^ (2 * m) ∂P k =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) *
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m * S k j j ^ m := by
  have hid := ((h.identDistrib_obsVec k i).comp
    (measurable_eucl_coord_pow j (2 * m))).integral_eq
  dsimp only [Function.comp_def] at hid
  rw [hid]; simp_rw [obsVec_apply]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin (p k)))) (h.sigma_posSemidef k) (i := j)
  have hzero : (0 : EuclideanSpace ℝ (Fin (p k))) j = 0 := rfl
  rw [hzero] at hmp
  have hf_int : Integrable (fun ζ : EuclideanSpace ℝ (Fin (p k)) ↦ ζ j ^ (2 * m))
      (multivariateGaussian 0 (S k)) :=
    (hmp.integrable_comp ((continuous_pow (2 * m)).aestronglyMeasurable)).mpr
      (integrable_pow_gaussianReal_zero (S k j j).toNNReal (2 * m))
  obtain ⟨_, heq⟩ := integral_ellipticalObs_homogeneous_multivariateGaussian (h.p_pos k) (S k)
    (h.u_hasLaw k) (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) m
    (integrable_xi_zero_pow_two_mul h k hm) (measurable_eucl_coord_pow j (2 * m))
    (fun c v _ ↦ by simp [mul_pow]) hf_int
  rw [heq, ← integral_map hmp.measurable.aemeasurable
    ((continuous_pow (2 * m)).aestronglyMeasurable), hmp.map_eq]
  have hg := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (S k j j).toNNReal m
  simp only [sub_zero, Real.coe_toNNReal _ (h.sigma_diag_pos k j).le] at hg
  rw [hg]; ring

/-- Second coordinate moment `E[x_{k,i,j}^2] = S_{k,jj}`. -/
theorem integral_obsVec_coord_sq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    ∫ ω, obsVec S u ξ k i ω j ^ 2 ∂P k = S k j j := by
  simpa [ellipticalRatio_one_eq h k] using integral_obsVec_coord_pow_two_mul h k i j 1 (by decide)

/-- Fourth coordinate moment `E[x_{k,i,j}^4] = 3 * r_2 * S_{k,jj}^2`. -/
theorem integral_obsVec_coord_pow_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    ∫ ω, obsVec S u ξ k i ω j ^ 4 ∂P k =
      3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * S k j j ^ 2 := by
  simpa [show Nat.doubleFactorial 3 = 3 by decide] using
    integral_obsVec_coord_pow_two_mul h k i j 2 (by decide)

/-- Sixth coordinate moment `E[x_{k,i,j}^6] = 15 * r_3 * S_{k,jj}^3`. -/
theorem integral_obsVec_coord_pow_six (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    ∫ ω, obsVec S u ξ k i ω j ^ 6 ∂P k =
      15 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 * S k j j ^ 3 := by
  simpa [show Nat.doubleFactorial 5 = 15 by decide] using
    integral_obsVec_coord_pow_two_mul h k i j 3 (by decide)

/-- Eighth coordinate moment `E[x_{k,i,j}^8] = 105 * r_4 * S_{k,jj}^4`. -/
theorem integral_obsVec_coord_pow_eight (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    ∫ ω, obsVec S u ξ k i ω j ^ 8 ∂P k =
      105 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * S k j j ^ 4 := by
  simpa [show Nat.doubleFactorial 7 = 105 by decide] using
    integral_obsVec_coord_pow_two_mul h k i j 4 (by decide)

private lemma tendsto_p_atTop (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  exact tendsto_atTop_mono' atTop (hp_ev.mono fun _ hk ↦ hk.1)
    ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc₁)

private lemma xi_std_var_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    Var[fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ); P k] =
      ((∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) - (p k : ℝ) ^ 2) / (p k : ℝ) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  let Z : Ω k → ℝ := fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)
  have hξ2 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) := by
    simpa using integrable_xi_zero_pow_two_mul h k (m := 1) (by decide)
  have hξ4 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 4) (P k) := by
    simpa using integrable_xi_zero_pow_two_mul h k (m := 2) (by decide)
  have hZ_meas : AEMeasurable Z (P k) :=
    (((aemeasurable_xi_zero h k).pow_const 2).sub_const _).div_const _
  have hZ_mean : ∫ ω, Z ω ∂P k = 0 := by
    dsimp only [Z]
    rw [integral_div, integral_sub hξ2 (integrable_const _), h.xi_sq_integral k,
      integral_const, probReal_univ, one_smul, sub_self, zero_div]
  rw [variance_of_integral_eq_zero hZ_meas hZ_mean]
  have hsub_int : Integrable
      (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 4 - 2 * (p k : ℝ) * ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) :=
    hξ4.sub (hξ2.const_mul _)
  have hZ_sq : (fun ω ↦ Z ω ^ 2) = fun ω ↦
      ((ξ k ⟨0, h.n_pos k⟩ ω ^ 4 - 2 * (p k : ℝ) * ξ k ⟨0, h.n_pos k⟩ ω ^ 2) +
        (p k : ℝ) ^ 2) / (p k : ℝ) := funext fun ω ↦ by
    dsimp only [Z]; rw [div_pow, Real.sq_sqrt hp_pos.le]; ring
  rw [hZ_sq, integral_div, integral_add hsub_int (integrable_const _),
    integral_sub hξ4 (hξ2.const_mul _), integral_const_mul, h.xi_sq_integral k,
    integral_const, probReal_univ, one_smul]
  ring

/-- Scaled second-order moment-ratio limit `p_k * (r_2 - 1) → τ - 2` (`eq:relationofr2`). -/
theorem tendsto_mul_ellipticalRatio_two_sub_one (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1))
      atTop (𝓝 (τ - 2)) := by
  have hp_lim := tendsto_p_div_add_const h.p_pos (tendsto_p_atTop h) 2 zero_le_two
  have hprod := hp_lim.mul (h.xi_std_var_tendsto.sub (tendsto_const_nhds (x := (2 : ℝ))))
  rw [one_mul] at hprod
  refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hp2_pos : (0 : ℝ) < (p k : ℝ) + 2 := by positivity
  rw [xi_std_var_eq h k, ellipticalRatio_def, show 2 * 2 = 4 by rfl,
    integral_norm_pow_two_mul_stdGaussian (h.p_pos k) 2, Finset.prod_range_succ,
    Finset.prod_range_one]
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
  field_simp [hp_pos.ne', hp2_pos.ne']; ring

/-- Second-order ratio expansion `p_k * (r_2 - 1 - (τ - 2) / p_k) → 0` (`eq:relationofr2`). -/
theorem tendsto_ellipticalRatio_two_expansion (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1 - (τ - 2) / (p k : ℝ)))
      atTop (𝓝 0) := by
  have hsub := (tendsto_mul_ellipticalRatio_two_sub_one h).sub (tendsto_const_nhds (x := τ - 2))
  rw [sub_self] at hsub
  refine hsub.congr' (Eventually.of_forall fun k ↦ ?_)
  have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
  dsimp only; field_simp [hp_ne]

private lemma tendsto_rpow_quarter_mul_eLpNorm_delta (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) *
      (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal)
      atTop (𝓝 0) := by
  refine h.xi_std_eighth_tendsto.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hfun : (fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)) =
      (√(p k : ℝ)) • (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) := funext fun ω ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hp_pos.ne']
    rw [Real.sq_sqrt hp_pos.le]; ring
  rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    div_eq_iff (Real.rpow_pos_of_pos hp_pos _).ne']
  have hr : (p k : ℝ) ^ (1 / 2 : ℝ) = (p k : ℝ) ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hp_pos]; norm_num
  rw [hr]; ring

private lemma integral_abs_delta_pow_le_eLpNorm_eight (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    Integrable (fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) ^ j) (P k) ∧
      ∫ ω, |ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1| ^ j ∂P k ≤
        (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal ^ j := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let Δ : Ω k → ℝ := fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1
  have hΔ_meas : AEStronglyMeasurable Δ (P k) :=
    (((aemeasurable_xi_zero h k).pow_const 2).div_const _ |>.sub_const 1).aestronglyMeasurable
  have hξ16_int : Integrable (fun ω ↦ |ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)| ^ 8) (P k) := by
    have heq : (fun ω ↦ |ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)| ^ 8) =
        fun ω ↦ ((p k : ℝ) ^ 8)⁻¹ * ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * 8) := funext fun ω ↦ by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)), div_pow, ← pow_mul]; ring
    rw [heq]; exact (integrable_xi_zero_pow_two_mul h k (m := 8) le_rfl).const_mul _
  have hΔ_mem8 : MemLp Δ 8 (P k) :=
    (memLp_of_integrable_abs_pow (by decide : 0 < 8)
      (((aemeasurable_xi_zero h k).pow_const 2).div_const _).aestronglyMeasurable hξ16_int).sub
      (memLp_const 1)
  have hj_le_8 : ((j : ℕ) : ℝ≥0∞) ≤ 8 := by exact_mod_cast hj8
  have hΔ_memj : MemLp Δ (j : ℝ≥0∞) (P k) := hΔ_mem8.mono_exponent hj_le_8
  have hint_abs : Integrable (fun ω ↦ |Δ ω| ^ j) (P k) := by
    simpa only [Real.norm_eq_abs] using hΔ_memj.integrable_norm_pow (by omega)
  have hint_pow : Integrable (fun ω ↦ Δ ω ^ j) (P k) :=
    hint_abs.mono' (hΔ_meas.pow j) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow])
  have heLp_eq : (eLpNorm Δ (j : ℝ≥0∞) (P k)).toReal ^ j = ∫ ω, |Δ ω| ^ j ∂P k := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast (by omega : j ≠ 0))
        (ENNReal.natCast_ne_top j) hΔ_meas,
      ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) j)
        ((continuous_abs.pow j).comp_aestronglyMeasurable hΔ_meas)]
    congr 1; refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  have hlyap : (eLpNorm Δ (j : ℝ≥0∞) (P k)).toReal ≤ (eLpNorm Δ 8 (P k)).toReal :=
    ENNReal.toReal_mono hΔ_mem8.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hj_le_8)
  exact ⟨hint_pow, heLp_eq ▸ pow_le_pow_left₀ ENNReal.toReal_nonneg hlyap j⟩

private lemma tendsto_rpow_three_quarters_mul_integral_delta_pow
    (h : IsEllipticalNullArray n p P S u ξ τ) {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
      ∫ ω, (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) ^ j ∂P k) atTop (𝓝 0) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
    have hξ2 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) := by
      simpa using integrable_xi_zero_pow_two_mul h k (m := 1) (by decide)
    simp only [pow_one]
    rw [integral_sub (hξ2.div_const _) (integrable_const _), integral_div, h.xi_sq_integral k,
      div_self hp_ne, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  · by_cases hj_eq2 : j = 2
    · subst hj_eq2
      have hrpow : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (tendsto_p_atTop h))
      have hinv := hrpow.mul h.xi_std_var_tendsto; rw [zero_mul] at hinv
      refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hsq_eq : (fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) ^ 2) =
          fun ω ↦ ((p k : ℝ))⁻¹ *
            ((ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)) ^ 2 := funext fun ω ↦ by
        rw [div_pow, Real.sq_sqrt hp_pos.le]; field_simp [hp_pos.ne']
      have hZ_meas : AEMeasurable
          (fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ)) (P k) :=
        (((aemeasurable_xi_zero h k).pow_const 2).sub_const _).div_const _
      have hZ_mean : ∫ ω, (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 - (p k : ℝ)) / √(p k : ℝ) ∂P k = 0 := by
        have hξ2 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) := by
          simpa using integrable_xi_zero_pow_two_mul h k (m := 1) (by decide)
        rw [integral_div, integral_sub hξ2 (integrable_const _), h.xi_sq_integral k,
          integral_const, probReal_univ, one_smul, sub_self, zero_div]
      dsimp only
      rw [hsq_eq, integral_const_mul, ← variance_of_integral_eq_zero hZ_meas hZ_mean]
      have hr : ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ = (p k : ℝ) ^ (3 / 4 : ℝ) * ((p k : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, ← Real.rpow_neg hp_pos.le,
          show (p k : ℝ) ^ (3 / 4 : ℝ) / (p k : ℝ) =
            (p k : ℝ) ^ (3 / 4 : ℝ) / (p k : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hp_pos]
        norm_num
      rw [hr, mul_assoc]
    · have hj3 : 3 ≤ j := by omega
      have hlim : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ) *
          (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal) ^ j)
          atTop (𝓝 0) := by
        simpa [zero_pow (by omega : j ≠ 0)] using
          (tendsto_rpow_quarter_mul_eLpNorm_delta h).pow j
      refine squeeze_zero_norm (fun k ↦ ?_) hlim
      have hp1 : (1 : ℝ) ≤ p k := Nat.one_le_cast.mpr (h.p_pos k)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
      have habs_int : |∫ ω, (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) ^ j ∂P k| ≤
          ∫ ω, |ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1| ^ j ∂P k := by
        have hn := norm_integral_le_integral_norm (μ := P k)
          (fun ω ↦ (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) ^ j)
        simp_rw [Real.norm_eq_abs, abs_pow] at hn
        exact hn
      have hlyap := (integral_abs_delta_pow_le_eLpNorm_eight h k hj1 hj8).2
      have hrpow_le : (p k : ℝ) ^ (3 / 4 : ℝ) ≤ ((p k : ℝ) ^ (1 / 4 : ℝ)) ^ j := by
        rw [← Real.rpow_natCast ((p k : ℝ) ^ (1 / 4 : ℝ)) j, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by
          have hj3' : (3 : ℝ) ≤ j := by exact_mod_cast hj3
          linarith)
      exact (mul_le_mul hrpow_le (habs_int.trans hlyap) (abs_nonneg _) (by positivity)).trans_eq
        (mul_pow _ _ _).symm

private lemma tendsto_xi_even_moment_div_pow_sub_one
    (h : IsEllipticalNullArray n p P S u ξ τ) (m : ℕ) (hm : m ≤ 8) :
    Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
      ((∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m) ∂P k) / (p k : ℝ) ^ m - 1)) atTop (𝓝 0) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hsum := tendsto_sum_zero (Finset.Ico 1 (m + 1))
    (f := fun j k ↦ (Nat.choose m j : ℝ) * ((p k : ℝ) ^ (3 / 4 : ℝ) *
      ∫ ω, (ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) ^ j ∂P k)) fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      simpa using (tendsto_rpow_three_quarters_mul_integral_delta_pow h hj.1 (by omega)).const_mul
        (Nat.choose m j : ℝ)
  refine hsum.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  let Δ : Ω k → ℝ := fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1
  have hbinom (ω : Ω k) : ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m) / (p k : ℝ) ^ m =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * Δ ω ^ j := by
    have h1 : ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m) / (p k : ℝ) ^ m = (Δ ω + 1) ^ m := by
      dsimp only [Δ]; rw [sub_add_cancel, div_pow, ← pow_mul]
    rw [h1, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  have hint_j : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ (Nat.choose m j : ℝ) * Δ ω ^ j) (P k) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; simp
    · exact (integral_abs_delta_pow_le_eLpNorm_eight h k (by omega) (by omega)).1.const_mul _
  rw [← integral_div, integral_congr_ae (Eventually.of_forall hbinom),
    MeasureTheory.integral_finsetSum (Finset.range (m + 1)) hint_j]
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, integral_const,
    probReal_univ, one_smul, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; dsimp only [Δ]; ring

/-- First-order ratio decomposition `r_m = E[ξ^(2m)] / p^m - m(m - 1) / p + o(1 / p)` for `m ≤ 8`
(`eq:decomposerk`). -/
theorem tendsto_ellipticalRatio_decompose (h : IsEllipticalNullArray n p P S u ξ τ)
    (m : ℕ) (hm : m ≤ 8) :
    Tendsto (fun k ↦ (p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m -
        (∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m) ∂P k) / (p k : ℝ) ^ m +
        ((m * (m - 1) : ℕ) : ℝ) / (p k : ℝ)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun k ↦ ((p k : ℝ) ^ (3 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp (tendsto_p_atTop h))
  have hE : Tendsto (fun k ↦ (∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m) ∂P k) / (p k : ℝ) ^ m)
      atTop (𝓝 1) := by
    have hs := (hinv.mul (tendsto_xi_even_moment_div_pow_sub_one h m hm)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [mul_zero, zero_add] at hs
    refine hs.congr' (Eventually.of_forall fun k ↦ ?_)
    have hpos : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (h.p_pos k)) _
    dsimp only; field_simp [hpos.ne']; ring
  have hA := (tendsto_p_pow_div_prod_stdGaussian h.p_pos (tendsto_p_atTop h) m).2
  have hcomb := (hE.mul hA).add (tendsto_const_nhds (x := ((m * (m - 1) : ℕ) : ℝ)))
  rw [one_mul, neg_add_cancel] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hpm_ne : (p k : ℝ) ^ m ≠ 0 := (pow_pos hp_pos m).ne'
  have hprod_ne : (∏ l ∈ Finset.range m, ((p k : ℝ) + 2 * (l : ℝ))) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ by positivity).ne'
  rw [ellipticalRatio_def, integral_norm_pow_two_mul_stdGaussian (h.p_pos k) m]
  field_simp [hp_pos.ne', hpm_ne, hprod_ne]

/-- Rate `p_k^(3/4) * (r_m - 1) → 0` for all `m ≤ 8` (`lem:moment`). -/
theorem tendsto_ellipticalRatio_sub_one (h : IsEllipticalNullArray n p P S u ξ τ)
    (m : ℕ) (hm : m ≤ 8) :
    Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m - 1))
      atTop (𝓝 0) := by
  have hinv4 : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (tendsto_p_atTop h))
  have hcomb := ((hinv4.mul (tendsto_ellipticalRatio_decompose h m hm)).add
    (tendsto_xi_even_moment_div_pow_sub_one h m hm)).sub
    (hinv4.const_mul ((m * (m - 1) : ℕ) : ℝ))
  simp only [mul_zero, add_zero, sub_zero] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hr1 : ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (p k : ℝ) = (p k : ℝ) ^ (3 / 4 : ℝ) := by
    rw [inv_mul_eq_div, show (p k : ℝ) / (p k : ℝ) ^ (1 / 4 : ℝ) =
      (p k : ℝ) ^ (1 : ℝ) / (p k : ℝ) ^ (1 / 4 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hp_pos]
    norm_num
  have hr2 : ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ = (p k : ℝ) ^ (3 / 4 : ℝ) / (p k : ℝ) := by
    rw [← Real.rpow_neg hp_pos.le,
      show (p k : ℝ) ^ (3 / 4 : ℝ) / (p k : ℝ) =
        (p k : ℝ) ^ (3 / 4 : ℝ) / (p k : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hp_pos]
    norm_num
  rw [← mul_assoc, hr1, hr2]; ring

/-- Convergence `r_m → 1` for all `m ≤ 8` (`lem:moment`). -/
theorem tendsto_ellipticalRatio_one (h : IsEllipticalNullArray n p P S u ξ τ)
    (m : ℕ) (hm : m ≤ 8) :
    Tendsto (fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun k ↦ ((p k : ℝ) ^ (3 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp (tendsto_p_atTop h))
  have hlim := (hinv.mul (tendsto_ellipticalRatio_sub_one h m hm)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
  have hpos : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (h.p_pos k)) _
  dsimp only; field_simp [hpos.ne']; ring

private lemma tendsto_ellipticalRatio_altSum_even (h : IsEllipticalNullArray n p P S u ξ τ)
    {M : ℕ} (hM4 : 4 ≤ M) (hM8 : M ≤ 8) (hMeven : Even M)
    (hpoly : ∑ l ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ l * (Nat.choose M l : ℝ) * ((l * (l - 1) : ℕ) : ℝ) = 0) :
    Tendsto (fun k ↦ (p k : ℝ) * ∑ l ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l) atTop (𝓝 0) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hd_sum := tendsto_sum_zero (Finset.range (M + 1))
    (f := fun l k ↦ ((-1 : ℝ) ^ l * (Nat.choose M l : ℝ)) *
      ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l -
        (∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * l) ∂P k) / (p k : ℝ) ^ l +
        ((l * (l - 1) : ℕ) : ℝ) / (p k : ℝ)))) fun l hl ↦ by
      rw [Finset.mem_range] at hl
      simpa using (tendsto_ellipticalRatio_decompose h l (by omega)).const_mul _
  have hΔ_lim : Tendsto (fun k ↦ (p k : ℝ) *
      ∫ ω, (1 - ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)) ^ M ∂P k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ) *
        (eLpNorm (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1) 8 (P k)).toReal) ^ M)
        atTop (𝓝 0) := by
      simpa [zero_pow (by omega : M ≠ 0)] using
        (tendsto_rpow_quarter_mul_eLpNorm_delta h).pow M
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hpow
    · refine mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (E := ℝ) fun ω ↦ ?_)
      obtain ⟨m', rfl⟩ := hMeven
      rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) m'
    · have hp1 : (1 : ℝ) ≤ p k := Nat.one_le_cast.mpr (h.p_pos k)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have habs_eq : (fun ω ↦ (1 - ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)) ^ M) =
          fun ω ↦ |ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) - 1| ^ M := funext fun ω ↦ by
        obtain ⟨m', rfl⟩ := hMeven
        rw [← two_mul, pow_mul, pow_mul, sq_abs]
        congr 1; ring
      rw [habs_eq]
      have hlyap := (integral_abs_delta_pow_le_eLpNorm_eight h k (by omega) hM8).2
      have hrpow_le : (p k : ℝ) ≤ ((p k : ℝ) ^ (1 / 4 : ℝ)) ^ M := by
        rw [← Real.rpow_natCast ((p k : ℝ) ^ (1 / 4 : ℝ)) M, ← Real.rpow_mul hp_pos.le]
        conv_lhs => rw [← Real.rpow_one (p k : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by
          have h4 : (4 : ℝ) ≤ M := by exact_mod_cast hM4
          linarith)
      exact (mul_le_mul hrpow_le hlyap
        (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq
        (mul_pow _ _ _).symm
  have h0 := hd_sum.add hΔ_lim; rw [add_zero] at h0
  refine h0.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
  have hbinom_int : ∫ ω, (1 - ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)) ^ M ∂P k =
      ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
        ((∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * l) ∂P k) / (p k : ℝ) ^ l) := by
    have hpt (ω : Ω k) : (1 - ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)) ^ M =
        ∑ l ∈ Finset.range (M + 1), (-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
          (ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * l) / (p k : ℝ) ^ l) := by
      rw [show (1 : ℝ) - ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ) =
        -(ξ k ⟨0, h.n_pos k⟩ ω ^ 2 / (p k : ℝ)) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, mul_one, neg_pow, div_pow, ← pow_mul]; ring
    have hint : ∀ l ∈ Finset.range (M + 1), Integrable (fun ω ↦
        (-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
          (ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * l) / (p k : ℝ) ^ l)) (P k) := fun l hl ↦ by
      rw [Finset.mem_range] at hl
      exact ((integrable_xi_zero_pow_two_mul h k (by omega)).div_const _).const_mul _
    rw [integral_congr_ae (Eventually.of_forall hpt),
      MeasureTheory.integral_finsetSum (Finset.range (M + 1)) hint]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, integral_div]
  rw [hbinom_int, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∑ l ∈ Finset.range (M + 1),
      ((-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
        ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l -
          (∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * l) ∂P k) / (p k : ℝ) ^ l +
          ((l * (l - 1) : ℕ) : ℝ) / (p k : ℝ))) +
      (p k : ℝ) * ((-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
        ((∫ ω, ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * l) ∂P k) / (p k : ℝ) ^ l))) =
      (∑ l ∈ Finset.range (M + 1), (p k : ℝ) *
        ((-1 : ℝ) ^ l * (Nat.choose M l : ℝ) *
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l)) +
      ∑ l ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ l * (Nat.choose M l : ℝ) * ((l * (l - 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by field_simp [hp_ne]; ring
  rw [hterm, hpoly, add_zero]

/-- Repaired fourth-order moment-ratio relation
`(r_4 - 4 r_3 - r_2^2 + 8 r_2 - 4) - ∑_{l=0}^4 (-1)^l C(4, l) r_l = o(1 / p)` (`eqn:firstrk`). -/
theorem tendsto_ellipticalRatio_four_comb_altSum (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) *
      ((ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
          4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 +
          8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 4) -
        ∑ l ∈ Finset.range 5, (-1 : ℝ) ^ l * (Nat.choose 4 l : ℝ) *
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l))
      atTop (𝓝 0) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hr2_sub : Tendsto (fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)
      atTop (𝓝 0) := by
    simpa using (tendsto_ellipticalRatio_one h 2 (by decide)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hprod := (tendsto_mul_ellipticalRatio_two_sub_one h).neg.mul hr2_sub
  rw [mul_zero] at hprod
  refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ellipticalRatio_zero,
    ellipticalRatio_one_eq h k, Nat.choose]
  ring

/-- Fourth-order alternating binomial cancellation `∑_{l=0}^4 (-1)^l C(4, l) r_l = o(1 / p)`
(`eqn:secondrk`). -/
theorem tendsto_ellipticalRatio_altSum_four (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) * ∑ l ∈ Finset.range 5,
      (-1 : ℝ) ^ l * (Nat.choose 4 l : ℝ) *
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l)
      atTop (𝓝 0) :=
  tendsto_ellipticalRatio_altSum_even h le_rfl (by decide) ⟨2, rfl⟩
    (by norm_num [Finset.sum_range_succ, Nat.choose])

/-- Combined fourth-order ratio cancellation `r_4 - 4 r_3 - r_2^2 + 8 r_2 - 4 = o(1 / p)`
(`eqn:firstrk` and `eqn:secondrk`). -/
theorem tendsto_ellipticalRatio_four_comb_zero (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
        4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 +
        8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 4))
      atTop (𝓝 0) := by
  have hsum := (tendsto_ellipticalRatio_four_comb_altSum h).add
    (tendsto_ellipticalRatio_altSum_four h)
  rw [add_zero] at hsum
  exact hsum.congr' (Eventually.of_forall fun k ↦ by dsimp only; ring)

/-- Eighth-order alternating binomial cancellation `∑_{l=0}^8 (-1)^l C(8, l) r_l = o(1 / p)`
(`eqn:thirdrk`). -/
theorem tendsto_ellipticalRatio_altSum_eight (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) * ∑ l ∈ Finset.range 9,
      (-1 : ℝ) ^ l * (Nat.choose 8 l : ℝ) *
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) l)
      atTop (𝓝 0) :=
  tendsto_ellipticalRatio_altSum_even h (by decide) le_rfl ⟨4, rfl⟩
    (by norm_num [Finset.sum_range_succ, Nat.choose])

/-- Uniform bound on marginal even moments up to order `16` when `S_k` has unit diagonal entries
(`eq:momentboundofxij`). -/
theorem exists_obsVec_coord_even_moment_bound (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ (m : ℕ), 1 ≤ m → m ≤ 8 →
      ∀ (i : Fin (n k)) (j : Fin (p k)),
        ∫ ω, obsVec S u ξ k i ω j ^ (2 * m) ∂P k ≤ C := by
  let C : ℝ := 2 * (Nat.doubleFactorial 15 : ℝ)
  have hC_pos : 0 < C := mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.doubleFactorial_pos 15))
  have hev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range 9,
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) m < 2 :=
    (Filter.eventually_all_finset _).mpr fun m hm ↦
      (tendsto_ellipticalRatio_one h m (by rw [Finset.mem_range] at hm; omega)).eventually
        (gt_mem_nhds one_lt_two)
  refine ⟨C, hC_pos, hev.mono fun k hk m hm1 hm8 i j ↦ ?_⟩
  rw [integral_obsVec_coord_pow_two_mul h k i j m hm8, hdiag k j, one_pow, mul_one]
  have hdf : (Nat.doubleFactorial (2 * m - 1) : ℝ) ≤ (Nat.doubleFactorial 15 : ℝ) := by
    exact_mod_cast (by interval_cases m <;> decide :
      Nat.doubleFactorial (2 * m - 1) ≤ Nat.doubleFactorial 15)
  exact (mul_le_mul hdf (hk m (Finset.mem_range.mpr (by omega))).le
    (ellipticalRatio_nonneg _ _ _ _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

private lemma memLp_two_obsVec_coord_pow (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    MemLp (fun ω ↦ obsVec S u ξ k i ω j ^ a) 2 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have h2a : ((2 * a : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (by omega : 2 * a ≤ 16)
  have hnorm_int : Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ (2 * a)) (P k) :=
    ((h.memLp_obsVec k i).mono_exponent h2a).integrable_norm_pow (by omega)
  have hmeas : AEStronglyMeasurable (fun ω ↦ obsVec S u ξ k i ω j ^ a) (P k) :=
    ((measurable_eucl_coord_pow j a).comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ |obsVec S u ξ k i ω j ^ a| ^ 2) (P k) :=
    hnorm_int.mono' ((continuous_abs.pow 2).comp_aestronglyMeasurable hmeas)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_pow, ← pow_mul, mul_comm a 2]
        exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (obsVec S u ξ k i ω) j) (2 * a))
  simpa using memLp_of_integrable_abs_pow (by decide : 0 < 2) hmeas hint

private lemma integral_obsVec_coord_prod_even (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j l : Fin (p k)) {m₁ m₂ : ℕ} (hm : m₁ + m₂ ≤ 4) :
    ∫ ω, obsVec S u ξ k i ω j ^ (2 * m₁) * obsVec S u ξ k i ω l ^ (2 * m₂) ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) (m₁ + m₂) *
        ∫ ζ : EuclideanSpace ℝ (Fin (p k)),
          ζ j ^ (2 * m₁) * ζ l ^ (2 * m₂) ∂multivariateGaussian 0 (S k) := by
  have hid := ((h.identDistrib_obsVec k i).comp
    (measurable_eucl_coord_prod j l (2 * m₁) (2 * m₂))).integral_eq
  dsimp only [Function.comp_def] at hid
  rw [hid]; simp_rw [obsVec_apply]
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (p k))) (S k)
  have hf_int : Integrable (fun ζ : EuclideanSpace ℝ (Fin (p k)) ↦
      ζ j ^ (2 * m₁) * ζ l ^ (2 * m₂)) μ := by
    by_cases hm0 : m₁ + m₂ = 0
    · have hm1 : m₁ = 0 := by omega
      have hm2 : m₂ = 0 := by omega
      subst hm1 hm2; simp
    · refine ((IsGaussian.memLp_id μ (2 * (m₁ + m₂) : ℕ)
          (ENNReal.natCast_ne_top _)).integrable_norm_pow (by omega)).mono'
        (measurable_eucl_coord_prod j l (2 * m₁) (2 * m₂)).aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, id_eq, mul_add, pow_add]
      exact mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le ζ j) (2 * m₁))
        (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le ζ l) (2 * m₂))
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
  exact (integral_ellipticalObs_homogeneous_multivariateGaussian (h.p_pos k) (S k)
    (h.u_hasLaw k) (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) (m₁ + m₂)
    (integrable_xi_zero_pow_two_mul h k (by omega))
    (measurable_eucl_coord_prod j l (2 * m₁) (2 * m₂))
    (fun c v _ ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, mul_add, pow_add]
      ring) hf_int).2

/-- Covariance `Cov(x_{k,i,j}^4, x_{k,i,l}^4)` for elliptical observations (`lem:covariances`). -/
theorem cov_obsVec_pow_four_pow_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j l : Fin (p k)) :
    cov[fun ω ↦ obsVec S u ξ k i ω j ^ 4, fun ω ↦ obsVec S u ξ k i ω l ^ 4; P k] =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 *
        (72 * S k j j * S k l l * S k j l ^ 2 + 24 * S k j l ^ 4) +
      9 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2) *
        S k j j ^ 2 * S k l l ^ 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [covariance_eq_sub (memLp_two_obsVec_coord_pow h k i j (by decide) le_rfl)
    (memLp_two_obsVec_coord_pow h k i l (by decide) le_rfl)]
  dsimp only [Pi.mul_apply]
  have hjoint := integral_obsVec_coord_prod_even h k i j l (m₁ := 2) (m₂ := 2) le_rfl
  rw [show 2 * 2 = 4 by rfl, show 2 + 2 = 4 by rfl] at hjoint
  rw [hjoint, (bivariate_multivariateGaussian_even_moments (h.sigma_posSemidef k)
      (h.sigma_diag_pos k j)).2.2,
    integral_obsVec_coord_pow_four h k i j, integral_obsVec_coord_pow_four h k i l]
  ring

/-- Covariance `Cov(x_{k,i,j}^2, x_{k,i,l}^2)` for elliptical observations (`lem:covariances`). -/
theorem cov_obsVec_sq_sq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j l : Fin (p k)) :
    cov[fun ω ↦ obsVec S u ξ k i ω j ^ 2, fun ω ↦ obsVec S u ξ k i ω l ^ 2; P k] =
      2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * S k j l ^ 2 +
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) * S k j j * S k l l := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [covariance_eq_sub (memLp_two_obsVec_coord_pow h k i j (by decide) (by decide))
    (memLp_two_obsVec_coord_pow h k i l (by decide) (by decide))]
  dsimp only [Pi.mul_apply]
  have hjoint := integral_obsVec_coord_prod_even h k i j l (m₁ := 1) (m₂ := 1) (by decide)
  rw [show 2 * 1 = 2 by rfl, show 1 + 1 = 2 by rfl] at hjoint
  rw [hjoint, (bivariate_multivariateGaussian_even_moments (h.sigma_posSemidef k)
      (h.sigma_diag_pos k j)).1,
    integral_obsVec_coord_sq h k i j, integral_obsVec_coord_sq h k i l]
  ring

/-- Mixed covariance `Cov(x_{k,i,l}^2, x_{k,i,j}^4)` for elliptical observations
(`lem:covariances`). -/
theorem cov_obsVec_sq_pow_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j l : Fin (p k)) :
    cov[fun ω ↦ obsVec S u ξ k i ω l ^ 2, fun ω ↦ obsVec S u ξ k i ω j ^ 4; P k] =
      12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 * S k j j * S k j l ^ 2 +
      3 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * S k j j ^ 2 * S k l l := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [covariance_eq_sub (memLp_two_obsVec_coord_pow h k i l (by decide) (by decide))
    (memLp_two_obsVec_coord_pow h k i j (by decide) le_rfl)]
  dsimp only [Pi.mul_apply]
  have hcomm : (fun ω ↦ obsVec S u ξ k i ω l ^ 2 * obsVec S u ξ k i ω j ^ 4) =
      fun ω ↦ obsVec S u ξ k i ω j ^ 4 * obsVec S u ξ k i ω l ^ 2 := funext fun _ ↦ mul_comm _ _
  have hjoint := integral_obsVec_coord_prod_even h k i j l (m₁ := 2) (m₂ := 1) (by decide)
  rw [show 2 * 2 = 4 by rfl, show 2 * 1 = 2 by rfl, show 2 + 1 = 3 by rfl] at hjoint
  rw [hcomm, hjoint, (bivariate_multivariateGaussian_even_moments (h.sigma_posSemidef k)
      (h.sigma_diag_pos k j)).2.1,
    integral_obsVec_coord_sq h k i l, integral_obsVec_coord_pow_four h k i j]
  ring

/-- Exact variance `Var(⟪x_{k,i}, x_{k,i'}⟫^2) = 3 r_2^2 (ν_2^2 + 2 ν_4) - ν_2^2` for distinct
indices `i ≠ i'`. -/
theorem var_inner_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i i' : Fin (n k)} (hne : i ≠ i') :
    Var[fun ω ↦ ⟪obsVec S u ξ k i ω, obsVec S u ξ k i' ω⟫_ℝ ^ 2; P k] =
      3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
        (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let E := EuclideanSpace ℝ (Fin (p k))
  let X := obsVec S u ξ k i
  let Y := obsVec S u ξ k i'
  let X₀ := obsVec S u ξ k ⟨0, h.n_pos k⟩
  let μ₀ : Measure E := (P k).map X₀
  have hX₀_meas : AEMeasurable X₀ (P k) := h.aemeasurable_obsVec k _
  have : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff hX₀_meas).mpr ‹_›
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) (P k) :=
    (h.aemeasurable_obsVec k i).prodMk (h.aemeasurable_obsVec k i')
  have hmap_prod : (P k).map (fun ω ↦ (X ω, Y ω)) = μ₀.prod μ₀ := by
    rw [((h.iIndepFun_obsVec k).indepFun hne).map_prod_eq_prod_map_map
      (h.aemeasurable_obsVec k i) (h.aemeasurable_obsVec k i'),
      (h.identDistrib_obsVec k i).map_eq, (h.identDistrib_obsVec k i').map_eq]
  have hprod_int (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
      Integrable (fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ ^ (2 * m)) (μ₀.prod μ₀) ∧
        ∫ ω, ⟪X ω, Y ω⟫_ℝ ^ (2 * m) ∂P k = ∫ x : E, (∫ y : E, ⟪x, y⟫_ℝ ^ (2 * m) ∂μ₀) ∂μ₀ := by
    have h2m : ((2 * m : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (by omega : 2 * m ≤ 16)
    have hnorm_μ : Integrable (fun x : E ↦ ‖x‖ ^ (2 * m)) μ₀ :=
      (integrable_map_measure ((continuous_norm.pow (2 * m)).aestronglyMeasurable) hX₀_meas).mpr
        (((h.memLp_obsVec k _).mono_exponent h2m).integrable_norm_pow (by omega))
    have hq_meas : Continuous (fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ ^ (2 * m)) :=
      (continuous_fst.inner continuous_snd).pow (2 * m)
    have hint : Integrable (fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ ^ (2 * m)) (μ₀.prod μ₀) :=
      (hnorm_μ.mul_prod hnorm_μ).mono' hq_meas.aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q.1 q.2) (2 * m))
    refine ⟨hint, ?_⟩
    rw [← integral_prod _ hint, ← hmap_prod, integral_map hpair_meas hq_meas.aestronglyMeasurable]
  have hmem2 : MemLp (fun ω ↦ ⟪X ω, Y ω⟫_ℝ ^ 2) 2 (P k) := by
    have h4_prod := (hprod_int 2 (by decide) le_rfl).1
    rw [← hmap_prod] at h4_prod
    have h4_P : Integrable (fun ω ↦ |⟪X ω, Y ω⟫_ℝ ^ 2| ^ 2) (P k) :=
      ((integrable_map_measure (((continuous_fst.inner continuous_snd).pow 4).aestronglyMeasurable)
        hpair_meas).mp h4_prod).congr (Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, Pi.pow_apply]; rw [sq_abs]; ring)
    exact memLp_of_integrable_abs_pow (f := fun ω ↦ ⟪X ω, Y ω⟫_ℝ ^ 2) (by decide : 0 < 2)
      ((((continuous_fst.inner continuous_snd).pow 2).measurable.comp_aemeasurable
        hpair_meas).aestronglyMeasurable) h4_P
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  have hξ2 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) := by
    simpa using integrable_xi_zero_pow_two_mul h k (m := 1) (by decide)
  have hξ4 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 4) (P k) := by
    simpa using integrable_xi_zero_pow_two_mul h k (m := 2) (by decide)
  have he2 : ∫ ω, ⟪X ω, Y ω⟫_ℝ ^ 2 ∂P k = nu (S k) 2 := by
    have hinner (x : E) : ∫ y : E, ⟪x, y⟫_ℝ ^ 2 ∂μ₀ = ⟪x, (S k).toEuclideanLin x⟫_ℝ := by
      obtain ⟨_, hquad, htr1, _⟩ := rankOne_quadForm_traces hS_symm x
      rw [integral_map hX₀_meas
        (((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable)]
      have hcongr : (fun ω ↦ ⟪x, X₀ ω⟫_ℝ ^ 2) = fun ω ↦
          ⟪ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω),
            (Matrix.of fun a b ↦ x a * x b).toEuclideanLin
              (ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω))⟫_ℝ :=
        funext fun ω ↦ by dsimp only [X₀]; rw [obsVec_apply, hquad]
      rw [hcongr, (integral_inner_toEuclideanLin_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
        (h.u_hasLaw k) (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) hξ2 _).2,
        ellipticalRatio_one_eq h k, one_mul, htr1]
    rw [show (2 : ℕ) = 2 * 1 by rfl, (hprod_int 1 le_rfl (by decide)).2]
    simp_rw [show 2 * 1 = 2 by rfl, hinner]
    rw [integral_map hX₀_meas
      (continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional
        |>.aestronglyMeasurable)]
    simpa only [X₀, obsVec_apply, ellipticalRatio_one_eq h k, one_mul, nu_def, pow_two] using
      (integral_inner_toEuclideanLin_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
        (h.u_hasLaw k) (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) hξ2 (S k)).2
  have he4 : ∫ ω, ⟪X ω, Y ω⟫_ℝ ^ 4 ∂P k =
      3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
        (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) := by
    have hinner (x : E) : ∫ y : E, ⟪x, y⟫_ℝ ^ 4 ∂μ₀ =
        3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
          ⟪x, (S k).toEuclideanLin x⟫_ℝ ^ 2 := by
      let M : Matrix (Fin (p k)) (Fin (p k)) ℝ := Matrix.of fun a b ↦ x a * x b
      obtain ⟨hMT, hquad, htr1, htr2⟩ := rankOne_quadForm_traces hS_symm x
      rw [integral_map hX₀_meas
        (((continuous_const.inner continuous_id).pow 4).aestronglyMeasurable)]
      have hcongr : (fun ω ↦ ⟪x, X₀ ω⟫_ℝ ^ 4) = fun ω ↦
          ⟪ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω),
            M.toEuclideanLin
              (ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω))⟫_ℝ *
          ⟪ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω),
            M.toEuclideanLin
              (ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω))⟫_ℝ :=
        funext fun ω ↦ by dsimp only [X₀, M]; rw [obsVec_apply, hquad]; ring
      rw [hcongr, (integral_inner_mul_inner_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
        (h.u_hasLaw k) (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) hξ4 M M).2]
      dsimp only [M]; rw [hMT, htr1, htr2]; ring
    rw [show (4 : ℕ) = 2 * 2 by rfl, (hprod_int 2 (by decide) le_rfl).2]
    simp_rw [show 2 * 2 = 4 by rfl, hinner]
    rw [integral_const_mul, integral_map hX₀_meas
      (((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).pow 2)
        |>.aestronglyMeasurable)]
    have hmul_eq : (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ ^ 2) = fun ω ↦
        ⟪ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω),
          (S k).toEuclideanLin
            (ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω))⟫_ℝ *
        ⟪ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω),
          (S k).toEuclideanLin
            (ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω))⟫_ℝ :=
      funext fun ω ↦ by dsimp only [X₀]; rw [obsVec_apply, sq]
    rw [hmul_eq, (integral_inner_mul_inner_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
      (h.u_hasLaw k) (aemeasurable_xi_zero h k) (h.xi_nonneg k _) (h.u_indep_xi k) hξ4
      (S k) (S k)).2, hS_symm.eq]
    have hnu2 : (S k * S k).trace = nu (S k) 2 := by rw [nu_def, pow_two]
    have hnu4 : (S k * S k * S k * S k).trace = nu (S k) 4 := by
      rw [nu_def, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one]
    rw [hnu2, hnu4]; ring
  rw [variance_eq_sub hmem2]; dsimp only [Pi.pow_apply]
  have hpow4 : (fun ω ↦ (⟪X ω, Y ω⟫_ℝ ^ 2) ^ 2) = fun ω ↦ ⟪X ω, Y ω⟫_ℝ ^ 4 :=
    funext fun _ ↦ by ring
  rw [hpow4, he4, he2]

end NullArrayMoments

end Papers.arxiv_2408_05514
