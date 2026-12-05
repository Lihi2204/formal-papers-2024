module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.Defs

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Non-Adaptive Hypercube Perturbations and Chebyshev Concentration Comparison

This module formalizes the non-adaptive signal-in-Gaussian-noise comparison in Section 1 of Gleb
Smirnov, *Detecting adversarial attacks on random samples* (`arXiv:2408.06166v1`).

When the adversary must choose a hypercube perturbation `θ ∈ {-a, a}^n` before observing the
standard Gaussian sample `X = (X₁, …, Xₙ)`, the coordinates `(Xᵢ + θᵢ)²` are independent and
identically distributed as `(Xᵢ + a)²` with mean `1 + a²` and variance `2 (1 + 2 a²)`. Chebyshev's
inequality shows that the rescaled squared Euclidean norm `n⁻¹/² ∑ i, (Xᵢ + θᵢ)²` concentrates
around `n¹/² (1 + a²)` while the null norm concentrates around `n¹/²`, enabling consistent
detection whenever `a` decays slower than `n⁻¹/⁴` (in sharp contrast to the `1 / √(ln n)` threshold
for data-dependent adaptive adversaries).

## Main declarations

* `Papers.«arxiv-2408.06166».integral_sq_add_gaussianReal`: second moment `1 + a ^ 2` of `x + a`
  under `N(0, 1)`.
* `Papers.«arxiv-2408.06166».variance_sq_add_gaussianReal`: variance `2 * (1 + 2 * a ^ 2)` of
  `(x + a) ^ 2` under `N(0, 1)`.
* `Papers.«arxiv-2408.06166».hasLaw_sum_sq_add_of_mem_hypercubePerturbationSet`: distributional
  invariance of `∑ i, (x i + θ i) ^ 2` across all `θ ∈ {-a, a}^n`.
* `Papers.«arxiv-2408.06166».measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_le`,
  `Papers.«arxiv-2408.06166».measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_lt_six`, and
  `Papers.«arxiv-2408.06166».measureReal_abs_inv_sqrt_mul_sum_sq_sub_ge_le`: Chebyshev
  concentration inequalities under non-adaptive hypercube perturbations and under the null law.
* `Papers.«arxiv-2408.06166».exists_nonadaptive_hypercube_test_of_rpow_atTop`: consistent
  norm-threshold test detecting non-adaptive hypercube perturbations `θ ∈ {-a n, a n}^n` whenever
  `|a n| < 1` and `n ^ (1 / 4 : ℝ) * a n ^ 2 → ∞`.

## Source correspondence

Corresponds to Section 1 (`\label{intro}`, lines 315–334) of `arXiv:2408.06166v1`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06166

open Filter MeasureTheory Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Pointwise ProbabilityTheory

section NonAdaptiveChebyshev

/-- Under `N(0, 1)`, the second moment of `x + a` equals `1 + a ^ 2`. -/
theorem integral_sq_add_gaussianReal (a : ℝ) :
    ∫ x, (x + a) ^ 2 ∂gaussianReal 0 1 = 1 + a ^ 2 := by
  have hmap :
      ∫ x, (x + a) ^ 2 ∂gaussianReal 0 1 =
        ∫ y, y ^ 2 ∂(gaussianReal 0 1).map (· + a) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [hmap, gaussianReal_map_add_const, zero_add, TauCeti.Probability.integral_sq_gaussianReal]
  simp

private lemma memLp_two_sq_add_gaussianReal (a : ℝ) :
    MemLp (fun x : ℝ ↦ (x + a) ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (fun x : ℝ ↦ x + a) 4 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 4).add (memLp_const a)
  have h2 := h4.norm_rpow_div 2
  have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  rw [hdiv] at h2
  refine h2.congr_norm (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

/-- Under `N(0, 1)`, the variance of `(x + a) ^ 2` equals `2 * (1 + 2 * a ^ 2)`. -/
theorem variance_sq_add_gaussianReal (a : ℝ) :
    Var[fun x ↦ (x + a) ^ 2; gaussianReal 0 1] = 2 * (1 + 2 * a ^ 2) := by
  have hint_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := fun k ↦ by
    refine (memLp_id_gaussianReal (k : ℝ≥0)).integrable_norm_pow'.mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    simp
  have hx1 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hx2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hx3 : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
    have hneg : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) := by
      calc
        ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 =
            ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1).map (fun x : ℝ ↦ -x) := by
          simp [gaussianReal_map_neg]
        _ = ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 := by
          rw [integral_map (by fun_prop) (by fun_prop)]
        _ = ∫ x : ℝ, -(x ^ 3) ∂gaussianReal 0 1 := by
          congr with x
          ring
        _ = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) := integral_neg _
    linarith
  have hx4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := hint_pow 4
  have hi3 : Integrable (fun x : ℝ ↦ 4 * a * x ^ 3) (gaussianReal 0 1) :=
    (hint_pow 3).const_mul _
  have hi43 : Integrable (fun x : ℝ ↦ x ^ 4 + 4 * a * x ^ 3) (gaussianReal 0 1) := hi4.add hi3
  have hi2 : Integrable (fun x : ℝ ↦ (4 * a ^ 2 - 2) * x ^ 2) (gaussianReal 0 1) :=
    (hint_pow 2).const_mul _
  have hi1 : Integrable (fun x : ℝ ↦ -4 * a * x) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _
  have hi0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have hi10 : Integrable (fun x : ℝ ↦ -4 * a * x + 1) (gaussianReal 0 1) := hi1.add hi0
  have hi210 :
      Integrable (fun x : ℝ ↦ (4 * a ^ 2 - 2) * x ^ 2 + (-4 * a * x + 1)) (gaussianReal 0 1) :=
    hi2.add hi10
  rw [variance_eq_integral (by fun_prop), integral_sq_add_gaussianReal a]
  have hpoly :
      (fun x : ℝ ↦ ((x + a) ^ 2 - (1 + a ^ 2)) ^ 2) =
        fun x ↦
          (x ^ 4 + 4 * a * x ^ 3) + ((4 * a ^ 2 - 2) * x ^ 2 + (-4 * a * x + 1)) := by
    ext x
    ring
  rw [hpoly, integral_add hi43 hi210, integral_add hi4 hi3, integral_add hi2 hi10,
    integral_add hi1 hi0, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, mul_one, hx1, hx2, hx3, hx4]
  ring

/-- For any fixed hypercube vertex `θ ∈ {-a, a}^n`, the squared norm `∑ i, (x i + θ i) ^ 2`
under `stdGaussian (EuclideanSpace ℝ (Fin n))` has the same distribution as
`∑ i, (x i + a) ^ 2`. -/
theorem hasLaw_sum_sq_add_of_mem_hypercubePerturbationSet {n : ℕ} {a : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ hypercubePerturbationSet n a) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, (x i + θ i) ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ ∑ i, (x i + a) ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  classical
  let s : Fin n → ℝ := fun i ↦ if θ i = a then 1 else -1
  have hs_sq : ∀ i, s i ^ 2 = 1 := fun i ↦ by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_mul : ∀ i (t : ℝ), s i * (s i * t) = t := fun i t ↦ by
    calc
      s i * (s i * t) = s i ^ 2 * t := by ring
      _ = t := by rw [hs_sq i, one_mul]
  let eLin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ s i * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm]
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ s i * x i)
      left_inv := fun x ↦ by ext i; exact hs_mul i (x i)
      right_inv := fun x ↦ by ext i; exact hs_mul i (x i) }
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { eLin with
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc
          (s i * x i) ^ 2 = s i ^ 2 * x i ^ 2 := by ring
          _ = x i ^ 2 := by rw [hs_sq i, one_mul] }
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, (x i + θ i) ^ 2) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, (y i + a) ^ 2) ∘ e := by
    ext x
    simp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hθi := mem_hypercubePerturbationSet_iff.1 hθ i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθi
    change (x i + θ i) ^ 2 = (s i * x i + a) ^ 2
    by_cases hia : θ i = a
    · simp [s, hia]
    · rcases hθi with hneg | hpos
      · dsimp only [s]
        rw [ite_eq_right hia, hneg]
        ring
      · exact (hia hpos).elim
  refine ⟨by fun_prop, ?_⟩
  rw [hcomp, ← Measure.map_map (by fun_prop) e.continuous.measurable, stdGaussian_map e]

/-- Chebyshev concentration bound for a non-adaptive hypercube perturbation `θ ∈ {-a, a}^n`:
for `0 < n` and `0 < ε`, the probability under `stdGaussian (EuclideanSpace ℝ (Fin n))` that
`|(√n)⁻¹ ∑ i, (x i + θ i)^2 - √n (1 + a^2)| ≥ ε` is at most `2 * (1 + 2 * a ^ 2) * ε⁻¹ ^ 2`. -/
theorem measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_le {n : ℕ} (hn : 0 < n)
    {a ε : ℝ} (hε : 0 < ε) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ hypercubePerturbationSet n a) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | ε ≤ |(Real.sqrt n)⁻¹ * (∑ i, (x i + θ i) ^ 2) - Real.sqrt n * (1 + a ^ 2)|} ≤
      2 * (1 + 2 * a ^ 2) * ε⁻¹ ^ 2 := by
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let Sθ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i, (x i + θ i) ^ 2
  let Sa : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ i, (x i + a) ^ 2
  have hSa_meas : Measurable Sa := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (((measurable_pi_apply i).comp
      (WithLp.measurable_ofLp 2 (Fin n → ℝ))).add_const a).pow_const 2
  let p : ℝ → Prop := fun s ↦ ε ≤ |(Real.sqrt n)⁻¹ * s - Real.sqrt n * (1 + a ^ 2)|
  have hp : MeasurableSet {s | p s} :=
    measurableSet_le measurable_const (by fun_prop)
  have hlaw_θ : HasLaw Sθ (γ.map Sa) γ :=
    hasLaw_sum_sq_add_of_mem_hypercubePerturbationSet hθ
  have hlaw_a : HasLaw Sa (γ.map Sa) γ := ⟨hSa_meas.aemeasurable, rfl⟩
  have heq_prob : γ.real {x | p (Sθ x)} = γ.real {x | p (Sa x)} := by
    rw [hlaw_θ.measureReal_eq hp, hlaw_a.measureReal_eq hp]
  change γ.real {x | p (Sθ x)} ≤ 2 * (1 + 2 * a ^ 2) * ε⁻¹ ^ 2
  rw [heq_prob]
  let Y : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ (x i + a) ^ 2
  have hY_memLp : ∀ i, MemLp (Y i) 2 γ := fun i ↦
    (hasLaw_eval_stdGaussian i).memLp_fun_comp (memLp_two_sq_add_gaussianReal a)
  have hSa_eq : Sa = ∑ i : Fin n, Y i := by
    ext x
    simp [Sa, Y]
  have hSa_memLp : MemLp Sa 2 γ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hY_memLp i
  let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (Real.sqrt n)⁻¹ * Sa x
  have hZ_memLp : MemLp Z 2 γ := hSa_memLp.const_mul (Real.sqrt n)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
  have hY_mean : ∀ i, ∫ x, Y i x ∂γ = 1 + a ^ 2 := fun i ↦ by
    have hcomp := (hasLaw_eval_stdGaussian i).integral_comp
      (f := fun t : ℝ ↦ (t + a) ^ 2) (by fun_prop)
    simpa [Y, Function.comp_def, integral_sq_add_gaussianReal a] using hcomp
  have hZ_mean : γ[Z] = Real.sqrt n * (1 + a ^ 2) := by
    simp only [Z, integral_const_mul]
    change (Real.sqrt (n : ℝ))⁻¹ * ∫ x, ∑ i : Fin n, Y i x ∂γ = Real.sqrt (n : ℝ) * (1 + a ^ 2)
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hY_memLp i).integrable one_le_two]
    simp only [hY_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) * (1 + a ^ 2)) =
          ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) * (1 + a ^ 2) := by
        rw [Real.mul_self_sqrt hn_pos.le, mul_assoc]
      _ = Real.sqrt (n : ℝ) * (1 + a ^ 2) := by
        rw [inv_mul_cancel_left₀ hsqrt_ne]
  have hY_indep : iIndepFun Y γ :=
    (iIndepFun_eval_stdGaussian n).comp (fun _ t ↦ (t + a) ^ 2) (fun _ ↦ by fun_prop)
  have hY_var : ∀ i, Var[Y i; γ] = 2 * (1 + 2 * a ^ 2) := fun i ↦ by
    have hlaw_Yi : HasLaw (Y i) ((gaussianReal 0 1).map fun t : ℝ ↦ (t + a) ^ 2) γ :=
      (hasLaw_map (P := gaussianReal 0 1) (X := fun t : ℝ ↦ (t + a) ^ 2) (by fun_prop)).fun_comp
        (hasLaw_eval_stdGaussian i)
    rw [hlaw_Yi.variance_eq, variance_map aemeasurable_id (by fun_prop)]
    exact variance_sq_add_gaussianReal a
  have hZ_var : Var[Z; γ] = 2 * (1 + 2 * a ^ 2) := by
    simp only [Z, variance_const_mul, hSa_eq]
    rw [IndepFun.variance_sum (fun i _ ↦ hY_memLp i)
      (fun i _ j _ hij ↦ hY_indep.indepFun hij)]
    simp only [hY_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_pow, Real.sq_sqrt hn_pos.le, inv_mul_cancel_left₀ hn_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hZ_memLp hε
  rw [hZ_mean, hZ_var, div_eq_mul_inv, ← inv_pow] at hcheb
  have hnonneg : 0 ≤ 2 * (1 + 2 * a ^ 2) * ε⁻¹ ^ 2 := by positivity
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rwa [ENNReal.toReal_ofReal hnonneg] at hreal

/-- When `|a| < 1`, the Chebyshev upper bound for a non-adaptive hypercube perturbation is strictly
less than `6 * ε⁻¹ ^ 2`. -/
theorem measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_lt_six {n : ℕ} (hn : 0 < n)
    {a ε : ℝ} (ha : |a| < 1) (hε : 0 < ε) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ hypercubePerturbationSet n a) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | ε ≤ |(Real.sqrt n)⁻¹ * (∑ i, (x i + θ i) ^ 2) - Real.sqrt n * (1 + a ^ 2)|} <
      6 * ε⁻¹ ^ 2 := by
  refine (measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_le hn hε hθ).trans_lt ?_
  have ha2 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
  have h6 : 2 * (1 + 2 * a ^ 2) < 6 := by linarith
  exact mul_lt_mul_of_pos_right h6 (by positivity)

/-- Null-hypothesis Chebyshev concentration bound: for `0 < n` and `0 < ε`, the probability under
`stdGaussian (EuclideanSpace ℝ (Fin n))` that `|(√n)⁻¹ ∑ i, x i ^ 2 - √n| ≥ ε` is at most
`2 * ε⁻¹ ^ 2`. -/
theorem measureReal_abs_inv_sqrt_mul_sum_sq_sub_ge_le {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x | ε ≤ |(Real.sqrt n)⁻¹ * (∑ i, x i ^ 2) - Real.sqrt n|} ≤
      2 * ε⁻¹ ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ hypercubePerturbationSet n 0 := by simp
  simpa using measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_le hn hε h0

/-- Consistent norm-threshold detection for non-adaptive hypercube perturbations: when `|a n| < 1`
and `√n * a n ^ 2 → ∞` as `n → ∞`, for every `α > 0` there exist Borel acceptance regions `Ω n`
such that for all sufficiently large `n`, both the null false alarm rate and the false negative rate
under every non-adaptive perturbation `θ ∈ hypercubePerturbationSet n (a n)` are at most `α`. -/
theorem exists_nonadaptive_hypercube_test_of_rpow_atTop
    {a : ℕ → ℝ} (ha_lt : ∀ n, |a n| < 1)
    (htend : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n * (a n) ^ 2) Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 0 < α) :
    ∃ Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)),
      (∀ n, MeasurableSet (Ω n)) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        falseAlarmRate (stdGaussian (EuclideanSpace ℝ (Fin n))) (Ω n) ≤ α ∧
        ∀ θ ∈ hypercubePerturbationSet n (a n),
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | x + θ ∈ Ω n} ≤ α := by
  let Ω : ∀ n : ℕ, Set (EuclideanSpace ℝ (Fin n)) := fun n ↦
    {x | (Real.sqrt n)⁻¹ * (∑ i, x i ^ 2) - Real.sqrt n < Real.sqrt n * (a n) ^ 2 / 2}
  have hΩ_meas : ∀ n : ℕ, MeasurableSet (Ω n) := fun n ↦ by
    refine measurableSet_lt ?_ measurable_const
    refine (Measurable.const_mul ?_ _).sub measurable_const
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))).pow_const 2
  refine ⟨Ω, hΩ_meas, ?_⟩
  let M : ℝ := Real.sqrt (24 / α) + 1
  filter_upwards [Filter.eventually_gt_atTop 0, htend.eventually_gt_atTop M] with n hn hM
  let ε : ℝ := Real.sqrt n * (a n) ^ 2 / 2
  have hM_pos : 0 < M := by positivity
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hM_sq : 24 / α ≤ M ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hε_sq : 6 / α ≤ ε ^ 2 := by
    have h2 : M < 2 * ε := by dsimp only [ε]; linarith
    have hsq : M ^ 2 ≤ 4 * ε ^ 2 := by
      have := pow_le_pow_left₀ hM_pos.le h2.le 2
      linarith
    have h24 : 24 / α = 4 * (6 / α) := by ring
    linarith
  have hsix_le : 6 * ε⁻¹ ^ 2 ≤ α := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hε)]
    rw [div_le_iff₀ hα] at hε_sq
    linarith
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  refine ⟨?_, fun θ hθ ↦ ?_⟩
  · have hsub : (Ω n)ᶜ ⊆ {x | ε ≤ |(Real.sqrt n)⁻¹ * (∑ i, x i ^ 2) - Real.sqrt n|} := by
      intro x hx
      simp only [Ω, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx
      exact hx.trans (le_abs_self _)
    rw [falseAlarmRate_def]
    refine (measureReal_mono hsub).trans
      ((measureReal_abs_inv_sqrt_mul_sum_sq_sub_ge_le hn hε).trans ?_)
    linarith [show 2 * ε⁻¹ ^ 2 ≤ 6 * ε⁻¹ ^ 2 by
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)]
  · have hsub : {x : EuclideanSpace ℝ (Fin n) | x + θ ∈ Ω n} ⊆
        {x | ε ≤ |(Real.sqrt n)⁻¹ * (∑ i, (x i + θ i) ^ 2) - Real.sqrt n * (1 + (a n) ^ 2)|} := by
      intro x hx
      simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply] at hx ⊢
      have hdiff :
          Real.sqrt n * (1 + (a n) ^ 2) - (Real.sqrt n)⁻¹ * (∑ i, (x i + θ i) ^ 2) =
            Real.sqrt n * (a n) ^ 2 - ((Real.sqrt n)⁻¹ * (∑ i, (x i + θ i) ^ 2) - Real.sqrt n) := by
        ring
      have hlt : ε < Real.sqrt n * (1 + (a n) ^ 2) - (Real.sqrt n)⁻¹ * (∑ i, (x i + θ i) ^ 2) := by
        rw [hdiff]; dsimp only [ε]; linarith
      rw [abs_sub_comm]
      exact hlt.le.trans (le_abs_self _)
    exact (measureReal_mono hsub).trans
      ((measureReal_abs_inv_sqrt_mul_sum_sq_add_sub_ge_lt_six hn (ha_lt n) hε hθ).le.trans
        hsix_le)

end NonAdaptiveChebyshev

end Papers.arxiv_2408_06166

end
