module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.OptimalDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Phenomenological Log-Normal Bounds and Optimal Circuit Depth Analysis

Phenomenological log-normal Gaussian sample-complexity lower bounds (including the literal
parenthesization of Appendix D.2, `main.tex:857`) and global-minimizer existence, critical-point
equation, weak-noise Taylor expansion, and explicit $d^*$-free subleading bounds on optimal
circuit depth under standard Lean axioms for `arXiv:2402.17911v2`.

## Main declarations
- `phenomMean`, `phenomLengthVar`, `phenomLogWeightVar`, `phenomGaussian_integral_exp`,
  `phenomPauliWeight_ge`, `phenomPauliWeight_ge_literal_eq44`.
- `exists_globalMin_shadowNormLog3Bound`, `exists_globalMin_shadowNormLog3Bound_of_nonneg`,
  `hasDerivAt_shadowNormLog3Bound`, `criticalPoint_shadowNormLog3Bound`, `optimalDepthLeading`,
  `optimalDepthUpperBound`, `optimalDepth_eq_leading_add_subleading`,
  `optimalDepth_bounds_free_of_minimizer`, `optimalDepthLeading_strictAnti_lam`,
  `optimalDepthLeading_taylor`.

## Source correspondence
- Section 3.1, Theorem 1 (`\label{thm:optimal}`, `main.tex:231–241`):
  `exists_globalMin_shadowNormLog3Bound`, `exists_globalMin_shadowNormLog3Bound_of_nonneg`,
  `hasDerivAt_shadowNormLog3Bound`, `criticalPoint_shadowNormLog3Bound`, `optimalDepthLeading`,
  `optimalDepthUpperBound`, `optimalDepth_eq_leading_add_subleading`,
  `optimalDepth_bounds_free_of_minimizer`, `optimalDepthLeading_strictAnti_lam`,
  `optimalDepthLeading_taylor`.
- Appendix D.2 (`main.tex:824–859`, with $v_b$ in `v2`, `eq42d_intermediate_counterexample` at
  `main.tex:839`, and literal bound at `main.tex:857`): `sum_exp_neg_div_le`,
  `sum_mul_exp_neg_div_le`, `phenomMean`, `phenomMean_ge_integral_bound`,
  `phenomMean_ge_linear_bound`, `eq42d_intermediate_counterexample`, `phenomLengthVar`,
  `phenomLogWeightVar`, `phenomGaussian_integral_exp`, `phenomPauliWeight_ge`,
  `one_lt_log_three`, `phenomPauliWeight_ge_literal_eq44`.
-/
public section
namespace Papers.arxiv_2402_17911
open scoped BigOperators NNReal

private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-! ### 1. Phenomenological Log-Normal Model on Canonical Gaussian Measures -/

private lemma two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  have hm : (1 + u + u ^ 2 / 2) * Real.exp (-u) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hu)
      (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hq : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 :=
    le_of_mul_le_mul_left (hm.trans (by nlinarith [sq_nonneg (u ^ 2)])) (by positivity)
  linarith [Real.quadratic_le_exp_of_nonneg hu]
private lemma sum_Icc_geom_le {r : ℝ} (hr0 : 0 ≤ r) (t : ℕ) :
    (∑ i ∈ Finset.Icc 1 t, r ^ i) * (1 - r) ≤ r := by
  suffices h : (∑ i ∈ Finset.Icc 1 t, r ^ i) * (1 - r) = r - r ^ (t + 1) by
    linarith [pow_nonneg hr0 (t + 1)]
  induction t with
  | zero => simp
  | succ m ih => rw [Icc_one_succ, Finset.sum_insert (by simp), add_mul, ih, pow_succ]; ring
private lemma sum_Icc_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (t : ℕ) :
    (∑ i ∈ Finset.Icc 1 t, (i : ℝ) * r ^ i) * (1 - r) ≤ ∑ i ∈ Finset.Icc 1 t, r ^ i := by
  suffices h : (∑ i ∈ Finset.Icc 1 t, (i : ℝ) * r ^ i) * (1 - r) + (t : ℝ) * r ^ (t + 1) =
      ∑ i ∈ Finset.Icc 1 t, r ^ i by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (pow_nonneg hr0 (t + 1))]
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_succ (a := r)]
    push_cast; linear_combination ih
private lemma exp_neg_div_eq_pow (t₀ : ℝ) (i : ℕ) :
    Real.exp (-(i : ℝ) / t₀) = Real.exp (-1 / t₀) ^ i := by rw [← Real.exp_nat_mul]; congr 1; ring
/-- Geometric decay sum bound $\sum_{i=1}^t e^{-i / t_0} \le t_0$ for all $t_0 > 0$. -/
theorem sum_exp_neg_div_le {t₀ : ℝ} (ht₀ : 0 < t₀) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, Real.exp (-(i : ℝ) / t₀) ≤ t₀ := by
  simp_rw [exp_neg_div_eq_pow]; set r : ℝ := Real.exp (-1 / t₀)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hexp : 1 + 1 / t₀ ≤ Real.exp (1 / t₀) := by linarith [Real.add_one_le_exp (1 / t₀)]
  have hmul : (1 + 1 / t₀) * r ≤ 1 := (mul_le_mul_of_nonneg_right hexp hr0).trans_eq
    (by rw [← Real.exp_add, show 1 / t₀ + -1 / t₀ = 0 by ring, Real.exp_zero])
  have her : r ≤ (1 - r) * t₀ :=
    (div_le_iff₀ ht₀).mp (by linarith [show 1 / t₀ * r = r / t₀ by ring])
  exact le_of_mul_le_mul_right ((sum_Icc_geom_le hr0 t).trans (by linarith)) (sub_pos.mpr hr1)
/-- Weighted geometric decay bound $\sum_{i=1}^t i e^{-i / t_0} \le t_0^2$ for $t_0 > 0$. -/
theorem sum_mul_exp_neg_div_le {t₀ : ℝ} (ht₀ : 0 < t₀) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * Real.exp (-(i : ℝ) / t₀) ≤ t₀ ^ 2 := by
  simp_rw [exp_neg_div_eq_pow]; set r : ℝ := Real.exp (-1 / t₀)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have h1r : 0 < 1 - r := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity))
  have hsinh : r ≤ t₀ ^ 2 * (1 - r) ^ 2 := by
    set u : ℝ := 1 / (2 * t₀)
    have hsq := pow_le_pow_left₀ (by positivity)
      (two_mul_le_exp_sub_exp_neg (show 0 ≤ u by positivity)) 2
    have hr_sq : r = Real.exp (-u) ^ 2 := by rw [sq, ← Real.exp_add]; dsimp [r, u]; congr 1; ring
    have hexp1 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul_r : r * (Real.exp u - Real.exp (-u)) ^ 2 = (1 - r) ^ 2 := by
      rw [hr_sq, show Real.exp (-u) ^ 2 * (Real.exp u - Real.exp (-u)) ^ 2 =
        (Real.exp (-u) * Real.exp u - Real.exp (-u) ^ 2) ^ 2 by ring, hexp1]
    have h2u_sq : (2 * u) ^ 2 = 1 / t₀ ^ 2 := by dsimp [u]; field_simp [ne_of_gt ht₀]
    have hdiv : r / t₀ ^ 2 ≤ (1 - r) ^ 2 := by
      calc r / t₀ ^ 2 = r * (2 * u) ^ 2 := by rw [h2u_sq]; ring
        _ ≤ r * (Real.exp u - Real.exp (-u)) ^ 2 := mul_le_mul_of_nonneg_left hsq hr0
        _ = (1 - r) ^ 2 := hmul_r
    linarith [(div_le_iff₀ (sq_pos_of_pos ht₀)).mp hdiv]
  have hprod : (∑ i ∈ Finset.Icc 1 t, (i : ℝ) * r ^ i) * (1 - r) ^ 2 ≤ t₀ ^ 2 * (1 - r) ^ 2 := by
    calc (∑ i ∈ Finset.Icc 1 t, (i : ℝ) * r ^ i) * (1 - r) ^ 2
        = ((∑ i ∈ Finset.Icc 1 t, (i : ℝ) * r ^ i) * (1 - r)) * (1 - r) := by ring
      _ ≤ (∑ i ∈ Finset.Icc 1 t, r ^ i) * (1 - r) :=
          mul_le_mul_of_nonneg_right (sum_Icc_mul_geom_le hr0 t) (le_of_lt h1r)
      _ ≤ t₀ ^ 2 * (1 - r) ^ 2 := (sum_Icc_geom_le hr0 t).trans hsinh
  exact le_of_mul_le_mul_right hprod (sq_pos_of_pos h1r)

/-- Phenomenological mean $\mu_k(t)$ of $X(t) = -l_t \log 3 - \lambda \sum_{i=1}^t l_i$. -/
noncomputable def phenomMean (k V_b t₀ lam : ℝ) (t : ℕ) : ℝ :=
  -Real.log 3 * ((k + V_b * (t : ℝ)) / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) -
    (lam / 4) * ∑ i ∈ Finset.Icc 1 t, (k + V_b * (i : ℝ)) * (3 + Real.exp (-(i : ℝ) / t₀))
/-- Unfolding formula for `phenomMean`. -/
theorem phenomMean_def (k V_b t₀ lam : ℝ) (t : ℕ) :
    phenomMean k V_b t₀ lam t =
      -Real.log 3 * ((k + V_b * (t : ℝ)) / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) -
        (lam / 4) * ∑ i ∈ Finset.Icc 1 t, (k + V_b * (i : ℝ)) * (3 + Real.exp (-(i : ℝ) / t₀)) :=
  by rfl
private lemma sum_Icc_cast (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (i : ℝ) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => simp
  | succ m ih => rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; push_cast; ring
/-- Integral-comparison lower bound on `phenomMean` for $k, v_b, \lambda \ge 0$ and $t_0 > 0$. -/
theorem phenomMean_ge_integral_bound {k V_b t₀ lam : ℝ}
    (hk : 0 ≤ k) (hVb : 0 ≤ V_b) (ht₀ : 0 < t₀) (hlam : 0 ≤ lam) (t : ℕ) :
    -Real.log 3 * ((k + V_b * (t : ℝ)) / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) -
      (lam / 4) * (3 * (k * (t : ℝ) + V_b * (t : ℝ) * ((t : ℝ) + 1) / 2) +
        V_b * t₀ ^ 2 + k * t₀) ≤ phenomMean k V_b t₀ lam t := by
  unfold phenomMean; refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  have hsplit : ∑ i ∈ Finset.Icc 1 t, (k + V_b * (i : ℝ)) * (3 + Real.exp (-(i : ℝ) / t₀)) =
      3 * (∑ _i ∈ Finset.Icc 1 t, k + V_b * ∑ i ∈ Finset.Icc 1 t, (i : ℝ)) +
        (k * ∑ i ∈ Finset.Icc 1 t, Real.exp (-(i : ℝ) / t₀) +
          V_b * ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * Real.exp (-(i : ℝ) / t₀)) := by
    have hcongr : ∑ i ∈ Finset.Icc 1 t, (k + V_b * (i : ℝ)) * (3 + Real.exp (-(i : ℝ) / t₀)) =
        ∑ i ∈ Finset.Icc 1 t, ((3 * k + 3 * V_b * (i : ℝ)) +
          (k * Real.exp (-(i : ℝ) / t₀) + V_b * ((i : ℝ) * Real.exp (-(i : ℝ) / t₀)))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsum1 : ∑ _i ∈ Finset.Icc 1 t, k = k * (t : ℝ) := by simp [Nat.card_Icc, mul_comm]
  rw [hsplit, hsum1, sum_Icc_cast]
  linarith [mul_le_mul_of_nonneg_left (sum_exp_neg_div_le ht₀ t) hk,
    mul_le_mul_of_nonneg_left (sum_mul_exp_neg_div_le ht₀ t) hVb]
/-- Linear-factor lower bound on `phenomMean` for $t \ge 1$, $0 < t_0 \le 1$, and
$k, v_b, \lambda \ge 0$. -/
theorem phenomMean_ge_linear_bound {k V_b t₀ lam : ℝ}
    (hk : 0 ≤ k) (hVb : 0 ≤ V_b) (ht₀0 : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hlam : 0 ≤ lam)
    {t : ℕ} (ht : 1 ≤ t) :
    -(k + V_b * (t : ℝ)) *
        ((Real.log 3 / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) + 3 * lam * (t : ℝ)) ≤
      phenomMean k V_b t₀ lam t := by
  have h1 := phenomMean_ge_integral_bound hk hVb ht₀0 hlam t
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0_sq : t₀ ^ 2 ≤ 1 := by nlinarith
  have hk_sub := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show 3 * (t : ℝ) + t₀ ≤ 12 * (t : ℝ) by linarith) hk)
    (show 0 ≤ lam / 4 by positivity)
  have hVb_sub := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (show 3 * ((t : ℝ) * ((t : ℝ) + 1) / 2) + t₀ ^ 2 ≤ 12 * (t : ℝ) ^ 2 by nlinarith) hVb)
    (show 0 ≤ lam / 4 by positivity)
  have hlin : -(k + V_b * (t : ℝ)) *
      ((Real.log 3 / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) + 3 * lam * (t : ℝ)) =
      -Real.log 3 * ((k + V_b * (t : ℝ)) / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) -
        (3 * lam * (t : ℝ) * k + 3 * lam * (t : ℝ) * (V_b * (t : ℝ))) := by ring
  linarith
/-- Counterexample at $k = 1, v_b = 1, t_0 = 13/20, \lambda = 1, t = 2$ showing that the
intermediate expression in Appendix D.2 (`main.tex:839`) with $-3\lambda t(k t + v_b(t+1)/2)$ is
strictly smaller than the target linearized bound. -/
theorem eq42d_intermediate_counterexample :
    let k : ℝ := 1; let V_b : ℝ := 1; let t₀ : ℝ := 13 / 20; let lam : ℝ := 1; let t : ℕ := 2;
    -Real.log 3 * ((k + V_b * (t : ℝ)) / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) -
        3 * lam * (t : ℝ) * (k * (t : ℝ) + V_b * ((t : ℝ) + 1) / 2) <
      -(k + V_b * (t : ℝ)) *
        ((Real.log 3 / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) + 3 * lam * (t : ℝ)) := by
  dsimp only; push_cast; linarith

/-- Phenomenological variance $(m k + b)(1 - e^{-t}) + V' t$ of the evolved Pauli length $l_t$. -/
noncomputable def phenomLengthVar (m b V' k : ℝ) (t : ℕ) : ℝ :=
  (m * k + b) * (1 - Real.exp (-(t : ℝ))) + V' * (t : ℝ)
/-- Unfolding formula for `phenomLengthVar`. -/
theorem phenomLengthVar_def (m b V' k : ℝ) (t : ℕ) :
    phenomLengthVar m b V' k t = (m * k + b) * (1 - Real.exp (-(t : ℝ))) + V' * (t : ℝ) := by rfl
/-- Non-negative variance $(\log 3)^2 \mathrm{var}(l_t)$ of the Gaussian model for
$-l_t \log 3$. -/
noncomputable def phenomLogWeightVar (m b V' k : ℝ) (t : ℕ) : ℝ≥0 :=
  ((Real.log 3) ^ 2 * phenomLengthVar m b V' k t).toNNReal
/-- Unfolding formula for `phenomLogWeightVar`. -/
theorem phenomLogWeightVar_def (m b V' k : ℝ) (t : ℕ) :
    phenomLogWeightVar m b V' k t = ((Real.log 3) ^ 2 * phenomLengthVar m b V' k t).toNNReal := by
  rfl
/-- Exact Gaussian expectation $\int e^x \, d\mathcal{N}(\mu_k(t), \sigma_k^2(t)) =
\exp(\mu_k(t) + (\log 3)^2 \mathrm{var}(l_t) / 2)$ on `ProbabilityTheory.gaussianReal`. -/
theorem phenomGaussian_integral_exp {k V_b t₀ lam m b V' : ℝ} {t : ℕ}
    (hvar : 0 ≤ phenomLengthVar m b V' k t) :
    (∫ x, Real.exp x ∂ProbabilityTheory.gaussianReal
        (phenomMean k V_b t₀ lam t) (phenomLogWeightVar m b V' k t)) =
      Real.exp (phenomMean k V_b t₀ lam t +
        (Real.log 3) ^ 2 * phenomLengthVar m b V' k t / 2) := by
  have hmgf := congrFun (ProbabilityTheory.mgf_id_gaussianReal
    (μ := phenomMean k V_b t₀ lam t) (v := phenomLogWeightVar m b V' k t)) 1
  simp only [ProbabilityTheory.mgf, id_eq, one_mul, mul_one, one_pow] at hmgf
  rw [hmgf, phenomLogWeightVar, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hvar)]
/-- Phenomenological log-normal lower bound on $\int e^x \, d\mathcal{N}(\mu_k(t), \sigma_k^2(t))$
for $t \ge 1$ and $0 < t_0 \le 1$. -/
theorem phenomPauliWeight_ge {k V_b t₀ lam m b V' : ℝ}
    (hk : 0 ≤ k) (hVb : 0 ≤ V_b) (ht₀0 : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hlam : 0 ≤ lam)
    {t : ℕ} (ht : 1 ≤ t) (hvar : 0 ≤ phenomLengthVar m b V' k t) :
    Real.exp (-(k + V_b * (t : ℝ)) *
        ((Real.log 3 / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) + 3 * lam * (t : ℝ)) +
      (Real.log 3) ^ 2 * phenomLengthVar m b V' k t / 2) ≤
      ∫ x, Real.exp x ∂ProbabilityTheory.gaussianReal
        (phenomMean k V_b t₀ lam t) (phenomLogWeightVar m b V' k t) := by
  rw [phenomGaussian_integral_exp hvar]
  exact Real.exp_le_exp.mpr (by linarith [phenomMean_ge_linear_bound hk hVb ht₀0 ht₀1 hlam ht])

/-! ### 2. Global Minimizer, Critical-Point Equation, and Optimal Depth Expansion -/

/-- Continuity of $d \mapsto f_{k,\lambda}(d)$ on $(0, \infty)$. -/
theorem continuousOn_shadowNormLog3Bound (k lam : ℝ) :
    ContinuousOn (shadowNormLog3Bound k lam) (Set.Ioi 0) := by
  have hfn : shadowNormLog3Bound k lam = fun d ↦
      (k + d) * (3 / 4 + Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) +
        d * lam / Real.log 3) := funext (shadowNormLog3Bound_def k lam)
  rw [hfn]
  refine (continuous_const.add continuous_id).continuousOn.mul ((continuousOn_const.add ?_).add
    ((continuous_id.mul continuous_const).div_const _).continuousOn)
  exact ContinuousOn.div
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (ContinuousOn.rpow_const continuousOn_id (fun _ hd ↦ Or.inl (ne_of_gt hd)))
    (fun _ hd ↦ ne_of_gt (Real.rpow_pos_of_pos hd _))
/-- Existence of a global minimizing circuit depth $d^* > 0$ of `shadowNormLog3Bound k lam` on
$(0, \infty)$ for all $k > 0$ and $\lambda > 0$. -/
theorem exists_globalMin_shadowNormLog3Bound {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    ∃ d_star ∈ Set.Ioi (0 : ℝ),
      ∀ d ∈ Set.Ioi (0 : ℝ), shadowNormLog3Bound k lam d_star ≤ shadowNormLog3Bound k lam d := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let M : ℝ := shadowNormLog3Bound k lam 1
  have hM_ge : 3 / 4 * k ≤ M := by
    dsimp [M]; rw [shadowNormLog3Bound_def]
    have h1 : 0 ≤ Real.exp (-decayRateGamma * 1) / (1 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h2 : 0 ≤ 1 * lam / Real.log 3 := div_nonneg (by linarith) (le_of_lt hlog3_pos)
    nlinarith
  let b : ℝ := max 2 ((M + 1) * Real.log 3 / (k * lam))
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C : ℝ := k * Real.exp (-decayRateGamma) / (M + 1)
  have hM1_pos : 0 < M + 1 := by linarith
  have hC_pos : 0 < C := by positivity
  let a : ℝ := min (1 / 2) (C ^ (2 / 3 : ℝ))
  have ha_pos : 0 < a := lt_min (by norm_num) (Real.rpow_pos_of_pos hC_pos _)
  have ha_lt1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨d_star, hd_star_mem, hd_star_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr (le_of_lt (ha_lt1.trans hb_gt1))⟩
      ((continuousOn_shadowNormLog3Bound k lam).mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1)
  refine ⟨d_star, lt_of_lt_of_le ha_pos hd_star_mem.1, fun d hd ↦ ?_⟩
  by_cases hmem : d ∈ Set.Icc a b
  · exact hd_star_min hmem
  · refine (hd_star_min ⟨le_of_lt ha_lt1, le_of_lt hb_gt1⟩).trans ?_
    have hd_pos : 0 < d := hd
    have hrpow_pos : 0 < d ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
    have hdlam : 0 ≤ d * lam / Real.log 3 := div_nonneg (by positivity) (le_of_lt hlog3_pos)
    have hexpr : 0 ≤ Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) := by positivity
    change M ≤ shadowNormLog3Bound k lam d; rw [shadowNormLog3Bound_def]
    rcases lt_or_ge d a with hda | hda
    · have h_exp_ge : Real.exp (-decayRateGamma) ≤ Real.exp (-decayRateGamma * d) :=
        Real.exp_le_exp.mpr (by nlinarith [decayRateGamma_pos, lt_trans hda ha_lt1])
      have h_rpow_le : d ^ (3 / 2 : ℝ) ≤ C := (Real.rpow_le_rpow (le_of_lt hd_pos)
        (le_trans (le_of_lt hda) (min_le_right _ _)) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul (le_of_lt hC_pos)]; norm_num)
      have h_div_ge := mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) h_exp_ge hrpow_pos h_rpow_le) (le_of_lt hk)
      have hC_eq : k * (Real.exp (-decayRateGamma) / C) = M + 1 := by
        dsimp [C]
        field_simp [ne_of_gt hk, ne_of_gt (Real.exp_pos (-decayRateGamma)), ne_of_gt hM1_pos]
      nlinarith
    · have hbd : b < d := by by_contra hle; exact hmem ⟨hda, not_lt.mp hle⟩
      have hb2 : (M + 1) * Real.log 3 ≤ d * (k * lam) :=
        (div_le_iff₀ (by positivity)).mp (le_trans (le_max_right _ _) (le_of_lt hbd))
      have hmul_ge : M + 1 ≤ k * (d * lam / Real.log 3) := by
        rw [← mul_div_assoc, le_div_iff₀ hlog3_pos]; linarith
      nlinarith
/-- Derivative of `shadowNormLog3Bound k lam` at any circuit depth $d > 0$. -/
theorem hasDerivAt_shadowNormLog3Bound (k lam : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (shadowNormLog3Bound k lam)
      (3 / 4 + (k + 2 * d) * lam / Real.log 3 -
        Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) *
          ((k + d) * (decayRateGamma + 3 / (2 * d)) - 1)) d := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hrpow_ne : d ^ (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hd _)
  have hkd : HasDerivAt (fun x : ℝ ↦ k + x) (0 + 1) d :=
    (hasDerivAt_const d k).add (hasDerivAt_id' d)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-decayRateGamma * x))
      (Real.exp (-decayRateGamma * d) * (-decayRateGamma * 1)) d :=
    ((hasDerivAt_id' d).const_mul (-decayRateGamma)).exp
  have hrpow := Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hd_ne)
  have hquot : HasDerivAt (fun x : ℝ ↦ Real.exp (-decayRateGamma * x) / x ^ (3 / 2 : ℝ))
      (-(Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) *
        (decayRateGamma + 3 / (2 * d)))) d := by
    convert hexp.div hrpow hrpow_ne using 1
    have hrpow_split : d ^ ((3 / 2 : ℝ) - 1) * d = d ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.rpow_add_one hd_ne]; congr 1; ring
    set E := Real.exp (-decayRateGamma * d); set P := d ^ (3 / 2 : ℝ)
    set Q := d ^ ((3 / 2 : ℝ) - 1)
    have hP_ne : P ≠ 0 := hrpow_ne
    field_simp [hd_ne, hP_ne]; rw [← hrpow_split]; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ x * lam / Real.log 3) (1 * lam / Real.log 3) d :=
    ((hasDerivAt_id' d).mul_const lam).div_const (Real.log 3)
  have hinner : HasDerivAt
      (fun x : ℝ ↦ 3 / 4 + Real.exp (-decayRateGamma * x) / x ^ (3 / 2 : ℝ) +
        x * lam / Real.log 3)
      (0 + -(Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) *
        (decayRateGamma + 3 / (2 * d))) + 1 * lam / Real.log 3) d :=
    ((hasDerivAt_const d (3 / 4 : ℝ)).add hquot).add hlin
  have hfn : shadowNormLog3Bound k lam = fun x ↦
      (k + x) * (3 / 4 + Real.exp (-decayRateGamma * x) / x ^ (3 / 2 : ℝ) +
        x * lam / Real.log 3) := funext (shadowNormLog3Bound_def k lam)
  rw [hfn]; convert hkd.mul hinner using 1; ring
/-- Fermat critical-point identity for any global minimizer $d^* > 0$ of `shadowNormLog3Bound`. -/
theorem criticalPoint_shadowNormLog3Bound {k lam d_star : ℝ} (hd_star : 0 < d_star)
    (hmin : ∀ d ∈ Set.Ioi (0 : ℝ),
      shadowNormLog3Bound k lam d_star ≤ shadowNormLog3Bound k lam d) :
    Real.exp (-decayRateGamma * d_star) / d_star ^ (3 / 2 : ℝ) *
        ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) =
      3 / 4 + (k + 2 * d_star) * lam / Real.log 3 := by
  have hminOn : IsMinOn (shadowNormLog3Bound k lam) (Set.Ioi 0) d_star := hmin
  have hzero := (hminOn.isLocalMin (isOpen_Ioi.mem_nhds hd_star)).deriv_eq_zero
  rw [(hasDerivAt_shadowNormLog3Bound k lam hd_star).deriv] at hzero; linarith
/-- Explicit numerical bound $1 / \gamma < 3$ on the inverse relaxation rate. -/
theorem inv_decayRateGamma_lt_three : 1 / decayRateGamma < 3 := by
  rw [div_lt_iff₀ decayRateGamma_pos]
  have hexp_inv : (5 / 6 : ℝ) * Real.exp (1 / 6) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) by
      linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add, show (-1 / 6 : ℝ) + 1 / 6 = 0 by ring, Real.exp_zero])
  have hlog_lt : (1 / 6 : ℝ) < Real.log (5 / 4) := by
    rw [← Real.log_exp (1 / 6 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  rw [decayRateGamma_def]; linarith
/-- Leading-order optimal circuit depth $d^*_{\mathrm{lead}}(k, \lambda) =
\frac{1}{\gamma} \log \frac{k}{3 \log 3 + 4 k \lambda}$. -/
noncomputable def optimalDepthLeading (k lam : ℝ) : ℝ :=
  (1 / decayRateGamma) * Real.log (k / (3 * Real.log 3 + 4 * k * lam))
/-- Unfolding formula for `optimalDepthLeading`. -/
theorem optimalDepthLeading_def (k lam : ℝ) :
    optimalDepthLeading k lam =
      (1 / decayRateGamma) * Real.log (k / (3 * Real.log 3 + 4 * k * lam)) := by rfl
/-- Exact-to-all-orders decomposition of any global minimizer $d^* > 0$ of
`shadowNormLog3Bound k lam` (for $k \ge 1/\gamma$ and $\lambda \ge 0$) into `optimalDepthLeading`
plus an explicit logarithmic subleading correction. -/
theorem optimalDepth_eq_leading_add_subleading {k lam d_star : ℝ}
    (hd_star : 0 < d_star) (hk_gamma : 1 / decayRateGamma ≤ k) (hlam : 0 ≤ lam)
    (hmin : ∀ d ∈ Set.Ioi (0 : ℝ),
      shadowNormLog3Bound k lam d_star ≤ shadowNormLog3Bound k lam d) :
    d_star = optimalDepthLeading k lam +
      (1 / decayRateGamma) * Real.log
        ((4 * Real.log 3 * d_star ^ (-3 / 2 : ℝ) *
            ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k) *
          ((3 * Real.log 3 + 4 * k * lam) / (3 * Real.log 3 + 4 * (k + 2 * d_star) * lam))) := by
  have hg : 0 < decayRateGamma := decayRateGamma_pos
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hk_gamma
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcrit := criticalPoint_shadowNormLog3Bound hd_star hmin
  have hk_mul : 1 ≤ k * decayRateGamma := (div_le_iff₀ hg).mp hk_gamma
  have hfac_pos : 0 < (k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1 := by
    nlinarith [show 0 < 3 / (2 * d_star) by positivity]
  have hrpow_pos : 0 < d_star ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hd_star _
  have hrpow32_pos : 0 < d_star ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hd_star _
  have hexp_eq : Real.exp (decayRateGamma * d_star) =
      (k / (3 * Real.log 3 + 4 * k * lam)) *
        ((4 * Real.log 3 * d_star ^ (-3 / 2 : ℝ) *
            ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k) *
          ((3 * Real.log 3 + 4 * k * lam) / (3 * Real.log 3 + 4 * (k + 2 * d_star) * lam))) := by
    rw [show Real.exp (-decayRateGamma * d_star) = (Real.exp (decayRateGamma * d_star))⁻¹ by
      rw [neg_mul, Real.exp_neg]] at hcrit
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hd_star)]
    field_simp [ne_of_gt hk, ne_of_gt hlog3, show 3 * Real.log 3 + 4 * k * lam ≠ 0 by positivity,
      show 3 * Real.log 3 + 4 * (k + 2 * d_star) * lam ≠ 0 by positivity, ne_of_gt hrpow32_pos,
      ne_of_gt (Real.exp_pos (decayRateGamma * d_star))] at hcrit ⊢
    linarith
  have hlog := congrArg Real.log hexp_eq
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity)] at hlog
  unfold optimalDepthLeading; rw [← mul_add, ← hlog]; field_simp [ne_of_gt hg]
/-- Strict decrease of `optimalDepthLeading k` with respect to noise strength $\lambda \ge 0$. -/
theorem optimalDepthLeading_strictAnti_lam {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (optimalDepthLeading k) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hlt; unfold optimalDepthLeading
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ lam₁ := Set.mem_Ici.mp hlam₁
  have hden1 : 0 < 3 * Real.log 3 + 4 * k * lam₁ := by positivity
  have hden_lt : 3 * Real.log 3 + 4 * k * lam₁ < 3 * Real.log 3 + 4 * k * lam₂ := by nlinarith
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hk (lt_trans hden1 hden_lt))
      (div_lt_div_of_pos_left hk hden1 hden_lt)) (one_div_pos.mpr decayRateGamma_pos)
/-- Weak-noise first-order Taylor expansion of `optimalDepthLeading` in $k \lambda$ with explicit
quadratic remainder bound $|R| \le \frac{1}{2}\left(\frac{4 k \lambda}{3 \log 3}\right)^2$. -/
theorem optimalDepthLeading_taylor {k lam : ℝ} (hk : 0 < k) (hlam : 0 ≤ lam) :
    ∃ R : ℝ,
      optimalDepthLeading k lam =
        (1 / decayRateGamma) * (Real.log (k / (3 * Real.log 3)) -
          4 * k * lam / (3 * Real.log 3) + R) ∧
      |R| ≤ (1 / 2) * (4 * k * lam / (3 * Real.log 3)) ^ 2 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3log3_pos : 0 < 3 * Real.log 3 := by positivity
  set x : ℝ := 4 * k * lam / (3 * Real.log 3); have hx : 0 ≤ x := by positivity
  refine ⟨-Real.log (1 + x) + x, ?_, ?_⟩
  · unfold optimalDepthLeading; congr 1
    have hdiv : k / (3 * Real.log 3 + 4 * k * lam) = (k / (3 * Real.log 3)) / (1 + x) := by
      dsimp [x]
      field_simp [ne_of_gt h3log3_pos, show 3 * Real.log 3 + 4 * k * lam ≠ 0 by positivity]
    rw [hdiv, Real.log_div (by positivity) (by positivity)]; ring
  · have hupper : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]
    have hlower : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
      let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
      have hg0 : g 0 = 0 := by simp [g]
      have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
        have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) (0 + 1) t :=
          (hasDerivAt_const t 1).add (hasDerivAt_id' t)
        have h3 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2)
            (1 - ((2 : ℕ) * t ^ (2 - 1) * 1) / 2) t :=
          (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)
        convert (h1.log ht1).sub h3 using 1; push_cast; field_simp [ht1]; ring
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
            rw [(hderiv t (interior_subset ht)).deriv]; positivity)
      have hle : g 0 ≤ g x := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
      rw [hg0] at hle; dsimp only [g] at hle; linarith
    rw [abs_of_nonneg (by linarith)]; linarith

/-! ### 3. Literal Parenthesization of Phenomenological Appendix D.2 Bound (`main.tex:857`) -/

/-- Strict lower bound `1 < Real.log 3`, since `Real.exp 1 < 2.7182818286 < 3`. -/
theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))

/-- Literal parenthesization of Appendix D.2 (`main.tex:857`): under the hypotheses of
`phenomPauliWeight_ge` plus `0 ≤ V'`, the variant with numerator
`((Real.log 3)^2 * (m*k + b) * (1 - Real.exp (-t)) + V' * t) / 2` also lower-bounds the
phenomenological log-normal Gaussian expectation. -/
theorem phenomPauliWeight_ge_literal_eq44 {k V_b t₀ lam m b V' : ℝ}
    (hk : 0 ≤ k) (hVb : 0 ≤ V_b) (ht₀0 : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hlam : 0 ≤ lam)
    {t : ℕ} (ht : 1 ≤ t) (hvar : 0 ≤ phenomLengthVar m b V' k t) (hV' : 0 ≤ V') :
    Real.exp (-(k + V_b * (t : ℝ)) *
        ((Real.log 3 / 4) * (3 + Real.exp (-(t : ℝ) / t₀)) + 3 * lam * (t : ℝ)) +
      ((Real.log 3) ^ 2 * (m * k + b) * (1 - Real.exp (-(t : ℝ))) + V' * (t : ℝ)) / 2) ≤
      ∫ x, Real.exp x ∂ProbabilityTheory.gaussianReal
        (phenomMean k V_b t₀ lam t) (phenomLogWeightVar m b V' k t) := by
  have hsq : 1 ≤ (Real.log 3) ^ 2 := by nlinarith [one_lt_log_three]
  have hvt : V' * (t : ℝ) ≤ (Real.log 3) ^ 2 * (V' * (t : ℝ)) :=
    le_mul_of_one_le_left (mul_nonneg hV' (Nat.cast_nonneg t)) hsq
  exact (Real.exp_le_exp.mpr (by rw [phenomLengthVar_def]; linarith)).trans
    (phenomPauliWeight_ge hk hVb ht₀0 ht₀1 hlam ht hvar)

/-! ### 4. Global Minimizer for `0 ≤ lam` and Explicit $d^*$-Free Subleading Bounds -/

/-- Existence of a global minimizing circuit depth $d^* > 0$ of `shadowNormLog3Bound k lam` on
$(0, \infty)$ for all $k > 0$ and $\lambda \ge 0$ (including noiseless $\lambda = 0$). -/
theorem exists_globalMin_shadowNormLog3Bound_of_nonneg {k lam : ℝ} (hk : 0 < k) (hlam : 0 ≤ lam) :
    ∃ d_star ∈ Set.Ioi (0 : ℝ),
      ∀ d ∈ Set.Ioi (0 : ℝ), shadowNormLog3Bound k lam d_star ≤ shadowNormLog3Bound k lam d := by
  let M : ℝ := shadowNormLog3Bound k lam 1
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM1_pos : 0 < M + 1 := by
    dsimp [M]; rw [shadowNormLog3Bound_def]
    have h1 : 0 ≤ Real.exp (-decayRateGamma * 1) / (1 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h2 : 0 ≤ 1 * lam / Real.log 3 := div_nonneg (by positivity) (le_of_lt hlog3_pos)
    nlinarith
  let b : ℝ := max 2 (4 / 3 * (M + 1)); let C : ℝ := k * Real.exp (-decayRateGamma) / (M + 1)
  let a : ℝ := min (1 / 2) (C ^ (2 / 3 : ℝ)); have hC_pos : 0 < C := by positivity
  have ha_pos : 0 < a := lt_min (by norm_num) (Real.rpow_pos_of_pos hC_pos _)
  have ha_lt1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨d_star, hd_star_mem, hd_star_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr (le_of_lt (ha_lt1.trans hb_gt1))⟩
      ((continuousOn_shadowNormLog3Bound k lam).mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1)
  refine ⟨d_star, lt_of_lt_of_le ha_pos hd_star_mem.1, fun d hd ↦ ?_⟩
  by_cases hmem : d ∈ Set.Icc a b
  · exact hd_star_min hmem
  · refine (hd_star_min ⟨le_of_lt ha_lt1, le_of_lt hb_gt1⟩).trans ?_
    have hd_pos : 0 < d := hd
    have hrpow_pos : 0 < d ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
    have hdlam : 0 ≤ d * lam / Real.log 3 := div_nonneg (by positivity) (le_of_lt hlog3_pos)
    have hexpr : 0 ≤ Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) := by positivity
    change M ≤ shadowNormLog3Bound k lam d; rw [shadowNormLog3Bound_def]
    rcases lt_or_ge d a with hda | hda
    · have h_exp_ge : Real.exp (-decayRateGamma) ≤ Real.exp (-decayRateGamma * d) :=
        Real.exp_le_exp.mpr (by nlinarith [decayRateGamma_pos, lt_trans hda ha_lt1])
      have h_rpow_le : d ^ (3 / 2 : ℝ) ≤ C := (Real.rpow_le_rpow (le_of_lt hd_pos)
        (le_trans (le_of_lt hda) (min_le_right _ _)) (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul (le_of_lt hC_pos)]; norm_num)
      have h_div_ge := mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) h_exp_ge hrpow_pos h_rpow_le) (le_of_lt hk)
      have hC_eq : k * (Real.exp (-decayRateGamma) / C) = M + 1 := by
        have h1 := ne_of_gt hk; have h2 := ne_of_gt (Real.exp_pos (-decayRateGamma))
        have h3 := ne_of_gt hM1_pos; dsimp [C]; field_simp [h1, h2, h3]
      have hM1 : M + 1 ≤ k * (Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ)) := by
        linarith [h_div_ge, hC_eq]
      nlinarith
    · have hb2 : 4 / 3 * (M + 1) ≤ d :=
        le_trans (le_max_right _ _) (le_of_lt (by by_contra hle; exact hmem ⟨hda, not_lt.mp hle⟩))
      nlinarith

/-- Explicit $d^*$-free upper bound function on optimal circuit depth. -/
noncomputable def optimalDepthUpperBound (k lam : ℝ) : ℝ :=
  max 1 (optimalDepthLeading k lam +
    (1 / decayRateGamma) * Real.log (4 * Real.log 3 * (decayRateGamma + 3 / 2) * (1 + 1 / k)))
/-- Unfolding formula for `optimalDepthUpperBound`. -/
theorem optimalDepthUpperBound_def (k lam : ℝ) :
    optimalDepthUpperBound k lam = max 1 (optimalDepthLeading k lam +
      (1 / decayRateGamma) *
        Real.log (4 * Real.log 3 * (decayRateGamma + 3 / 2) * (1 + 1 / k))) := by rfl
/-- Explicit $d^*$-free two-sided bounds on any global minimizer $d^* > 0$ of
`shadowNormLog3Bound k lam` for $k \ge 2/\gamma$ and $\lambda \ge 0$, proving that the
subleading correction to `optimalDepthLeading k lam` is $O(\log \log k)$. -/
theorem optimalDepth_bounds_free_of_minimizer {k lam d_star : ℝ}
    (hd_star : 0 < d_star) (hk_gamma : 2 / decayRateGamma ≤ k) (hlam : 0 ≤ lam)
    (hmin : ∀ d ∈ Set.Ioi (0 : ℝ),
      shadowNormLog3Bound k lam d_star ≤ shadowNormLog3Bound k lam d) :
    d_star ≤ optimalDepthUpperBound k lam ∧
    optimalDepthLeading k lam - (1 / decayRateGamma) * Real.log
        ((optimalDepthUpperBound k lam) ^ (3 / 2 : ℝ) *
          (3 * Real.log 3 + 4 * (k + 2 * optimalDepthUpperBound k lam) * lam) /
          (2 * decayRateGamma * Real.log 3 * (3 * Real.log 3 + 4 * k * lam))) ≤
      d_star := by
  have hg := decayRateGamma_pos
  have hk_gamma1 : 1 / decayRateGamma ≤ k :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hg)) hk_gamma
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hk_gamma1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdecomp := optimalDepth_eq_leading_add_subleading hd_star hk_gamma1 hlam hmin
  have hkmul2 : 2 ≤ k * decayRateGamma := (div_le_iff₀ hg).mp hk_gamma
  have hbr_pos : 0 < (k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1 := by
    nlinarith [show 0 < 3 / (2 * d_star) by positivity]
  have hrpow_pos : 0 < d_star ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hd_star _
  have hrpow_neg_eq : d_star ^ (-3 / 2 : ℝ) = (d_star ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hd_star)]
  have hub : d_star ≤ optimalDepthUpperBound k lam := by
    by_cases hd1 : d_star ≤ 1
    · exact hd1.trans (le_max_left _ _)
    · have hd_gt1 : 1 < d_star := not_le.mp hd1
      have hdpow1 : 1 ≤ d_star ^ (3 / 2 : ℝ) := Real.one_le_rpow (le_of_lt hd_gt1) (by norm_num)
      have hdpow_d : d_star ≤ d_star ^ (3 / 2 : ℝ) := (Real.rpow_one d_star).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hd_gt1) (by norm_num))
      have h1 : d_star ^ (-3 / 2 : ℝ) * (k + d_star) ≤ k + 1 := by
        rw [hrpow_neg_eq, inv_mul_le_iff₀ (lt_of_lt_of_le (by norm_num) hdpow1)]; nlinarith
      have h32d : 3 / (2 * d_star) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsub : d_star ^ (-3 / 2 : ℝ) *
          ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) ≤
          (k + 1) * (decayRateGamma + 3 / 2) := by
        have ha : (k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1 ≤
            (k + d_star) * (decayRateGamma + 3 / 2) := by
          nlinarith [show 0 ≤ k + d_star by positivity]
        calc d_star ^ (-3 / 2 : ℝ) * ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1)
            ≤ d_star ^ (-3 / 2 : ℝ) * (k + d_star) * (decayRateGamma + 3 / 2) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha (by positivity)
          _ ≤ (k + 1) * (decayRateGamma + 3 / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have hfac_ub : 4 * Real.log 3 * d_star ^ (-3 / 2 : ℝ) *
            ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k ≤
          4 * Real.log 3 * (decayRateGamma + 3 / 2) * (1 + 1 / k) := by
        have h3 : 4 * Real.log 3 * ((k + 1) * (decayRateGamma + 3 / 2)) / k =
            4 * Real.log 3 * (decayRateGamma + 3 / 2) * (1 + 1 / k) := by field_simp [ne_of_gt hk]
        rw [← h3, mul_assoc (4 * Real.log 3)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub (by positivity)) (le_of_lt hk)
      have hlam_le : (3 * Real.log 3 + 4 * k * lam) /
          (3 * Real.log 3 + 4 * (k + 2 * d_star) * lam) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith) (by positivity)
      have hlog_le := Real.log_le_log (by positivity)
        ((mul_le_of_le_one_right (by positivity) hlam_le).trans hfac_ub)
      have hmul_le := mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr (le_of_lt hg))
      exact le_trans (by linarith [hdecomp]) (le_max_right _ _)
  refine ⟨hub, ?_⟩
  set U : ℝ := optimalDepthUpperBound k lam
  have hU_pos : 0 < U := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hU32_pos : 0 < U ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hU_pos _
  have hrpow_inv_ge : (U ^ (3 / 2 : ℝ))⁻¹ ≤ d_star ^ (-3 / 2 : ℝ) := by
    rw [hrpow_neg_eq]; exact inv_anti₀ (Real.rpow_pos_of_pos hd_star _)
      (Real.rpow_le_rpow (le_of_lt hd_star) hub (by norm_num))
  have hfac_lb : decayRateGamma / 2 ≤
      ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k := by
    rw [le_div_iff₀ hk]; nlinarith [show 0 < 3 / (2 * d_star) by positivity]
  have hA_lb : 2 * decayRateGamma * Real.log 3 / U ^ (3 / 2 : ℝ) ≤
      4 * Real.log 3 * d_star ^ (-3 / 2 : ℝ) *
        ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k := by
    calc 2 * decayRateGamma * Real.log 3 / U ^ (3 / 2 : ℝ)
        = 4 * Real.log 3 * (U ^ (3 / 2 : ℝ))⁻¹ * (decayRateGamma / 2) := by ring
      _ ≤ 4 * Real.log 3 * d_star ^ (-3 / 2 : ℝ) *
          (((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_inv_ge (by positivity)) hfac_lb
            (by positivity) (by positivity)
      _ = _ := by ring
  have hlam_ge : (3 * Real.log 3 + 4 * k * lam) / (3 * Real.log 3 + 4 * (k + 2 * U) * lam) ≤
      (3 * Real.log 3 + 4 * k * lam) / (3 * Real.log 3 + 4 * (k + 2 * d_star) * lam) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hcomb_lb :
      (2 * decayRateGamma * Real.log 3 * (3 * Real.log 3 + 4 * k * lam)) /
          (U ^ (3 / 2 : ℝ) * (3 * Real.log 3 + 4 * (k + 2 * U) * lam)) ≤
        (4 * Real.log 3 * d_star ^ (-3 / 2 : ℝ) *
            ((k + d_star) * (decayRateGamma + 3 / (2 * d_star)) - 1) / k) *
          ((3 * Real.log 3 + 4 * k * lam) / (3 * Real.log 3 + 4 * (k + 2 * d_star) * lam)) := by
    rw [show (2 * decayRateGamma * Real.log 3 * (3 * Real.log 3 + 4 * k * lam)) /
          (U ^ (3 / 2 : ℝ) * (3 * Real.log 3 + 4 * (k + 2 * U) * lam)) =
        (2 * decayRateGamma * Real.log 3 / U ^ (3 / 2 : ℝ)) *
          ((3 * Real.log 3 + 4 * k * lam) / (3 * Real.log 3 + 4 * (k + 2 * U) * lam)) by
      have hden_ne : 3 * Real.log 3 + 4 * (k + 2 * U) * lam ≠ 0 := by positivity
      field_simp [ne_of_gt hU32_pos, hden_ne]]
    exact mul_le_mul hA_lb hlam_ge (by positivity) (by positivity)
  have hlog_ge := Real.log_le_log (by positivity) hcomb_lb
  rw [show Real.log ((2 * decayRateGamma * Real.log 3 * (3 * Real.log 3 + 4 * k * lam)) /
        (U ^ (3 / 2 : ℝ) * (3 * Real.log 3 + 4 * (k + 2 * U) * lam))) =
      -Real.log (U ^ (3 / 2 : ℝ) * (3 * Real.log 3 + 4 * (k + 2 * U) * lam) /
        (2 * decayRateGamma * Real.log 3 * (3 * Real.log 3 + 4 * k * lam))) by
    rw [← Real.log_inv, inv_div]] at hlog_ge
  have hmul_ge := mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr (le_of_lt hg))
  linarith [hdecomp]

end Papers.arxiv_2402_17911
