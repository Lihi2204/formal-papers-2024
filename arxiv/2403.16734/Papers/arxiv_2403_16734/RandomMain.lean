module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.GaussianSmin
public import Papers.arxiv_2403_16734.NonlinearTail

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Convergence Theorem for Random `AAA` (`arXiv:2403.16734v1`, Lemma 4.11(2) & Thm 4.12(2))

Formalization of `Lemma 4.11` Part 2 (`\label{eq:sig_rs_2}`) and `Theorem 4.12` Part 2
(`\label{thm:main}`, `\label{eq:rand}`) for the random Gaussian `AAA` method of Ye, Lin, Chang,
and Zhang (`arXiv:2403.16734v1`), proved unconditionally under standard Lean axioms using the
Wishart smallest-eigenvalue tail and Gaussian Lipschitz operator-norm bounds in `GaussianSmin.lean`.

## Main declarations

* `Papers.arxiv_2403_16734.random_jacErr_n_step_det_bound_of_halving`: geometric-decay bound
  removing the `√n` factor from `random_jacErr_n_step_det_bound` under iterate halving.
* `Papers.arxiv_2403_16734.random_jacErr_n_step_high_prob_uncond`: unconditional `Lemma 4.11`
  Part 2 bound retaining the `√n` factor without initialization hypotheses.
* `Papers.arxiv_2403_16734.random_jacErr_n_step_high_prob`: `Lemma 4.11` Part 2
  (`\label{eq:sig_rs_2}`) under the standing initialization hypothesis `hInit` for all `n ≥ 1`.
* `Papers.arxiv_2403_16734.random_n_step_super_quadratic`: `Theorem 4.12` Part 2
  (`\label{thm:main}`, `\label{eq:rand}`), establishing the `1 - 2 δ` super quadratic bound for
  all `n ≥ 1` and `k ≥ 0` with `c₁ = 8`.
* `Papers.arxiv_2403_16734.random_n_step_super_quadratic_rate_tendsto`: decay of the random
  super quadratic rate factor (`Remark 4.13`) and sure convergence under `hInit`.
* `Papers.arxiv_2403_16734.random_n_step_super_quadratic_in_prob`: high-probability super
  quadratic ratio bound (`Remark 4.13`).
* `Papers.arxiv_2403_16734.lemma48_frobenius_sum_counterexample`: counterexample to the
  unweighted Frobenius-to-sum inequality at `main.tex:1085`.
* `Papers.«arxiv-2403.16734».exists_nontrivial_random_aaa_witness`: joint satisfiability witness
  on a non-degenerate nonlinear equation in `ℝ²` (`δ = 1 / 4`, `1 - 2 δ = 1 / 2`).

## Source correspondence

* `main.tex`:
  * `\label{eq:sig_rs_2}` (`main.tex:997`--`1001`, `1076`--`1104`):
    `random_jacErr_n_step_high_prob_uncond`, `random_jacErr_n_step_high_prob`,
    `lemma48_frobenius_sum_counterexample`.
  * `\label{thm:main}`, `\label{eq:rand}` (`main.tex:1123`--`1131`, `1169`--`1188`):
    `random_n_step_super_quadratic`, `random_n_step_super_quadratic_rate_tendsto`,
    `random_n_step_super_quadratic_in_prob`.

## Formalization notes

* Replacing the literally false `ε √n` scaling of `Appendix Lemma A.1` (`\label{lem:gauss_inv}`,
  refuted by `gauss_inv_sqrt_n_counterexample`) with `stdGaussianMatrix_minSingularValue_le_tail`
  and `gaussBlockMatrix_inv_and_opNorm_high_prob` removes the dimension threshold `n ≥ n_0` and
  gives explicit constant `c₁ = 8 > 1` for all `n ≥ 1`.
* The proof step at `main.tex:1085` omits a `√n` factor (`lemma48_frobenius_sum_counterexample`);
  under the standing initialization condition `hInit` (`c (σ_0 + 4 M r_0) ≤ 1/3`), geometric
  halving `r_{t+1} ≤ r_t / 2` absorbs `√n` into a constant factor (`4 / √3 ≤ 5 / 2`), recovering
  the exact `n + 4 log(2 n / δ)` scaling of `\label{eq:sig_rs_2}` and `\label{eq:rand}`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

section RandomMain

variable {n : ℕ}

private lemma one_le_cast_of_nonempty_r [Nonempty (Fin n)] : (1 : ℝ) ≤ n := by
  have h := Fintype.card_pos (α := Fin n); rw [Fintype.card_fin] at h; exact Nat.one_le_cast.mpr h

private lemma invJacNorm_nonneg_r (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ invJacNorm A := by
  rw [invJacNorm_def]; exact opNorm_nonneg _

private lemma jacErrNorm_nonneg_r (B J : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ jacErrNorm B J := by
  rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _

private lemma errRadius_nonneg_r (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ errRadius x y := by
  rw [errRadius_def]; exact norm_nonneg _

private lemma geom_sum_quarter_le (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
  norm_num; linarith

private lemma geom_sum_half_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  norm_num; linarith

private lemma sqrt_two_mul_le_quarter_add_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (2 * a * b) ≤ a / 4 + 2 * b := by
  have hsq : 2 * a * b ≤ (a / 4 + 2 * b) ^ 2 := by nlinarith [sq_nonneg (a / 4 - 2 * b)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma conditioning_factor_base_le [Nonempty (Fin n)]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Real.sqrt n * (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))) ≤
      (9 / 4 : ℝ) * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) := by
  have hn1 : (1 : ℝ) ≤ n := one_le_cast_of_nonempty_r
  have h2d_gt : (1 : ℝ) < 2 / δ := by rw [one_lt_div hδ₀]; linarith
  have hlog_nn : 0 ≤ Real.log (2 / δ) := (Real.log_pos h2d_gt).le
  have hlog_mono : Real.log (2 / δ) ≤ Real.log (2 * (n : ℝ) / δ) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ hδ₀ hδ₀]
    nlinarith
  have hsqrt_mul : Real.sqrt n * (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))) =
      2 * (n : ℝ) + Real.sqrt (2 * (n : ℝ) * Real.log (2 / δ)) := by
    rw [mul_add, mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg n),
      ← Real.sqrt_mul (Nat.cast_nonneg n), show (n : ℝ) * (2 * Real.log (2 / δ)) =
        2 * (n : ℝ) * Real.log (2 / δ) by ring]
  rw [hsqrt_mul]
  have h2 := sqrt_two_mul_le_quarter_add_two (Nat.cast_nonneg n) hlog_nn
  linarith

private lemma conditioning_factor_le [Nonempty (Fin n)] {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (5 / 2 : ℝ) * (2 * Real.exp 1 * Real.sqrt n / δ) *
        (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))) ≤
      4 * (8 : ℝ) * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) := by
  have hn1 : (1 : ℝ) ≤ n := one_le_cast_of_nonempty_r
  have h2nd_gt : (1 : ℝ) < 2 * (n : ℝ) / δ := by rw [one_lt_div hδ₀]; linarith
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / δ) := (Real.log_pos h2nd_gt).le
  have hbase := conditioning_factor_base_le (n := n) hδ₀ hδ₁
  have hexp : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hcoef : (5 / 2 : ℝ) * (2 * Real.exp 1) * (9 / 4) ≤ 32 := by linarith
  have hlhs_eq : (5 / 2 : ℝ) * (2 * Real.exp 1 * Real.sqrt n / δ) *
      (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))) =
      ((5 / 2 : ℝ) * (2 * Real.exp 1) * δ⁻¹) *
        (Real.sqrt n * (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ)))) := by ring
  rw [hlhs_eq]
  calc ((5 / 2 : ℝ) * (2 * Real.exp 1) * δ⁻¹) *
        (Real.sqrt n * (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))))
      ≤ ((5 / 2 : ℝ) * (2 * Real.exp 1) * δ⁻¹) *
          ((9 / 4 : ℝ) * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = ((5 / 2 : ℝ) * (2 * Real.exp 1) * (9 / 4)) *
          (δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) := by ring
    _ ≤ 32 * (δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 4 * (8 : ℝ) * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) := by ring

private lemma conditioning_factor_uncond_le [Nonempty (Fin n)]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (2 * Real.exp 1 * Real.sqrt n / δ) *
        (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))) ≤
      4 * (4 : ℝ) * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) := by
  have hn1 : (1 : ℝ) ≤ n := one_le_cast_of_nonempty_r
  have h2nd_gt : (1 : ℝ) < 2 * (n : ℝ) / δ := by rw [one_lt_div hδ₀]; linarith
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / δ) := (Real.log_pos h2nd_gt).le
  have hbase := conditioning_factor_base_le (n := n) hδ₀ hδ₁
  have hexp : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hcoef : (2 * Real.exp 1) * (9 / 4) ≤ 16 := by linarith
  have hlhs_eq : (2 * Real.exp 1 * Real.sqrt n / δ) *
      (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))) =
      (2 * Real.exp 1 * δ⁻¹) *
        (Real.sqrt n * (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ)))) := by ring
  rw [hlhs_eq]
  calc (2 * Real.exp 1 * δ⁻¹) *
        (Real.sqrt n * (2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))))
      ≤ (2 * Real.exp 1 * δ⁻¹) *
          ((9 / 4 : ℝ) * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = ((2 * Real.exp 1) * (9 / 4)) *
          (δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) := by ring
    _ ≤ 16 * (δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 4 * (4 : ℝ) * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) := by ring

private lemma radius_le_pow_half_of_halving
    {r : ℕ → ℝ} (hhalf : ∀ t, r (t + 1) ≤ r t / 2) {a b : ℕ} (hab : a ≤ b) :
    r b ≤ (1 / 2 : ℝ) ^ (b - a) * r a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Nat.succ_sub ham, pow_succ]
    calc r (m + 1) ≤ r m / 2 := hhalf m
      _ ≤ ((1 / 2 : ℝ) ^ (m - a) * r a) / 2 := div_le_div_of_nonneg_right ih zero_le_two
      _ = (1 / 2 : ℝ) ^ (m - a) * (1 / 2 : ℝ) * r a := by ring

private lemma geom_sum_half_Ico_r {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ (t - a) = 2 - 2 * (1 / 2 : ℝ) ^ (b - a) := by
  have hrew : ∑ t ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ (t - a) =
      ∑ u ∈ Finset.range (b - a), (1 / 2 : ℝ) ^ u := by
    refine Finset.sum_nbij' (fun t ↦ t - a) (fun u ↦ a + u)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
      (fun u hu ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hu; omega))
      (fun t ht ↦ by have := Finset.mem_Ico.mp ht; omega)
      (fun u _ ↦ by omega) (fun _ _ ↦ rfl)
  rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

/-- **Deterministic geometric-weighted `Lemma 4.11`, Part 2 bound**: when the iterate error radii
halve (`r_{t+1} ≤ r_t / 2`), `S_k = [s_k, ..., s_{k+n-1}]` has inverse `S_k⁻¹`, and
`‖s_{k+i}‖ ≤ B`, the `√n` factor vanishes and `σ_{k+n} ≤ (5 / 2) opNorm S_k⁻¹ * B * M * r_k`. -/
theorem random_jacErr_n_step_det_bound_of_halving
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hhalf : ∀ t, errRadius (randomAAAIter F J x₀ B₀ ω (t + 1)).1 xStar ≤
      errRadius (randomAAAIter F J x₀ B₀ ω t).1 xStar / 2)
    (Sk : Matrix (Fin n) (Fin n) ℝ)
    (hSk_cols : ∀ i : Fin n, Sk *ᵥ Pi.single i 1 = (ω (k + i.1)).ofLp)
    (hSk_inv : Sk * Sk⁻¹ = 1)
    {B : ℝ} (hB : 0 ≤ B) (hnorm_le : ∀ i : Fin n, ‖ω (k + i.1)‖ ≤ B) :
    let iter := randomAAAIter F J x₀ B₀ ω
    let r := fun t ↦ errRadius (iter t).1 xStar
    let σ := fun t ↦ jacErrNorm (iter t).2 (J xStar)
    σ (k + n) ≤ (5 / 2 : ℝ) * opNorm Sk⁻¹ * B * (M * r k) := by
  intro iter r σ
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ errRadius_nonneg_r _ _
  have hfac : (iter (k + n)).2 - J xStar = (((iter (k + n)).2 - J xStar) * Sk) * Sk⁻¹ := by
    rw [Matrix.mul_assoc, hSk_inv, Matrix.mul_one]
  have hfrob_sq : frobeniusNorm (((iter (k + n)).2 - J xStar) * Sk) ^ 2 ≤
      ((5 / 2 : ℝ) * (M * r k * B)) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_col_sq]
    have hcol : ∀ i : Fin n,
        ‖WithLp.toLp 2 ((((iter (k + n)).2 - J xStar) * Sk) *ᵥ Pi.single i 1)‖ ^ 2 ≤
          4 * (1 / 4 : ℝ) ^ i.1 * (M * r k * B) ^ 2 := fun i ↦ by
      rw [← Matrix.mulVec_mulVec, hSk_cols i]
      have hpast := random_past_direction_bound hLip F x₀ B₀ ω (by omega : k + i.1 < k + n)
      have hr_pow : ∀ t, k ≤ t → r t ≤ (1 / 2 : ℝ) ^ (t - k) * r k := fun t hkt ↦
        radius_le_pow_half_of_halving hhalf hkt
      have hsum_tail : ∑ t ∈ Finset.Ico (k + i.1) (k + n), M * r t ≤
          2 * (1 / 2 : ℝ) ^ i.1 * (M * r k) := by
        have h1 : ∑ t ∈ Finset.Ico (k + i.1) (k + n), M * r t ≤
            ∑ t ∈ Finset.Ico (k + i.1) (k + n), (1 / 2 : ℝ) ^ (t - k) * (M * r k) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hkt : k ≤ t := by have := Finset.mem_Ico.mp ht; omega
          calc M * r t ≤ M * ((1 / 2 : ℝ) ^ (t - k) * r k) :=
                mul_le_mul_of_nonneg_left (hr_pow t hkt) hM
            _ = (1 / 2 : ℝ) ^ (t - k) * (M * r k) := by ring
        have h2 : ∑ t ∈ Finset.Ico (k + i.1) (k + n), (1 / 2 : ℝ) ^ (t - k) * (M * r k) =
            (∑ t ∈ Finset.Ico (k + i.1) (k + n), (1 / 2 : ℝ) ^ (t - k)) * (M * r k) :=
          (Finset.sum_mul _ _ _).symm
        have h3 : ∑ t ∈ Finset.Ico (k + i.1) (k + n), (1 / 2 : ℝ) ^ (t - k) ≤
            2 * (1 / 2 : ℝ) ^ i.1 := by
          have hrew : ∑ t ∈ Finset.Ico (k + i.1) (k + n), (1 / 2 : ℝ) ^ (t - k) =
              (1 / 2 : ℝ) ^ i.1 * ∑ u ∈ Finset.range (n - i.1), (1 / 2 : ℝ) ^ u := by
            have hsub : ∑ t ∈ Finset.Ico (k + i.1) (k + n), (1 / 2 : ℝ) ^ (t - k) =
                ∑ u ∈ Finset.range (n - i.1), (1 / 2 : ℝ) ^ (i.1 + u) := by
              refine Finset.sum_nbij' (fun t ↦ t - (k + i.1)) (fun u ↦ k + i.1 + u)
                (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
                (fun u hu ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hu; omega))
                (fun t ht ↦ by have := Finset.mem_Ico.mp ht; omega)
                (fun u _ ↦ by omega)
                (fun t ht ↦ by have := Finset.mem_Ico.mp ht; congr 1; omega)
            rw [hsub, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [pow_add]
          rw [hrew]
          have hle := geom_sum_half_le_two (n - i.1)
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ i.1 := by positivity
          nlinarith
        exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (mul_nonneg hM (hr_nn k))))
      have hvec_le : ‖WithLp.toLp 2 (((iter (k + n)).2 - J xStar) *ᵥ (ω (k + i.1)).ofLp)‖ ≤
          2 * (1 / 2 : ℝ) ^ i.1 * (M * r k * B) := by
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico (k + i.1) (k + n), M * r t :=
          Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (hr_nn t)
        have hprod := mul_le_mul hsum_tail (hnorm_le i) (norm_nonneg _)
          (by have := hr_nn k; positivity)
        exact hpast.trans (hprod.trans_eq (by ring))
      have hsq : ‖WithLp.toLp 2 (((iter (k + n)).2 - J xStar) *ᵥ (ω (k + i.1)).ofLp)‖ ^ 2 ≤
          (2 * (1 / 2 : ℝ) ^ i.1 * (M * r k * B)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by have := hr_nn k; positivity)]
          exact hvec_le)
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm i.1 2, pow_mul]
      norm_num
    calc ∑ i : Fin n, ‖WithLp.toLp 2 ((((iter (k + n)).2 - J xStar) * Sk) *ᵥ Pi.single i 1)‖ ^ 2
        ≤ ∑ i : Fin n, 4 * (1 / 4 : ℝ) ^ i.1 * (M * r k * B) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcol i
      _ = 4 * (∑ i : Fin n, (1 / 4 : ℝ) ^ i.1) * (M * r k * B) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 4 * (∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i) * (M * r k * B) ^ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ (1 / 4 : ℝ) ^ i)]
      _ ≤ 4 * (4 / 3 : ℝ) * (M * r k * B) ^ 2 := by
          have h1 : ∑ i ∈ Finset.range n, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := geom_sum_quarter_le n
          have h2 : 0 ≤ (M * r k * B) ^ 2 := sq_nonneg _
          nlinarith
      _ ≤ ((5 / 2 : ℝ) * (M * r k * B)) ^ 2 := by
          have h2 : 0 ≤ (M * r k * B) ^ 2 := sq_nonneg _
          nlinarith
  have hfrob_le : frobeniusNorm (((iter (k + n)).2 - J xStar) * Sk) ≤
      (5 / 2 : ℝ) * (M * r k * B) := by
    have hnn1 : 0 ≤ frobeniusNorm (((iter (k + n)).2 - J xStar) * Sk) := frobeniusNorm_nonneg _
    have hnn2 : 0 ≤ (5 / 2 : ℝ) * (M * r k * B) := by have := hr_nn k; positivity
    nlinarith
  dsimp only [σ]; rw [jacErrNorm_def, hfac]
  calc frobeniusNorm ((((iter (k + n)).2 - J xStar) * Sk) * Sk⁻¹)
      ≤ frobeniusNorm (((iter (k + n)).2 - J xStar) * Sk) * opNorm Sk⁻¹ :=
        frobeniusNorm_mul_le_mul_opNorm _ _
    _ ≤ ((5 / 2 : ℝ) * (M * r k * B)) * opNorm Sk⁻¹ :=
        mul_le_mul_of_nonneg_right hfrob_le (opNorm_nonneg _)
    _ = (5 / 2 : ℝ) * opNorm Sk⁻¹ * B * (M * r k) := by ring

/-- **Lemma 4.11, Part 2 (unconditional version without `hInit`)**:
Without assuming `c (σ_0 + 4 M r_0) ≤ 1 / 3`, random Gaussian `AAA` satisfies for all `n ≥ 1`,
`k ≥ 0`, and `0 < δ < 1` with probability at least `1 - δ` that
`σ_{k+n} ≤ 4 * 4 * δ⁻¹ * √n * (n + 4 log(2 n / δ)) * ∑_{t=k}^{k+n-1} M r_t`. -/
theorem random_jacErr_n_step_high_prob_uncond [Nonempty (Fin n)]
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    let iter := randomAAAIter F J x₀ B₀
    let r := fun ω t ↦ errRadius (iter ω t).1 xStar
    let σ := fun ω t ↦ jacErrNorm (iter ω t).2 (J xStar)
    let c₁ : ℝ := 4
    (gaussSeqMeasure n).real {ω |
      σ ω (k + n) ≤
        4 * c₁ * δ⁻¹ * Real.sqrt n * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) *
          ∑ t ∈ Finset.Ico k (k + n), M * r ω t} ≥ 1 - δ := by
  intro iter r σ c₁
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hblock := gaussBlockMatrix_inv_and_opNorm_high_prob (n := n) hδ₀ hδ₁ k
  dsimp only at hblock
  set B : ℝ := 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))
  have hB_nn : 0 ≤ B := by positivity
  have hsub : {ω : ℕ → EuclideanSpace ℝ (Fin n) |
      IsUnit (gaussBlockMatrix k ω) ∧
      opNorm (gaussBlockMatrix k ω)⁻¹ ≤ 2 * Real.exp 1 * Real.sqrt n / δ ∧
      opNorm (gaussBlockMatrix k ω) ≤ B} ⊆
      {ω | σ ω (k + n) ≤
        4 * c₁ * δ⁻¹ * Real.sqrt n * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) *
          ∑ t ∈ Finset.Ico k (k + n), M * r ω t} := by
    intro ω hω
    rcases hω with ⟨hunit, hinv_le, hop_le⟩
    have hcols : ∀ i : Fin n, gaussBlockMatrix k ω *ᵥ Pi.single i 1 = (ω (k + i.1)).ofLp :=
      gaussBlockMatrix_mulVec_single k ω
    have hSk_inv : gaussBlockMatrix k ω * (gaussBlockMatrix k ω)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have hnorm_le : ∀ i : Fin n, ‖ω (k + i.1)‖ ≤ B := fun i ↦ by
      have hvec : ω (k + i.1) =
          WithLp.toLp 2 (gaussBlockMatrix k ω *ᵥ (stdBasisVec i).ofLp) := by
        ext j
        have := congrFun (hcols i) j
        simpa [stdBasisVec_def] using this.symm
      rw [hvec]
      calc ‖WithLp.toLp 2 (gaussBlockMatrix k ω *ᵥ (stdBasisVec i).ofLp)‖
          ≤ opNorm (gaussBlockMatrix k ω) * ‖stdBasisVec i‖ := opNorm_mulVec_le _ _
        _ ≤ B * 1 := mul_le_mul hop_le (norm_stdBasisVec i).le (norm_nonneg _) hB_nn
        _ = B := mul_one B
    have hdet := random_jacErr_n_step_det_bound hLip F x₀ B₀ ω k (gaussBlockMatrix k ω)
      hcols hSk_inv hB_nn hnorm_le
    dsimp only at hdet
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico k (k + n), M * r ω t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (errRadius_nonneg_r _ _)
    have hcond := conditioning_factor_uncond_le (n := n) hδ₀ hδ₁
    have h2 : opNorm (gaussBlockMatrix k ω)⁻¹ * B ≤
        (2 * Real.exp 1 * Real.sqrt n / δ) * B :=
      mul_le_mul_of_nonneg_right hinv_le hB_nn
    have h3 : opNorm (gaussBlockMatrix k ω)⁻¹ * (∑ t ∈ Finset.Ico k (k + n), M * r ω t) * B ≤
        (4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) *
          ∑ t ∈ Finset.Ico k (k + n), M * r ω t := by
      have heq : opNorm (gaussBlockMatrix k ω)⁻¹ *
          (∑ t ∈ Finset.Ico k (k + n), M * r ω t) * B =
          (opNorm (gaussBlockMatrix k ω)⁻¹ * B) *
            ∑ t ∈ Finset.Ico k (k + n), M * r ω t := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (h2.trans hcond) hsum_nn
    have h4 : Real.sqrt n *
        (opNorm (gaussBlockMatrix k ω)⁻¹ * (∑ t ∈ Finset.Ico k (k + n), M * r ω t) * B) ≤
        Real.sqrt n * ((4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) *
          ∑ t ∈ Finset.Ico k (k + n), M * r ω t) :=
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg n)
    exact hdet.trans (h4.trans_eq (by dsimp only [c₁]; ring))
  exact hblock.2.trans (measureReal_mono hsub)

/-- **Lemma 4.11, Part 2 (`\label{eq:sig_rs_2}`, under standing initialization `hInit`)**:
Under `c (σ_0 + 4 M r_0) ≤ 1 / 3`, for every `n ≥ 1`, `k ≥ 0`, and `0 < δ < 1`, random Gaussian
`AAA` satisfies with `gaussSeqMeasure n`-probability at least `1 - δ` that
`σ_{k+n} ≤ 4 * c₁ * δ⁻¹ * (n + 4 log(2 n / δ)) * ∑_{t=k}^{k+n-1} M r_t` with `c₁ = 8`. -/
theorem random_jacErr_n_step_high_prob [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    let iter := randomAAAIter F J x₀ B₀
    let r := fun ω t ↦ errRadius (iter ω t).1 xStar
    let σ := fun ω t ↦ jacErrNorm (iter ω t).2 (J xStar)
    let c₁ : ℝ := 8
    (gaussSeqMeasure n).real {ω |
      σ ω (k + n) ≤
        4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) *
          ∑ t ∈ Finset.Ico k (k + n), M * r ω t} ≥ 1 - δ := by
  intro iter r σ c₁
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hn_pos : 1 ≤ n := by have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  have hblock := gaussBlockMatrix_inv_and_opNorm_high_prob (n := n) hδ₀ hδ₁ k
  dsimp only at hblock
  set B : ℝ := 2 * Real.sqrt n + Real.sqrt (2 * Real.log (2 / δ))
  have hB_nn : 0 ≤ B := by positivity
  have hsub : {ω : ℕ → EuclideanSpace ℝ (Fin n) |
      IsUnit (gaussBlockMatrix k ω) ∧
      opNorm (gaussBlockMatrix k ω)⁻¹ ≤ 2 * Real.exp 1 * Real.sqrt n / δ ∧
      opNorm (gaussBlockMatrix k ω) ≤ B} ⊆
      {ω | σ ω (k + n) ≤
        4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) *
          ∑ t ∈ Finset.Ico k (k + n), M * r ω t} := by
    intro ω hω
    rcases hω with ⟨hunit, hinv_le, hop_le⟩
    have hcols : ∀ i : Fin n, gaussBlockMatrix k ω *ᵥ Pi.single i 1 = (ω (k + i.1)).ofLp :=
      gaussBlockMatrix_mulVec_single k ω
    have hSk_inv : gaussBlockMatrix k ω * (gaussBlockMatrix k ω)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have hnorm_le : ∀ i : Fin n, ‖ω (k + i.1)‖ ≤ B := fun i ↦ by
      have hvec : ω (k + i.1) =
          WithLp.toLp 2 (gaussBlockMatrix k ω *ᵥ (stdBasisVec i).ofLp) := by
        ext j; have := congrFun (hcols i) j; simpa [stdBasisVec_def] using this.symm
      rw [hvec]
      calc ‖WithLp.toLp 2 (gaussBlockMatrix k ω *ᵥ (stdBasisVec i).ofLp)‖
          ≤ opNorm (gaussBlockMatrix k ω) * ‖stdBasisVec i‖ := opNorm_mulVec_le _ _
        _ ≤ B * 1 := mul_le_mul hop_le (norm_stdBasisVec i).le (norm_nonneg _) hB_nn
        _ = B := mul_one B
    have hhalf : ∀ t, r ω (t + 1) ≤ r ω t / 2 := fun t ↦
      (radius_halving_of_init hF hLip hRoot x₀ B₀ ω hInit t).1
    have hdet := random_jacErr_n_step_det_bound_of_halving hLip F x₀ B₀ ω k hhalf
      (gaussBlockMatrix k ω) hcols hSk_inv hB_nn hnorm_le
    dsimp only at hdet
    have hrk_le_sum : M * r ω k ≤ ∑ t ∈ Finset.Ico k (k + n), M * r ω t :=
      Finset.single_le_sum (f := fun t ↦ M * r ω t)
        (fun t _ ↦ mul_nonneg hM (errRadius_nonneg_r _ _))
        (Finset.mem_Ico.mpr ⟨le_refl k, Nat.lt_add_of_pos_right hn_pos⟩)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico k (k + n), M * r ω t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg hM (errRadius_nonneg_r _ _)
    have hcond := conditioning_factor_le (n := n) hδ₀ hδ₁
    have hcoef : (5 / 2 : ℝ) * opNorm (gaussBlockMatrix k ω)⁻¹ * B ≤
        4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) := by
      have h1 : (5 / 2 : ℝ) * opNorm (gaussBlockMatrix k ω)⁻¹ * B ≤
          (5 / 2 : ℝ) * (2 * Real.exp 1 * Real.sqrt n / δ) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hB_nn
      exact h1.trans hcond
    calc σ ω (k + n) ≤ (5 / 2 : ℝ) * opNorm (gaussBlockMatrix k ω)⁻¹ * B * (M * r ω k) := hdet
      _ ≤ (4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))) *
            ∑ t ∈ Finset.Ico k (k + n), M * r ω t :=
          mul_le_mul hcoef hrk_le_sum (mul_nonneg hM (errRadius_nonneg_r _ _))
            ((mul_nonneg (mul_nonneg (by norm_num) (opNorm_nonneg _)) hB_nn).trans hcoef)
  exact hblock.2.trans (measureReal_mono hsub)

/-- **Theorem 4.12, Part 2 (`\label{thm:main}`, `\label{eq:rand}`)**:
Under `n c M r_0 ≤ 1 / 24`, `c (σ_0 + 4 M r_0) ≤ 1 / 3`, `k ≥ 0`, and `0 < δ < 1`, for all
`n ≥ 1`, random Gaussian `AAA` satisfies with `gaussSeqMeasure n`-probability at least `1 - 2 δ`
that
`r_{k+n+1} ≤ 12 c c₁ δ⁻¹ (n + 4 log(2 n / δ)) M (∏_{t=k}^{k+n-1} ρ'_t) r_k²`, with `c₁ = 8`. -/
theorem random_n_step_super_quadratic [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (k : ℕ) :
    let iter := randomAAAIter F J x₀ B₀
    let r := fun ω t ↦ errRadius (iter ω t).1 xStar
    let c := invJacNorm (J xStar)
    let ρ' := randomRateFactor n δ c M (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
    let c₁ : ℝ := 8
    (gaussSeqMeasure n).real {ω |
      r ω (k + n + 1) ≤
        12 * c * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) * M *
          (∏ t ∈ Finset.Ico k (k + n), ρ' t) * r ω k ^ 2} ≥ 1 - 2 * δ := by
  intro iter r c ρ' c₁
  set P := gaussSeqMeasure n
  set σ := fun ω t ↦ jacErrNorm (iter ω t).2 (J xStar)
  have hc : 0 ≤ c := invJacNorm_nonneg_r _
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hσ₀ : 0 ≤ jacErrNorm B₀ (J xStar) := jacErrNorm_nonneg_r _ _
  have hr₀ : 0 ≤ errRadius x₀ xStar := errRadius_nonneg_r _ _
  have hn1 : (1 : ℝ) ≤ n := one_le_cast_of_nonempty_r
  let E₁ : Set (ℕ → EuclideanSpace ℝ (Fin n)) := {ω | ∀ m,
    r ω (m + 1) ≤
      24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ m *
        c * (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar) * r ω m}
  let θ : ℝ := 4 * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ))
  let E₂ : Set (ℕ → EuclideanSpace ℝ (Fin n)) := {ω |
    σ ω (k + n) ≤ θ * ∑ t ∈ Finset.Ico k (k + n), M * r ω t}
  have hE₁_prob : P.real E₁ ≥ 1 - δ :=
    random_radius_contraction_high_prob hF hLip hRoot x₀ B₀ hSmall hInit hδ₀ hδ₁
  have hE₂_prob : P.real E₂ ≥ 1 - δ :=
    random_jacErr_n_step_high_prob hF hLip hRoot x₀ B₀ hInit hδ₀ hδ₁ k
  have hr_meas : ∀ t, Measurable (fun ω ↦ r ω t) := fun t ↦
    measurable_errRadius_randomAAAIter hF x₀ xStar B₀ t
  have hσ_meas : ∀ t, Measurable (fun ω ↦ σ ω t) := fun t ↦
    measurable_jacErrNorm_randomAAAIter hF x₀ B₀ (J xStar) t
  have hE₁_meas : MeasurableSet E₁ := by
    have heq : E₁ = ⋂ m : ℕ, {ω |
        r ω (m + 1) -
          (24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ m *
            c * (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar)) * r ω m ≤ 0} := by
      ext ω; simp [E₁]
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ ?_
    exact ((hr_meas (m + 1)).sub ((hr_meas m).const_mul _)) measurableSet_Iic
  have hE₂_meas : MeasurableSet E₂ := by
    have hsum_meas : Measurable (fun ω ↦ ∑ t ∈ Finset.Ico k (k + n), M * r ω t) :=
      Finset.measurable_sum (Finset.Ico k (k + n)) fun t _ ↦ (hr_meas t).const_mul M
    have heq : E₂ = {ω | σ ω (k + n) - θ * ∑ t ∈ Finset.Ico k (k + n), M * r ω t ≤ 0} := by
      ext ω; simp [E₂]
    rw [heq]
    exact ((hσ_meas (k + n)).sub (hsum_meas.const_mul θ)) measurableSet_Iic
  have hE₁₂_prob : 1 - 2 * δ ≤ P.real (E₁ ∩ E₂) := by
    have h1 : P.real E₁ᶜ ≤ δ := by
      have h := measureReal_compl (μ := P) hE₁_meas
      rw [probReal_univ] at h
      linarith
    have h2 : P.real E₂ᶜ ≤ δ := by
      have h := measureReal_compl (μ := P) hE₂_meas
      rw [probReal_univ] at h
      linarith
    have hc_eq : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
    have hc_le : P.real (E₁ ∩ E₂)ᶜ ≤ 2 * δ := by
      rw [hc_eq]
      exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by linarith)
    have hcompl := measureReal_compl (μ := P) (hE₁_meas.inter hE₂_meas)
    rw [probReal_univ] at hcompl
    linarith
  have hsub : E₁ ∩ E₂ ⊆ {ω |
      r ω (k + n + 1) ≤
        12 * c * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) * M *
          (∏ t ∈ Finset.Ico k (k + n), ρ' t) * r ω k ^ 2} := by
    intro ω ⟨hω₁, hω₂⟩
    have hr_nn : ∀ t, 0 ≤ r ω t := fun t ↦ errRadius_nonneg_r _ _
    have hσ_nn : ∀ t, 0 ≤ σ ω t := fun t ↦ jacErrNorm_nonneg_r _ _
    have hhalf_all : ∀ t, r ω (t + 1) ≤ r ω t / 2 ∧ c * (σ ω t + M * r ω t) ≤ 1 / 3 := fun t ↦ by
      have h := radius_halving_of_init hF hLip hRoot x₀ B₀ ω hInit t
      exact ⟨h.1, h.2.2⟩
    have hstep_kn : r ω (k + n + 1) ≤
        (3 / 2 : ℝ) * c * (σ ω (k + n) + (3 / 2 : ℝ) * M * r ω (k + n)) * r ω (k + n) := by
      have hbound := (one_step_radius_bound hF hLip hRoot (iter ω (k + n)).1 (iter ω (k + n)).2
        (lt_of_le_of_lt (hhalf_all (k + n)).2 (by norm_num))).2
      have hdenom : 2 / 3 ≤ 1 - c * (σ ω (k + n) + M * r ω (k + n)) := by
        linarith [(hhalf_all (k + n)).2]
      have hnum_nn : 0 ≤ 3 * c * M * r ω (k + n) / 2 + c * σ ω (k + n) := by
        have := hr_nn (k + n); have := hσ_nn (k + n); positivity
      have hdiv := div_le_div_of_nonneg_left hnum_nn (by norm_num : (0 : ℝ) < 2 / 3) hdenom
      have hmul := mul_le_mul_of_nonneg_right hdiv (hr_nn (k + n))
      have hr1 : r ω (k + n + 1) ≤
          ((3 * c * M * r ω (k + n) / 2 + c * σ ω (k + n)) /
            (1 - c * (σ ω (k + n) + M * r ω (k + n)))) * r ω (k + n) := by
        simpa only [r, σ, iter, randomAAAIter_succ, randomAAAStep_def] using hbound
      linarith [hr1, hmul,
        show ((3 * c * M * r ω (k + n) / 2 + c * σ ω (k + n)) / (2 / 3)) * r ω (k + n) =
          (3 / 2 : ℝ) * c * (σ ω (k + n) + (3 / 2 : ℝ) * M * r ω (k + n)) * r ω (k + n) by ring]
    have hρ'_nn : ∀ t, 0 ≤ ρ' t := fun t ↦ by
      dsimp only [ρ']
      rw [randomRateFactor_def]
      have h4n1 : 0 ≤ 1 - 1 / (4 * (n : ℝ) + 1) := by
        have : 1 / (4 * (n : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      exact le_min (by positivity) (by norm_num)
    have hr_ρ' : ∀ t, r ω (t + 1) ≤ ρ' t * r ω t := fun t ↦ by
      dsimp only [ρ']
      rw [randomRateFactor_def, min_mul_of_nonneg _ _ (hr_nn t)]
      exact le_min (hω₁ t) ((hhalf_all t).1.trans_eq (by ring))
    have hr_prod : r ω (k + n) ≤ (∏ t ∈ Finset.Ico k (k + n), ρ' t) * r ω k := by
      have hind : ∀ m : ℕ, r ω (k + m) ≤ (∏ t ∈ Finset.Ico k (k + m), ρ' t) * r ω k := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right k m)]
          calc r ω (k + m + 1) ≤ ρ' (k + m) * r ω (k + m) := hr_ρ' (k + m)
            _ ≤ ρ' (k + m) * ((∏ t ∈ Finset.Ico k (k + m), ρ' t) * r ω k) :=
                mul_le_mul_of_nonneg_left ih (hρ'_nn (k + m))
            _ = ((∏ t ∈ Finset.Ico k (k + m), ρ' t) * ρ' (k + m)) * r ω k := by ring
      exact hind n
    have hsum_le : ∑ t ∈ Finset.Ico k (k + n), M * r ω t ≤
        (2 - 2 * (1 / 2 : ℝ) ^ n) * (M * r ω k) := by
      calc ∑ t ∈ Finset.Ico k (k + n), M * r ω t
          ≤ ∑ t ∈ Finset.Ico k (k + n), M * ((1 / 2 : ℝ) ^ (t - k) * r ω k) :=
            Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
              (radius_le_pow_half_of_halving (fun m ↦ (hhalf_all m).1) (Finset.mem_Ico.mp ht).1) hM
        _ = (∑ t ∈ Finset.Ico k (k + n), (1 / 2 : ℝ) ^ (t - k)) * (M * r ω k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ = (2 - 2 * (1 / 2 : ℝ) ^ n) * (M * r ω k) := by
            rw [geom_sum_half_Ico_r (Nat.le_add_right k n), Nat.add_sub_cancel_left]
    have hrkn_pow : r ω (k + n) ≤ (1 / 2 : ℝ) ^ n * r ω k := by
      simpa only [Nat.add_sub_cancel_left] using
        radius_le_pow_half_of_halving (fun m ↦ (hhalf_all m).1) (Nat.le_add_right k n)
    have hθ_ge : 1 ≤ θ := by
      have h2nd_gt : (1 : ℝ) < 2 * (n : ℝ) / δ := by rw [one_lt_div hδ₀]; linarith
      have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) / δ) := (Real.log_pos h2nd_gt).le
      have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).mpr hδ₁.le
      have hmul : 32 * 1 * 1 ≤ θ := by
        dsimp only [θ, c₁]
        have : 1 ≤ (n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ) := by linarith
        nlinarith
      linarith
    have hbracket : σ ω (k + n) + (3 / 2 : ℝ) * M * r ω (k + n) ≤ 2 * θ * M * r ω k := by
      have h1 : σ ω (k + n) ≤ θ * ((2 - 2 * (1 / 2 : ℝ) ^ n) * (M * r ω k)) :=
        hω₂.trans (mul_le_mul_of_nonneg_left hsum_le (by linarith))
      have h2 : (3 / 2 : ℝ) * M * r ω (k + n) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M * r ω k) := by
        have h3 : (3 / 2 : ℝ) * M * r ω (k + n) ≤ (3 / 2 : ℝ) * M * ((1 / 2 : ℝ) ^ n * r ω k) :=
          mul_le_mul_of_nonneg_left hrkn_pow (by positivity)
        linarith
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      have hMr_nn : 0 ≤ M * r ω k := mul_nonneg hM (hr_nn k)
      have hcoeff : θ * (2 - 2 * (1 / 2 : ℝ) ^ n) + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 * θ := by
        nlinarith
      calc σ ω (k + n) + (3 / 2 : ℝ) * M * r ω (k + n)
          ≤ θ * ((2 - 2 * (1 / 2 : ℝ) ^ n) * (M * r ω k)) +
              (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (M * r ω k) := add_le_add h1 h2
        _ = (θ * (2 - 2 * (1 / 2 : ℝ) ^ n) + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) * (M * r ω k) := by
            ring
        _ ≤ (2 * θ) * (M * r ω k) := mul_le_mul_of_nonneg_right hcoeff hMr_nn
        _ = 2 * θ * M * r ω k := by ring
    have hprod_nn : 0 ≤ ∏ t ∈ Finset.Ico k (k + n), ρ' t := Finset.prod_nonneg fun t _ ↦ hρ'_nn t
    calc r ω (k + n + 1)
        ≤ (3 / 2 : ℝ) * c * (σ ω (k + n) + (3 / 2 : ℝ) * M * r ω (k + n)) * r ω (k + n) :=
          hstep_kn
      _ ≤ (3 / 2 : ℝ) * c * (2 * θ * M * r ω k) *
            ((∏ t ∈ Finset.Ico k (k + n), ρ' t) * r ω k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbracket (by positivity)) hr_prod (hr_nn (k + n))
            (by positivity [hr_nn k])
      _ = 12 * c * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) * M *
            (∏ t ∈ Finset.Ico k (k + n), ρ' t) * r ω k ^ 2 := by
          dsimp only [θ]; ring
  exact hE₁₂_prob.trans (measureReal_mono hsub)

/-- **Asymptotic decay of the random super quadratic factor (`Remark 4.13`,
`main.tex:1190`--`1203`)**:
under `hInit`, every trajectory `randomAAAIter` converges to `x*` (`r_k → 0`) and for fixed
`0 < δ`, the random super quadratic coefficient `12 c c₁ δ⁻¹ (n + 4 log(2 n / δ)) M ∏ ρ'_t`
tends to `0` as `k → ∞`. -/
theorem random_n_step_super_quadratic_rate_tendsto [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    let c := invJacNorm (J xStar)
    let ρ' := randomRateFactor n δ c M (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar)
    let c₁ : ℝ := 8
    (∀ ω : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (randomAAAIter F J x₀ B₀ ω k).1) atTop (𝓝 xStar)) ∧
      Tendsto (fun k ↦
        12 * c * c₁ * δ⁻¹ * ((n : ℝ) + 4 * Real.log (2 * (n : ℝ) / δ)) * M *
          ∏ t ∈ Finset.Ico k (k + n), ρ' t) atTop (𝓝 0) := by
  intro c ρ' c₁
  have hc : 0 ≤ c := invJacNorm_nonneg_r _
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hσ₀ : 0 ≤ jacErrNorm B₀ (J xStar) := jacErrNorm_nonneg_r _ _
  have hr₀ : 0 ≤ errRadius x₀ xStar := errRadius_nonneg_r _ _
  have hn_pos : 1 ≤ n := by have h := Fin.pos (Classical.arbitrary (Fin n)); omega
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * errRadius x₀ xStar) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ norm_nonneg _) fun k ↦ ?_
    have hhalf : ∀ t, errRadius (randomAAAIter F J x₀ B₀ ω (t + 1)).1 xStar ≤
        errRadius (randomAAAIter F J x₀ B₀ ω t).1 xStar / 2 :=
      fun t ↦ (radius_halving_of_init hF hLip hRoot x₀ B₀ ω hInit t).1
    have hle := radius_le_pow_half_of_halving
      (r := fun t ↦ errRadius (randomAAAIter F J x₀ B₀ ω t).1 xStar) hhalf (Nat.zero_le k)
    simpa [errRadius_def] using hle
  · have hbase_nn : 0 ≤ 1 - 1 / (4 * (n : ℝ) + 1) := by
      have : 1 / (4 * (n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      linarith
    have hbase_lt : 1 - 1 / (4 * (n : ℝ) + 1) < 1 := by
      linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ) + 1) by positivity]
    have hρ'_nn : ∀ t, 0 ≤ ρ' t := fun t ↦ by
      dsimp only [ρ']; rw [randomRateFactor_def]; exact le_min (by positivity) (by norm_num)
    have hρ'_le : ∀ t, ρ' t ≤
        24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ t *
          c * (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar) := fun t ↦ by
      dsimp only [ρ']; rw [randomRateFactor_def]; exact min_le_left _ _
    have hρ'_half : ∀ t, ρ' t ≤ 1 / 2 := fun t ↦ by
      dsimp only [ρ']; rw [randomRateFactor_def]; exact min_le_right _ _
    have hprod_le : ∀ k, ∏ t ∈ Finset.Ico k (k + n), ρ' t ≤
        24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
          c * (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar) := fun k ↦ by
      have hsplit : Finset.Ico k (k + n) = insert k (Finset.Ico (k + 1) (k + n)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have hrest_le : ∏ t ∈ Finset.Ico (k + 1) (k + n), ρ' t ≤ 1 := by
        have hind : ∀ S : Finset ℕ, ∏ t ∈ S, ρ' t ≤ 1 := fun S ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            calc ρ' a * ∏ t ∈ s, ρ' t ≤ 1 * 1 :=
                  mul_le_mul ((hρ'_half a).trans (by norm_num)) ih
                    (Finset.prod_nonneg fun t _ ↦ hρ'_nn t) zero_le_one
              _ = 1 := one_mul 1
        exact hind _
      calc ρ' k * ∏ t ∈ Finset.Ico (k + 1) (k + n), ρ' t
          ≤ ρ' k * 1 := mul_le_mul_of_nonneg_left hrest_le (hρ'_nn k)
        _ = ρ' k := mul_one _
        _ ≤ _ := hρ'_le k
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / (4 * (n : ℝ) + 1)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt
    have hupper_lim : Tendsto (fun k : ℕ ↦
        24 * (n : ℝ) ^ 2 * δ⁻¹ * (1 - 1 / (4 * (n : ℝ) + 1)) ^ k *
          c * (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hpow_lim).mul tendsto_const_nhds).mul
        tendsto_const_nhds
    have hprod_lim : Tendsto (fun k ↦ ∏ t ∈ Finset.Ico k (k + n), ρ' t) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
        (fun k ↦ Finset.prod_nonneg fun t _ ↦ hρ'_nn t) hprod_le
    simpa using tendsto_const_nhds.mul hprod_lim

/-- **Probabilistic $n$-step super quadratic convergence (`Remark 4.13`, `main.tex:1190`--`1203`)**:
under `n c M r_0 ≤ 1 / 24`, `c (σ_0 + 4 M r_0) ≤ 1 / 3`, and `0 < δ < 1`, for every `ε > 0`,
for all sufficiently large `k` the super quadratic ratio bound `r_{k+n+1} ≤ ε r_k²` holds with
`gaussSeqMeasure n`-probability at least `1 - 2 δ`. -/
theorem random_n_step_super_quadratic_in_prob [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    let iter := randomAAAIter F J x₀ B₀
    let r := fun ω t ↦ errRadius (iter ω t).1 xStar
    ∀ᶠ k in atTop,
      (gaussSeqMeasure n).real {ω | r ω (k + n + 1) ≤ ε * r ω k ^ 2} ≥ 1 - 2 * δ := by
  intro iter r
  have hlim := (random_n_step_super_quadratic_rate_tendsto hF hLip hRoot x₀ B₀ hInit hδ₀).2
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with k hk
  have hprob := random_n_step_super_quadratic hF hLip hRoot x₀ B₀ hSmall hInit hδ₀ hδ₁ k
  dsimp only at hprob
  exact hprob.trans (measureReal_mono fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_right hk.le
    (sq_nonneg _)))

/-- **Erratum 4 (`Lemma 4.11` Part 2, `main.tex:1085`)**:
The algebraic inequality bounding `√(∑_{i=0}^{n-1} (∑_{t=k+i}^{k+n-1} M r_t ‖s_{k+i}‖)²)` above by
`(∑_{t=k}^{k+n-1} M r_t) · max_{0 ≤ i < n} ‖s_{k+i}‖` omits a `√n` factor and fails even for
`n = 2`, `M = 1`, halving radii `r_t = 2^{-t}`, and unit basis vectors `s_i = e_i`. -/
theorem lemma48_frobenius_sum_counterexample :
    ∃ (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (M : ℝ) (r : ℕ → ℝ)
      (s : Fin n → EuclideanSpace ℝ (Fin n)),
      0 < M ∧ (∀ t, 0 < r t) ∧ (∀ t, r (t + 1) ≤ r t / 2) ∧
      (∑ t ∈ Finset.Ico k (k + n), M * r t) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖s i‖) <
        Real.sqrt (∑ i : Fin n,
          (∑ t ∈ Finset.Ico (k + i.1) (k + n), M * r t * ‖s i‖) ^ 2) := by
  let r : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) ^ t
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ stdBasisVec i
  refine ⟨2, by omega, 0, 1, r, s, one_pos, fun t ↦ by positivity, fun t ↦ ?_, ?_⟩
  · simp [r, pow_succ]; ring_nf; exact le_rfl
  · have hsn : ∀ i : Fin 2, ‖s i‖ = 1 := fun i ↦ norm_stdBasisVec i
    have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun i : Fin 2 ↦ ‖s i‖) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hsn i).le) ?_
      exact (hsn ⟨0, by omega⟩).symm.le.trans
        (Finset.le_sup' (fun i : Fin 2 ↦ ‖s i‖) (Finset.mem_univ _))
    rw [hsup, mul_one]
    simp_rw [hsn, mul_one, zero_add]
    have hsum0 : ∑ t ∈ Finset.Ico 0 2, (1 : ℝ) * r t = 3 / 2 := by
      rw [show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [r]; norm_num
    have hsum1 : ∑ t ∈ Finset.Ico 1 2, (1 : ℝ) * r t = 1 / 2 := by
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]; simp [r]
    rw [hsum0, Fin.sum_univ_two]
    change (3 / 2 : ℝ) < Real.sqrt
      ((∑ t ∈ Finset.Ico 0 2, (1 : ℝ) * r t) ^ 2 + (∑ t ∈ Finset.Ico 1 2, (1 : ℝ) * r t) ^ 2)
    rw [hsum0, hsum1]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Intended-domain non-vacuity witness**: on `ℝ²` (`n = 2`), the nonlinear system
`F(x₁, x₂) = (x₁ + (1/100) x₁², 2 x₂ + (1/100) x₂²)` with root `x* = (0, 0)`, initial point
`x₀ = (1, 0)`, `B₀ = diag(1, 21/10)`, `M = 1 / 50`, and `δ = 1 / 4` satisfies all hypotheses of
`Theorem 4.12` Part 2 (`M > 0`, `σ₀ > 0`, `r₀ > 0`, `1 - 2 δ = 1 / 2 > 0`). -/
theorem exists_nontrivial_random_aaa_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (xStar x₀ : EuclideanSpace ℝ (Fin 2)) (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (M δ : ℝ),
      0 < M ∧ 0 < jacErrNorm B₀ (J xStar) ∧ 0 < errRadius x₀ xStar ∧
      0 < δ ∧ δ < 1 ∧ 0 < 1 - 2 * δ ∧
      HasDifferentiableJacobian F J ∧ HasJacobianLipschitzAt J xStar M ∧
      IsNondegenerateRoot F J xStar ∧
      (2 : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24 ∧
      invJacNorm (J xStar) * (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3 ∧
      ∀ k : ℕ,
        (gaussSeqMeasure 2).real {ω |
          errRadius (randomAAAIter F J x₀ B₀ ω (k + 2 + 1)).1 xStar ≤
            12 * invJacNorm (J xStar) * (8 : ℝ) * δ⁻¹ *
              ((2 : ℝ) + 4 * Real.log (2 * (2 : ℝ) / δ)) * M *
              (∏ t ∈ Finset.Ico k (k + 2),
                randomRateFactor 2 δ (invJacNorm (J xStar)) M
                  (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar) t) *
              errRadius (randomAAAIter F J x₀ B₀ ω k).1 xStar ^ 2} ≥ 1 - 2 * δ := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    WithLp.toLp 2 ![x.ofLp 0 + (1 / 100 : ℝ) * x.ofLp 0 ^ 2,
      2 * x.ofLp 1 + (1 / 100 : ℝ) * x.ofLp 1 ^ 2]
  let J : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
    Matrix.of ![![1 + (1 / 50 : ℝ) * x.ofLp 0, 0], ![0, 2 + (1 / 50 : ℝ) * x.ofLp 1]]
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 21 / 10]]
  have hF : HasDifferentiableJacobian F J := by
    rw [hasDifferentiableJacobian_iff F J]; intro x
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let d₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := L₀ + (1 / 100 : ℝ) • ((2 * x.ofLp 0) • L₀)
    let d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (2 : ℝ) • L₁ + (1 / 100 : ℝ) • ((2 * x.ofLp 1) • L₁)
    have hpi : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ![y.ofLp 0 + (1 / 100 : ℝ) * y.ofLp 0 ^ 2,
            2 * y.ofLp 1 + (1 / 100 : ℝ) * y.ofLp 1 ^ 2])
        (ContinuousLinearMap.pi ![d₀, d₁]) x := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact (L₀.hasFDerivAt.add (((L₀.hasFDerivAt).pow 2).const_mul (1 / 100 : ℝ))).congr_fderiv
          (by ext v; simp [d₀, L₀])
      · exact (((L₁.hasFDerivAt).const_mul 2).add
          (((L₁.hasFDerivAt).pow 2).const_mul (1 / 100 : ℝ))).congr_fderiv
          (by ext v; simp [d₁, L₁])
    let eL := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have hfn : F = fun y : EuclideanSpace ℝ (Fin 2) ↦
        eL ![y.ofLp 0 + (1 / 100 : ℝ) * y.ofLp 0 ^ 2,
          2 * y.ofLp 1 + (1 / 100 : ℝ) * y.ofLp 1 ^ 2] := by
      funext y; ext i; fin_cases i <;> rfl
    have hderiv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (J x) =
        eL.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![d₀, d₁]) := by
      ext v i; rw [Matrix.ofLp_toEuclideanCLM]; fin_cases i <;>
        simp [eL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, J, d₀, d₁, L₀, L₁] <;> ring
    rw [hfn, hderiv]; exact eL.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hLip : HasJacobianLipschitzAt J xStar (1 / 50) := by
    rw [hasJacobianLipschitzAt_iff J xStar (1 / 50)]
    refine ⟨by norm_num, fun x ↦ ?_⟩
    have hfrob_sq : frobeniusNorm (J x - J xStar) ^ 2 =
        ((1 / 50 : ℝ) * x.ofLp 0) ^ 2 + ((1 / 50 : ℝ) * x.ofLp 1) ^ 2 := by
      rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [J, xStar]
    have hnorm_sq : ‖x - xStar‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsq : frobeniusNorm (J x - J xStar) ^ 2 ≤ ((1 / 50 : ℝ) * ‖x - xStar‖) ^ 2 := by
      rw [hfrob_sq, mul_pow (1 / 50 : ℝ) ‖x - xStar‖, hnorm_sq]; ring_nf; exact le_rfl
    nlinarith [frobeniusNorm_nonneg (J x - J xStar), norm_nonneg (x - xStar)]
  have hJStar_eq : J xStar = Matrix.of ![![(1 : ℝ), 0], ![0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, xStar]
  have hJStar_inv : (J xStar)⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [hJStar_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hRoot : IsNondegenerateRoot F J xStar := by
    rw [isNondegenerateRoot_iff F J xStar]
    refine ⟨by ext i; fin_cases i <;> simp [F, xStar],
      (Matrix.isUnit_iff_isUnit_det (J xStar)).mpr
        (by rw [hJStar_eq, Matrix.det_fin_two]; norm_num)⟩
  have hc_le : invJacNorm (J xStar) ≤ 1 := by
    rw [invJacNorm_def, opNorm_le_iff zero_le_one]; intro v
    have hsq : ‖WithLp.toLp 2 ((J xStar)⁻¹ *ᵥ v.ofLp)‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hJStar_inv, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
        sq_abs]
      nlinarith [sq_nonneg (v.ofLp 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((J xStar)⁻¹ *ᵥ v.ofLp)), norm_nonneg v]
  have hc_nn : 0 ≤ invJacNorm (J xStar) := invJacNorm_nonneg_r _
  have hσ₀_eq : jacErrNorm B₀ (J xStar) = 1 / 10 := by
    rw [jacErrNorm_def, frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, hJStar_eq, B₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num; rw [h100]; norm_num
  have hr₀_eq : errRadius x₀ xStar = 1 := by
    rw [errRadius_def, sub_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x₀]
  have hSmall : (2 : ℝ) * invJacNorm (J xStar) * (1 / 50) * errRadius x₀ xStar ≤ 1 / 24 := by
    rw [hr₀_eq]; nlinarith
  have hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * (1 / 50) * errRadius x₀ xStar) ≤ 1 / 3 := by
    rw [hσ₀_eq, hr₀_eq]; nlinarith
  refine ⟨F, J, xStar, x₀, B₀, 1 / 50, 1 / 4, by norm_num, ?_, ?_, by norm_num, by norm_num,
    by norm_num, hF, hLip, hRoot, hSmall, hInit, fun k ↦
      random_n_step_super_quadratic hF hLip hRoot x₀ B₀ hSmall hInit (by norm_num)
        (by norm_num) k⟩
  · rw [hσ₀_eq]; norm_num
  · rw [hr₀_eq]; norm_num

end RandomMain

end Papers.arxiv_2403_16734

