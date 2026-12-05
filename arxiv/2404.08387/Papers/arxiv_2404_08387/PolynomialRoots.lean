
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Topology.Order.IntermediateValue

/-!
# Roots of the Pseudo Golden Mean Polynomial

This module formalizes the polynomial $p_n(x) = x^n - (1 + x + \cdots + x^{n-1})$ for $n \ge 2$,
the existence, uniqueness, and asymptotic properties of its positive root
$\beta = \beta_n \in (1, 2)$ (the pseudo golden mean), the simplicity and modulus bounds of all
complex roots $\lambda_1, \dots, \lambda_n$, and the algebraic normalization identities for the
stationary density.

## Main declarations

* `Papers.arxiv_2404_08387.pseudoGoldenPoly`: the real polynomial $x^n - \sum_{k=0}^{n-1} x^k$.
* `Papers.arxiv_2404_08387.pseudoGoldenPolyC`: the complex polynomial
  $z^n - \sum_{k=0}^{n-1} z^k$.
* `Papers.arxiv_2404_08387.pseudoGoldenMean`: the unique positive root $\beta \in (1, 2)$ for
  $n \ge 2$.
* `Papers.arxiv_2404_08387.orderedRoots`: all $n$ distinct complex roots of `pseudoGoldenPolyC n`
  ordered by nonincreasing modulus with $\lambda_1 = \beta$.
* `Papers.arxiv_2404_08387.secondRootModulus`: $|\lambda_2|$, satisfying
  $\beta^{-1/(n-1)} \le |\lambda_2| < 1$ with equality for $n = 2, 3$.
* `Papers.arxiv_2404_08387.innerVU` and `Papers.arxiv_2404_08387.normConstD`: the inner
  product $\langle v, u \rangle = p_n'(\beta)$ and normalization constant
  $D(\beta) = \beta^{-(n-1)} \langle v, u \rangle$.

## Source correspondence

* Equation `(1.1)` (`\eqref{betan}`): `pseudoGoldenMean_pow_eq`
* Equations `(4.6)`–`(4.8)` (`\eqref{identity}`, `\eqref{D}`):
  `pseudoGoldenMean_leftEigenvec_identity`, `innerVU_pos`, `normConstD_def`,
  `normConstD_eq_sum`
* Appendix B, Lemma B.1: `unique_pos_root_pseudoGoldenPoly`,
  `pseudoGoldenPoly_odd_real_root_eq`, `existsUnique_neg_root_pseudoGoldenPoly_of_even`,
  `orderedRoots_norm_anti`, `orderedRoots_norm_lt_one`, `orderedRoots_norm_gt_rpow`,
  `orderedRoots_second_ge`, `orderedRoots_second_eq_two`, `orderedRoots_second_eq_three`,
  `orderedRoots_even_last_neg`, `pseudoGoldenPolyC_separable`, `pseudoGoldenMean_strictMono`,
  `two_sub_pseudoGoldenMean_eq`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2404_08387

open Polynomial

/-- The characteristic polynomial $p_n(x) = x^n - \sum_{k=0}^{n-1} x^k$ over `ℝ`. -/
noncomputable def pseudoGoldenPoly (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ k ∈ Finset.range n, X ^ k

/-- The characteristic polynomial $p_n(z) = z^n - \sum_{k=0}^{n-1} z^k$ over `ℂ`. -/
noncomputable def pseudoGoldenPolyC (n : ℕ) : ℂ[X] :=
  X ^ n - ∑ k ∈ Finset.range n, X ^ k

lemma pseudoGoldenPoly_def (n : ℕ) :
    pseudoGoldenPoly n = X ^ n - ∑ k ∈ Finset.range n, X ^ k := rfl

lemma pseudoGoldenPolyC_def (n : ℕ) :
    pseudoGoldenPolyC n = X ^ n - ∑ k ∈ Finset.range n, X ^ k := rfl

@[simp]
lemma eval_pseudoGoldenPoly (n : ℕ) (x : ℝ) :
    (pseudoGoldenPoly n).eval x = x ^ n - ∑ k ∈ Finset.range n, x ^ k := by
  simp [pseudoGoldenPoly]

@[simp]
lemma eval_pseudoGoldenPolyC (n : ℕ) (z : ℂ) :
    (pseudoGoldenPolyC n).eval z = z ^ n - ∑ k ∈ Finset.range n, z ^ k := by
  simp [pseudoGoldenPolyC]

@[simp]
lemma map_pseudoGoldenPoly (n : ℕ) :
    (pseudoGoldenPoly n).map (algebraMap ℝ ℂ) = pseudoGoldenPolyC n := by
  simp [pseudoGoldenPoly, pseudoGoldenPolyC, Polynomial.map_sub, Polynomial.map_sum]

private lemma degree_sum_X_pow_lt (n : ℕ) :
    (∑ k ∈ Finset.range n, (X : ℝ[X]) ^ k).degree < ((X : ℝ[X]) ^ n).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr hk

lemma pseudoGoldenPoly_monic (n : ℕ) :
    (pseudoGoldenPoly n).Monic := by
  rw [pseudoGoldenPoly_def]
  exact (monic_X_pow n).sub_of_left (degree_sum_X_pow_lt n)

lemma pseudoGoldenPolyC_monic (n : ℕ) :
    (pseudoGoldenPolyC n).Monic := by
  rw [← map_pseudoGoldenPoly]
  exact (pseudoGoldenPoly_monic n).map _

lemma pseudoGoldenPoly_natDegree {n : ℕ} (_hn : 2 ≤ n) :
    (pseudoGoldenPoly n).natDegree = n := by
  have hdeg : (pseudoGoldenPoly n).degree = (n : WithBot ℕ) := by
    rw [pseudoGoldenPoly_def, degree_sub_eq_left_of_degree_lt (degree_sum_X_pow_lt n),
      degree_X_pow]
  exact natDegree_eq_of_degree_eq_some hdeg

lemma pseudoGoldenPolyC_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).natDegree = n := by
  rw [← map_pseudoGoldenPoly, natDegree_map, pseudoGoldenPoly_natDegree hn]

lemma mul_sub_one_eval_pseudoGoldenPoly (n : ℕ) (x : ℝ) :
    (x - 1) * (pseudoGoldenPoly n).eval x = x ^ (n + 1) - 2 * x ^ n + 1 := by
  rw [eval_pseudoGoldenPoly, mul_sub]
  have hgeom : (x - 1) * ∑ k ∈ Finset.range n, x ^ k = x ^ n - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [hgeom]
  ring

lemma mul_sub_one_eval_pseudoGoldenPolyC (n : ℕ) (z : ℂ) :
    (z - 1) * (pseudoGoldenPolyC n).eval z = z ^ (n + 1) - 2 * z ^ n + 1 := by
  rw [eval_pseudoGoldenPolyC, mul_sub]
  have hgeom : (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [hgeom]
  ring

private lemma sum_inv_pow_eq_div {n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    ∑ k ∈ Finset.range n, x⁻¹ ^ (k + 1) = (∑ k ∈ Finset.range n, x ^ k) / x ^ n := by
  rw [← Finset.sum_range_reflect (fun k ↦ x ^ k) n, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hsub : (k + 1) + (n - 1 - k) = n := by omega
  rw [inv_pow, eq_div_iff (pow_ne_zero n hx), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero (k + 1) hx),
    ← pow_add, hsub]

private lemma eval_pseudoGoldenPoly_eq_iff_inv_sum {n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    (pseudoGoldenPoly n).eval x = 0 ↔ ∑ k ∈ Finset.range n, x⁻¹ ^ (k + 1) = 1 := by
  rw [eval_pseudoGoldenPoly, sub_eq_zero, sum_inv_pow_eq_div hx,
    div_eq_one_iff_eq (pow_ne_zero n hx), eq_comm]

private lemma eval_pseudoGoldenPoly_one {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPoly n).eval 1 < 0 := by
  rw [eval_pseudoGoldenPoly]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma eval_pseudoGoldenPoly_two (n : ℕ) :
    (pseudoGoldenPoly n).eval 2 = 1 := by
  have h := mul_sub_one_eval_pseudoGoldenPoly n 2
  have hp : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := pow_succ' 2 n
  linarith

private lemma exists_pseudoGoldenMean {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ (pseudoGoldenPoly n).eval x = 0 := by
  have hcont : ContinuousOn (fun x ↦ (pseudoGoldenPoly n).eval x) (Set.Icc 1 2) :=
    (pseudoGoldenPoly n).continuous.continuousOn
  have hle : (pseudoGoldenPoly n).eval 1 ≤ (pseudoGoldenPoly n).eval 2 := by
    linarith [eval_pseudoGoldenPoly_one hn, eval_pseudoGoldenPoly_two n]
  have hmem : (0 : ℝ) ∈ Set.Icc ((pseudoGoldenPoly n).eval 1) ((pseudoGoldenPoly n).eval 2) :=
    ⟨(eval_pseudoGoldenPoly_one hn).le, by linarith [eval_pseudoGoldenPoly_two n]⟩
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  refine ⟨x, ?_, ?_, hx0⟩
  · refine lt_of_le_of_ne hxIcc.1 ?_
    rintro rfl
    linarith [eval_pseudoGoldenPoly_one hn]
  · refine lt_of_le_of_ne hxIcc.2 ?_
    rintro rfl
    linarith [eval_pseudoGoldenPoly_two n]

/-- The pseudo golden mean $\beta = \beta_n \in (1, 2)$, defined as the unique positive root of
$x^n - (1 + x + \cdots + x^{n-1}) = 0$ for $n \ge 2$. -/
noncomputable def pseudoGoldenMean (n : ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ ↦ 1 < x ∧ x < 2 ∧ (pseudoGoldenPoly n).eval x = 0)

lemma pseudoGoldenMean_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < pseudoGoldenMean n :=
  (Classical.epsilon_spec (exists_pseudoGoldenMean hn)).1

lemma pseudoGoldenMean_lt_two {n : ℕ} (hn : 2 ≤ n) : pseudoGoldenMean n < 2 :=
  (Classical.epsilon_spec (exists_pseudoGoldenMean hn)).2.1

lemma pseudoGoldenMean_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pseudoGoldenMean n :=
  zero_lt_one.trans (pseudoGoldenMean_gt_one hn)

lemma pseudoGoldenMean_ne_zero {n : ℕ} (hn : 2 ≤ n) : pseudoGoldenMean n ≠ 0 :=
  (pseudoGoldenMean_pos hn).ne'

lemma pseudoGoldenMean_ne_one {n : ℕ} (hn : 2 ≤ n) : pseudoGoldenMean n ≠ 1 :=
  (pseudoGoldenMean_gt_one hn).ne'

lemma eval_pseudoGoldenPoly_pseudoGoldenMean {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPoly n).eval (pseudoGoldenMean n) = 0 :=
  (Classical.epsilon_spec (exists_pseudoGoldenMean hn)).2.2

lemma eval_pseudoGoldenPolyC_pseudoGoldenMean {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).eval (pseudoGoldenMean n : ℂ) = 0 := by
  rw [← map_pseudoGoldenPoly, eval_map]
  change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (pseudoGoldenMean n)) (pseudoGoldenPoly n) = 0
  rw [eval₂_at_apply, eval_pseudoGoldenPoly_pseudoGoldenMean hn, map_zero]

/-- Equation `(1.1)` (`\eqref{betan}`): $\beta^n = 1 + \beta + \cdots + \beta^{n-1}$. -/
lemma pseudoGoldenMean_pow_eq {n : ℕ} (hn : 2 ≤ n) :
    pseudoGoldenMean n ^ n = ∑ k ∈ Finset.range n, pseudoGoldenMean n ^ k := by
  have h := eval_pseudoGoldenPoly_pseudoGoldenMean hn
  rw [eval_pseudoGoldenPoly, sub_eq_zero] at h
  exact h

/-- Equivalent reciprocal form $\sum_{k=1}^n \beta^{-k} = 1$ of `\eqref{betan}`. -/
lemma sum_inv_pseudoGoldenMean_pow {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) = 1 :=
  (eval_pseudoGoldenPoly_eq_iff_inv_sum (pseudoGoldenMean_ne_zero hn)).mp
    (eval_pseudoGoldenPoly_pseudoGoldenMean hn)

/-- Lemma B.1(5): $2 - \beta_n = \beta_n^{-n}$. -/
lemma two_sub_pseudoGoldenMean_eq {n : ℕ} (hn : 2 ≤ n) :
    2 - pseudoGoldenMean n = (pseudoGoldenMean n)⁻¹ ^ n := by
  have h := mul_sub_one_eval_pseudoGoldenPoly n (pseudoGoldenMean n)
  rw [eval_pseudoGoldenPoly_pseudoGoldenMean hn, mul_zero] at h
  have hpow : (2 - pseudoGoldenMean n) * pseudoGoldenMean n ^ n = 1 := by
    calc (2 - pseudoGoldenMean n) * pseudoGoldenMean n ^ n
        = -(pseudoGoldenMean n ^ (n + 1) - 2 * pseudoGoldenMean n ^ n + 1) + 1 := by
          rw [pow_succ]; ring
      _ = 1 := by rw [← h]; ring
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left hpow

/-- Lemma B.1(1): $\beta_n$ is the unique positive root of $p_n$. -/
theorem unique_pos_root_pseudoGoldenPoly {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hxp : (pseudoGoldenPoly n).eval x = 0) :
    x = pseudoGoldenMean n := by
  have hsumx := (eval_pseudoGoldenPoly_eq_iff_inv_sum hx0.ne').mp hxp
  have hsumb := sum_inv_pseudoGoldenMean_pow hn
  by_contra hne
  rcases lt_trichotomy x (pseudoGoldenMean n) with hlt | rfl | hgt
  · have hlt' : ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) <
        ∑ k ∈ Finset.range n, x⁻¹ ^ (k + 1) := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le)
          (inv_anti₀ hx0 hlt.le) _
      · simp only [zero_add, pow_one]
        exact inv_strictAnti₀ hx0 hlt
    linarith
  · exact hne rfl
  · have hlt' : ∑ k ∈ Finset.range n, x⁻¹ ^ (k + 1) <
        ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (inv_nonneg.mpr hx0.le)
          (inv_anti₀ (pseudoGoldenMean_pos hn) hgt.le) _
      · simp only [zero_add, pow_one]
        exact inv_strictAnti₀ (pseudoGoldenMean_pos hn) hgt
    linarith

/-- Lemma B.1(5): $\beta_n$ is strictly increasing in $n \ge 2$. -/
theorem pseudoGoldenMean_strictMono :
    StrictMonoOn pseudoGoldenMean { n : ℕ | 2 ≤ n } := by
  intro m hm n hn hmn
  change 2 ≤ m at hm
  change 2 ≤ n at hn
  have hsumm := sum_inv_pseudoGoldenMean_pow hm
  have hsumn := sum_inv_pseudoGoldenMean_pow hn
  have hgt : 1 < ∑ k ∈ Finset.range n, (pseudoGoldenMean m)⁻¹ ^ (k + 1) := by
    rw [← hsumm]
    refine Finset.sum_lt_sum_of_subset (Finset.range_mono hmn.le)
      (Finset.mem_range.mpr hmn) (Finset.notMem_range_self) ?_
      (fun _ _ _ ↦ pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hm).le) _)
    exact pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hm)) _
  by_contra hle
  push Not at hle
  have hle' : ∑ k ∈ Finset.range n, (pseudoGoldenMean m)⁻¹ ^ (k + 1) ≤
      ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact pow_le_pow_left₀ (inv_nonneg.mpr (pseudoGoldenMean_pos hm).le)
      (inv_anti₀ (pseudoGoldenMean_pos hn) hle) _
  linarith

private lemma eval_pseudoGoldenPoly_zero {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPoly n).eval 0 = -1 := by
  rw [eval_pseudoGoldenPoly, zero_pow (by omega : n ≠ 0), zero_sub, neg_eq_iff_add_eq_zero]
  have hsum : ∑ k ∈ Finset.range n, (0 : ℝ) ^ k = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      exact zero_pow hk0
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0
  linarith

/-- Lemma B.1(2) (odd case): when $n \ge 2$ is odd, $\beta_n$ is the unique real root of $p_n$. -/
theorem pseudoGoldenPoly_odd_real_root_eq {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    {x : ℝ} (hxp : (pseudoGoldenPoly n).eval x = 0) :
    x = pseudoGoldenMean n := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · exfalso
    have hmul := mul_sub_one_eval_pseudoGoldenPoly n x
    rw [hxp, mul_zero] at hmul
    have heven : Even (n + 1) := hodd.add_one
    have hp1 : 0 < x ^ (n + 1) := heven.pow_pos hneg.ne
    have hpn : x ^ n < 0 := hodd.pow_neg hneg
    linarith
  · rw [eval_pseudoGoldenPoly_zero hn] at hxp
    linarith
  · exact unique_pos_root_pseudoGoldenPoly hn hpos hxp

/-- Lemma B.1(2) (even case): when $n \ge 2$ is even, $p_n$ has a unique negative root
(lying in $(-1, 0)$), and $\beta_n$ and this negative root are the only real roots of $p_n$. -/
theorem existsUnique_neg_root_pseudoGoldenPoly_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃! x : ℝ, x < 0 ∧ (pseudoGoldenPoly n).eval x = 0 := by
  let g : ℝ → ℝ := fun t ↦ t ^ (n + 1) + 2 * t ^ n - 1
  have hg_iff : ∀ t : ℝ, 0 < t → ((pseudoGoldenPoly n).eval (-t) = 0 ↔ g t = 0) := by
    intro t ht
    have hmul := mul_sub_one_eval_pseudoGoldenPoly n (-t)
    have h1 : (-t) ^ n = t ^ n := heven.neg_pow t
    have h2 : (-t) ^ (n + 1) = -(t ^ (n + 1)) := heven.add_one.neg_pow t
    rw [h1, h2] at hmul
    have hne : -t - 1 ≠ 0 := by linarith
    constructor
    · intro h
      rw [h, mul_zero] at hmul
      dsimp [g]
      linarith
    · intro h
      dsimp [g] at h
      have hmul0 : (-t - 1) * (pseudoGoldenPoly n).eval (-t) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hg_strictMono : StrictMonoOn g (Set.Ici 0) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    dsimp [g]
    have h1 : a ^ (n + 1) < b ^ (n + 1) := pow_lt_pow_left₀ hab ha (by omega)
    have h2 : a ^ n < b ^ n := pow_lt_pow_left₀ hab ha (by omega)
    linarith
  have hg0 : g 0 = -1 := by
    dsimp [g]
    rw [zero_pow (by omega : n + 1 ≠ 0), zero_pow (by omega : n ≠ 0)]
    norm_num
  have hg1 : g 1 = 2 := by
    dsimp [g]
    norm_num
  have hcont : ContinuousOn g (Set.Icc 0 1) := by fun_prop
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀Icc, ht₀⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem0
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀Icc.1 ?_
    rintro rfl
    linarith
  refine ⟨-t₀, ⟨by linarith, (hg_iff t₀ ht₀_pos).mpr ht₀⟩, ?_⟩
  intro y ⟨hyneg, hyp⟩
  have hty : 0 < -y := by linarith
  have hgy : g (-y) = 0 := (hg_iff (-y) hty).mp (by simpa using hyp)
  have heq : -y = t₀ := by
    rcases lt_trichotomy (-y) t₀ with hlt | heq | hgt
    · linarith [hg_strictMono hty.le ht₀_pos.le hlt]
    · exact heq
    · linarith [hg_strictMono ht₀_pos.le hty.le hgt]
  linarith

theorem pseudoGoldenPoly_even_real_root_cases {n : ℕ} (hn : 2 ≤ n) (_heven : Even n)
    {x : ℝ} (hxp : (pseudoGoldenPoly n).eval x = 0) :
    x = pseudoGoldenMean n ∨ x < 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · exact Or.inr hneg
  · rw [eval_pseudoGoldenPoly_zero hn] at hxp
    linarith
  · exact Or.inl (unique_pos_root_pseudoGoldenPoly hn hpos hxp)

private lemma pseudoGoldenPolyC_eval_ne_zero_zero {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).eval 0 ≠ 0 := by
  rw [← map_pseudoGoldenPoly, eval_map]
  have h0 : (0 : ℂ) = algebraMap ℝ ℂ 0 := (map_zero _).symm
  rw [h0, eval₂_at_apply, eval_pseudoGoldenPoly_zero hn]
  norm_num

private lemma pseudoGoldenPolyC_eval_one_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).eval 1 ≠ 0 := by
  rw [eval_pseudoGoldenPolyC]
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  intro h
  have hre : ((1 : ℂ) - (n : ℂ)).re = 0 := by rw [h]; simp
  simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at hre
  have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  linarith

private lemma norm_add_one_eq_norm_add_one_imp {w : ℂ} (h : ‖w + 1‖ = ‖w‖ + 1) :
    w.im = 0 ∧ 0 ≤ w.re := by
  have hsq : ‖w + 1‖ ^ 2 = (‖w‖ + 1) ^ 2 := congrArg (· ^ 2) h
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hsq
  have hns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : w.re = ‖w‖ := by linarith
  have him : w.im ^ 2 = 0 := by nlinarith [norm_nonneg w]
  exact ⟨sq_eq_zero_iff.mp him, hre ▸ norm_nonneg w⟩

/-- Lemma B.1(3): every complex root $\lambda \neq \beta_n$ of $p_n$ satisfies
$|\lambda| < 1$. -/
theorem pseudoGoldenPolyC_root_norm_lt_one {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (pseudoGoldenPolyC n).eval z = 0) (hne : z ≠ (pseudoGoldenMean n : ℂ)) :
    ‖z‖ < 1 := by
  by_contra hge
  push Not at hge
  have hz0 : z ≠ 0 := fun h ↦ pseudoGoldenPolyC_eval_ne_zero_zero hn (h ▸ hz)
  have hz1 : z ≠ 1 := fun h ↦ pseudoGoldenPolyC_eval_one_ne_zero hn (h ▸ hz)
  have hmulC := mul_sub_one_eval_pseudoGoldenPolyC n z
  rw [hz, mul_zero] at hmulC
  have h2zn : 2 * z ^ n = z ^ (n + 1) + 1 := by linear_combination hmulC
  have htri1 : 2 * ‖z‖ ^ n ≤ ‖z‖ ^ (n + 1) + 1 := by
    calc 2 * ‖z‖ ^ n = ‖(2 : ℂ) * z ^ n‖ := by simp [norm_pow]
      _ = ‖z ^ (n + 1) + 1‖ := by rw [h2zn]
      _ ≤ ‖z ^ (n + 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ ^ (n + 1) + 1 := by simp [norm_pow]
  have hp_nonneg : 0 ≤ (‖z‖ - 1) * (pseudoGoldenPoly n).eval ‖z‖ := by
    rw [mul_sub_one_eval_pseudoGoldenPoly]
    linarith
  have hzn_eq : z ^ n = ∑ k ∈ Finset.range n, z ^ k := by
    rw [eval_pseudoGoldenPolyC, sub_eq_zero] at hz
    exact hz
  have hp_nonpos : (pseudoGoldenPoly n).eval ‖z‖ ≤ 0 := by
    rw [eval_pseudoGoldenPoly, sub_nonpos]
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
      _ = ‖∑ k ∈ Finset.range n, z ^ k‖ := by rw [hzn_eq]
      _ ≤ ∑ k ∈ Finset.range n, ‖z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖z‖ ^ k := by simp [norm_pow]
  have hle_beta : ‖z‖ ≤ pseudoGoldenMean n := by
    by_contra hgt_b
    push Not at hgt_b
    have hlt_sum : ∑ k ∈ Finset.range n, ‖z‖⁻¹ ^ (k + 1) <
        ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z))
          (inv_anti₀ (pseudoGoldenMean_pos hn) hgt_b.le) _
      · simp only [zero_add, pow_one]
        exact inv_strictAnti₀ (pseudoGoldenMean_pos hn) hgt_b
    have hinv_le : 1 ≤ ∑ k ∈ Finset.range n, ‖z‖⁻¹ ^ (k + 1) := by
      rw [sum_inv_pow_eq_div (by positivity),
        one_le_div (pow_pos (by positivity) n)]
      rw [eval_pseudoGoldenPoly, sub_nonpos] at hp_nonpos
      exact hp_nonpos
    linarith [sum_inv_pseudoGoldenMean_pow hn]
  have hcases : ‖z‖ = 1 ∨ ‖z‖ = pseudoGoldenMean n := by
    by_contra hneither
    push Not at hneither
    have h1lt : 1 < ‖z‖ := lt_of_le_of_ne hge (Ne.symm hneither.1)
    have hltb : ‖z‖ < pseudoGoldenMean n := lt_of_le_of_ne hle_beta hneither.2
    have hgt_sum : ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) <
        ∑ k ∈ Finset.range n, ‖z‖⁻¹ ^ (k + 1) := by
      refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le)
          (inv_anti₀ (by linarith) hltb.le) _
      · simp only [zero_add, pow_one]
        exact inv_strictAnti₀ (by linarith) hltb
    rw [sum_inv_pseudoGoldenMean_pow hn, sum_inv_pow_eq_div (by positivity),
      one_lt_div (pow_pos (by positivity) n)] at hgt_sum
    rw [eval_pseudoGoldenPoly] at hp_nonneg
    have : 0 < ‖z‖ - 1 := sub_pos.mpr h1lt
    nlinarith
  rcases hcases with hnorm1 | hnormb
  · have heq_norm : ‖z ^ (n + 1) + 1‖ = ‖z ^ (n + 1)‖ + 1 := by
      rw [← h2zn, norm_mul, norm_pow, Complex.norm_ofNat, norm_pow, hnorm1]
      norm_num
    obtain ⟨him, hre⟩ := norm_add_one_eq_norm_add_one_imp heq_norm
    have hzn1_re : (z ^ (n + 1)).re = 1 := by
      have h1 : ‖z ^ (n + 1)‖ = 1 := by rw [norm_pow, hnorm1, one_pow]
      have h2 : (z ^ (n + 1)).re * (z ^ (n + 1)).re + (z ^ (n + 1)).im * (z ^ (n + 1)).im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, h1, one_pow]
      rw [him] at h2
      nlinarith
    have hzn1 : z ^ (n + 1) = 1 := Complex.ext hzn1_re him
    have hzn1' : z ^ n = 1 := by
      have : (2 : ℂ) * z ^ n = (2 : ℂ) * 1 := by rw [h2zn, hzn1]; norm_num
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
    have hz_eq1 : z = 1 := by
      have : z ^ (n + 1) = z ^ n * z := pow_succ z n
      rw [hzn1, hzn1', one_mul] at this
      exact this.symm
    exact hz1 hz_eq1
  · have heq_norm : ‖z ^ (n + 1) + 1‖ = ‖z ^ (n + 1)‖ + 1 := by
      rw [← h2zn, norm_mul, norm_pow, hnormb, Complex.norm_ofNat]
      have hb2 : 2 * pseudoGoldenMean n ^ n = pseudoGoldenMean n ^ (n + 1) + 1 := by
        have h := mul_sub_one_eval_pseudoGoldenPoly n (pseudoGoldenMean n)
        rw [eval_pseudoGoldenPoly_pseudoGoldenMean hn, mul_zero] at h
        linarith
      rw [norm_pow, hnormb, hb2]
    obtain ⟨him, _⟩ := norm_add_one_eq_norm_add_one_imp heq_norm
    have hzn_im : (z ^ n).im = 0 := by
      have : (2 * z ^ n).im = (z ^ (n + 1) + 1).im := congrArg Complex.im h2zn
      simp only [Complex.re_ofNat, Complex.mul_im, Complex.im_ofNat, zero_mul, add_zero,
        Complex.add_im, Complex.one_im, him] at this
      linarith
    have hz_im : z.im = 0 := by
      have hsucc : z ^ (n + 1) = z ^ n * z := pow_succ z n
      have him' : (z ^ (n + 1)).im = (z ^ n * z).im := congrArg Complex.im hsucc
      rw [him, Complex.mul_im, hzn_im, zero_mul, add_zero] at him'
      have hzn_ne : (z ^ n).re ≠ 0 := by
        intro hre0
        have : z ^ n = 0 := Complex.ext hre0 hzn_im
        exact pow_ne_zero n hz0 this
      exact (mul_eq_zero.mp him'.symm).resolve_left hzn_ne
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl hz_im
    have hre_eval : (pseudoGoldenPoly n).eval z.re = 0 := by
      have hmap : algebraMap ℝ ℂ ((pseudoGoldenPoly n).eval z.re) = 0 := by
        rw [← eval₂_at_apply, ← eval_map, map_pseudoGoldenPoly]
        exact (congrArg (eval · (pseudoGoldenPolyC n)) hz_real.symm).trans hz
      exact (map_eq_zero (algebraMap ℝ ℂ)).mp hmap
    have hzre_eq : z.re = pseudoGoldenMean n := by
      have hnorm_re : |z.re| = pseudoGoldenMean n := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hz_real, hnormb]
      rcases abs_cases z.re with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · linarith
      · exfalso
        have hneg' : z.re < 0 := by linarith [pseudoGoldenMean_pos hn]
        have hmul := mul_sub_one_eval_pseudoGoldenPoly n z.re
        rw [hre_eval, mul_zero] at hmul
        have hsub_ne : z.re - 1 ≠ 0 := by linarith
        have hroot1 : z.re ^ (n + 1) - 2 * z.re ^ n + 1 = 0 := hmul.symm
        have habs_b : -z.re = pseudoGoldenMean n := by linarith
        rcases Nat.even_or_odd n with hev | hodd
        · have h1 : z.re ^ n = pseudoGoldenMean n ^ n := by
            calc z.re ^ n = (-(-z.re)) ^ n := by ring
              _ = (-z.re) ^ n := hev.neg_pow _
              _ = pseudoGoldenMean n ^ n := by rw [habs_b]
          have h2 : z.re ^ (n + 1) = -(pseudoGoldenMean n ^ (n + 1)) := by
            calc z.re ^ (n + 1) = (-(-z.re)) ^ (n + 1) := by ring
              _ = -((-z.re) ^ (n + 1)) := hev.add_one.neg_pow _
              _ = -(pseudoGoldenMean n ^ (n + 1)) := by rw [habs_b]
          have hb_eq := mul_sub_one_eval_pseudoGoldenPoly n (pseudoGoldenMean n)
          rw [eval_pseudoGoldenPoly_pseudoGoldenMean hn, mul_zero] at hb_eq
          rw [h1, h2] at hroot1
          linarith [pow_pos (pseudoGoldenMean_pos hn) (n + 1)]
        · have h1 : z.re ^ n = -(pseudoGoldenMean n ^ n) := by
            calc z.re ^ n = (-(-z.re)) ^ n := by ring
              _ = -((-z.re) ^ n) := hodd.neg_pow _
              _ = -(pseudoGoldenMean n ^ n) := by rw [habs_b]
          have h2 : z.re ^ (n + 1) = pseudoGoldenMean n ^ (n + 1) := by
            calc z.re ^ (n + 1) = (-(-z.re)) ^ (n + 1) := by ring
              _ = (-z.re) ^ (n + 1) := hodd.add_one.neg_pow _
              _ = pseudoGoldenMean n ^ (n + 1) := by rw [habs_b]
          rw [h1, h2] at hroot1
          linarith [pow_pos (pseudoGoldenMean_pos hn) (n + 1),
            pow_pos (pseudoGoldenMean_pos hn) n]
    exact hne (hz_real.trans (congrArg Complex.ofReal hzre_eq))

/-- Lemma B.1(3): every complex root $\lambda$ of $p_n$ satisfies
$|\lambda| > 3^{-1/n}$. -/
theorem pseudoGoldenPolyC_root_norm_gt_rpow {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : (pseudoGoldenPolyC n).eval z = 0) :
    (3 : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) < ‖z‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hbeta : z = (pseudoGoldenMean n : ℂ)
  · subst hbeta
    rw [Complex.norm_real, Real.norm_of_nonneg (pseudoGoldenMean_pos hn).le]
    have h3lt1 : (3 : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hn_pos)
    exact h3lt1.trans (pseudoGoldenMean_gt_one hn)
  · have hlt1 : ‖z‖ < 1 := pseudoGoldenPolyC_root_norm_lt_one hn hz hbeta
    have hz0 : z ≠ 0 := fun h ↦ pseudoGoldenPolyC_eval_ne_zero_zero hn (h ▸ hz)
    have hmulC := mul_sub_one_eval_pseudoGoldenPolyC n z
    rw [hz, mul_zero] at hmulC
    have h2zn : 2 * z ^ n = z ^ (n + 1) + 1 := by linear_combination hmulC
    have htri : 1 - ‖z‖ ^ (n + 1) ≤ 2 * ‖z‖ ^ n := by
      have h2 : ‖(1 : ℂ)‖ - ‖-z ^ (n + 1)‖ ≤ ‖(1 : ℂ) - -z ^ (n + 1)‖ :=
        norm_sub_norm_le _ _
      rw [sub_neg_eq_add, add_comm (1 : ℂ), ← h2zn, norm_mul, norm_pow, Complex.norm_ofNat,
        norm_neg, norm_pow, norm_one] at h2
      exact h2
    have hprod : 1 < ‖z‖ ^ n * 3 := by
      have hzn_pos : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.mpr hz0) n
      have hpow_succ : ‖z‖ ^ (n + 1) = ‖z‖ ^ n * ‖z‖ := pow_succ ‖z‖ n
      nlinarith
    have hthird : (3 : ℝ)⁻¹ < ‖z‖ ^ n := by linarith
    calc (3 : ℝ) ^ (-(1 : ℝ) / (n : ℝ))
        = ((3 : ℝ)⁻¹) ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
      _ < (‖z‖ ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_lt_rpow (by norm_num) hthird (one_div_pos.mpr hn_pos)
      _ = ‖z‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]

private lemma two_mul_two_mul_pow_gt_succ_pow {n : ℕ} (hn : 2 ≤ n) :
    (n + 1 : ℝ) ^ (n + 1) < 2 * (2 * (n : ℝ)) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hquad : ((k : ℝ) * ((k : ℝ) + 2)) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hpow_le : (((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hquad)
    have hfront : ((k : ℝ) + 2) ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      nlinarith
    have hratio : ((k : ℝ) + 2) ^ (k + 2) * (2 * (k : ℝ)) ^ k ≤
        (2 * ((k : ℝ) + 1)) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) := by
      have hid : (((k : ℝ) + 2) ^ (k + 2) * (2 * (k : ℝ)) ^ k) /
          ((2 * ((k : ℝ) + 1)) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1)) =
          (((k : ℝ) + 2) ^ 2 / (2 * ((k : ℝ) + 1) ^ 2)) *
            (((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ^ k := by
        have h1 : ((k : ℝ) + 2) ^ (k + 2) = ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 2) ^ k := by
          rw [← pow_add]; ring_nf
        have h2 : (2 * ((k : ℝ) + 1)) ^ (k + 1) =
            2 * ((k : ℝ) + 1) * (2 ^ k * ((k : ℝ) + 1) ^ k) := by
          rw [mul_pow, pow_succ, pow_succ]; ring
        have h3 : ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := pow_succ' _ k
        have h4 : (2 * (k : ℝ)) ^ k = 2 ^ k * (k : ℝ) ^ k := mul_pow 2 (k : ℝ) k
        rw [h1, h2, h3, h4, div_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      have hle1 : (((k : ℝ) + 2) ^ (k + 2) * (2 * (k : ℝ)) ^ k) /
          ((2 * ((k : ℝ) + 1)) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1)) ≤ 1 := by
        rw [hid]
        calc (((k : ℝ) + 2) ^ 2 / (2 * ((k : ℝ) + 1) ^ 2)) *
              (((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ^ k
            ≤ 1 * 1 := mul_le_mul ((div_le_one (by positivity)).mpr hfront) hpow_le
              (by positivity) zero_le_one
          _ = 1 := one_mul 1
      exact (div_le_one (by positivity)).mp hle1
    have hmul : ((k : ℝ) + 2) ^ (k + 2) * (2 * (k : ℝ)) ^ k <
        2 * (2 * ((k : ℝ) + 1)) ^ (k + 1) * (2 * (k : ℝ)) ^ k := by
      calc ((k : ℝ) + 2) ^ (k + 2) * (2 * (k : ℝ)) ^ k
          ≤ (2 * ((k : ℝ) + 1)) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) := hratio
        _ < (2 * ((k : ℝ) + 1)) ^ (k + 1) * (2 * (2 * (k : ℝ)) ^ k) :=
          mul_lt_mul_of_pos_left ih (by positivity)
        _ = 2 * (2 * ((k : ℝ) + 1)) ^ (k + 1) * (2 * (k : ℝ)) ^ k := by ring
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hcast2 : 2 * ((k + 1 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rw [hcast, hcast2]
    exact lt_of_mul_lt_mul_right hmul (by positivity)

/-- Lemma B.1(4): all complex roots of $p_n$ are simple. -/
theorem pseudoGoldenPolyC_separable {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).Separable := by
  rw [Polynomial.separable_def]
  have hpoly_eq : (X - 1) * pseudoGoldenPolyC n = X ^ (n + 1) - 2 * X ^ n + 1 := by
    have hgeom : (∑ k ∈ Finset.range n, (X : ℂ[X]) ^ k) * (X - 1) = X ^ n - 1 :=
      geom_sum_mul (X : ℂ[X]) n
    calc (X - 1) * pseudoGoldenPolyC n
        = (X - 1) * X ^ n - (∑ k ∈ Finset.range n, (X : ℂ[X]) ^ k) * (X - 1) := by
            rw [pseudoGoldenPolyC_def]; ring
      _ = (X - 1) * X ^ n - (X ^ n - 1) := by rw [hgeom]
      _ = X ^ (n + 1) - 2 * X ^ n + 1 := by rw [pow_succ']; ring
  have hderiv_eq : pseudoGoldenPolyC n + (X - 1) * derivative (pseudoGoldenPolyC n) =
      X ^ (n - 1) * (C ((n : ℂ) + 1) * X - C (2 * (n : ℂ))) := by
    have hd := congrArg derivative hpoly_eq
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, one_mul, zero_mul,
      derivative_add, derivative_X_pow, derivative_ofNat, add_zero, sub_zero, zero_add] at hd
    have hpowX : (X : ℂ[X]) ^ (n + 1 - 1) = X ^ (n - 1) * X := by
      have hsub1 : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub1, pow_succ]
    rw [hpowX] at hd
    calc pseudoGoldenPolyC n + (X - 1) * derivative (pseudoGoldenPolyC n)
        = C (((n + 1 : ℕ) : ℂ)) * (X ^ (n - 1) * X) - 2 * (C ((n : ℂ)) * X ^ (n - 1)) := hd
      _ = X ^ (n - 1) * (C ((n : ℂ) + 1) * X - C (2 * (n : ℂ))) := by
          simp only [Nat.cast_add, Nat.cast_one, C_add, C_1, C_mul, C_ofNat]
          ring
  have hcop_X : IsCoprime (X : ℂ[X]) (pseudoGoldenPolyC n) := by
    have hX : (X : ℂ[X]) = X - C 0 := by simp
    rw [hX]
    exact (irreducible_X_sub_C 0).coprime_iff_not_dvd.mpr
      (fun hdvd ↦ pseudoGoldenPolyC_eval_ne_zero_zero hn (dvd_iff_isRoot.mp hdvd))
  have hcop_pow : IsCoprime ((X : ℂ[X]) ^ (n - 1)) (pseudoGoldenPolyC n) :=
    hcop_X.pow_left
  have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have : (((n : ℂ) + 1)).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at this
    linarith
  have hlin_eq : C ((n : ℂ) + 1) * X - C (2 * (n : ℂ)) =
      C ((n : ℂ) + 1) * (X - C (2 * (n : ℂ) / ((n : ℂ) + 1))) := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hn1_ne]
  have hroot_ne : (pseudoGoldenPolyC n).eval (2 * (n : ℂ) / ((n : ℂ) + 1)) ≠ 0 := by
    intro hz
    let z0 : ℂ := ((2 * (n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hz0_eq : 2 * (n : ℂ) / ((n : ℂ) + 1) = z0 := by
      dsimp [z0]; push_cast; rfl
    rw [hz0_eq] at hz
    have hnorm_gt1 : 1 < ‖z0‖ := by
      dsimp [z0]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_lt_div (by positivity)]
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hz_beta : z0 = (pseudoGoldenMean n : ℂ) := by
      by_contra hne
      linarith [pseudoGoldenPolyC_root_norm_lt_one hn hz hne]
    have hbeta_val : pseudoGoldenMean n = 2 * (n : ℝ) / ((n : ℝ) + 1) :=
      Complex.ofReal_injective (hz_beta.symm)
    have h2sub := two_sub_pseudoGoldenMean_eq hn
    rw [hbeta_val] at h2sub
    have hident : (n + 1 : ℝ) ^ (n + 1) = 2 * (2 * (n : ℝ)) ^ n := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have hsub' : 2 - 2 * (n : ℝ) / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by
        field_simp; ring
      rw [hsub', inv_div, div_pow] at h2sub
      rw [div_eq_div_iff hn1_pos.ne' (pow_ne_zero n h2n_pos.ne')] at h2sub
      linear_combination -h2sub
    linarith [two_mul_two_mul_pow_gt_succ_pow hn]
  have hcop_lin : IsCoprime (C ((n : ℂ) + 1) * X - C (2 * (n : ℂ))) (pseudoGoldenPolyC n) := by
    rw [hlin_eq]
    refine IsCoprime.mul_left ?_ ?_
    · exact ⟨C (((n : ℂ) + 1)⁻¹), 0, by
        rw [← C_mul, inv_mul_cancel₀ hn1_ne, C_1, zero_mul, add_zero]⟩
    · exact (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
        (fun hdvd ↦ hroot_ne (dvd_iff_isRoot.mp hdvd))
  have hcop_prod : IsCoprime
      (pseudoGoldenPolyC n + (X - 1) * derivative (pseudoGoldenPolyC n))
      (pseudoGoldenPolyC n) := by
    rw [hderiv_eq]
    exact hcop_pow.mul_left hcop_lin
  obtain ⟨a, b, hab⟩ := hcop_prod
  refine ⟨a + b, a * (X - 1), ?_⟩
  linear_combination hab

private lemma pseudoGoldenPolyC_roots_card {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).roots.card = n := by
  have hsplits := IsAlgClosed.splits (pseudoGoldenPolyC n)
  rw [Polynomial.splits_iff_card_roots] at hsplits
  rw [hsplits, pseudoGoldenPolyC_natDegree hn]

private lemma pseudoGoldenPolyC_roots_nodup {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenPolyC n).roots.Nodup :=
  Polynomial.nodup_roots (pseudoGoldenPolyC_separable hn)

/-- Roots of `pseudoGoldenPolyC n` sorted by nonincreasing complex modulus. -/
noncomputable def sortedRootsList (n : ℕ) : List ℂ :=
  List.insertionSort (fun a b : ℂ ↦ ‖b‖ ≤ ‖a‖) (pseudoGoldenPolyC n).roots.toList

private lemma sortedRootsList_perm (n : ℕ) :
    (sortedRootsList n).Perm (pseudoGoldenPolyC n).roots.toList :=
  List.perm_insertionSort _ _

private lemma sortedRootsList_length {n : ℕ} (hn : 2 ≤ n) :
    (sortedRootsList n).length = n := by
  rw [sortedRootsList, List.length_insertionSort, Multiset.length_toList,
    pseudoGoldenPolyC_roots_card hn]

/-- The $n$ distinct complex roots $\lambda_1, \dots, \lambda_n$ of $p_n$, indexed by `Fin n`
and ordered so that $|\lambda_1| > |\lambda_2| \ge \cdots \ge |\lambda_n|$ with
$\lambda_1 = \beta_n$. -/
noncomputable def orderedRoots {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ℂ :=
  (sortedRootsList n)[i.1]'(by rw [sortedRootsList_length hn]; exact i.2)

lemma orderedRoots_mem_roots {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    orderedRoots hn i ∈ (pseudoGoldenPolyC n).roots := by
  have hmem : orderedRoots hn i ∈ sortedRootsList n := List.getElem_mem _
  rwa [sortedRootsList, List.mem_insertionSort, Multiset.mem_toList] at hmem

lemma eval_pseudoGoldenPolyC_orderedRoots {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (pseudoGoldenPolyC n).eval (orderedRoots hn i) = 0 := by
  have hm := orderedRoots_mem_roots hn i
  rw [mem_roots (pseudoGoldenPolyC_monic n).ne_zero, IsRoot] at hm
  exact hm

lemma orderedRoots_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (orderedRoots hn) := by
  intro i j hij
  have hnodup : (sortedRootsList n).Nodup := by
    refine (sortedRootsList_perm n).nodup_iff.mpr ?_
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact pseudoGoldenPolyC_roots_nodup hn
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)

lemma orderedRoots_norm_anti {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≤ j) :
    ‖orderedRoots hn j‖ ≤ ‖orderedRoots hn i‖ := by
  have hpair : (sortedRootsList n).Pairwise (fun a b : ℂ ↦ ‖b‖ ≤ ‖a‖) :=
    List.pairwise_insertionSort _ _
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact hpair.rel_get_of_lt hlt

lemma orderedRoots_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    orderedRoots hn ⟨0, by omega⟩ = (pseudoGoldenMean n : ℂ) := by
  have hb_mem : (pseudoGoldenMean n : ℂ) ∈ sortedRootsList n := by
    rw [sortedRootsList, List.mem_insertionSort, Multiset.mem_toList,
      mem_roots (pseudoGoldenPolyC_monic n).ne_zero, IsRoot,
      eval_pseudoGoldenPolyC_pseudoGoldenMean hn]
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hb_mem
  have hklt : k < n := by rw [sortedRootsList_length hn] at hk; exact hk
  have hkeq' : orderedRoots hn ⟨k, hklt⟩ = (pseudoGoldenMean n : ℂ) := hkeq
  have hkfin : (⟨k, hklt⟩ : Fin n) = ⟨0, by omega⟩ := by
    by_contra hne
    have hgt0 : (⟨0, by omega⟩ : Fin n) < ⟨k, hklt⟩ := by
      change 0 < k
      have : k ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      omega
    have hanti := orderedRoots_norm_anti hn hgt0.le
    have h0_ne : orderedRoots hn ⟨0, by omega⟩ ≠ (pseudoGoldenMean n : ℂ) := by
      intro h0
      exact hne (orderedRoots_injective hn (hkeq'.trans h0.symm))
    have hlt1 := pseudoGoldenPolyC_root_norm_lt_one hn
      (eval_pseudoGoldenPolyC_orderedRoots hn ⟨0, by omega⟩) h0_ne
    have hbnorm : ‖orderedRoots hn ⟨k, hklt⟩‖ = pseudoGoldenMean n := by
      rw [hkeq', Complex.norm_real, Real.norm_of_nonneg (pseudoGoldenMean_pos hn).le]
    linarith [pseudoGoldenMean_gt_one hn]
  calc orderedRoots hn ⟨0, by omega⟩
      = orderedRoots hn ⟨k, hklt⟩ := congrArg (orderedRoots hn) hkfin.symm
    _ = (pseudoGoldenMean n : ℂ) := hkeq'

private lemma list_map_prod_eq_fin_prod {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (l.map f).prod = ∏ i : Fin l.length, f l[i.1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

lemma pseudoGoldenPolyC_eq_prod_orderedRoots {n : ℕ} (hn : 2 ≤ n) :
    pseudoGoldenPolyC n = ∏ i : Fin n, (X - C (orderedRoots hn i)) := by
  have hprod := (IsAlgClosed.splits (pseudoGoldenPolyC n)).eq_prod_roots_of_monic
    (pseudoGoldenPolyC_monic n)
  have hperm := sortedRootsList_perm n
  have hmult : (pseudoGoldenPolyC n).roots = Multiset.ofList (sortedRootsList n) := by
    rw [← Multiset.coe_toList (pseudoGoldenPolyC n).roots]
    exact Multiset.coe_eq_coe.mpr hperm.symm
  rw [hprod, hmult, Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
  have hlen : (sortedRootsList n).length = n := sortedRootsList_length hn
  refine Finset.prod_bij (fun (i : Fin (sortedRootsList n).length) _ ↦ (⟨i.1, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ i₂ _ _ h ↦ Fin.ext (congrArg (fun x : Fin n ↦ x.1) h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ rfl)

lemma prod_orderedRoots {n : ℕ} (hn : 2 ≤ n) :
    ∏ i : Fin n, orderedRoots hn i = (-1 : ℂ) ^ (n + 1) := by
  have h := congrArg (eval 0) (pseudoGoldenPolyC_eq_prod_orderedRoots hn)
  simp only [eval_pseudoGoldenPolyC, zero_pow (by omega : n ≠ 0), zero_sub, eval_prod, eval_sub,
    eval_X, eval_C] at h
  have hsum : (∑ k ∈ Finset.range n, (0 : ℂ) ^ k) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [zero_pow hk0]
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
  rw [hsum] at h
  have hprod_neg : ∏ i : Fin n, -orderedRoots hn i =
      (-1 : ℂ) ^ n * ∏ i : Fin n, orderedRoots hn i := by
    calc ∏ i : Fin n, -orderedRoots hn i
        = ∏ i : Fin n, (-1 : ℂ) * orderedRoots hn i := by simp
      _ = (∏ _i : Fin n, (-1 : ℂ)) * ∏ i : Fin n, orderedRoots hn i := Finset.prod_mul_distrib
      _ = (-1 : ℂ) ^ n * ∏ i : Fin n, orderedRoots hn i := by simp
  rw [hprod_neg] at h
  calc ∏ i : Fin n, orderedRoots hn i
      = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * ∏ i : Fin n, orderedRoots hn i) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : ℂ) ^ n * (-1 : ℂ) := by rw [← h]
    _ = (-1 : ℂ) ^ (n + 1) := by rw [pow_succ]

lemma prod_norm_orderedRoots {n : ℕ} (hn : 2 ≤ n) :
    ∏ i : Fin n, ‖orderedRoots hn i‖ = 1 := by
  rw [← norm_prod, prod_orderedRoots hn, norm_pow, norm_neg, norm_one, one_pow]

/-- Second largest root modulus $|\lambda_2|$. -/
noncomputable def secondRootModulus {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  ‖orderedRoots hn ⟨1, by omega⟩‖

lemma orderedRoots_norm_lt_one {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    ‖orderedRoots hn i‖ < 1 := by
  refine pseudoGoldenPolyC_root_norm_lt_one hn (eval_pseudoGoldenPolyC_orderedRoots hn i) ?_
  rw [← orderedRoots_zero_eq hn]
  exact fun h ↦ hi (orderedRoots_injective hn h)

lemma secondRootModulus_lt_one {n : ℕ} (hn : 2 ≤ n) :
    secondRootModulus hn < 1 :=
  orderedRoots_norm_lt_one hn (by simp [Fin.ext_iff])

lemma secondRootModulus_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < secondRootModulus hn := by
  have h := pseudoGoldenPolyC_root_norm_gt_rpow hn
    (eval_pseudoGoldenPolyC_orderedRoots hn ⟨1, by omega⟩)
  exact (Real.rpow_pos_of_pos (by norm_num) _).trans h

private lemma finset_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf0 a (Finset.mem_insert_self a t)
    have hac := hfc a (Finset.mem_insert_self a t)
    have hprod0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hac
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi)))
      hprod0 (ha0.trans hac)

/-- Lemma B.1(3): $|\lambda_2| \ge \beta_n^{-1/(n-1)}$ for all $n \ge 2$. -/
theorem secondRootModulus_ge_rpow {n : ℕ} (hn : 2 ≤ n) :
    (pseudoGoldenMean n) ^ (-(1 : ℝ) / ((n : ℝ) - 1)) ≤ secondRootModulus hn := by
  have hprod := prod_norm_orderedRoots hn
  let i0 : Fin n := ⟨0, by omega⟩
  have hsplit : ∏ i : Fin n, ‖orderedRoots hn i‖ =
      ‖orderedRoots hn i0‖ * ∏ i ∈ Finset.univ.erase i0, ‖orderedRoots hn i‖ :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
  rw [hsplit, orderedRoots_zero_eq hn, Complex.norm_real,
    Real.norm_of_nonneg (pseudoGoldenMean_pos hn).le] at hprod
  have hle_pow : ∏ i ∈ Finset.univ.erase i0, ‖orderedRoots hn i‖ ≤
      (secondRootModulus hn) ^ (n - 1) := by
    have hcard : (Finset.univ.erase i0).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    rw [← hcard]
    refine finset_prod_le_pow _ _ _ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
    rw [Finset.mem_erase] at hi
    dsimp [i0] at hi
    have h1le : (⟨1, by omega⟩ : Fin n) ≤ i := by
      change 1 ≤ i.1
      have : i.1 ≠ 0 := fun h0 ↦ hi.1 (Fin.ext h0)
      omega
    exact orderedRoots_norm_anti hn h1le
  have h1le : 1 ≤ (secondRootModulus hn) ^ (n - 1) * pseudoGoldenMean n := by
    nlinarith [pseudoGoldenMean_pos hn]
  have hb_inv : (pseudoGoldenMean n)⁻¹ ≤ (secondRootModulus hn) ^ (n - 1) := by
    rw [inv_le_iff_one_le_mul₀ (pseudoGoldenMean_pos hn)]
    exact h1le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  calc (pseudoGoldenMean n) ^ (-(1 : ℝ) / ((n : ℝ) - 1))
      = ((pseudoGoldenMean n)⁻¹) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
        rw [Real.inv_rpow (pseudoGoldenMean_pos hn).le,
          ← Real.rpow_neg (pseudoGoldenMean_pos hn).le]
        congr 1; ring
    _ ≤ ((secondRootModulus hn) ^ (n - 1)) ^ ((1 : ℝ) / ((n : ℝ) - 1)) :=
        Real.rpow_le_rpow (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) hb_inv
          (one_div_pos.mpr hn1_pos).le
    _ = secondRootModulus hn := by
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one,
          ← Real.rpow_mul (secondRootModulus_pos hn).le,
          mul_one_div_cancel hn1_pos.ne', Real.rpow_one]

/-- Lemma B.1(3): for $n = 2$, $|\lambda_2| = \beta_2^{-1}$. -/
theorem secondRootModulus_eq_two :
    secondRootModulus (by omega : 2 ≤ 2) = (pseudoGoldenMean 2)⁻¹ := by
  have hn : 2 ≤ 2 := le_rfl
  have hprod := prod_norm_orderedRoots hn
  rw [Fin.prod_univ_two] at hprod
  have h0 : orderedRoots hn 0 = (pseudoGoldenMean 2 : ℂ) := orderedRoots_zero_eq hn
  rw [h0, Complex.norm_real, Real.norm_of_nonneg (pseudoGoldenMean_pos hn).le] at hprod
  change pseudoGoldenMean 2 * secondRootModulus hn = 1 at hprod
  exact eq_inv_of_mul_eq_one_right hprod

/-- Lemma B.1(3): for $n = 3$, $|\lambda_2| = \beta_3^{-1/2}$. -/
theorem secondRootModulus_eq_three :
    secondRootModulus (by omega : 2 ≤ 3) = (pseudoGoldenMean 3) ^ (-(1 : ℝ) / 2) := by
  have hn : 2 ≤ 3 := by omega
  let z2 := orderedRoots hn ⟨1, by omega⟩
  let z3 := orderedRoots hn ⟨2, by omega⟩
  have hz2_eval : (pseudoGoldenPolyC 3).eval z2 = 0 :=
    eval_pseudoGoldenPolyC_orderedRoots hn ⟨1, by omega⟩
  have hconj_eval : (pseudoGoldenPolyC 3).eval (star z2) = 0 := by
    have hstar := aeval_conj (pseudoGoldenPoly 3) z2
    simp only [aeval_def, ← eval_map, map_pseudoGoldenPoly, Complex.star_def] at hstar ⊢
    rw [hstar, hz2_eval, map_zero]
  have hz2_nonreal : z2.im ≠ 0 := by
    intro him
    have hz2_real : z2 = (z2.re : ℂ) := Complex.ext rfl him
    have hre : (pseudoGoldenPoly 3).eval z2.re = 0 := by
      have hmap : algebraMap ℝ ℂ ((pseudoGoldenPoly 3).eval z2.re) = 0 := by
        rw [← eval₂_at_apply, ← eval_map, map_pseudoGoldenPoly]
        exact (congrArg (eval · (pseudoGoldenPolyC 3)) hz2_real.symm).trans hz2_eval
      exact (map_eq_zero (algebraMap ℝ ℂ)).mp hmap
    have hreal_eq := pseudoGoldenPoly_odd_real_root_eq hn (by decide) hre
    have h01 : (⟨1, by omega⟩ : Fin 3) = ⟨0, by omega⟩ :=
      orderedRoots_injective hn (hz2_real.trans
        ((congrArg Complex.ofReal hreal_eq).trans (orderedRoots_zero_eq hn).symm))
    simp at h01
  have hstar_mem : star z2 ∈ sortedRootsList 3 := by
    rw [sortedRootsList, List.mem_insertionSort, Multiset.mem_toList,
      mem_roots (pseudoGoldenPolyC_monic 3).ne_zero, IsRoot, hconj_eval]
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hstar_mem
  have hklt : k < 3 := by rw [sortedRootsList_length hn] at hk; exact hk
  have hkeq' : orderedRoots hn ⟨k, hklt⟩ = star z2 := hkeq
  have hk2 : k = 2 := by
    have hne0 : (⟨k, hklt⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by
      intro h0
      rw [h0, orderedRoots_zero_eq hn] at hkeq'
      have him0 : (star z2).im = 0 := by rw [← hkeq']; simp
      simp only [Complex.star_def, Complex.conj_im, neg_eq_zero] at him0
      exact hz2_nonreal him0
    have hne1 : (⟨k, hklt⟩ : Fin 3) ≠ ⟨1, by omega⟩ := by
      intro h1
      have hsame : z2 = star z2 := (congrArg (orderedRoots hn) h1).symm.trans hkeq'
      have him0 : z2.im = 0 := by
        have := congrArg Complex.im hsame
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact hz2_nonreal him0
    have : k ≠ 0 := fun h ↦ hne0 (Fin.ext h)
    have : k ≠ 1 := fun h ↦ hne1 (Fin.ext h)
    omega
  have hz3_eq : z3 = star z2 := by
    have : (⟨2, by omega⟩ : Fin 3) = ⟨k, hklt⟩ := Fin.ext hk2.symm
    change orderedRoots hn ⟨2, by omega⟩ = star z2
    rw [this]
    exact hkeq'
  have hnorm_eq : ‖z3‖ = ‖z2‖ := by
    rw [hz3_eq]
    exact Complex.norm_conj z2
  have hprod := prod_norm_orderedRoots hn
  rw [Fin.prod_univ_three] at hprod
  have h0 : orderedRoots hn 0 = (pseudoGoldenMean 3 : ℂ) := orderedRoots_zero_eq hn
  rw [h0, Complex.norm_real, Real.norm_of_nonneg (pseudoGoldenMean_pos hn).le] at hprod
  change pseudoGoldenMean 3 * ‖z2‖ * ‖z3‖ = 1 at hprod
  rw [hnorm_eq] at hprod
  have hsq : (secondRootModulus hn) ^ 2 = (pseudoGoldenMean 3)⁻¹ := by
    change ‖z2‖ ^ 2 = (pseudoGoldenMean 3)⁻¹
    have hmul1 : ‖z2‖ ^ 2 * pseudoGoldenMean 3 = 1 := by
      linarith [show pseudoGoldenMean 3 * (‖z2‖ ^ 2) = pseudoGoldenMean 3 * ‖z2‖ * ‖z2‖ by ring]
    exact eq_inv_of_mul_eq_one_left hmul1
  calc secondRootModulus hn
      = ((secondRootModulus hn) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (secondRootModulus_pos hn).le]
        norm_num
    _ = ((pseudoGoldenMean 3)⁻¹) ^ ((1 : ℝ) / 2) := by rw [hsq]
    _ = (pseudoGoldenMean 3) ^ (-(1 : ℝ) / 2) := by
        rw [Real.inv_rpow (pseudoGoldenMean_pos hn).le,
          ← Real.rpow_neg (pseudoGoldenMean_pos hn).le]
        congr 1; ring

private lemma norm_one_add_eq_one_sub_norm_imp {w : ℂ} (h : ‖w + 1‖ = 1 - ‖w‖) :
    w.im = 0 ∧ w.re ≤ 0 := by
  have hle1 : ‖w‖ ≤ 1 := by linarith [norm_nonneg (w + 1)]
  have hsq : (w + 1).re * (w + 1).re + (w + 1).im * (w + 1).im = (1 - ‖w‖) ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hsq
  have hns : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hre : w.re = -‖w‖ := by linarith
  have him : w.im ^ 2 = 0 := by nlinarith [norm_nonneg w]
  exact ⟨sq_eq_zero_iff.mp him, by linarith [norm_nonneg w]⟩

/-- Lemma B.1(3) (even case): when $n \ge 2$ is even, $\lambda_n$ is the unique negative root
and satisfies $|\lambda_n| < |\lambda_{n-1}|$. -/
theorem orderedRoots_even_last_neg {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (orderedRoots hn ⟨n - 1, by omega⟩).im = 0 ∧
    (orderedRoots hn ⟨n - 1, by omega⟩).re < 0 ∧
    ‖orderedRoots hn ⟨n - 1, by omega⟩‖ < ‖orderedRoots hn ⟨n - 2, by omega⟩‖ := by
  obtain ⟨xneg, ⟨hxneg_lt, hxneg_root⟩, _⟩ :=
    existsUnique_neg_root_pseudoGoldenPoly_of_even hn heven
  have hxneg_evalC : (pseudoGoldenPolyC n).eval (xneg : ℂ) = 0 := by
    rw [← map_pseudoGoldenPoly, eval_map]
    change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ xneg) (pseudoGoldenPoly n) = 0
    rw [eval₂_at_apply, hxneg_root, map_zero]
  have hxneg_mem : (xneg : ℂ) ∈ sortedRootsList n := by
    rw [sortedRootsList, List.mem_insertionSort, Multiset.mem_toList,
      mem_roots (pseudoGoldenPolyC_monic n).ne_zero, IsRoot, hxneg_evalC]
  have hxneg_strict_min : ∀ z : ℂ, (pseudoGoldenPolyC n).eval z = 0 →
      z ≠ (xneg : ℂ) → ‖(xneg : ℂ)‖ < ‖z‖ := by
    intro z hz hzne
    have hmul_x := mul_sub_one_eval_pseudoGoldenPoly n xneg
    rw [hxneg_root, mul_zero] at hmul_x
    have hx_abs : |xneg| = -xneg := abs_of_neg hxneg_lt
    have hx_neg_eq : xneg = -|xneg| := by linarith
    have hx_eq : 2 * |xneg| ^ n = 1 - |xneg| ^ (n + 1) := by
      have h1 : xneg ^ n = |xneg| ^ n := by
        calc xneg ^ n = (-|xneg|) ^ n := congrArg (· ^ n) hx_neg_eq
          _ = |xneg| ^ n := heven.neg_pow _
      have h2 : xneg ^ (n + 1) = -(|xneg| ^ (n + 1)) := by
        calc xneg ^ (n + 1) = (-|xneg|) ^ (n + 1) := congrArg (· ^ (n + 1)) hx_neg_eq
          _ = -(|xneg| ^ (n + 1)) := heven.add_one.neg_pow _
      rw [h1, h2] at hmul_x
      linarith
    have hmul_z := mul_sub_one_eval_pseudoGoldenPolyC n z
    rw [hz, mul_zero] at hmul_z
    have h2zn : 2 * z ^ n = z ^ (n + 1) + 1 := by linear_combination hmul_z
    have hz_ineq : 1 - ‖z‖ ^ (n + 1) ≤ 2 * ‖z‖ ^ n := by
      have hsub := norm_sub_norm_le (1 : ℂ) (-z ^ (n + 1))
      rw [sub_neg_eq_add, add_comm (1 : ℂ), ← h2zn, norm_mul, norm_pow, Complex.norm_ofNat,
        norm_neg, norm_pow, norm_one] at hsub
      exact hsub
    have hle_norm : ‖(xneg : ℂ)‖ ≤ ‖z‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_contra hlt
      push Not at hlt
      have h1 : ‖z‖ ^ n < |xneg| ^ n := pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega)
      have h2 : ‖z‖ ^ (n + 1) < |xneg| ^ (n + 1) :=
        pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega)
      linarith
    refine lt_of_le_of_ne hle_norm ?_
    intro heq_norm
    rw [Complex.norm_real, Real.norm_eq_abs] at heq_norm
    have htri_eq : ‖z ^ (n + 1) + 1‖ = 1 - ‖z ^ (n + 1)‖ := by
      rw [← h2zn, norm_mul, norm_pow, Complex.norm_ofNat, norm_pow, ← heq_norm, hx_eq]
    obtain ⟨him_pow, _⟩ := norm_one_add_eq_one_sub_norm_imp htri_eq
    have hzn_im : (z ^ n).im = 0 := by
      have := congrArg Complex.im h2zn
      simp only [Complex.re_ofNat, Complex.mul_im, Complex.im_ofNat, zero_mul, add_zero,
        Complex.add_im, Complex.one_im, him_pow] at this
      linarith
    have hz0 : z ≠ 0 := fun h ↦ pseudoGoldenPolyC_eval_ne_zero_zero hn (h ▸ hz)
    have hz_im : z.im = 0 := by
      have hsucc : z ^ (n + 1) = z ^ n * z := pow_succ z n
      have him' := congrArg Complex.im hsucc
      rw [him_pow] at him'
      simp only [Complex.mul_im, hzn_im, zero_mul, add_zero] at him'
      have hzn_ne : (z ^ n).re ≠ 0 := fun hre0 ↦
        pow_ne_zero n hz0 (Complex.ext hre0 hzn_im)
      have hmul0 : (z ^ n).re * z.im = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hzn_ne
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl hz_im
    have hz_rootR : (pseudoGoldenPoly n).eval z.re = 0 := by
      have hmap : algebraMap ℝ ℂ ((pseudoGoldenPoly n).eval z.re) = 0 := by
        rw [← eval₂_at_apply, ← eval_map, map_pseudoGoldenPoly]
        exact (congrArg (eval · (pseudoGoldenPolyC n)) hz_real.symm).trans hz
      exact (map_eq_zero (algebraMap ℝ ℂ)).mp hmap
    rcases pseudoGoldenPoly_even_real_root_cases hn heven hz_rootR with hpos | hneg
    · have hnorm_b : |xneg| = pseudoGoldenMean n := by
        calc |xneg| = ‖z‖ := heq_norm
          _ = ‖(z.re : ℂ)‖ := congrArg norm hz_real
          _ = ‖(pseudoGoldenMean n : ℂ)‖ := by rw [hpos]
          _ = pseudoGoldenMean n := by
              rw [Complex.norm_real, Real.norm_of_nonneg (pseudoGoldenMean_pos hn).le]
      rw [hnorm_b] at hx_eq
      have hgt1 : 1 < pseudoGoldenMean n ^ n :=
        one_lt_pow₀ (pseudoGoldenMean_gt_one hn) (by omega)
      linarith [pow_pos (pseudoGoldenMean_pos hn) (n + 1)]
    · have heq_xneg : z.re = xneg := by
        have habs_eq : |z.re| = |xneg| := by
          rw [heq_norm, ← Real.norm_eq_abs, ← Complex.norm_real, ← hz_real]
        rw [abs_of_neg hneg, abs_of_neg hxneg_lt] at habs_eq
        linarith
      exact hzne (hz_real.trans (congrArg Complex.ofReal heq_xneg))
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hxneg_mem
  have hklt : k < n := by rw [sortedRootsList_length hn] at hk; exact hk
  have hkeq' : orderedRoots hn ⟨k, hklt⟩ = (xneg : ℂ) := hkeq
  have hk_last : k = n - 1 := by
    by_contra hne
    have hlt_last : (⟨k, hklt⟩ : Fin n) < ⟨n - 1, by omega⟩ := by
      change k < n - 1
      omega
    have hanti := orderedRoots_norm_anti hn hlt_last.le
    have hne_last : orderedRoots hn ⟨n - 1, by omega⟩ ≠ (xneg : ℂ) := by
      intro hlast
      have hfin := orderedRoots_injective hn (hlast.trans hkeq'.symm)
      have hval : n - 1 = k := Fin.ext_iff.mp hfin
      exact hne hval.symm
    have hlt_min := hxneg_strict_min (orderedRoots hn ⟨n - 1, by omega⟩)
      (eval_pseudoGoldenPolyC_orderedRoots hn ⟨n - 1, by omega⟩) hne_last
    rw [hkeq'] at hanti
    linarith
  have hlast_eq : orderedRoots hn ⟨n - 1, by omega⟩ = (xneg : ℂ) := by
    have : (⟨n - 1, by omega⟩ : Fin n) = ⟨k, hklt⟩ := Fin.ext hk_last.symm
    rw [this]
    exact hkeq'
  refine ⟨by rw [hlast_eq]; simp, by rw [hlast_eq]; simpa using hxneg_lt, ?_⟩
  rw [hlast_eq]
  refine hxneg_strict_min (orderedRoots hn ⟨n - 2, by omega⟩)
    (eval_pseudoGoldenPolyC_orderedRoots hn ⟨n - 2, by omega⟩) ?_
  intro hprev
  have : (⟨n - 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    orderedRoots_injective hn (hprev.trans hlast_eq.symm)
  simp at this
  omega

/-- Equation `(4.6)` (`\eqref{identity}`): for $1 \le j \le n$,
$\beta^{j-1} - (\beta^{j-2} + \cdots + 1) = \beta^{-1} + \cdots + \beta^{-(n - (j - 1))}$. -/
theorem pseudoGoldenMean_leftEigenvec_identity {n : ℕ} (hn : 2 ≤ n)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    pseudoGoldenMean n ^ (j - 1) - ∑ k ∈ Finset.range (j - 1), pseudoGoldenMean n ^ k =
      ∑ k ∈ Finset.range (n - (j - 1)), (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
  let β := pseudoGoldenMean n
  have hβ : β ≠ 0 := pseudoGoldenMean_ne_zero hn
  have hsplit : ∑ k ∈ Finset.range n, β⁻¹ ^ (k + 1) =
      ∑ k ∈ Finset.range (j - 1), β⁻¹ ^ (k + 1) +
        ∑ k ∈ Finset.range (n - (j - 1)), β⁻¹ ^ (j - 1 + k + 1) := by
    have := Finset.sum_range_add (fun k ↦ β⁻¹ ^ (k + 1)) (j - 1) (n - (j - 1))
    rwa [Nat.add_sub_of_le (by omega)] at this
  have h1 := sum_inv_pseudoGoldenMean_pow hn
  change ∑ k ∈ Finset.range n, β⁻¹ ^ (k + 1) = 1 at h1
  rw [hsplit] at h1
  have htail : β ^ (j - 1) * ∑ k ∈ Finset.range (n - (j - 1)), β⁻¹ ^ (j - 1 + k + 1) =
      ∑ k ∈ Finset.range (n - (j - 1)), β⁻¹ ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : j - 1 + k + 1 = (j - 1) + (k + 1) := by omega
    rw [hexp, pow_add, ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero (j - 1) hβ), one_mul]
  have hhead : β ^ (j - 1) * ∑ k ∈ Finset.range (j - 1), β⁻¹ ^ (k + 1) =
      ∑ k ∈ Finset.range (j - 1), β ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k ↦ β ^ k) (j - 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hexp : j - 1 - 1 - k + (k + 1) = j - 1 := by omega
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero (k + 1) hβ), ← pow_add, hexp]
  have hmul := congrArg (β ^ (j - 1) * ·) h1
  rw [mul_add, mul_one, hhead, htail] at hmul
  linarith

/-- The inner product $\langle v, u \rangle = \sum_{r=0}^{n-1} v_r u_r$ from Section 4,
where $u_r = \beta^{n-1-r}$ and $v_r = \beta^r - \sum_{k=0}^{r-1} \beta^k$. -/
noncomputable def innerVU (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n,
    (pseudoGoldenMean n ^ r - ∑ k ∈ Finset.range r, pseudoGoldenMean n ^ k) *
      pseudoGoldenMean n ^ (n - 1 - r)

lemma innerVU_def (n : ℕ) :
    innerVU n = ∑ r ∈ Finset.range n,
      (pseudoGoldenMean n ^ r - ∑ k ∈ Finset.range r, pseudoGoldenMean n ^ k) *
        pseudoGoldenMean n ^ (n - 1 - r) := rfl

lemma innerVU_pos {n : ℕ} (hn : 2 ≤ n) : 0 < innerVU n := by
  rw [innerVU_def]
  refine Finset.sum_pos (fun r hr ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hr
  have hid := pseudoGoldenMean_leftEigenvec_identity hn (j := r + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hid
  rw [hid]
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n - r), (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
    Finset.sum_pos (fun k _ ↦ pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _)
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  exact mul_pos hsum_pos (pow_pos (pseudoGoldenMean_pos hn) _)

lemma innerVU_ne_zero {n : ℕ} (hn : 2 ≤ n) : innerVU n ≠ 0 :=
  (innerVU_pos hn).ne'

/-- Explicit evaluation $\langle v, u \rangle = \sqrt{5}$ for $n = 2$ (golden mean). -/
theorem innerVU_two : innerVU 2 = Real.sqrt 5 := by
  have hn : 2 ≤ 2 := le_rfl
  have hβ_gt1 := pseudoGoldenMean_gt_one hn
  have hβ_sq : pseudoGoldenMean 2 ^ 2 = pseudoGoldenMean 2 + 1 := by
    have hp := pseudoGoldenMean_pow_eq hn
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hp
    simpa [add_comm] using hp
  have hval : innerVU 2 = 2 * pseudoGoldenMean 2 - 1 := by
    rw [innerVU_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.sum_range_zero, Finset.sum_range_one]
    norm_num
    ring
  rw [hval]
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Equation `(4.7)` (`\eqref{D}`): $D(\beta) = \beta^{-(n-1)} \langle v, u \rangle$. -/
noncomputable def normConstD (n : ℕ) : ℝ :=
  (pseudoGoldenMean n)⁻¹ ^ (n - 1) * innerVU n

lemma normConstD_def (n : ℕ) :
    normConstD n = (pseudoGoldenMean n)⁻¹ ^ (n - 1) * innerVU n := rfl

lemma normConstD_pos {n : ℕ} (hn : 2 ≤ n) : 0 < normConstD n :=
  mul_pos (pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _) (innerVU_pos hn)

lemma normConstD_ne_zero {n : ℕ} (hn : 2 ≤ n) : normConstD n ≠ 0 :=
  (normConstD_pos hn).ne'

/-- Verification that $D(\beta)$ in `(4.7)` equals the normalization sum of `(1.3)`
(`\eqref{fbeta1}`). -/
theorem normConstD_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    normConstD n = ∑ s ∈ Finset.range n,
      (pseudoGoldenMean n)⁻¹ ^ s *
        ∑ k ∈ Finset.range (n - s), (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
  rw [normConstD_def, innerVU_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  have hid := pseudoGoldenMean_leftEigenvec_identity hn (j := s + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hid
  rw [hid]
  have hpow : (pseudoGoldenMean n)⁻¹ ^ (n - 1) * pseudoGoldenMean n ^ (n - 1 - s) =
      (pseudoGoldenMean n)⁻¹ ^ s := by
    have hsub : n - 1 - s + s = n - 1 := by omega
    calc (pseudoGoldenMean n)⁻¹ ^ (n - 1) * pseudoGoldenMean n ^ (n - 1 - s)
        = (pseudoGoldenMean n)⁻¹ ^ (n - 1 - s + s) * pseudoGoldenMean n ^ (n - 1 - s) := by
            rw [hsub]
      _ = (pseudoGoldenMean n)⁻¹ ^ s *
            ((pseudoGoldenMean n)⁻¹ ^ (n - 1 - s) * pseudoGoldenMean n ^ (n - 1 - s)) := by
            rw [pow_add]; ring
      _ = (pseudoGoldenMean n)⁻¹ ^ s := by
            rw [← mul_pow, inv_mul_cancel₀ (pseudoGoldenMean_ne_zero hn), one_pow, mul_one]
  calc (pseudoGoldenMean n)⁻¹ ^ (n - 1) *
        ((∑ k ∈ Finset.range (n - s), (pseudoGoldenMean n)⁻¹ ^ (k + 1)) *
          pseudoGoldenMean n ^ (n - 1 - s))
      = ((pseudoGoldenMean n)⁻¹ ^ (n - 1) * pseudoGoldenMean n ^ (n - 1 - s)) *
          ∑ k ∈ Finset.range (n - s), (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by ring
    _ = (pseudoGoldenMean n)⁻¹ ^ s *
          ∑ k ∈ Finset.range (n - s), (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by rw [hpow]

end Papers.arxiv_2404_08387

