module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Raimundo
   Saona, Jakub Svoboda, "Deterministic Sub-exponential Algorithm for Discounted-sum Games with
   Unary Weights", arXiv:2405.02479, https://arxiv.org/abs/2405.02479. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_02479.PolynomialLowerBound

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Roots of Integer Polynomials Near 1

Formalizes Section 4.2 of Asadi, Chatterjee, Saona, and
Svoboda (`arXiv:2405.02479`), constructing polynomials with small integer coefficients having
real roots `< 1` quasi-polynomially and sub-exponentially close to `1`.

## Main definitions

* `Papers.arxiv_2405_02479.liftedRootPoly`: the lifting construction
  `H(x) = ((x - 1) F(x))|_{x ↦ x^d} * ((1 - x^d) / (1 - x)) + F(x)` from Lemma 4.7.
* `Papers.arxiv_2405_02479.binaryRootPoly`: explicit `{-1, 0, +1}`-polynomial
  `∏_{i=0}^{r-1} (x^(2^i) - 1)` of degree `2^r - 1` with root of order `r` at `1`.
* `Papers.arxiv_2405_02479.constructivePoly`: explicit degree-`N` polynomial with
  `{-2, -1, 0, +1, +2}` coefficients witnessing Theorem 4.2(2).

## Main results

* `Papers.arxiv_2405_02479.exists_poly_root_close_to_one_of_rootMultiplicity` (`Lemma 4.7`,
  ).
* `Papers.arxiv_2405_02479.constructive_quasipoly_root_upper_bound_log2`,
  `Papers.arxiv_2405_02479.constructive_quasipoly_root_upper_bound` (`Theorem 4.2(2)`,
  ).
* `Papers.arxiv_2405_02479.exists_littlewood_high_rootMultiplicity` (`Lemma 4.8`,
  , Borwein–Erdélyi–Kós
  Theorem 2.7).
* `Papers.arxiv_2405_02479.nonconstructive_subexp_root_upper_bound` (`Theorem 4.2(3)`,
  ).
-/

public section

namespace Papers.arxiv_2405_02479

open Polynomial
open scoped BigOperators

/-! ### Helper Lemmas on Geometric Sums, Block Expansions, and Elementary Log Bounds -/

/-- Geometric sum polynomial `S_d(x) = ∑_{j < d} x^j`. -/
noncomputable def geomSumPoly (d : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range d, Polynomial.X ^ j

theorem geomSumPoly_mul_X_sub_one (d : ℕ) :
    (Polynomial.X - 1) * geomSumPoly d = Polynomial.X ^ d - 1 := by
  unfold geomSumPoly
  rw [mul_comm]
  simpa using geom_sum_mul (Polynomial.X : ℤ[X]) d

theorem geomSumPoly_eval_one (d : ℕ) : (geomSumPoly d).eval 1 = (d : ℤ) := by
  unfold geomSumPoly
  change (Polynomial.evalRingHom (1 : ℤ)) (∑ j ∈ Finset.range d, Polynomial.X ^ j) = (d : ℤ)
  rw [map_sum]
  simp

theorem coeff_comp_X_pow_mul_geomSumPoly (A : ℤ[X]) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (A.comp (Polynomial.X ^ d) * geomSumPoly d).coeff n = A.coeff (n / d) := by
  have hA : A = ∑ r ∈ Finset.range (A.natDegree + 1),
      Polynomial.C (A.coeff r) * Polynomial.X ^ r := by
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' A (A.natDegree + 1) (Nat.lt_succ_self _)
  have hcomp : A.comp (Polynomial.X ^ d) =
      ∑ r ∈ Finset.range (A.natDegree + 1),
        Polynomial.C (A.coeff r) * Polynomial.X ^ (r * d) := by
    conv_lhs => rw [hA]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
      mul_comm d r]
  rw [hcomp, geomSumPoly, Finset.sum_mul]
  change (Polynomial.lcoeff ℤ n) _ = _
  rw [map_sum]
  have hterm : ∀ r : ℕ,
      (Polynomial.C (A.coeff r) * Polynomial.X ^ (r * d) *
          ∑ j ∈ Finset.range d, Polynomial.X ^ j).coeff n =
        if n / d = r then A.coeff r else 0 := by
    intro r
    rw [Finset.mul_sum]
    change (Polynomial.lcoeff ℤ n) _ = _
    rw [map_sum]
    by_cases hr : n / d = r
    · rw [ite_eq_left hr, Finset.sum_eq_single (n % d)]
      · change (Polynomial.C (A.coeff r) * Polynomial.X ^ (r * d) *
            Polynomial.X ^ (n % d)).coeff n = A.coeff r
        rw [mul_assoc, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hdiv : n = r * d + n % d := by
          rw [← hr, mul_comm]
          exact (Nat.div_add_mod n d).symm
        rw [← hdiv, ite_eq_left rfl, mul_one]
      · intro j hj hne
        have hjd := Finset.mem_range.mp hj
        change (Polynomial.C (A.coeff r) * Polynomial.X ^ (r * d) *
            Polynomial.X ^ j).coeff n = 0
        rw [mul_assoc, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hneq : n ≠ r * d + j := by
          intro heq
          have hmod := congrArg (· % d) heq
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjd] at hmod
          exact hne hmod.symm
        rw [ite_eq_right hneq, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hd)) hnot
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjd := Finset.mem_range.mp hj
      change (Polynomial.C (A.coeff r) * Polynomial.X ^ (r * d) *
          Polynomial.X ^ j).coeff n = 0
      rw [mul_assoc, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hneq : n ≠ r * d + j := by
        intro heq
        have hq := congrArg (· / d) heq
        rw [mul_comm r d, Nat.mul_add_div hd, Nat.div_eq_of_lt hjd, add_zero] at hq
        exact hr hq
      rw [ite_eq_right hneq, mul_zero]
  have hsum_eq :
      ∑ r ∈ Finset.range (A.natDegree + 1),
          (Polynomial.lcoeff ℤ n)
            (Polynomial.C (A.coeff r) * Polynomial.X ^ (r * d) *
              ∑ j ∈ Finset.range d, Polynomial.X ^ j) =
        ∑ r ∈ Finset.range (A.natDegree + 1), if n / d = r then A.coeff r else 0 :=
    Finset.sum_congr rfl fun r _ ↦ hterm r
  rw [hsum_eq]
  by_cases hlt : n / d < A.natDegree + 1
  · rw [Finset.sum_eq_single (n / d)]
    · simp
    · intro r _ hr
      rw [ite_eq_right (Ne.symm hr)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
  · have hzero : A.coeff (n / d) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrlt := Finset.mem_range.mp hr
    rw [ite_eq_right (by omega : n / d ≠ r)]

private lemma eval_map_real_eq_taylor_sum' {P : ℤ[X]} {N : ℕ} (hdeg : P.natDegree ≤ N) (α : ℝ) :
    (P.map (Int.castRingHom ℝ)).eval α =
      ∑ j ∈ Finset.range (N + 1),
        (((Polynomial.hasseDeriv j P).eval 1 : ℤ) : ℝ) * (α - 1) ^ j := by
  have h1 : (P.map (Int.castRingHom ℝ)).eval α =
      ((P.map (Int.castRingHom ℝ)).taylor 1).eval (α - 1) := by
    rw [Polynomial.taylor_eval_sub]
  rw [h1]
  have hdeg_tay : ((P.map (Int.castRingHom ℝ)).taylor 1).natDegree ≤ N := by
    rw [Polynomial.natDegree_taylor]
    exact Polynomial.natDegree_map_le.trans hdeg
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_tay)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, ← map_one (Int.castRingHom ℝ),
    Polynomial.eval_map_apply]
  simp

private lemma log_two_gt_19_div_36 : (19 / 36 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (53 / 72 : ℝ) ≤ Real.exp (-(19 / 72 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(19 / 72 : ℝ))]
  have h2 : (53 / 72 : ℝ) ^ 2 ≤ (Real.exp (-(19 / 72 : ℝ))) ^ 2 := by gcongr
  have hexp_sq : (Real.exp (-(19 / 72 : ℝ))) ^ 2 = Real.exp (-(19 / 36 : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp_sq, Real.exp_neg] at h2
  have hhalf : (1 / 2 : ℝ) < (Real.exp (19 / 36 : ℝ))⁻¹ := by
    have : (1 / 2 : ℝ) < (53 / 72 : ℝ) ^ 2 := by norm_num
    linarith
  have hpos : (0 : ℝ) < Real.exp (19 / 36 : ℝ) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right hhalf hpos
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by gcongr
  have hexp : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp] at h2
  linarith

private lemma two_lt_log_nine : (2 : ℝ) < Real.log 9 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have h2 : (7 / 8 : ℝ) ^ 16 ≤ (Real.exp (-(1 / 8 : ℝ))) ^ 16 := by gcongr
  have hexp : (Real.exp (-(1 / 8 : ℝ))) ^ 16 = (Real.exp 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    norm_num
  rw [hexp] at h2
  have hgt : (1 / 9 : ℝ) < (7 / 8 : ℝ) ^ 16 := by norm_num
  have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hgt h2) hpos
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  linarith

/-! ### Lemma 4.7: Lifting a High-Order Root at `1` to a Root Close to `1` -/

/-- The lifted polynomial `H(x) = ((x - 1) F(x))|_{x ↦ x^d} * ((1 - x^d) / (1 - x)) + F(x)`
from Lemma 4.7. -/
noncomputable def liftedRootPoly (F : ℤ[X]) (d : ℕ) : ℤ[X] :=
  ((Polynomial.X - 1) * F).comp (Polynomial.X ^ d) * geomSumPoly d + F

theorem liftedRootPoly_isCoeffBounded {F : ℤ[X]} {d : ℕ}
    (hF : IsCoeffBounded F 1) (hd : F.natDegree < d) :
    IsCoeffBounded (liftedRootPoly F d) 2 := by
  rw [isCoeffBounded_iff]
  intro n
  unfold liftedRootPoly
  rw [Polynomial.coeff_add, coeff_comp_X_pow_mul_geomSumPoly _ (by omega : 0 < d)]
  have hFhat : ∀ r : ℕ, (((Polynomial.X : ℤ[X]) - 1) * F).coeff r =
      (if r = 0 then 0 else F.coeff (r - 1)) - F.coeff r := by
    intro r
    rw [sub_mul, one_mul, Polynomial.coeff_sub]
    cases r with
    | zero => simp
    | succ r => simp [Polynomial.coeff_X_mul]
  have hFb : ∀ i : ℕ, |F.coeff i| ≤ 1 := fun i ↦ by
    simpa using (isCoeffBounded_iff F 1).mp hF i
  by_cases hnd : n < d
  · have hq : n / d = 0 := Nat.div_eq_of_lt hnd
    rw [hq, hFhat 0, ite_eq_left rfl, zero_sub]
    have htri := abs_add_le (-F.coeff 0) (F.coeff n)
    rw [abs_neg] at htri
    have h0 := hFb 0
    have hn := hFb n
    norm_cast
    linarith
  · have hF0 : F.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hF0, add_zero, hFhat (n / d)]
    have htri := abs_sub (if n / d = 0 then 0 else F.coeff (n / d - 1)) (F.coeff (n / d))
    have h1 : |if n / d = 0 then 0 else F.coeff (n / d - 1)| ≤ 1 := by
      split_ifs
      · norm_num
      · exact hFb (n / d - 1)
    have h2 := hFb (n / d)
    norm_cast
    linarith

theorem liftedRootPoly_natDegree {F : ℤ[X]} {d : ℕ}
    (hFne : F ≠ 0) (hd : F.natDegree < d) :
    (liftedRootPoly F d).natDegree = d * (F.natDegree + 2) - 1 := by
  set M := F.natDegree
  set N := d * (M + 2) - 1
  have hdpos : 0 < d := by omega
  have hFhat : ∀ r : ℕ, (((Polynomial.X : ℤ[X]) - 1) * F).coeff r =
      (if r = 0 then 0 else F.coeff (r - 1)) - F.coeff r := by
    intro r
    rw [sub_mul, one_mul, Polynomial.coeff_sub]
    cases r with
    | zero => simp
    | succ r => simp [Polynomial.coeff_X_mul]
  have hle : (liftedRootPoly F d).natDegree ≤ N := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    unfold liftedRootPoly
    rw [Polynomial.coeff_add, coeff_comp_X_pow_mul_geomSumPoly _ hdpos, hFhat (n / d)]
    have hdiv : M + 2 ≤ n / d := by
      rw [Nat.le_div_iff_mul_le hdpos]
      have : d * (M + 2) ≤ n := by omega
      linarith
    have hF1 : F.coeff (n / d - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hF2 : F.coeff (n / d) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hF3 : F.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have hmul : M + 2 ≤ d * (M + 2) := Nat.le_mul_of_pos_left _ hdpos
      omega)
    rw [ite_eq_right (by omega : n / d ≠ 0), hF1, hF2, hF3]
    simp
  have hge : N ≤ (liftedRootPoly F d).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    unfold liftedRootPoly
    rw [Polynomial.coeff_add, coeff_comp_X_pow_mul_geomSumPoly _ hdpos, hFhat (N / d)]
    have hNdiv : N / d = M + 1 := by
      have hNeq : N = (M + 1) * d + (d - 1) := by
        have : d * (M + 2) = (M + 1) * d + d := by ring
        omega
      rw [hNeq, mul_comm (M + 1) d, Nat.mul_add_div hdpos,
        Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
    have hF_N : F.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
      have hmul : M + 2 ≤ d * (M + 2) := Nat.le_mul_of_pos_left _ hdpos
      omega)
    have hF_M1 : F.coeff (M + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hNdiv, ite_eq_right (by omega : M + 1 ≠ 0), Nat.add_sub_cancel, hF_M1, hF_N, sub_zero,
      add_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  exact le_antisymm hle hge

private lemma liftedRootPoly_exists_root_of_pos {F f : ℤ[X]} {k d : ℕ}
    (hF : IsCoeffBounded F 1)
    (hfac : F = (Polynomial.X - Polynomial.C 1) ^ k * f)
    (hk : 9 ≤ k) (hf1 : 1 ≤ f.eval 1)
    (hd : ((F.natDegree : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ)) :
    ∃ α : ℝ,
      ((liftedRootPoly F d).map (Int.castRingHom ℝ)).eval α = 0 ∧
      α < 1 ∧
      |1 - α| ≤ 2 * (d : ℝ) ^ (-(k + 2 : ℤ)) := by
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hf1; omega
  have hF_ne : F ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) hf_ne
  set M := F.natDegree
  have hkM : k ≤ M := by
    have hdegF : F.natDegree = k + f.natDegree := by
      rw [hfac, Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) hf_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hM2_cube : (M + 2) ^ 3 ≤ d ^ 2 := by
    have hbase : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
    have hsq := pow_le_pow_left₀ (by positivity) hd 2
    have hlhs : (((M : ℝ) + 2) ^ (3 / 2 : ℝ)) ^ 2 = ((M : ℝ) + 2) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      norm_num
    rw [hlhs] at hsq
    exact_mod_cast (show ((M + 2 : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 by push_cast; exact hsq)
  have hMd : M + 2 ≤ d := by
    by_contra hlt
    push Not at hlt
    have h1 : d ^ 2 < (M + 2) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    have h2 : (M + 2) ^ 2 < (M + 2) ^ 3 := by nlinarith
    omega
  have hd36 : 36 < d := by
    have h11 : 11 ≤ M + 2 := by omega
    have h11_3 : 11 ^ 3 ≤ (M + 2) ^ 3 := Nat.pow_le_pow_left h11 3
    have hsq : 36 ^ 2 < d ^ 2 := by omega
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 2
    omega
  set H := liftedRootPoly F d
  set N := d * (M + 2) - 1
  have hH_deg : H.natDegree = N := liftedRootPoly_natDegree hF_ne (by omega)
  have hH_W : IsCoeffBounded H 2 := liftedRootPoly_isCoeffBounded hF (by omega)
  have hN1 : N + 1 = d * (M + 2) := by
    have : 1 ≤ d * (M + 2) := by nlinarith
    omega
  -- Express H = (X - 1)^k * g
  set g : ℤ[X] := f + (Polynomial.X - 1) * (geomSumPoly d) ^ (k + 2) * f.comp (Polynomial.X ^ d)
  have hHg : H = (Polynomial.X - Polynomial.C 1) ^ k * g := by
    have hFhat :
        ((Polynomial.X : ℤ[X]) - 1) * F = (Polynomial.X - Polynomial.C 1) ^ (k + 1) * f := by
      rw [hfac, Polynomial.C_1, pow_succ']
      ring
    have hcomp : (((Polynomial.X : ℤ[X]) - 1) * F).comp (Polynomial.X ^ d) * geomSumPoly d =
        (Polynomial.X - Polynomial.C 1) ^ (k + 1) * (geomSumPoly d) ^ (k + 2) *
          f.comp (Polynomial.X ^ d) := by
      rw [hFhat, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, Polynomial.C_1, ← geomSumPoly_mul_X_sub_one d, mul_pow,
        pow_succ (geomSumPoly d) (k + 1)]
      ring
    unfold H liftedRootPoly
    rw [hcomp, hfac]
    simp only [g, Polynomial.C_1, pow_succ]
    ring
  -- Key Taylor coefficients of g at 1
  have hg1 : g.eval 1 = f.eval 1 := by simp [g]
  have hgd1 : g.derivative.eval 1 = f.derivative.eval 1 + (d : ℤ) ^ (k + 2) * f.eval 1 := by
    have hderiv : g.derivative = f.derivative +
        (geomSumPoly d) ^ (k + 2) * f.comp (Polynomial.X ^ d) +
        (Polynomial.X - 1) *
          ((geomSumPoly d) ^ (k + 2) * f.comp (Polynomial.X ^ d)).derivative := by
      simp only [g, Polynomial.derivative_add, mul_assoc, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero,
        one_mul]
      ring
    rw [hderiv]; simp [geomSumPoly_eval_one]
  have hg_hasse : ∀ j : ℕ, (Polynomial.hasseDeriv j g).eval 1 =
      (Polynomial.hasseDeriv (j + k) H).eval 1 := by
    intro j
    have htay : Polynomial.taylor 1 H = Polynomial.X ^ k * Polynomial.taylor 1 g := by
      rw [hHg, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C]
    rw [← Polynomial.taylor_coeff, ← Polynomial.taylor_coeff, htay, Polynomial.coeff_X_pow_mul]
  have hf_hasse1 : f.derivative.eval 1 = (Polynomial.hasseDeriv (k + 1) F).eval 1 := by
    have htay : Polynomial.taylor 1 F = Polynomial.X ^ k * Polynomial.taylor 1 f := by
      rw [hfac, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C]
    rw [← Polynomial.taylor_coeff_one, ← Polynomial.taylor_coeff, htay, add_comm,
      Polynomial.coeff_X_pow_mul]
  -- Evaluate g at β = 1 - 2 / d^(k+2)
  set dpow : ℝ := (d : ℝ) ^ (k + 2)
  have hdpow_pos : 0 < dpow := by positivity
  set β : ℝ := 1 - 2 / dpow
  have hβ_lt_one : β < 1 := by
    have : 0 < 2 / dpow := by positivity
    linarith
  have hdeg_g : g.natDegree ≤ N - k := by
    have hH_ne : H ≠ 0 := by
      rw [hHg]
      have hg_ne : g ≠ 0 := by intro h0; rw [h0, Polynomial.eval_zero] at hg1; omega
      exact mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) hg_ne
    have hg_ne : g ≠ 0 := by intro h0; rw [h0, Polynomial.eval_zero] at hg1; omega
    have hdegH : H.natDegree = k + g.natDegree := by
      rw [hHg, Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) hg_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    omega
  -- Check key numeric inequalities via 3rd powers
  have hN1_cube : (N + 1) ^ 3 ≤ d ^ 5 := by
    rw [hN1, mul_pow]
    calc
      d ^ 3 * (M + 2) ^ 3 ≤ d ^ 3 * d ^ 2 := Nat.mul_le_mul_left _ hM2_cube
      _ = d ^ 5 := by ring
  have hclose : |β - 1| ≤ 1 / ((N : ℝ) + 1) := by
    have h2N1 : 2 * (N + 1) ≤ d ^ (k + 2) := by
      have hcube : (2 * (N + 1)) ^ 3 ≤ (d ^ (k + 2)) ^ 3 := by
        calc
          (2 * (N + 1)) ^ 3 = 8 * (N + 1) ^ 3 := by ring
          _ ≤ 8 * d ^ 5 := Nat.mul_le_mul_left 8 hN1_cube
          _ ≤ d * d ^ 5 := Nat.mul_le_mul_right _ (by omega)
          _ = d ^ 6 := by ring
          _ ≤ d ^ (3 * (k + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (d ^ (k + 2)) ^ 3 := by rw [pow_mul]; ring_nf
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _) hcube
    have h2N1_r : 2 * ((N : ℝ) + 1) ≤ dpow := by
      have hcast : ((2 * (N + 1) : ℕ) : ℝ) ≤ ((d ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast h2N1
      simpa [dpow] using hcast
    have hsub : |β - 1| = 2 / dpow := by
      rw [show β - 1 = -(2 / dpow) by simp [β], abs_neg, abs_of_pos (by positivity)]
    rw [hsub, div_le_div_iff₀ hdpow_pos (by positivity)]
    linarith
  have hNpow_le : ((N : ℝ) + 1) ^ (k + 3) ≤ dpow ^ 2 := by
    have hnat : (N + 1) ^ (k + 3) ≤ (d ^ (k + 2)) ^ 2 := by
      have hcube : ((N + 1) ^ (k + 3)) ^ 3 ≤ ((d ^ (k + 2)) ^ 2) ^ 3 := by
        calc
          ((N + 1) ^ (k + 3)) ^ 3 = ((N + 1) ^ 3) ^ (k + 3) := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (d ^ 5) ^ (k + 3) := Nat.pow_le_pow_left hN1_cube _
          _ = d ^ (5 * (k + 3)) := by rw [← pow_mul]
          _ ≤ d ^ (6 * (k + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = ((d ^ (k + 2)) ^ 2) ^ 3 := by rw [← pow_mul, ← pow_mul]; ring_nf
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _) hcube
    have hcast : ((N + 1 : ℕ) : ℝ) ^ (k + 3) ≤ ((d : ℝ) ^ (k + 2)) ^ 2 := by
      exact_mod_cast hnat
    simpa [dpow] using hcast
  -- Bound the tail sum E(β)
  have hE_bound :
      |∑ j ∈ Finset.Icc 2 (N - k),
          (((Polynomial.hasseDeriv j g).eval 1 : ℤ) : ℝ) * (β - 1) ^ j| ≤
        16 / ((k + 2).factorial : ℝ) := by
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsub_abs : |β - 1| = 2 / dpow := by
      rw [show β - 1 = -(2 / dpow) by simp [β], abs_neg, abs_of_pos (by positivity)]
    have hprod_le : ((N : ℝ) + 1) * |β - 1| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hclose hN1_pos.le
      rwa [mul_one_div_cancel hN1_pos.ne'] at this
    calc
      |∑ j ∈ Finset.Icc 2 (N - k),
          (((Polynomial.hasseDeriv j g).eval 1 : ℤ) : ℝ) * (β - 1) ^ j|
        ≤ ∑ j ∈ Finset.Icc 2 (N - k),
            |(((Polynomial.hasseDeriv j g).eval 1 : ℤ) : ℝ)| * |β - 1| ^ j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.Icc 2 (N - k),
            2 * ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 * (1 / ((j + k).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [hg_hasse j]
          have hhd := abs_eval_one_hasseDeriv_le hH_deg.le hH_W (j + k)
          have hpow :
              ((N : ℝ) + 1) ^ (j + k + 1) * |β - 1| ^ j ≤
                ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 := by
            have he1 : j + k + 1 = (k + 3) + (j - 2) := by omega
            have he2 : j = 2 + (j - 2) := by omega
            have hpow1 : ((N : ℝ) + 1) ^ (j + k + 1) =
                ((N : ℝ) + 1) ^ (k + 3) * ((N : ℝ) + 1) ^ (j - 2) := by
              rw [he1, pow_add]
            have hpow2 : |β - 1| ^ j = |β - 1| ^ 2 * |β - 1| ^ (j - 2) := by
              conv_lhs => rw [he2]
              rw [pow_add]
            rw [hpow1, hpow2]
            have hpp : (((N : ℝ) + 1) * |β - 1|) ^ (j - 2) ≤ 1 :=
              pow_le_one₀ (by positivity) hprod_le
            calc
              ((N : ℝ) + 1) ^ (k + 3) * ((N : ℝ) + 1) ^ (j - 2) *
                  (|β - 1| ^ 2 * |β - 1| ^ (j - 2))
                = ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 *
                    (((N : ℝ) + 1) * |β - 1|) ^ (j - 2) := by rw [mul_pow]; ring
              _ ≤ ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 * 1 := by gcongr
              _ = ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 := mul_one _
          calc
            |(((Polynomial.hasseDeriv (j + k) H).eval 1 : ℤ) : ℝ)| * |β - 1| ^ j
              ≤ ((2 : ℕ) * ((N : ℝ) + 1) ^ (j + k + 1) / ((j + k).factorial : ℝ)) *
                  |β - 1| ^ j := by gcongr
            _ = 2 * (((N : ℝ) + 1) ^ (j + k + 1) * |β - 1| ^ j) / ((j + k).factorial : ℝ) := by
                push_cast; ring
            _ ≤ 2 * (((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2) / ((j + k).factorial : ℝ) := by
                gcongr
            _ = 2 * ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 *
                  (1 / ((j + k).factorial : ℝ)) := by ring
      _ = 2 * ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 *
            ∑ j ∈ Finset.Icc 2 (N - k), (1 : ℝ) / ((j + k).factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ((N : ℝ) + 1) ^ (k + 3) * |β - 1| ^ 2 * (2 / ((k + 2).factorial : ℝ)) := by
          have hsum_shift :
              ∑ j ∈ Finset.Icc 2 (N - k), (1 : ℝ) / ((j + k).factorial : ℝ) =
                ∑ r ∈ Finset.Icc (k + 2) N, (1 : ℝ) / (r.factorial : ℝ) := by
            refine Finset.sum_nbij (fun j ↦ j + k) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_Icc] at hj ⊢
              omega
            · intro j₁ _ j₂ _ h
              dsimp only at h
              omega
            · intro r hr
              simp only [Finset.mem_coe, Finset.mem_Icc] at hr
              refine ⟨r - k, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_Icc]
                omega
              · dsimp only; omega
            · intro j _
              rfl
          rw [hsum_shift]
          gcongr
          exact (sum_inv_factorial_lt (k + 1) N).le
      _ = (16 / ((k + 2).factorial : ℝ)) * (((N : ℝ) + 1) ^ (k + 3) / dpow ^ 2) := by
          rw [hsub_abs]; ring
      _ ≤ (16 / ((k + 2).factorial : ℝ)) * 1 := by
          gcongr
          exact (div_le_one (by positivity)).mpr hNpow_le
      _ = 16 / ((k + 2).factorial : ℝ) := mul_one _
  -- Bound f'(1) / d^(k+2)
  have hf1_deriv : |((f.derivative.eval 1 : ℤ) : ℝ)| / dpow ≤ 1 / ((k + 1).factorial : ℝ) := by
    rw [hf_hasse1]
    have hhd := abs_eval_one_hasseDeriv_le (N := M) (W := 1) le_rfl hF (k + 1)
    have hMd_pow : ((M : ℝ) + 1) ^ (k + 2) ≤ dpow := by
      have : (M : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show M + 1 ≤ d by omega)
      exact pow_le_pow_left₀ (by positivity) this (k + 2)
    calc
      |(((Polynomial.hasseDeriv (k + 1) F).eval 1 : ℤ) : ℝ)| / dpow
        ≤ ((1 : ℕ) * ((M : ℝ) + 1) ^ (k + 2) / ((k + 1).factorial : ℝ)) / dpow := by gcongr
      _ = (1 / ((k + 1).factorial : ℝ)) * (((M : ℝ) + 1) ^ (k + 2) / dpow) := by
          push_cast; ring
      _ ≤ (1 / ((k + 1).factorial : ℝ)) * 1 := by
          gcongr
          exact (div_le_one hdpow_pos).mpr hMd_pow
      _ = 1 / ((k + 1).factorial : ℝ) := mul_one _
  -- Show g(β) < 0
  have hgβ_neg : (g.map (Int.castRingHom ℝ)).eval β < 0 := by
    have htay := eval_map_real_eq_taylor_sum' hdeg_g β
    have hNk2 : 2 ≤ N - k := by
      have hmul : 2 * (M + 2) ≤ d * (M + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hdecomp : Finset.range (N - k + 1) = {0, 1} ∪ Finset.Icc 2 (N - k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (N - k)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
      rw [Finset.mem_Icc] at hj2
      omega
    rw [hdecomp, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at htay
    simp only [Polynomial.hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one,
      Polynomial.hasseDeriv_one, pow_one, hg1, hgd1, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast] at htay
    have hβ_sub : β - 1 = -(2 / dpow) := by simp [β]
    have hlin :
        ((f.eval 1 : ℤ) : ℝ) +
            (((f.derivative.eval 1 : ℤ) : ℝ) + (d : ℝ) ^ (k + 2) * ((f.eval 1 : ℤ) : ℝ)) *
              (β - 1) =
          -((f.eval 1 : ℤ) : ℝ) - 2 * (((f.derivative.eval 1 : ℤ) : ℝ) / dpow) := by
      rw [hβ_sub]
      change ((f.eval 1 : ℤ) : ℝ) +
          (((f.derivative.eval 1 : ℤ) : ℝ) + dpow * ((f.eval 1 : ℤ) : ℝ)) * (-(2 / dpow)) = _
      field_simp
      ring
    have hf1_r : (1 : ℝ) ≤ ((f.eval 1 : ℤ) : ℝ) := by exact_mod_cast hf1
    have hneg_deriv :
        -(2 * (((f.derivative.eval 1 : ℤ) : ℝ) / dpow)) ≤ 2 / ((k + 1).factorial : ℝ) := by
      have habs : |((f.derivative.eval 1 : ℤ) : ℝ) / dpow| =
          |((f.derivative.eval 1 : ℤ) : ℝ)| / dpow := by
        rw [abs_div, abs_of_pos hdpow_pos]
      have h1 := (neg_le_abs (((f.derivative.eval 1 : ℤ) : ℝ) / dpow)).trans
        (by rw [habs])
      have h2 := h1.trans hf1_deriv
      have h2eq : 2 * (1 / ((k + 1).factorial : ℝ)) = 2 / ((k + 1).factorial : ℝ) := by ring
      linarith
    have hE_le :
        ∑ j ∈ Finset.Icc 2 (N - k),
            (((Polynomial.hasseDeriv j g).eval 1 : ℤ) : ℝ) * (β - 1) ^ j ≤
          16 / ((k + 2).factorial : ℝ) :=
      (le_abs_self _).trans hE_bound
    have hfac1 : (24 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      have : 4 ≤ k + 1 := by omega
      have hnat : 24 ≤ (k + 1).factorial := by
        calc
          24 = (4 : ℕ).factorial := by decide
          _ ≤ (k + 1).factorial := Nat.factorial_le this
      exact_mod_cast hnat
    have hfac2 : (120 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      have : 5 ≤ k + 2 := by omega
      have hnat : 120 ≤ (k + 2).factorial := by
        calc
          120 = (5 : ℕ).factorial := by decide
          _ ≤ (k + 2).factorial := Nat.factorial_le this
      exact_mod_cast hnat
    have h2div : 2 / ((k + 1).factorial : ℝ) ≤ 2 / 24 := by gcongr
    have h16div : 16 / ((k + 2).factorial : ℝ) ≤ 16 / 120 := by gcongr
    linarith
  -- Apply Intermediate Value Theorem to g on [β, 1]
  have hg1_pos : (0 : ℝ) < (g.map (Int.castRingHom ℝ)).eval 1 := by
    have : (g.map (Int.castRingHom ℝ)).eval 1 = ((f.eval 1 : ℤ) : ℝ) := by
      rw [← map_one (Int.castRingHom ℝ), Polynomial.eval_map_apply, hg1]
      simp
    rw [this]
    have : (1 : ℝ) ≤ ((f.eval 1 : ℤ) : ℝ) := by exact_mod_cast hf1
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (g.map (Int.castRingHom ℝ)).eval x) (Set.Icc β 1) :=
    (g.map (Int.castRingHom ℝ)).continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Ioo ((g.map (Int.castRingHom ℝ)).eval β)
      ((g.map (Int.castRingHom ℝ)).eval 1) := ⟨hgβ_neg, hg1_pos⟩
  obtain ⟨α, hα_mem, hα_root⟩ := intermediate_value_Ioo hβ_lt_one.le hcont hmem
  refine ⟨α, ?_, hα_mem.2, ?_⟩
  · have hHmap : H.map (Int.castRingHom ℝ) =
        (Polynomial.X - Polynomial.C 1) ^ k * g.map (Int.castRingHom ℝ) := by
      rw [hHg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, map_one]
    dsimp only at hα_root
    rw [hHmap, Polynomial.eval_mul, hα_root, mul_zero]
  · rw [abs_of_pos (sub_pos.mpr hα_mem.2)]
    have hα_gt : β < α := hα_mem.1
    have h1sub : 1 - β = 2 * (d : ℝ) ^ (-(k + 2 : ℤ)) := by
      have hexp : (-(k + 2 : ℤ)) = -((k + 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [hexp, zpow_neg, zpow_natCast]
      simp only [β, dpow]
      ring
    linarith

/-- Lemma 4.7:
given a `{-1, 0, +1}`-polynomial `F(x) = (x - 1)^k f(x)` with `k ≥ 9` and `f(1) ≠ 0`, for every
positive integer `d ≥ (deg F + 2)^(3/2)`, there exists a polynomial `P` of degree
`d (deg F + 2) - 1` with `{-2, -1, 0, +1, +2}` coefficients and a root `α < 1` such that
`|1 - α| ≤ 2 d^{-(k+2)}`. -/
theorem exists_poly_root_close_to_one_of_rootMultiplicity {F f : ℤ[X]} {k d : ℕ}
    (hF : IsCoeffBounded F 1)
    (hfac : F = (Polynomial.X - Polynomial.C 1) ^ k * f)
    (hk : 9 ≤ k) (hf1 : f.eval 1 ≠ 0)
    (hd : ((F.natDegree : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ)) :
    ∃ (P : ℤ[X]) (α : ℝ),
      P.natDegree = d * (F.natDegree + 2) - 1 ∧
      IsCoeffBounded P 2 ∧
      (P.map (Int.castRingHom ℝ)).eval α = 0 ∧
      α < 1 ∧
      |1 - α| ≤ 2 * (d : ℝ) ^ (-(k + 2 : ℤ)) := by
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.eval_zero] at hf1; exact hf1 rfl
  have hF_ne : F ≠ 0 := by
    rw [hfac]; exact mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) hf_ne
  have hMlt : F.natDegree < d := by
    have hkM : k ≤ F.natDegree := by
      rw [hfac, Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) hf_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    have hcube : (F.natDegree + 2) ^ 3 ≤ d ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hd 2
      have hlhs :
          (((F.natDegree : ℝ) + 2) ^ (3 / 2 : ℝ)) ^ 2 = ((F.natDegree : ℝ) + 2) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hlhs] at hsq
      exact_mod_cast
        (show ((F.natDegree + 2 : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 by push_cast; exact hsq)
    by_contra hge
    push Not at hge
    have h1 : d ^ 2 ≤ F.natDegree ^ 2 := Nat.pow_le_pow_left hge 2
    have h2 : F.natDegree ^ 2 < (F.natDegree + 2) ^ 3 := by nlinarith
    omega
  rcases lt_or_gt_of_ne hf1 with hneg | hpos
  · have hFneg : IsCoeffBounded (-F) 1 := isCoeffBounded_neg hF
    have hfac_neg : -F = (Polynomial.X - Polynomial.C 1) ^ k * (-f) := by
      rw [hfac, mul_neg]
    have hf1_neg : 1 ≤ (-f).eval 1 := by
      rw [Polynomial.eval_neg]; omega
    have hdeg_neg : (-F).natDegree = F.natDegree := Polynomial.natDegree_neg F
    obtain ⟨α, hroot, hα1, hbd⟩ := liftedRootPoly_exists_root_of_pos hFneg hfac_neg hk hf1_neg
      (by rwa [hdeg_neg])
    refine ⟨liftedRootPoly (-F) d, α, ?_, ?_, hroot, hα1, hbd⟩
    · rw [liftedRootPoly_natDegree (neg_ne_zero.mpr hF_ne) (by omega), hdeg_neg]
    · exact liftedRootPoly_isCoeffBounded hFneg (by omega)
  · obtain ⟨α, hroot, hα1, hbd⟩ := liftedRootPoly_exists_root_of_pos hF hfac hk (by omega) hd
    refine ⟨liftedRootPoly F d, α, liftedRootPoly_natDegree hF_ne hMlt,
      liftedRootPoly_isCoeffBounded hF hMlt, hroot, hα1, hbd⟩

/-! ### Binary-Exponent Product Polynomial and Theorem 4.2(2) -/

/-- Explicit `{-1, 0, +1}`-polynomial `∏_{i=0}^{r-1} (x^(2^i) - 1)` of degree `2^r - 1` with a root
of exact order `r` at `1`. -/
noncomputable def binaryRootPoly (r : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range r, (Polynomial.X ^ (2 ^ i) - 1)

theorem binaryRootPoly_zero : binaryRootPoly 0 = 1 := by
  simp [binaryRootPoly]

theorem binaryRootPoly_succ (r : ℕ) :
    binaryRootPoly (r + 1) = binaryRootPoly r * (Polynomial.X ^ (2 ^ r) - 1) := by
  simp [binaryRootPoly, Finset.prod_range_succ]

theorem binaryRootPoly_monic (r : ℕ) : (binaryRootPoly r).Monic := by
  induction r with
  | zero => simp [binaryRootPoly_zero]
  | succ r ih =>
    rw [binaryRootPoly_succ]
    refine ih.mul ?_
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    exact Polynomial.monic_X_pow_sub_C 1 hpos.ne'

theorem binaryRootPoly_natDegree (r : ℕ) : (binaryRootPoly r).natDegree = 2 ^ r - 1 := by
  induction r with
  | zero => simp [binaryRootPoly_zero]
  | succ r ih =>
    rw [binaryRootPoly_succ]
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have hmon : (Polynomial.X ^ (2 ^ r) - (1 : ℤ[X])).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hpos.ne'
    have hdeg_fac : (Polynomial.X ^ (2 ^ r) - (1 : ℤ[X])).natDegree = 2 ^ r := by
      rw [← Polynomial.C_1]
      exact Polynomial.natDegree_X_pow_sub_C (1 : ℤ)
    rw [(binaryRootPoly_monic r).natDegree_mul hmon, ih, hdeg_fac]
    have hpow : 1 ≤ 2 ^ r := hpos
    rw [pow_succ']
    omega

theorem binaryRootPoly_isCoeffBounded (r : ℕ) : IsCoeffBounded (binaryRootPoly r) 1 := by
  induction r with
  | zero =>
    rw [binaryRootPoly_zero, isCoeffBounded_iff]
    intro i
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [binaryRootPoly_succ, isCoeffBounded_iff]
    intro n
    rw [mul_sub, mul_one, Polynomial.coeff_sub, mul_comm (binaryRootPoly r),
      Polynomial.coeff_X_pow_mul']
    have hdeg : (binaryRootPoly r).natDegree = 2 ^ r - 1 := binaryRootPoly_natDegree r
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    by_cases hn : 2 ^ r ≤ n
    · have hzero : (binaryRootPoly r).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ite_eq_left hn, hzero, sub_zero]
      exact (isCoeffBounded_iff _ 1).mp ih (n - 2 ^ r)
    · rw [ite_eq_right hn, zero_sub, abs_neg]
      exact (isCoeffBounded_iff _ 1).mp ih n

theorem binaryRootPoly_factorization (r : ℕ) :
    ∃ f : ℤ[X],
      binaryRootPoly r = (Polynomial.X - Polynomial.C 1) ^ r * f ∧
      f.eval 1 = (2 : ℤ) ^ (r * (r - 1) / 2) := by
  induction r with
  | zero =>
    exact ⟨1, by simp [binaryRootPoly_zero], by simp⟩
  | succ r ih =>
    rcases ih with ⟨f, hfac, hf1⟩
    refine ⟨f * geomSumPoly (2 ^ r), ?_, ?_⟩
    · rw [binaryRootPoly_succ, hfac, ← geomSumPoly_mul_X_sub_one (2 ^ r), Polynomial.C_1,
        pow_succ]
      ring
    · rw [Polynomial.eval_mul, hf1, geomSumPoly_eval_one, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      congr 1
      have hexp : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
        cases r with
        | zero => simp
        | succ m =>
          have h1 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
          have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
          rcases h1 with ⟨a, ha⟩
          rcases h2 with ⟨b, hb⟩
          have hm1 : (m + 1) * (m + 1 - 1) = 2 * a := by
            rw [Nat.add_sub_cancel, mul_comm]; exact ha
          have hm2 : (m + 1 + 1) * (m + 1) = 2 * b := by
            rw [mul_comm]; exact hb
          rw [hm1, hm2, Nat.mul_div_right a (by decide), Nat.mul_div_right b (by decide)]
          have : 2 * b = 2 * a + 2 * (m + 1) := by linarith
          omega
      simpa [Nat.add_sub_cancel] using hexp

/-- Helper arithmetic bound: for `N ≥ 32`, setting `M = ⌊N^(2/5)⌋ - 3` and
`d = ⌈(M + 2)^(3/2)⌉`, we have `d * (M + 2) - 1 ≤ N`. -/
private lemma lifted_degree_le_N {N : ℕ} (hN : 32 ≤ N) :
    let M := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ - 3
    let d := ⌈((M : ℝ) + 2) ^ (3 / 2 : ℝ)⌉₊
    d * (M + 2) - 1 ≤ N := by
  intro M d
  set u : ℝ := (N : ℝ) ^ (1 / 5 : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hu5 : u ^ 5 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hu2 : u ^ 2 = (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt
    push Not at hlt
    have hu0 : 0 ≤ u := by positivity
    have hpow : u ^ 5 < (2 : ℝ) ^ 5 := pow_lt_pow_left₀ hlt hu0 (by decide)
    have hN32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hfl_ge4 : 4 ≤ ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    rw [← hu2]
    norm_cast
    nlinarith
  have hM2_le : ((M : ℝ) + 2) ≤ u ^ 2 - 1 := by
    have hfl : (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) ≤ u ^ 2 := by
      rw [hu2]
      exact Nat.floor_le (by positivity)
    have hM2_eq : (M : ℝ) + 2 = (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1 := by
      have : M + 3 = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by omega
      have hcast : (M : ℝ) + 3 = (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hM2_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hd_lt : (d : ℝ) < ((M : ℝ) + 2) ^ (3 / 2 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h52_le : ((M : ℝ) + 2) ^ (5 / 2 : ℝ) ≤ u ^ 5 - u ^ 2 := by
    have h1 : ((M : ℝ) + 2) ^ (5 / 2 : ℝ) ≤ (u ^ 2 - 1) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow hM2_pos.le hM2_le (by norm_num)
    have hsq : ((u ^ 2 - 1) ^ (5 / 2 : ℝ)) ^ 2 ≤ (u ^ 5 - u ^ 2) ^ 2 := by
      have hlhs : ((u ^ 2 - 1) ^ (5 / 2 : ℝ)) ^ 2 = (u ^ 2 - 1) ^ 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith)]
        norm_num
      rw [hlhs]
      have hdiff : (u ^ 5 - u ^ 2) ^ 2 - (u ^ 2 - 1) ^ 5 =
          u ^ 6 * (5 * u ^ 2 - 2 * u - 10) + u ^ 2 * (11 * u ^ 2 - 5) + 1 := by ring
      have hA : 0 ≤ 5 * u ^ 2 - 2 * u - 10 := by nlinarith
      have hB : 0 ≤ 11 * u ^ 2 - 5 := by nlinarith
      have hpos_diff : 0 ≤ (u ^ 5 - u ^ 2) ^ 2 - (u ^ 2 - 1) ^ 5 := by
        rw [hdiff]
        positivity
      linarith
    have hnonneg : 0 ≤ u ^ 5 - u ^ 2 := by
      have : u ^ 2 * (u ^ 3 - 1) = u ^ 5 - u ^ 2 := by ring
      have : 1 ≤ u ^ 3 := by nlinarith
      nlinarith
    have h2 : (u ^ 2 - 1) ^ (5 / 2 : ℝ) ≤ u ^ 5 - u ^ 2 :=
      le_of_sq_le_sq hsq hnonneg
    exact h1.trans h2
  have hprod_lt : (d : ℝ) * ((M : ℝ) + 2) < (N : ℝ) + 1 := by
    have h1 : (d : ℝ) * ((M : ℝ) + 2) < (((M : ℝ) + 2) ^ (3 / 2 : ℝ) + 1) * ((M : ℝ) + 2) :=
      mul_lt_mul_of_pos_right hd_lt hM2_pos
    have hmul : ((M : ℝ) + 2) ^ (3 / 2 : ℝ) * ((M : ℝ) + 2) = ((M : ℝ) + 2) ^ (5 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((M : ℝ) + 2)]
      rw [← Real.rpow_add hM2_pos]
      norm_num
    linarith
  have hnat_lt : d * (M + 2) < N + 1 := by
    exact_mod_cast (show ((d * (M + 2) : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) by
      push_cast; exact hprod_lt)
  omega

/-- Explicit degree-`N` polynomial with `{-2, -1, 0, +1, +2}` coefficients witnessing Theorem 4.2(2)
(lifting `X^(M - 2^r + 1) * ∏_{i < r} (X^(2^i) - 1)` via `liftedRootPoly` and shifting by
`X^(N - deg Q)` to exact degree `N`). -/
noncomputable def constructivePoly (N : ℕ) : ℤ[X] :=
  let M := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ - 3
  let r := Nat.log 2 M
  let F := Polynomial.X ^ (M - 2 ^ r + 1) * binaryRootPoly r
  let d := ⌈((M : ℝ) + 2) ^ (3 / 2 : ℝ)⌉₊
  let Q := liftedRootPoly F d
  Polynomial.X ^ (N - Q.natDegree) * Q

private lemma zpow_neg_le_rpow_neg_three_halves {M d s k : ℕ}
    (hd_ge : ((M : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ)) (hsk : s ≤ k) :
    (d : ℝ) ^ (-(k : ℤ)) ≤ ((M : ℝ) + 2) ^ (-(3 / 2 : ℝ) * (s : ℝ)) := by
  have hM2_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) :=
    (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by norm_num)).trans hd_ge
  have hstep1 : (d : ℝ) ^ (-(k : ℤ)) ≤ (d : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    gcongr
  have hstep2 : (d : ℝ) ^ (-(s : ℤ)) ≤ ((M : ℝ) + 2) ^ (-(3 / 2 : ℝ) * (s : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_mul hM2_pos.le, Real.rpow_neg hM2_pos.le,
      Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hd_ge) s
  exact hstep1.trans hstep2

private lemma rpow_two_fifths_ge {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (hpow : c ^ 5 ≤ (N : ℝ) ^ 2) :
    c ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hlhs : (c ^ 5) ^ (1 / 5 : ℝ) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have hrhs : ((N : ℝ) ^ 2) ^ (1 / 5 : ℝ) = (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  linarith

/-- Theorem 4.2(2) (base-2 logarithm form, ): for every sufficiently large integer `N`, the
explicit polynomial
`constructivePoly N` has exact degree `N`, coefficients in `{-2, -1, 0, +1, +2}`, and a real root
`α < 1` with `|1 - α| ≤ 2 (⌊N^(2/5)⌋ - 1)^(-3/2 ⌊log₂(⌊N^(2/5)⌋ - 3)⌋)`. -/
theorem constructive_quasipoly_root_upper_bound_log2 :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (constructivePoly N).natDegree = N ∧
      IsCoeffBounded (constructivePoly N) 2 ∧
      ∃ α : ℝ,
        ((constructivePoly N).map (Int.castRingHom ℝ)).eval α = 0 ∧
        α < 1 ∧
        |1 - α| ≤ 2 * (((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1) ^
          (-(3 / 2 : ℝ) * (⌊Real.logb 2 ((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 3)⌋₊ : ℝ))) := by
  refine ⟨10 ^ 7, fun N hN ↦ ?_⟩
  set M := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ - 3
  set r := Nat.log 2 M
  set F := Polynomial.X ^ (M - 2 ^ r + 1) * binaryRootPoly r
  set d := ⌈((M : ℝ) + 2) ^ (3 / 2 : ℝ)⌉₊
  set Q := liftedRootPoly F d
  have hN25_ge : (515 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
    rpow_two_fifths_ge (by norm_num) (by
      have hN10 : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h5 : (515 : ℝ) ^ 5 ≤ (10 ^ 7 : ℝ) ^ 2 := by norm_num
      nlinarith)
  have hfl_ge : 515 ≤ ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := Nat.le_floor hN25_ge
  have hM_ge : 512 ≤ M := by omega
  have hr_ge : 9 ≤ r := by
    have h29 : 2 ^ 9 ≤ M := by omega
    exact Nat.le_log_of_pow_le (by decide) h29
  have h2r_le : 2 ^ r ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hF_deg : F.natDegree = M := by
    have hmon := binaryRootPoly_monic r
    have hne : binaryRootPoly r ≠ 0 := hmon.ne_zero
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne,
      Polynomial.natDegree_X_pow, binaryRootPoly_natDegree r]
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    omega
  have hF_W : IsCoeffBounded F 1 :=
    isCoeffBounded_mul_X_pow (binaryRootPoly_isCoeffBounded r) (M - 2 ^ r + 1)
  obtain ⟨f₀, hfac₀, hf₀1⟩ := binaryRootPoly_factorization r
  set f := Polynomial.X ^ (M - 2 ^ r + 1) * f₀
  have hF_fac : F = (Polynomial.X - Polynomial.C 1) ^ r * f := by
    simp only [F, f]
    rw [hfac₀]
    ring
  have hf1_pos : 1 ≤ f.eval 1 := by
    simp only [f, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      hf₀1]
    exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  have hd_ge : ((F.natDegree : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ) := by
    rw [hF_deg]
    exact Nat.le_ceil _
  have hF_ne : F ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hF_deg, Polynomial.natDegree_zero] at this
    omega
  have hMd : F.natDegree < d := by
    rw [hF_deg]
    have hcube : (M + 2) ^ 3 ≤ d ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hd_ge 2
      rw [hF_deg] at hsq
      have hlhs : (((M : ℝ) + 2) ^ (3 / 2 : ℝ)) ^ 2 = ((M : ℝ) + 2) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hlhs] at hsq
      exact_mod_cast (show ((M + 2 : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) ^ 2 by push_cast; exact hsq)
    by_contra hlt
    push Not at hlt
    have : d ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hlt 2
    nlinarith
  have hQ_deg : Q.natDegree = d * (M + 2) - 1 := by
    rw [← hF_deg]
    exact liftedRootPoly_natDegree hF_ne hMd
  have hQ_le_N : Q.natDegree ≤ N := by
    rw [hQ_deg]
    exact lifted_degree_le_N (by omega)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hQ_deg, Polynomial.natDegree_zero] at this
    have : 2 ≤ d * (M + 2) := by nlinarith
    omega
  have hQ_W : IsCoeffBounded Q 2 := liftedRootPoly_isCoeffBounded hF_W hMd
  obtain ⟨α, hQroot, hα1, hbd⟩ :=
    liftedRootPoly_exists_root_of_pos hF_W hF_fac hr_ge hf1_pos hd_ge
  have hP_eq : constructivePoly N = Polynomial.X ^ (N - Q.natDegree) * Q := rfl
  refine ⟨?_, ?_, α, ?_, hα1, ?_⟩
  · rw [hP_eq, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQ_ne,
      Polynomial.natDegree_X_pow]
    omega
  · rw [hP_eq]
    exact isCoeffBounded_mul_X_pow hQ_W _
  · rw [hP_eq, Polynomial.map_mul, Polynomial.eval_mul, hQroot, mul_zero]
  · have hM_cast : ((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 3) = (M : ℝ) := by
      have : M + 3 = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by omega
      have hcast : (M : ℝ) + 3 = (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
      linarith
    have hM2_cast : ((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1) = (M : ℝ) + 2 := by linarith
    have hr_eq_fl : ⌊Real.logb 2 (M : ℝ)⌋₊ = r := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      rw [Nat.floor_eq_iff (Real.logb_nonneg (by norm_num) hM1)]
      constructor
      · rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        exact_mod_cast h2r_le
      · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), ← Nat.cast_succ,
          Real.rpow_natCast]
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
    rw [hM_cast, hM2_cast, hr_eq_fl]
    have hd_ge' : ((M : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ) := by rw [← hF_deg]; exact hd_ge
    have hexp : (-(r + 2 : ℤ)) = -((r + 2 : ℕ) : ℤ) := by push_cast; rfl
    calc
      |1 - α| ≤ 2 * (d : ℝ) ^ (-((r + 2 : ℕ) : ℤ)) := by rwa [← hexp]
      _ ≤ 2 * ((M : ℝ) + 2) ^ (-(3 / 2 : ℝ) * (r : ℝ)) := by
          gcongr
          exact zpow_neg_le_rpow_neg_three_halves hd_ge' (by omega)

/-- Theorem 4.2(2) (natural logarithm form, ): direct consequence of
`constructive_quasipoly_root_upper_bound_log2` since
`ln x ≤ log₂ x`. -/
theorem constructive_quasipoly_root_upper_bound :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (constructivePoly N).natDegree = N ∧
      IsCoeffBounded (constructivePoly N) 2 ∧
      ∃ α : ℝ,
        ((constructivePoly N).map (Int.castRingHom ℝ)).eval α = 0 ∧
        α < 1 ∧
        |1 - α| ≤ 2 * (((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1) ^
          (-(3 / 2 : ℝ) * (⌊Real.log ((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 3)⌋₊ : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := constructive_quasipoly_root_upper_bound_log2
  refine ⟨max N₀ (10 ^ 7), fun N hN ↦ ?_⟩
  obtain ⟨hdeg, hW, α, hroot, hα1, hbd⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  refine ⟨hdeg, hW, α, hroot, hα1, hbd.trans ?_⟩
  have hN10 : 10 ^ 7 ≤ N := le_trans (le_max_right _ _) hN
  have hN25 : (515 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
    rpow_two_fifths_ge (by norm_num) (by
      have h1 : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      have h5 : (515 : ℝ) ^ 5 ≤ (10 ^ 7 : ℝ) ^ 2 := by norm_num
      nlinarith)
  have hfl_ge : (515 : ℝ) ≤ (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor hN25
  set x := (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 3
  have hx_ge : (1 : ℝ) ≤ x := by linarith
  have hlog_le : Real.log x ≤ Real.logb 2 x := by
    rw [Real.logb]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge
    have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_19_div_36]
    have hlog2_le : Real.log 2 ≤ 1 := log_two_lt_one.le
    exact le_div_iff₀ hlog2_pos |>.mpr (by nlinarith)
  have hfl_le : (⌊Real.log x⌋₊ : ℝ) ≤ (⌊Real.logb 2 x⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono hlog_le
  have hbase_ge : (1 : ℝ) ≤ (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1 := by linarith
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hbase_ge (by linarith)) (by norm_num)

/-! ### Lemma 4.8 (Pigeonhole Principle) and Theorem 4.2(3) -/

/-- Hockey-stick identity: `∑ i ∈ range (N + 1), C(i, j) = C(N + 1, j + 1)`. -/
private lemma sum_range_choose_eq (N j : ℕ) :
    ∑ i ∈ Finset.range (N + 1), i.choose j = (N + 1).choose (j + 1) := by
  induction N with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

/-- Polynomial with `{0, 1}` coefficients determined by a Boolean vector on `Fin (N + 1)`. -/
private noncomputable def boolPoly {N : ℕ} (a : Fin (N + 1) → Bool) : ℤ[X] :=
  ∑ i : Fin (N + 1), if a i then Polynomial.X ^ i.1 else 0

private lemma boolPoly_coeff {N : ℕ} (a : Fin (N + 1) → Bool) (d : ℕ) :
    (boolPoly a).coeff d = if h : d < N + 1 then (if a ⟨d, h⟩ then 1 else 0) else 0 := by
  unfold boolPoly
  change (Polynomial.lcoeff ℤ d) _ = _
  rw [map_sum]
  by_cases hd : d < N + 1
  · rw [dite_eq_left hd, Finset.sum_eq_single (⟨d, hd⟩ : Fin (N + 1))]
    · change (if a ⟨d, hd⟩ then (Polynomial.X : ℤ[X]) ^ d else 0).coeff d = _
      cases a ⟨d, hd⟩ <;> simp
    · intro i _ hi
      change (if a i then (Polynomial.X : ℤ[X]) ^ i.1 else 0).coeff d = 0
      have hne : d ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      cases a i
      · simp
      · simp [Polynomial.coeff_X_pow, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right hd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change (if a i then (Polynomial.X : ℤ[X]) ^ i.1 else 0).coeff d = 0
    have hne : d ≠ i.1 := by omega
    cases a i
    · simp
    · simp [Polynomial.coeff_X_pow, hne]

private lemma boolPoly_injective {N : ℕ} : Function.Injective (@boolPoly N) := by
  intro a b hab
  funext i
  have hc := congrArg (fun P : ℤ[X] ↦ P.coeff i.1) hab
  rw [boolPoly_coeff, boolPoly_coeff, dite_eq_left i.2, dite_eq_left i.2] at hc
  cases ha : a i <;> cases hb : b i <;> simp_all

private lemma boolPoly_natDegree_le {N : ℕ} (a : Fin (N + 1) → Bool) :
    (boolPoly a).natDegree ≤ N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  rw [boolPoly_coeff, dite_eq_right (by omega)]

private lemma boolPoly_hasseDeriv_eval_one {N : ℕ} (a : Fin (N + 1) → Bool) (j : ℕ) :
    (Polynomial.hasseDeriv j (boolPoly a)).eval 1 =
      ((∑ i : Fin (N + 1), if a i then i.1.choose j else 0 : ℕ) : ℤ) := by
  rw [eval_one_hasseDeriv_eq_sum (boolPoly_natDegree_le a) j, Nat.cast_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((i.choose j : ℕ) : ℤ) * (boolPoly a).coeff i) (N + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boolPoly_coeff, dite_eq_left i.2]
  cases a i <;> simp

private lemma prod_choose_add_one_lt_two_pow' {N k : ℕ} (hN : 9 ≤ N)
    (hk : k ≤ ⌊Real.sqrt ((N : ℝ) / Real.log N)⌋₊ - 2) (hkpos : 1 ≤ k) :
    ∏ j : Fin k, ((N + 1).choose (j.1 + 1) + 1) < 2 ^ (N + 1) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Fin.prod_univ_one, Fin.val_zero, zero_add, Nat.choose_one_right]
    have hpow : ∀ n : ℕ, 9 ≤ n → n + 2 < 2 ^ (n + 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        rw [pow_succ]
        omega
    exact hpow N hN
  · have hk2 : 2 ≤ k := by omega
    have hprod_le :
        ∏ j ∈ Finset.range k, ((N + 1).choose (j + 1) + 1) ≤ (N + 1) ^ (k * (k + 1) / 2) := by
      have hdecomp : Finset.range k = {0, 1} ∪ Finset.Ico 2 k := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 k) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
        rw [Finset.mem_Ico] at hj2
        omega
      have hpair : ((N + 1).choose 1 + 1) * ((N + 1).choose 2 + 1) ≤ (N + 1) ^ 3 := by
        rw [Nat.choose_one_right, Nat.choose_two_right, Nat.add_sub_cancel]
        set q := (N + 1) * N / 2
        have hdiv : 2 * q = (N + 1) * N := by
          have hev : 2 ∣ (N + 1) * N := by
            rw [mul_comm]; exact (Nat.even_mul_succ_self N).two_dvd
          rcases hev with ⟨t, ht⟩
          have : q = t := by simp only [q, ht]; omega
          omega
        nlinarith
      have htail : ∀ j ∈ Finset.Ico 2 k, (N + 1).choose (j + 1) + 1 ≤ (N + 1) ^ (j + 1) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hfac : 6 ≤ (j + 1).factorial := by
          calc
            6 = (3 : ℕ).factorial := by decide
            _ ≤ (j + 1).factorial := Nat.factorial_le (by omega)
        have hdesc : (j + 1).factorial * (N + 1).choose (j + 1) ≤ (N + 1) ^ (j + 1) := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow (N + 1) (j + 1)
        have hpos : 1 ≤ (N + 1) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hsum_j : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hev1 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
          have hev2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
          rcases hev1 with ⟨a, ha⟩
          rcases hev2 with ⟨b, hb⟩
          have hb' : (m + 1) * (m + 1 + 1) = 2 * b := hb
          rw [ha, hb', Nat.mul_div_right a (by decide), Nat.mul_div_right b (by decide)]
          have : 2 * b = 2 * a + 2 * (m + 1) := by linarith
          omega
      calc
        ∏ j ∈ Finset.range k, ((N + 1).choose (j + 1) + 1)
          = (∏ j ∈ ({0, 1} : Finset ℕ), ((N + 1).choose (j + 1) + 1)) *
              ∏ j ∈ Finset.Ico 2 k, ((N + 1).choose (j + 1) + 1) := by
            rw [hdecomp, Finset.prod_union hdisj]
        _ ≤ (N + 1) ^ 3 * ∏ j ∈ Finset.Ico 2 k, (N + 1) ^ (j + 1) := by
            rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
            gcongr with j hj
            exact htail j hj
        _ = (∏ j ∈ ({0, 1} : Finset ℕ), (N + 1) ^ (j + 1)) *
              ∏ j ∈ Finset.Ico 2 k, (N + 1) ^ (j + 1) := by
            rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
            ring
        _ = ∏ j ∈ Finset.range k, (N + 1) ^ (j + 1) := by
            rw [← Finset.prod_union hdisj, ← hdecomp]
        _ = (N + 1) ^ (∑ j ∈ Finset.range k, (j + 1)) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = (N + 1) ^ (k * (k + 1) / 2) := by rw [hsum_j k]
    have hpow_lt : (N + 1) ^ (k * (k + 1) / 2) < 2 ^ (N + 1) := by
      have hlogN_gt2 : (2 : ℝ) < Real.log (N : ℝ) := by
        have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact lt_of_lt_of_le two_lt_log_nine (Real.log_le_log (by norm_num) h9)
      have hlogN_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
      have hk1_lt : (k : ℝ) + 1 < Real.sqrt ((N : ℝ) / Real.log (N : ℝ)) := by
        have hfl_ge : k + 2 ≤ ⌊Real.sqrt ((N : ℝ) / Real.log (N : ℝ))⌋₊ := by omega
        have hfl_le := Nat.floor_le (by positivity : 0 ≤ Real.sqrt ((N : ℝ) / Real.log (N : ℝ)))
        have hcast : (k : ℝ) + 2 ≤ (⌊Real.sqrt ((N : ℝ) / Real.log (N : ℝ))⌋₊ : ℝ) := by
          exact_mod_cast hfl_ge
        linarith
      have hkk1_lt : (k : ℝ) * ((k : ℝ) + 1) < (N : ℝ) / Real.log (N : ℝ) := by
        have hsq := pow_lt_pow_left₀ hk1_lt (by positivity) (by decide : 2 ≠ 0)
        rw [Real.sq_sqrt (by positivity)] at hsq
        nlinarith
      have hlogN1_le : Real.log ((N : ℝ) + 1) ≤ (19 / 18 : ℝ) * Real.log (N : ℝ) := by
        have hN9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hfrac : ((N : ℝ) + 1) / (N : ℝ) ≤ 10 / 9 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hlog_div : Real.log (((N : ℝ) + 1) / (N : ℝ)) ≤ 1 / 9 := by
          calc
            Real.log (((N : ℝ) + 1) / (N : ℝ)) ≤ Real.log (10 / 9) :=
              Real.log_le_log (by positivity) hfrac
            _ ≤ 10 / 9 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
            _ = 1 / 9 := by norm_num
        rw [Real.log_div (by positivity) (by positivity)] at hlog_div
        linarith
      have hlog_ineq :
          ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) <
            ((N : ℝ) + 1) * Real.log 2 := by
        have hdiv2 : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
          have : 2 * (k * (k + 1) / 2) ≤ k * (k + 1) := Nat.mul_div_le _ 2
          have hcast : (2 : ℝ) * ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
            exact_mod_cast this
          linarith
        have hlogN1_pos : (0 : ℝ) < Real.log ((N : ℝ) + 1) :=
          Real.log_pos (by linarith [show (9 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
        calc
          ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)
            ≤ ((k : ℝ) * ((k : ℝ) + 1) / 2) * Real.log ((N : ℝ) + 1) := by gcongr
          _ < ((N : ℝ) / Real.log (N : ℝ) / 2) * Real.log ((N : ℝ) + 1) := by gcongr
          _ ≤ ((N : ℝ) / Real.log (N : ℝ) / 2) * ((19 / 18 : ℝ) * Real.log (N : ℝ)) := by gcongr
          _ = (19 / 36 : ℝ) * (N : ℝ) := by field_simp; ring
          _ < Real.log 2 * ((N : ℝ) + 1) := by
              have hlt2 := log_two_gt_19_div_36
              have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
              nlinarith
          _ = ((N : ℝ) + 1) * Real.log 2 := mul_comm _ _
      have hexp_lt :
          Real.exp (((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) <
            Real.exp (((N : ℝ) + 1) * Real.log 2) :=
        Real.exp_lt_exp.mpr hlog_ineq
      have hlhs : Real.exp (((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) =
          ((N : ℝ) + 1) ^ (k * (k + 1) / 2) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
      have hrhs : Real.exp (((N : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (N + 1) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), ← Nat.cast_succ, Real.rpow_natCast]
      rw [hlhs, hrhs] at hexp_lt
      exact_mod_cast (show (((N + 1) ^ (k * (k + 1) / 2) : ℕ) : ℝ) < ((2 ^ (N + 1) : ℕ) : ℝ) by
        push_cast; exact hexp_lt)
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ (N + 1).choose (j + 1) + 1) k]
    exact lt_of_le_of_lt hprod_le hpow_lt

/-- Lemma 4.8 (,
Borwein–Erdélyi–Kós Theorem 2.7): for every integer `N ≥ 9`, there exists a polynomial `P : ℤ[X]`
of exact degree `N` with `{-1, 0, +1}` coefficients having a root at `1` of order at least
`⌊√(N / log N)⌋ - 2`. -/
theorem exists_littlewood_high_rootMultiplicity {N : ℕ} (hN : 9 ≤ N) :
    ∃ P : ℤ[X],
      P.natDegree = N ∧
      IsCoeffBounded P 1 ∧
      ⌊Real.sqrt ((N : ℝ) / Real.log (N : ℝ))⌋₊ - 2 ≤ P.rootMultiplicity 1 := by
  set k := ⌊Real.sqrt ((N : ℝ) / Real.log (N : ℝ))⌋₊ - 2
  by_cases hk0 : k = 0
  · refine ⟨Polynomial.X ^ N, Polynomial.natDegree_X_pow N, ?_, by omega⟩
    rw [isCoeffBounded_iff]
    intro i
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  · have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let Φ : (Fin (N + 1) → Bool) → (j : Fin k) → Fin ((N + 1).choose (j.1 + 1) + 1) :=
      fun a j ↦
        ⟨∑ i : Fin (N + 1), if a i then i.1.choose j.1 else 0, by
          have hle : ∑ i : Fin (N + 1), (if a i then i.1.choose j.1 else 0) ≤
              ∑ i : Fin (N + 1), i.1.choose j.1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            cases a i <;> simp
          have heq : ∑ i : Fin (N + 1), i.1.choose j.1 = (N + 1).choose (j.1 + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun i ↦ i.choose j.1) (N + 1)]
            exact sum_range_choose_eq N j.1
          omega⟩
    have hcard : Fintype.card ((j : Fin k) → Fin ((N + 1).choose (j.1 + 1) + 1)) <
        Fintype.card (Fin (N + 1) → Bool) := by
      simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ]
      exact prod_choose_add_one_lt_two_pow' hN le_rfl hkpos
    obtain ⟨a₁, a₂, hne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard
    set Q := boolPoly a₁ - boolPoly a₂
    have hQne : Q ≠ 0 := by
      intro h0
      exact hne (boolPoly_injective (sub_eq_zero.mp h0))
    have hQdeg : Q.natDegree ≤ N :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (boolPoly_natDegree_le a₁) (boolPoly_natDegree_le a₂))
    have hQW : IsCoeffBounded Q 1 := by
      rw [isCoeffBounded_iff]
      intro d
      rw [Polynomial.coeff_sub, boolPoly_coeff, boolPoly_coeff]
      by_cases hd : d < N + 1
      · rw [dite_eq_left hd, dite_eq_left hd]
        cases a₁ ⟨d, hd⟩ <;> cases a₂ ⟨d, hd⟩ <;> norm_num
      · rw [dite_eq_right hd, dite_eq_right hd]
        norm_num
    have hQ_hasse : ∀ j < k, (Polynomial.hasseDeriv j Q).eval 1 = 0 := by
      intro j hj
      have hj_eq := congrArg Fin.val (congrFun hΦeq ⟨j, hj⟩)
      simp only [Φ] at hj_eq
      rw [map_sub, Polynomial.eval_sub, boolPoly_hasseDeriv_eval_one, boolPoly_hasseDeriv_eval_one,
        hj_eq, sub_self]
    have hdvd : (Polynomial.X - Polynomial.C (1 : ℤ)) ^ k ∣ Q := by
      have hdvdX : Polynomial.X ^ k ∣ Polynomial.taylor 1 Q := by
        rw [Polynomial.X_pow_dvd_iff]
        intro j hj
        rw [Polynomial.taylor_coeff]
        exact hQ_hasse j hj
      rcases hdvdX with ⟨R, hR⟩
      refine ⟨Polynomial.taylor (-1) R, ?_⟩
      have hback := congrArg (Polynomial.taylor (-1)) hR
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
        Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X, map_neg, map_one,
        ← sub_eq_add_neg] at hback
      simpa [Polynomial.C_1] using hback
    have hQmult : k ≤ Q.rootMultiplicity 1 := by
      by_contra hlt
      push Not at hlt
      have hle : Q.rootMultiplicity 1 ≤ k - 1 := by omega
      have hnot := (Polynomial.rootMultiplicity_le_iff hQne 1 (k - 1)).mp hle
      rw [Nat.sub_add_cancel hkpos] at hnot
      exact hnot hdvd
    set P := Polynomial.X ^ (N - Q.natDegree) * Q
    refine ⟨P, ?_, isCoeffBounded_mul_X_pow hQW _, ?_⟩
    · rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQne,
        Polynomial.natDegree_X_pow]
      omega
    · have hPne : P ≠ 0 := mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hQne
      rw [Polynomial.rootMultiplicity_mul hPne]
      have hnot : ¬Polynomial.IsRoot ((Polynomial.X : ℤ[X]) ^ (N - Q.natDegree)) 1 := by
        simp [Polynomial.IsRoot]
      rw [Polynomial.rootMultiplicity_eq_zero hnot, zero_add]
      exact hQmult

/-- Theorem 4.2(3):
for every sufficiently large integer `N`, there exists a polynomial `P : ℤ[X]` of exact degree `N`
with `{-2, -1, 0, +1, +2}` coefficients and a real root `α < 1` such that
`|1 - α| ≤ 2 (⌊N^(2/5)⌋ - 1)^(-3/2 ⌊√((⌊N^(2/5)⌋ - 3) / log(N^(2/5)))⌋)`. -/
theorem nonconstructive_subexp_root_upper_bound :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (P : ℤ[X]) (α : ℝ),
        P.natDegree = N ∧
        IsCoeffBounded P 2 ∧
        (P.map (Int.castRingHom ℝ)).eval α = 0 ∧
        α < 1 ∧
        |1 - α| ≤ 2 * (((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1) ^
          (-(3 / 2 : ℝ) * (⌊Real.sqrt (((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 3) /
            Real.log ((N : ℝ) ^ (2 / 5 : ℝ)))⌋₊ : ℝ))) := by
  refine ⟨10 ^ 10, fun N hN ↦ ?_⟩
  set M := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ - 3
  set d := ⌈((M : ℝ) + 2) ^ (3 / 2 : ℝ)⌉₊
  have hN25_ge : (10000 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
    rpow_two_fifths_ge (by norm_num) (by
      have h1 : (10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h5 : (10000 : ℝ) ^ 5 ≤ (10 ^ 10 : ℝ) ^ 2 := by norm_num
      nlinarith)
  have hfl_ge : 10000 ≤ ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := Nat.le_floor hN25_ge
  have hM_ge : 9997 ≤ M := by omega
  obtain ⟨F, hFdeg, hFW, hFmult⟩ := exists_littlewood_high_rootMultiplicity (by omega : 9 ≤ M)
  have hFne : F ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hFdeg, Polynomial.natDegree_zero] at this
    omega
  set k := F.rootMultiplicity 1
  obtain ⟨f, hFfac, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hFne 1
  have hf1 : f.eval 1 ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  -- Show k ≥ 9 (since M ≥ 9997 implies M / log M ≥ 121, so √(M / log M) ≥ 11 and k ≥ 9)
  have hsqrt_ge : (11 : ℝ) ≤ Real.sqrt ((M : ℝ) / Real.log (M : ℝ)) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    -- Since log M = 4 * log (M^(1/4)) ≤ 4 * M^(1/4), we get M / log M ≥ M^(3/4) / 4 > 121.
    have hlog_le : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((M : ℝ) ^ (1 / 4 : ℝ)) ≤ (M : ℝ) ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hMpos] at h1
      linarith
    have hM34 : (484 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) := by
      have h484 : (484 : ℝ) ^ 4 ≤ (M : ℝ) ^ 3 := by
        have hM_r : (9997 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
        have : (9997 : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hM_r 3
        linarith [show (484 : ℝ) ^ 4 ≤ (9997 : ℝ) ^ 3 by norm_num]
      have hpow4 : ((484 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (M : ℝ) ^ 4 := by
        rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hMpos.le]
        norm_num; nlinarith
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hMpos.le hpow4
    have hdiv : (121 : ℝ) ≤ (M : ℝ) / Real.log (M : ℝ) := (le_div_iff₀ hlog_pos).mpr (by nlinarith)
    calc (11 : ℝ) = Real.sqrt (11 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((M : ℝ) / Real.log (M : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hfl_sqrt_ge : 11 ≤ ⌊Real.sqrt ((M : ℝ) / Real.log (M : ℝ))⌋₊ := Nat.le_floor hsqrt_ge
  have hk9 : 9 ≤ k := by omega
  have hd_ge : ((F.natDegree : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ) := by rw [hFdeg]; exact Nat.le_ceil _
  obtain ⟨Q, α, hQdeg, hQW, hQroot, hα1, hbd⟩ :=
    exists_poly_root_close_to_one_of_rootMultiplicity hFW hFfac hk9 hf1 hd_ge
  rw [hFdeg] at hQdeg
  have hQ_le_N : Q.natDegree ≤ N := hQdeg ▸ lifted_degree_le_N (by omega)
  have hQne : Q ≠ 0 := by
    intro h0
    have h1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (fun h0' => by
      have h1r : (1 : ℝ) ≤ ((M : ℝ) + 2) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [show (9997 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge])
          (by norm_num)
      rw [h0', hFdeg] at hd_ge; simp at hd_ge; linarith)
    have hmul : M + 2 ≤ d * (M + 2) := Nat.le_mul_of_pos_left _ h1
    have := congrArg Polynomial.natDegree h0
    rw [hQdeg, Polynomial.natDegree_zero] at this; omega
  set P := Polynomial.X ^ (N - Q.natDegree) * Q
  refine ⟨P, α, ?_, isCoeffBounded_mul_X_pow hQW _, ?_, hα1, ?_⟩
  · rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hQne,
      Polynomial.natDegree_X_pow]
    omega
  · rw [Polynomial.map_mul, Polynomial.eval_mul, hQroot, mul_zero]
  · have hM_cast : ((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 3) = (M : ℝ) := by
      have : M + 3 = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := by omega
      have hcast : (M : ℝ) + 3 = (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) := by exact_mod_cast this
      linarith
    have hM2_cast : ((⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ) - 1) = (M : ℝ) + 2 := by linarith
    rw [hM_cast, hM2_cast]
    set s := ⌊Real.sqrt ((M : ℝ) / Real.log ((N : ℝ) ^ (2 / 5 : ℝ)))⌋₊
    have hs_le_k2 : s ≤ k + 2 := by
      have hM_lt_N25 : (M : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (2 / 5 : ℝ))
        linarith
      have hlog_le : Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ (2 / 5 : ℝ)) :=
        Real.log_le_log (by positivity) hM_lt_N25.le
      have hlogM_pos : 0 < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      have hdiv_le : (M : ℝ) / Real.log ((N : ℝ) ^ (2 / 5 : ℝ)) ≤ (M : ℝ) / Real.log (M : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogM_pos hlog_le
      have hs_le : s ≤ ⌊Real.sqrt ((M : ℝ) / Real.log (M : ℝ))⌋₊ :=
        Nat.floor_mono (Real.sqrt_le_sqrt hdiv_le)
      omega
    have hd_ge' : ((M : ℝ) + 2) ^ (3 / 2 : ℝ) ≤ (d : ℝ) := by rw [← hFdeg]; exact hd_ge
    have hexp : (-(k + 2 : ℤ)) = -((k + 2 : ℕ) : ℤ) := by push_cast; rfl
    calc
      |1 - α| ≤ 2 * (d : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) := by rwa [← hexp]
      _ ≤ 2 * ((M : ℝ) + 2) ^ (-(3 / 2 : ℝ) * (s : ℝ)) := by
          gcongr
          exact zpow_neg_le_rpow_neg_three_halves hd_ge' hs_le_k2

end Papers.arxiv_2405_02479

end
