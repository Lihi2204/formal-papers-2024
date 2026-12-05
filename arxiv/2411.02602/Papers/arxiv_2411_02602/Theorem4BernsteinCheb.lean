module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Bernstein–Chebyshev Threshold Polynomial and Discrete Cosine Bound

Computes in polynomial time the exact rational Chebyshev expansion coefficients `α_0, ..., α_k` of
the binomial threshold polynomial
`B_{k, t}((1 + u) / 2) = ∑_{j = t}^k C(k, j) ((1 + u) / 2)^j ((1 - u) / 2)^{k - j}`
via an integer-scaled Pascal DP (`4^k · α_d ∈ ℤ`) and proves the discrete cosine orthogonality
coefficient bound `|α_d| ≤ 2` (`∑_{d=0}^k |α_d| ≤ 2 * (k + 1)`) for Theorem 4 (`arXiv:2411.02602`).

## Main definitions

* `Papers.arxiv_2411_02602.chebVecAdd`, `Papers.arxiv_2411_02602.chebMulStep`,
  `Papers.arxiv_2411_02602.bernChebTable`, `Papers.arxiv_2411_02602.bernChebIntCoeffs`,
  `Papers.arxiv_2411_02602.bernChebRatCoeff`

## Main results

* `Papers.arxiv_2411_02602.eval_bernChebRatCoeff`
* `Papers.arxiv_2411_02602.abs_bernChebRatCoeff_le_two`
* `Papers.arxiv_2411_02602.sum_abs_bernChebRatCoeff_le`
* `Papers.arxiv_2411_02602.computableInPolyTime_bernChebIntCoeffs`
* `Papers.arxiv_2411_02602.computableInPolyTime_bernChebRatCoeff`
-/

public section

namespace Papers.arxiv_2411_02602

open Turing.MultiTapeTM Finset Polynomial

section BernsteinChebyshev

/-- Evaluate an integer Chebyshev coefficient vector `v` at `u : ℝ`:
`∑_{d < v.length} v[d] · T_d(u)`. -/
noncomputable def evalCheb (v : List ℤ) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.range v.length, (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u

/-- Pointwise addition of two integer Chebyshev coefficient vectors padded to length `L`. -/
@[expose] def chebVecAdd (L : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range L).map fun i => a.getD i 0 + b.getD i 0

/-- Integer-scaled multiplication by `4 · ((1 + u) / 2)` (`sign = true`) or `4 · ((1 - u) / 2)`
(`sign = false`) in the Chebyshev basis, truncated to length `L`. -/
@[expose] def chebMulStep (sign : Bool) (L : ℕ) (v : List ℤ) : List ℤ :=
  (List.range L).map fun i =>
    if sign then
      if i = 0 then 2 * v.getD 0 0 + v.getD 1 0
      else if i = 1 then 2 * v.getD 0 0 + 2 * v.getD 1 0 + v.getD 2 0
      else v.getD (i - 1) 0 + 2 * v.getD i 0 + v.getD (i + 1) 0
    else
      if i = 0 then 2 * v.getD 0 0 - v.getD 1 0
      else if i = 1 then -(2 * v.getD 0 0) + 2 * v.getD 1 0 - v.getD 2 0
      else -(v.getD (i - 1) 0) + 2 * v.getD i 0 - v.getD (i + 1) 0

/-- One Pascal-DP row update computing `4^{m+1} · C(m+1, j) ((1+u)/2)^j ((1-u)/2)^{m+1-j}` for
`j = 0 .. k` in the Chebyshev basis. -/
@[expose] def bernChebStep (k : ℕ) (table : List (List ℤ)) : List (List ℤ) :=
  (List.range (k + 1)).map fun j =>
    chebVecAdd (k + 1)
      (if j = 0 then [] else chebMulStep true (k + 1) (table.getD (j - 1) []))
      (chebMulStep false (k + 1) (table.getD j []))

/-- `m`-step Pascal-DP table of integer-scaled Chebyshev vectors (with vector length `k + 1`). -/
@[expose] def bernChebTableStep (k m : ℕ) : List (List ℤ) :=
  (List.range m).foldl (fun tab _ => bernChebStep k tab) [[1]]

/-- Complete degree-`k` Pascal-DP table. -/
@[expose] def bernChebTable (k : ℕ) : List (List ℤ) :=
  bernChebTableStep k k

/-- Integer-scaled Chebyshev coefficients `4^k · α_d` (`d = 0 .. k`) of the binomial tail
polynomial `∑_{j = t}^k C(k, j) ((1 + u) / 2)^j ((1 - u) / 2)^{k - j}`. -/
@[expose] def bernChebIntCoeffs (k t : ℕ) : List ℤ :=
  ((bernChebTable k).drop t).foldl (chebVecAdd (k + 1)) (List.replicate (k + 1) 0)

/-- Exact rational Chebyshev coefficient `α_d` (`d = 0 .. k`) of the binomial threshold
polynomial `B_{k, t}((1 + u) / 2)`. -/
@[expose] def bernChebRatCoeff (k t d : ℕ) : ℚ :=
  Rat.divInt ((bernChebIntCoeffs k t).getD d 0) ((4 : ℤ) ^ k)

/-- Real cast of `bernChebRatCoeff k t d` as the scaled integer coefficient divided by `4 ^ k`. -/
theorem cast_bernChebRatCoeff (k t d : ℕ) :
    (bernChebRatCoeff k t d : ℝ) = ((bernChebIntCoeffs k t).getD d 0 : ℝ) / (4 : ℝ) ^ k := by
  unfold bernChebRatCoeff
  rw [Rat.cast_divInt]
  push_cast
  rfl

private theorem evalCheb_eq_range {v : List ℤ} {M : ℕ} (hM : v.length ≤ M) (u : ℝ) :
    evalCheb v u =
      ∑ d ∈ Finset.range M, (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u := by
  unfold evalCheb
  refine Finset.sum_subset (Finset.range_mono hM) fun d _ hd => ?_
  have hge : v.length ≤ d := by simp only [Finset.mem_range, not_lt] at hd; exact hd
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem evalCheb_chebVecAdd {L : ℕ} {a b : List ℤ}
    (ha : a.length ≤ L) (hb : b.length ≤ L) (u : ℝ) :
    evalCheb (chebVecAdd L a b) u = evalCheb a u + evalCheb b u := by
  rw [evalCheb_eq_range ha u, evalCheb_eq_range hb u, ← Finset.sum_add_distrib]
  unfold evalCheb chebVecAdd
  rw [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdL : d < L := Finset.mem_range.mp hd
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdL,
    Option.map_some, Option.getD_some, Int.cast_add]
  ring

private theorem two_mul_X_mul_T_eval (d : ℕ) (hd : 1 ≤ d) (u : ℝ) :
    2 * u * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u =
      (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval u +
        (Polynomial.Chebyshev.T ℝ ((d - 1 : ℕ) : ℤ)).eval u := by
  have h := Polynomial.Chebyshev.T_add_one ℝ (d : ℤ)
  have hev := congrArg (fun p : Polynomial ℝ => p.eval u) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hev
  have h1 : (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) := by omega
  have h2 : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  rw [h1, h2] at hev
  linarith

private theorem evalCheb_chebMulStep {L m : ℕ} {v : List ℤ} (sign : Bool)
    (hmL : m + 1 < L) (hvlen : v.length ≤ L) (hdeg : ∀ d, m < d → v.getD d 0 = 0) (u : ℝ) :
    evalCheb (chebMulStep sign L v) u =
      (if sign then 2 * (1 + u) else 2 * (1 - u)) * evalCheb v u := by
  have hT (d : ℕ) :
      (if sign then 2 * (1 + u) else 2 * (1 - u)) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u =
      if d = 0 then
        2 * (Polynomial.Chebyshev.T ℝ 0).eval u +
          (if sign then 2 else -2) * (Polynomial.Chebyshev.T ℝ 1).eval u
      else
        2 * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u +
          (if sign then 1 else -1) *
            ((Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval u +
              (Polynomial.Chebyshev.T ℝ ((d - 1 : ℕ) : ℤ)).eval u) := by
    by_cases hd : d = 0
    · subst hd
      cases sign <;> simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one] <;> ring
    · rw [ite_eq_right hd]
      have hmul := two_mul_X_mul_T_eval d (by omega) u
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  have hcoeff (i : ℕ) (hi : i < L) :
      ((chebMulStep sign L v).getD i 0 : ℝ) =
      2 * (v.getD i 0 : ℝ) +
        (if sign then (1 : ℝ) else -1) *
          ((if i = 1 then (v.getD 0 0 : ℝ) else 0) +
            (if 1 ≤ i then (v.getD (i - 1) 0 : ℝ) else 0) +
            (v.getD (i + 1) 0 : ℝ)) := by
    unfold chebMulStep
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    cases sign <;> by_cases h0 : i = 0
    · subst h0; simp; ring
    · by_cases h1 : i = 1
      · subst h1; simp; ring
      · have hge : 1 ≤ i := by omega
        simp [h0, h1, hge]; ring
    · subst h0; simp
    · by_cases h1 : i = 1
      · subst h1; simp; ring
      · have hge : 1 ≤ i := by omega
        simp [h0, h1, hge]; ring
  have hLHS : evalCheb (chebMulStep sign L v) u =
      2 * (∑ i ∈ Finset.range L, (v.getD i 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u) +
      (if sign then (1 : ℝ) else -1) *
        ((v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u +
          (∑ i ∈ Finset.range L,
            (if 1 ≤ i then (v.getD (i - 1) 0 : ℝ) else 0) *
              (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u) +
          (∑ i ∈ Finset.range L,
            (v.getD (i + 1) 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u)) := by
    unfold evalCheb
    have hlen : (chebMulStep sign L v).length = L := by simp [chebMulStep]
    rw [hlen]
    have hsum1 : ∑ i ∈ Finset.range L,
        ((chebMulStep sign L v).getD i 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u =
      ∑ i ∈ Finset.range L,
        (2 * ((v.getD i 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u) +
          (if sign then (1 : ℝ) else -1) *
            ((if i = 1 then (v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u else 0) +
              (if 1 ≤ i then (v.getD (i - 1) 0 : ℝ) else 0) *
                (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u +
              (v.getD (i + 1) 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hcoeff i (Finset.mem_range.mp hi)]
      cases sign <;> by_cases h1 : i = 1
      · subst h1; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one]; ring
      · by_cases h0 : i = 0
        · subst h0; simp only [Bool.false_eq_true, ↓reduceIte, h1, Nat.not_le.mpr Nat.zero_lt_one]
          ring
        · have hge : 1 ≤ i := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, h1, hge]; ring
      · subst h1; simp only [↓reduceIte, Nat.cast_one]; ring
      · by_cases h0 : i = 0
        · subst h0; simp only [↓reduceIte, h1, Nat.not_le.mpr Nat.zero_lt_one]; ring
        · have hge : 1 ≤ i := by omega
          simp only [↓reduceIte, h1, hge]; ring
    rw [hsum1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsing : ∑ i ∈ Finset.range L,
        (if i = 1 then (v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u else 0) =
        (v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u := by
      rw [Finset.sum_ite_eq' (Finset.range L) 1,
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hsing]
  -- Now match RHS
  rw [hLHS, evalCheb_eq_range hvlen u]
  have hRHS :
      ∑ d ∈ Finset.range L,
        (if sign then 2 * (1 + u) else 2 * (1 - u)) *
          ((v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) =
      2 * (∑ d ∈ Finset.range L, (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) +
      (if sign then (1 : ℝ) else -1) *
        ((v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u +
          (∑ d ∈ Finset.range L,
            (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval u) +
          (∑ d ∈ Finset.range L,
            if d = 0 then 0
            else (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ ((d - 1 : ℕ) : ℤ)).eval u)) := by
    have hpoint (d : ℕ) :
        (if sign then 2 * (1 + u) else 2 * (1 - u)) *
          ((v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) =
        2 * ((v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) +
        (if sign then (1 : ℝ) else -1) *
          ((if d = 0 then (v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u else 0) +
            (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval u +
            (if d = 0 then 0
             else (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ ((d - 1 : ℕ) : ℤ)).eval u)) := by
      have hTd := hT d
      calc (if sign then 2 * (1 + u) else 2 * (1 - u)) *
            ((v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u)
          = (v.getD d 0 : ℝ) * ((if sign then 2 * (1 + u) else 2 * (1 - u)) *
              (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) := by ring
        _ = _ := by
          rw [hTd]
          by_cases hd : d = 0
          · subst hd; cases sign <;> simp <;> ring
          · cases sign <;> simp [hd] <;> ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsing0 : ∑ d ∈ Finset.range L,
        (if d = 0 then (v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u else 0) =
        (v.getD 0 0 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval u := by
      rw [Finset.sum_ite_eq' (Finset.range L) 0, ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hsing0]
  conv_rhs => rw [Finset.mul_sum, hRHS]
  congr 2
  have hshift1 :
      ∑ i ∈ Finset.range L,
        (if 1 ≤ i then (v.getD (i - 1) 0 : ℝ) else 0) *
          (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u =
      ∑ d ∈ Finset.range L,
        (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).eval u := by
    cases L with
    | zero => omega
    | succ L' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_mul, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
      have htop : v.getD L' 0 = 0 := hdeg L' (by omega)
      rw [htop]
      simp
  have hshift2 :
      ∑ i ∈ Finset.range L,
        (v.getD (i + 1) 0 : ℝ) * (Polynomial.Chebyshev.T ℝ (i : ℤ)).eval u =
      ∑ d ∈ Finset.range L,
        if d = 0 then 0
        else (v.getD d 0 : ℝ) * (Polynomial.Chebyshev.T ℝ ((d - 1 : ℕ) : ℤ)).eval u := by
    cases L with
    | zero => omega
    | succ L' =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have htop : v.getD (L' + 1) 0 = 0 := hdeg (L' + 1) (by omega)
      rw [htop]
      simp
  rw [hshift1, hshift2]

private theorem bernChebTableStep_spec (k m : ℕ) (hmk : m ≤ k) :
    (bernChebTableStep k m).length ≤ k + 1 ∧
    (∀ j, ((bernChebTableStep k m).getD j []).length ≤ k + 1) ∧
    (∀ j d, m < d → ((bernChebTableStep k m).getD j []).getD d 0 = 0) ∧
    (∀ j, m < j → ∀ d, ((bernChebTableStep k m).getD j []).getD d 0 = 0) ∧
    (∀ j ≤ k, ∀ u : ℝ,
      evalCheb ((bernChebTableStep k m).getD j []) u =
        (4 : ℝ) ^ m * (Nat.choose m j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (m - j)) ∧
    (∀ v ∈ bernChebTableStep k m, ∀ z ∈ v, |z| ≤ 10 ^ m) := by
  induction m with
  | zero =>
    refine ⟨by simp [bernChebTableStep], fun j => ?_, fun j d hd => ?_, fun j hj d => ?_,
      fun j _ u => ?_, fun v hv z hz => ?_⟩
    · cases j <;> simp [bernChebTableStep]
    · cases j <;> cases d <;> simp [bernChebTableStep] at hd ⊢
    · cases j with
      | zero => omega
      | succ j' => simp [bernChebTableStep]
    · cases j with
      | zero =>
        simp [bernChebTableStep, evalCheb, Polynomial.Chebyshev.T_zero]
      | succ j' =>
        simp [bernChebTableStep, evalCheb, Nat.choose_zero_succ]
    · simp only [bernChebTableStep, List.range_zero, List.foldl_nil, List.mem_singleton] at hv
      subst hv
      simp only [List.mem_singleton] at hz
      subst hz; norm_num
  | succ m ih =>
    obtain ⟨ih_len, ih_vlen, ih_deg, ih_jzero, ih_eval, ih_abs⟩ := ih (by omega)
    have hstep_eq : bernChebTableStep k (m + 1) = bernChebStep k (bernChebTableStep k m) := by
      simp [bernChebTableStep, List.range_succ, List.foldl_append]
    rw [hstep_eq]
    set tab := bernChebTableStep k m
    have hmul_zero (sign : Bool) (v : List ℤ) (hdegv : ∀ d, m < d → v.getD d 0 = 0) (d : ℕ)
        (hd : m + 1 < d) : (chebMulStep sign (k + 1) v).getD d 0 = 0 := by
      unfold chebMulStep
      by_cases hdk : d < k + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdk,
          Option.map_some, Option.getD_some]
        have hne0 : d ≠ 0 := by omega
        have hne1 : d ≠ 1 := by omega
        have h1 := hdegv (d - 1) (by omega)
        have h2 := hdegv d (by omega)
        have h3 := hdegv (d + 1) (by omega)
        cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte, hne0, hne1, h1, h2, h3] <;> ring
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    have hmul_allzero (sign : Bool) (v : List ℤ) (hv0 : ∀ d, v.getD d 0 = 0) (d : ℕ) :
        (chebMulStep sign (k + 1) v).getD d 0 = 0 := by
      unfold chebMulStep
      by_cases hdk : d < k + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdk,
          Option.map_some, Option.getD_some]
        cases sign <;> by_cases h0 : d = 0
        · subst h0; simp only [Bool.false_eq_true, ↓reduceIte, hv0]; ring
        · by_cases h1 : d = 1
          · subst h1; simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero, hv0]; ring
          · simp only [Bool.false_eq_true, ↓reduceIte, h0, h1, hv0]; ring
        · subst h0; simp only [↓reduceIte, hv0]; ring
        · by_cases h1 : d = 1
          · subst h1; simp only [↓reduceIte, one_ne_zero, hv0]; ring
          · simp only [↓reduceIte, h0, h1, hv0]; ring
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    have hgetD_step (j : ℕ) (hj : j ≤ k) :
        (bernChebStep k tab).getD j [] =
          chebVecAdd (k + 1)
            (if j = 0 then [] else chebMulStep true (k + 1) (tab.getD (j - 1) []))
            (chebMulStep false (k + 1) (tab.getD j [])) := by
      unfold bernChebStep
      simp [List.getD_eq_getElem?_getD, List.getElem?_range (by omega : j < k + 1)]
    refine ⟨by simp [bernChebStep], fun j => ?_, fun j d hd => ?_, fun j hj d => ?_,
      fun j hj u => ?_, fun v hv z hz => ?_⟩
    · by_cases hj : j ≤ k
      · rw [hgetD_step j hj]; simp [chebVecAdd]
      · have hge : (bernChebStep k tab).length ≤ j := by simp [bernChebStep]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    · by_cases hj : j ≤ k
      · rw [hgetD_step j hj]
        by_cases hdk : d < k + 1
        · unfold chebVecAdd
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdk,
            Option.map_some, Option.getD_some]
          have hright : (chebMulStep false (k + 1) (tab.getD j [])).getD d 0 = 0 :=
            hmul_zero false _ (ih_deg j) d hd
          by_cases hj0 : j = 0
          · subst hj0; rw [ite_eq_left rfl, hright]; simp
          · rw [ite_eq_right hj0]
            have hleft : (chebMulStep true (k + 1) (tab.getD (j - 1) [])).getD d 0 = 0 :=
              hmul_zero true _ (ih_deg (j - 1)) d hd
            rw [hleft, hright]; simp
        · rw [chebVecAdd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
            Option.getD_none]
      · have hge : (bernChebStep k tab).length ≤ j := by simp [bernChebStep]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    · by_cases hjk : j ≤ k
      · rw [hgetD_step j hjk]
        by_cases hdk : d < k + 1
        · unfold chebVecAdd
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdk,
            Option.map_some, Option.getD_some]
          have hj0 : j ≠ 0 := by omega
          rw [ite_eq_right hj0]
          have hl := hmul_allzero true (tab.getD (j - 1) []) (ih_jzero (j - 1) (by omega)) d
          have hr := hmul_allzero false (tab.getD j []) (ih_jzero j (by omega)) d
          rw [hl, hr]; simp
        · rw [chebVecAdd, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
            Option.getD_none]
      · have hge : (bernChebStep k tab).length ≤ j := by simp [bernChebStep]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    · rw [hgetD_step j hj]
      have hlen1 : (if j = 0 then ([] : List ℤ) else
          chebMulStep true (k + 1) (tab.getD (j - 1) [])).length ≤ k + 1 := by
        split_ifs <;> simp [chebMulStep]
      have hlen2 : (chebMulStep false (k + 1) (tab.getD j [])).length ≤ k + 1 := by
        simp [chebMulStep]
      rw [evalCheb_chebVecAdd hlen1 hlen2 u]
      have hR := evalCheb_chebMulStep (L := k + 1) (m := m) false (by omega)
        (ih_vlen j) (ih_deg j) u
      simp only [Bool.false_eq_true, ↓reduceIte] at hR
      rw [hR, ih_eval j hj u]
      cases j with
      | zero =>
        simp only [↓reduceIte, evalCheb, List.length_nil, Finset.range_zero, Finset.sum_empty,
          zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero]
        ring
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hL := evalCheb_chebMulStep (L := k + 1) (m := m) true (by omega)
          (ih_vlen j') (ih_deg j') u
        simp only [↓reduceIte] at hL
        rw [hL, ih_eval j' (by omega) u]
        by_cases hj'm : j' < m
        · have hsub : m - j' = (m - (j' + 1)) + 1 := by omega
          have hsub2 : m + 1 - (j' + 1) = m - j' := by omega
          rw [hsub2, Nat.choose_succ_succ m j', Nat.cast_add, hsub]
          ring
        · by_cases hjeq : j' = m
          · subst hjeq
            simp; ring
          · have hc1 : Nat.choose m j' = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have hc2 : Nat.choose m (j' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have hc3 : Nat.choose (m + 1) (j' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hc1, hc2, hc3]
    · unfold bernChebStep at hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      unfold chebVecAdd at hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      have habs_getD (r idx : ℕ) : |(tab.getD r []).getD idx 0| ≤ 10 ^ m := by
        by_cases hr : r < tab.length
        · have hmem_r : tab.getD r [] ∈ tab := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
            exact List.getElem_mem hr
          set vr := tab.getD r []
          by_cases hi' : idx < vr.length
          · have hmem_i : vr.getD idx 0 ∈ vr := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
              exact List.getElem_mem hi'
            exact ih_abs _ hmem_r _ hmem_i
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi'), Option.getD_none]
            simp
        · have hnil : tab.getD r [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hr), Option.getD_none]
          rw [hnil]; simp
      have habs_mul (sign : Bool) (r : ℕ) :
          |(chebMulStep sign (k + 1) (tab.getD r [])).getD i 0| ≤ 5 * 10 ^ m := by
        have hik : i < k + 1 := List.mem_range.mp hi
        unfold chebMulStep
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik,
          Option.map_some, Option.getD_some]
        have h0 := habs_getD r 0; have h1 := habs_getD r 1; have h2 := habs_getD r 2
        have hm1 := habs_getD r (i - 1); have hi0 := habs_getD r i; have hp1 := habs_getD r (i + 1)
        rw [abs_le] at h0 h1 h2 hm1 hi0 hp1 ⊢
        cases sign <;> by_cases hi0' : i = 0
        · subst hi0'; simp only [↓reduceIte, Bool.false_eq_true]; constructor <;> linarith
        · by_cases hi1' : i = 1
          · subst hi1'; simp only [one_ne_zero, ↓reduceIte, Bool.false_eq_true]
            constructor <;> linarith
          · simp only [hi0', hi1', ↓reduceIte, Bool.false_eq_true]; constructor <;> linarith
        · subst hi0'; simp only [↓reduceIte]; constructor <;> linarith
        · by_cases hi1' : i = 1
          · subst hi1'; simp only [one_ne_zero, ↓reduceIte]; constructor <;> linarith
          · simp only [hi0', hi1', ↓reduceIte]; constructor <;> linarith
      have hR := habs_mul false j
      have hL : |(if j = 0 then ([] : List ℤ) else
          chebMulStep true (k + 1) (tab.getD (j - 1) [])).getD i 0| ≤ 5 * 10 ^ m := by
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [ite_eq_right hj0]; exact habs_mul true (j - 1)
      calc |(if j = 0 then ([] : List ℤ) else
              chebMulStep true (k + 1) (tab.getD (j - 1) [])).getD i 0 +
            (chebMulStep false (k + 1) (tab.getD j [])).getD i 0|
          ≤ |(if j = 0 then ([] : List ℤ) else
              chebMulStep true (k + 1) (tab.getD (j - 1) [])).getD i 0| +
            |(chebMulStep false (k + 1) (tab.getD j [])).getD i 0| := abs_add_le _ _
        _ ≤ 5 * 10 ^ m + 5 * 10 ^ m := add_le_add hL hR
        _ = 10 ^ (m + 1) := by ring

/-- **Exact Chebyshev expansion of the binomial threshold polynomial**:
`∑_{d=0}^k α_d · T_d(u) = ∑_{j=t}^k C(k, j) ((1 + u) / 2)^j ((1 - u) / 2)^{k - j}`. -/
theorem eval_bernChebRatCoeff (k t : ℕ) (u : ℝ) :
    ∑ d ∈ Finset.range (k + 1),
      (bernChebRatCoeff k t d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u =
    ∑ j ∈ Finset.Icc t k,
      (Nat.choose k j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (k - j) := by
  have hspec := bernChebTableStep_spec k k le_rfl
  obtain ⟨hlen, hvlen, _, _, heval, _⟩ := hspec
  have hfold_eval : ∀ (l : List (List ℤ)) (acc : List ℤ),
      acc.length ≤ k + 1 → (∀ v ∈ l, v.length ≤ k + 1) →
      evalCheb (l.foldl (chebVecAdd (k + 1)) acc) u =
        evalCheb acc u + (l.map fun v => evalCheb v u).sum := by
    intro l
    induction l with
    | nil => intro acc _ _; simp
    | cons v rest ih =>
      intro acc hacc hmem
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hv : v.length ≤ k + 1 := hmem v (List.mem_cons_self ..)
      rw [ih _ (by simp [chebVecAdd]) (fun w hw => hmem w (List.mem_cons_of_mem _ hw)),
        evalCheb_chebVecAdd hacc hv u]
      ring
  have htab_len : (bernChebTable k).length = k + 1 ∨ k = 0 := by
    cases k with
    | zero => exact Or.inr rfl
    | succ k' =>
      left
      simp [bernChebTable, bernChebTableStep, List.range_succ, List.foldl_append, bernChebStep]
  have hacc0 : evalCheb (List.replicate (k + 1) 0) u = 0 := by
    unfold evalCheb
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdk : d < k + 1 := by simpa using hd
    simp [List.getD_eq_getElem?_getD, hdk]
  have hmem_drop : ∀ v ∈ (bernChebTable k).drop t, v.length ≤ k + 1 := by
    intro v hv
    have hv' := List.mem_of_mem_drop hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv'
    have h1 := hvlen idx
    change ((bernChebTable k).getD idx []).length ≤ k + 1 at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at h1
    exact h1
  have hsum_int : evalCheb (bernChebIntCoeffs k t) u =
      ∑ j ∈ Finset.Icc t k,
        (4 : ℝ) ^ k * (Nat.choose k j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (k - j) := by
    unfold bernChebIntCoeffs
    rw [hfold_eval _ _ (by simp) hmem_drop, hacc0, zero_add]
    have hlen_exact : (bernChebTable k).length = k + 1 := by
      rcases htab_len with h | rfl
      · exact h
      · simp [bernChebTable, bernChebTableStep]
    have hsum_get : ∀ (l : List ℝ), l.sum = ∑ i : Fin l.length, l[i.1] := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
          List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
    have hlist_sum :
        (((bernChebTable k).drop t).map fun v => evalCheb v u).sum =
        ∑ j ∈ Finset.Icc t k, evalCheb ((bernChebTable k).getD j []) u := by
      rw [hsum_get]
      have hdlen : (((bernChebTable k).drop t).map fun v => evalCheb v u).length =
          k + 1 - t := by simp [hlen_exact]
      rw [Finset.sum_fin_eq_sum_range]
      symm
      by_cases htk : t ≤ k
      · refine Finset.sum_bij (fun j _ => j - t) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; rw [hdlen]; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro r hr
          simp only [Finset.mem_range, hdlen] at hr
          exact ⟨t + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have hlt : j - t < (((bernChebTable k).drop t).map fun v => evalCheb v u).length := by
            rw [hdlen]; omega
          rw [dite_eq_left hlt, List.getElem_map, List.getElem_drop, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : j < (bernChebTable k).length), Option.getD_some]
          congr 2; dsimp only; omega
      · have hemp : Finset.Icc t k = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range, hdlen] at hi
        omega
    rw [hlist_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact heval j (Finset.mem_Icc.mp hj).2 u
  have hlen_int : (bernChebIntCoeffs k t).length ≤ k + 1 := by
    have haux : ∀ (l : List (List ℤ)) (acc : List ℤ), acc.length ≤ k + 1 →
        (l.foldl (chebVecAdd (k + 1)) acc).length ≤ k + 1 := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons _ rest ih => intro acc _; exact ih _ (by simp [chebVecAdd])
    exact haux _ _ (by simp)
  rw [evalCheb_eq_range hlen_int u] at hsum_int
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  calc ∑ d ∈ Finset.range (k + 1),
        (bernChebRatCoeff k t d : ℝ) * (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u
      = ∑ d ∈ Finset.range (k + 1),
          (((bernChebIntCoeffs k t).getD d 0 : ℝ) *
            (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) / (4 : ℝ) ^ k := by
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold bernChebRatCoeff
        rw [Rat.cast_divInt]
        push_cast; ring
    _ = (∑ d ∈ Finset.range (k + 1),
          ((bernChebIntCoeffs k t).getD d 0 : ℝ) *
            (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval u) / (4 : ℝ) ^ k := by
        rw [← Finset.sum_div]
    _ = (∑ j ∈ Finset.Icc t k,
          (4 : ℝ) ^ k * (Nat.choose k j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (k - j)) /
          (4 : ℝ) ^ k := by rw [hsum_int]
    _ = ∑ j ∈ Finset.Icc t k,
          (Nat.choose k j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (k - j) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [h4pos.ne']

/-- Discrete cosine orthogonality on the `2 * k` uniform angles `m * π / k` (`k ≥ 1`). -/
private theorem sum_cos_mul_cos_discrete {k : ℕ} (hk : 1 ≤ k) {d d' : ℕ}
    (hd : d ≤ k) (hd' : d' ≤ k) :
    ∑ m ∈ Finset.range (2 * k),
      Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) *
        Real.cos ((d' : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) =
    if d = d' then (if d = 0 ∨ d = k then (2 * k : ℝ) else (k : ℝ)) else 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcos_sum (r : ℤ) :
      ∑ m ∈ Finset.range (2 * k),
        Real.cos ((r : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) =
      if (2 * (k : ℤ)) ∣ r then (2 * k : ℝ) else 0 := by
    let ω : ℂ := Complex.exp (((r : ℝ) * Real.pi / (k : ℝ) : ℝ) * Complex.I)
    have hre : ∀ m : ℕ,
        Real.cos ((r : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) = (ω ^ m).re := by
      intro m
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * ((((r : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((((r : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre]
    rw [← Complex.re_sum]
    by_cases hdiv : (2 * (k : ℤ)) ∣ r
    · rw [ite_eq_left hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      have hω1 : ω = 1 := by
        dsimp only [ω]
        have harg : (((2 * (k : ℤ) * q : ℤ) : ℝ) * Real.pi / (k : ℝ) : ℝ) =
            (q : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hkpos.ne']
        rw [harg]
        simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I q
      rw [hω1]
      simp [Nat.cast_mul]
    · rw [ite_eq_right hdiv]
      have hωne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨q, hq⟩ := h1
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hC : (((r : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ) = ((q : ℂ) * (2 * (Real.pi : ℂ))) := by
          apply mul_right_cancel₀ hI
          simpa [mul_assoc] using hq
        have hR : (r : ℝ) * Real.pi / (k : ℝ) = (q : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.re hC
          simpa using this
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hrR : (r : ℝ) = ((2 * (k : ℤ) * q : ℤ) : ℝ) := by
          rw [div_eq_iff hkpos.ne'] at hR
          have h2 : ((r : ℝ) - 2 * (k : ℝ) * (q : ℝ)) * Real.pi = 0 := by linarith
          rcases mul_eq_zero.mp h2 with h0 | h0
          · push_cast; linarith
          · exact absurd h0 hpi
        have hrZ : r = 2 * (k : ℤ) * q := by exact_mod_cast hrR
        exact hdiv ⟨q, hrZ⟩
      rw [geom_sum_eq hωne]
      have hpow : ω ^ (2 * k) = 1 := by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : ((2 * k : ℕ) : ℂ) * ((((r : ℝ) * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hkC]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I r
      rw [hpow, sub_self, zero_div, Complex.zero_re]
  have hprod : ∀ m : ℕ,
      Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) *
        Real.cos ((d' : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) =
      (Real.cos ((((d : ℤ) + (d' : ℤ) : ℤ) : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) +
        Real.cos ((((d : ℤ) - (d' : ℤ) : ℤ) : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)))) / 2 := by
    intro m
    set θ := (m : ℝ) * Real.pi / (k : ℝ)
    have h1 : (((d : ℤ) + (d' : ℤ) : ℤ) : ℝ) * θ = (d : ℝ) * θ + (d' : ℝ) * θ := by
      push_cast; ring
    have h2 : (((d : ℤ) - (d' : ℤ) : ℤ) : ℝ) * θ = (d : ℝ) * θ - (d' : ℝ) * θ := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hprod]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hcos_sum ((d : ℤ) + (d' : ℤ)),
    hcos_sum ((d : ℤ) - (d' : ℤ))]
  have hdiv_sub : (2 * (k : ℤ)) ∣ ((d : ℤ) - (d' : ℤ)) ↔ d = d' := by
    constructor
    · rintro ⟨q, hq⟩
      have hlt : -(2 * (k : ℤ)) < (d : ℤ) - (d' : ℤ) ∧ (d : ℤ) - (d' : ℤ) < 2 * (k : ℤ) := by
        omega
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    · rintro rfl; simp
  have hdiv_add : (2 * (k : ℤ)) ∣ ((d : ℤ) + (d' : ℤ)) ↔ (d = 0 ∧ d' = 0) ∨ (d = k ∧ d' = k) := by
    constructor
    · rintro ⟨q, hq⟩
      have hbounds : 0 ≤ (d : ℤ) + (d' : ℤ) ∧ (d : ℤ) + (d' : ℤ) ≤ 2 * (k : ℤ) := by omega
      have hq01 : q = 0 ∨ q = 1 := by
        have hqge : 0 ≤ q := by nlinarith
        have hqle : q ≤ 1 := by nlinarith
        omega
      rcases hq01 with rfl | rfl
      · left; omega
      · right; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, by ring⟩
      · exact ⟨1, by ring⟩
  by_cases heq : d = d'
  · subst heq
    rw [ite_eq_left rfl, ite_eq_left (hdiv_sub.mpr rfl)]
    by_cases h0k : d = 0 ∨ d = k
    · rw [ite_eq_left h0k, ite_eq_left (hdiv_add.mpr (by rcases h0k with rfl | rfl <;> simp))]
      ring
    · rw [ite_eq_right h0k, ite_eq_right (by rw [hdiv_add]; tauto)]
      ring
  · rw [ite_eq_right heq,
      ite_eq_right (by rw [hdiv_add]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact heq rfl),
      ite_eq_right (by rw [hdiv_sub]; exact heq)]
    ring

/-- **Uniform coefficient bound**: every Chebyshev coefficient of the binomial threshold polynomial
satisfies `|α_d| ≤ 2` (via discrete cosine orthogonality, without integrals). -/
theorem abs_bernChebRatCoeff_le_two (k t d : ℕ) (hd : d ≤ k) :
    |(bernChebRatCoeff k t d : ℝ)| ≤ 2 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hd0 : d = 0 := by omega
    subst hd0
    have h := eval_bernChebRatCoeff 0 t 0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one] at h
    rw [h]
    by_cases ht0 : t = 0
    · subst ht0; norm_num
    · have hemp : Finset.Icc t 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let w_d : ℝ := if d = 0 ∨ d = k then (2 * k : ℝ) else (k : ℝ)
  have hw_ge : (k : ℝ) ≤ w_d := by
    dsimp only [w_d]; split_ifs <;> linarith
  have hw_pos : 0 < w_d := lt_of_lt_of_le hkpos hw_ge
  let P (u : ℝ) : ℝ := ∑ j ∈ Finset.Icc t k,
    (Nat.choose k j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (k - j)
  have hP_le (u : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) : |P u| ≤ 1 := by
    have hp0 : 0 ≤ (1 + u) / 2 := by linarith
    have hp1 : 0 ≤ (1 - u) / 2 := by linarith
    have hnn : 0 ≤ P u :=
      Finset.sum_nonneg fun j _ => by positivity
    rw [abs_of_nonneg hnn]
    calc P u ≤ ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ((1 + u) / 2) ^ j * ((1 - u) / 2) ^ (k - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
            simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
            (fun j _ _ => by positivity)
      _ = ((1 + u) / 2 + (1 - u) / 2) ^ k := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := by ring_nf
  have hproj :
      ∑ m ∈ Finset.range (2 * k),
        P (Real.cos ((m : ℝ) * Real.pi / (k : ℝ))) *
          Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) =
      w_d * (bernChebRatCoeff k t d : ℝ) := by
    have hstep (m : ℕ) :
        P (Real.cos ((m : ℝ) * Real.pi / (k : ℝ))) *
          Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) =
        ∑ d' ∈ Finset.range (k + 1),
          (bernChebRatCoeff k t d' : ℝ) *
            (Real.cos ((d' : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) *
              Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)))) := by
      dsimp only [P]
      rw [← eval_bernChebRatCoeff k t, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Polynomial.Chebyshev.T_real_cos]
      push_cast; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner (d' : ℕ) (hd' : d' ∈ Finset.range (k + 1)) :
        ∑ m ∈ Finset.range (2 * k),
          (bernChebRatCoeff k t d' : ℝ) *
            (Real.cos ((d' : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))) *
              Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)))) =
        if d' = d then w_d * (bernChebRatCoeff k t d : ℝ) else 0 := by
      rw [← Finset.mul_sum, sum_cos_mul_cos_discrete hk1 (by simp at hd'; omega) hd]
      by_cases hdd : d' = d
      · subst hdd; simp [w_d, mul_comm]
      · simp [hdd]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (k + 1)) d,
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hbound : w_d * |(bernChebRatCoeff k t d : ℝ)| ≤ 2 * (k : ℝ) := by
    rw [← abs_of_pos hw_pos, ← abs_mul, ← hproj]
    calc |∑ m ∈ Finset.range (2 * k),
            P (Real.cos ((m : ℝ) * Real.pi / (k : ℝ))) *
              Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)))|
        ≤ ∑ m ∈ Finset.range (2 * k),
            |P (Real.cos ((m : ℝ) * Real.pi / (k : ℝ))) *
              Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (2 * k), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          have h1 := hP_le (Real.cos ((m : ℝ) * Real.pi / (k : ℝ)))
            ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
          have h2 : |Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ)))| ≤ 1 :=
            Real.abs_cos_le_one _
          nlinarith [abs_nonneg (P (Real.cos ((m : ℝ) * Real.pi / (k : ℝ)))),
            abs_nonneg (Real.cos ((d : ℝ) * ((m : ℝ) * Real.pi / (k : ℝ))))]
      _ = 2 * (k : ℝ) := by simp [Nat.cast_mul]
  have h1 : (k : ℝ) * |(bernChebRatCoeff k t d : ℝ)| ≤ 2 * (k : ℝ) :=
    (mul_le_mul_of_nonneg_right hw_ge (abs_nonneg _)).trans hbound
  nlinarith

/-- **`ℓ¹` Chebyshev coefficient bound**: `∑_{d=0}^k |α_d| ≤ 2 * (k + 1)`. -/
theorem sum_abs_bernChebRatCoeff_le (k t : ℕ) :
    ∑ d ∈ Finset.range (k + 1), |(bernChebRatCoeff k t d : ℝ)| ≤ 2 * ((k : ℝ) + 1) := by
  calc ∑ d ∈ Finset.range (k + 1), |(bernChebRatCoeff k t d : ℝ)|
      ≤ ∑ _d ∈ Finset.range (k + 1), (2 : ℝ) :=
        Finset.sum_le_sum fun d hd => abs_bernChebRatCoeff_le_two k t d (by simp at hd; omega)
    _ = 2 * ((k : ℝ) + 1) := by simp; ring

/-! ### Part 3: Polynomial-time computability of `bernChebIntCoeffs` and `bernChebRatCoeff` -/

private theorem length_encIntBin_le_of_abs_le {z : ℤ} {B : ℕ} (h : |z| ≤ (10 : ℤ) ^ B) :
    (encIntBin z).length ≤ 4 * B + 4 := by
  have hnat : z.natAbs < 2 ^ (4 * B + 2) := by
    have h1 : (z.natAbs : ℤ) ≤ (10 : ℤ) ^ B := by simpa [Int.natCast_natAbs] using h
    have h2 : z.natAbs ≤ 10 ^ B := by exact_mod_cast h1
    have h3 : 10 ^ B ≤ 16 ^ B := Nat.pow_le_pow_left (by omega) B
    have h4 : 16 ^ B = 2 ^ (4 * B) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    have h5 : 2 ^ (4 * B) < 2 ^ (4 * B + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hbits : z.natAbs.bits.length ≤ 4 * B + 2 := by
    by_cases hz : z.natAbs = 0
    · simp [hz]
    · have hlen := Nat.size_eq_bits_len z.natAbs
      have hsz : z.natAbs.size ≤ 4 * B + 2 := Nat.size_le.mpr hnat
      omega
  simp only [encIntBin_apply, List.length_cons]
  omega

private theorem computableInPolyTime_listGetDInt :
    ComputableInPolyTime (fun p : List ℤ × ℕ => p.1.getD p.2 0)
      (encPair (encList encIntBin) encUnary) encIntBin := by
  have hget : ComputableInPolyTime (fun p : List ℤ × ℕ => p.1[p.2]?)
      (encPair (encList encIntBin) encUnary) (encOption encIntBin) :=
    ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hres := (ComputableInPolyTime.optionGetD (enc := encIntBin)).comp
    (hget.prod (ComputableInPolyTime.const (0 : ℤ)))
  simpa only [Function.comp_def, List.getD_eq_getElem?_getD] using hres

private theorem computableInPolyTime_listGetDListInt :
    ComputableInPolyTime (fun p : List (List ℤ) × ℕ => p.1.getD p.2 [])
      (encPair (encList (encList encIntBin)) encUnary) (encList encIntBin) := by
  have hget : ComputableInPolyTime (fun p : List (List ℤ) × ℕ => p.1[p.2]?)
      (encPair (encList (encList encIntBin)) encUnary) (encOption (encList encIntBin)) :=
    ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hres := (ComputableInPolyTime.optionGetD (enc := encList encIntBin)).comp
    (hget.prod (ComputableInPolyTime.const ([] : List ℤ)))
  simpa only [Function.comp_def, List.getD_eq_getElem?_getD] using hres

private theorem computableInPolyTime_chebVecAdd :
    ComputableInPolyTime (fun p : ℕ × (List ℤ × List ℤ) => chebVecAdd p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) (encList encIntBin) := by
  let encP := encPair encUnary (encPair (encList encIntBin) (encList encIntBin))
  let encQ := encPair encP encUnary
  let QTy := (ℕ × (List ℤ × List ℤ)) × ℕ
  have hq_a : ComputableInPolyTime (fun q : QTy => q.1.2.1) encQ (encList encIntBin) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hq_b : ComputableInPolyTime (fun q : QTy => q.1.2.2) encQ (encList encIntBin) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hq_i : ComputableInPolyTime (fun q : QTy => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have ha := computableInPolyTime_listGetDInt.comp (hq_a.prod hq_i)
  have hb := computableInPolyTime_listGetDInt.comp (hq_b.prod hq_i)
  have hbody := ComputableInPolyTime.intBin_add' ha hb
  unfold chebVecAdd
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))

private theorem computableInPolyTime_chebMulStep (sign : Bool) :
    ComputableInPolyTime (fun p : ℕ × List ℤ => chebMulStep sign p.1 p.2)
      (encPair encUnary (encList encIntBin)) (encList encIntBin) := by
  let encP := encPair encUnary (encList encIntBin)
  let encQ := encPair encP encUnary
  let QTy := (ℕ × List ℤ) × ℕ
  have hq_v : ComputableInPolyTime (fun q : QTy => q.1.2) encQ (encList encIntBin) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq_i : ComputableInPolyTime (fun q : QTy => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hv0 := computableInPolyTime_listGetDInt.comp (hq_v.prod (ComputableInPolyTime.const 0))
  have hv1 := computableInPolyTime_listGetDInt.comp (hq_v.prod (ComputableInPolyTime.const 1))
  have hv2 := computableInPolyTime_listGetDInt.comp (hq_v.prod (ComputableInPolyTime.const 2))
  have hvm := computableInPolyTime_listGetDInt.comp
    (hq_v.prod (ComputableInPolyTime.unary_sub' hq_i (ComputableInPolyTime.const 1)))
  have hvi := computableInPolyTime_listGetDInt.comp (hq_v.prod hq_i)
  have hvp := computableInPolyTime_listGetDInt.comp
    (hq_v.prod (ComputableInPolyTime.unary_add' hq_i (ComputableInPolyTime.const 1)))
  have h2v0 := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hv0
  have h2v1 := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hv1
  have h2vi := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hvi
  have hi0 : ComputableInPolyTime (fun q : QTy => decide (q.2 = 0)) encQ encBool :=
    ComputableInPolyTime.decide_eq' hq_i (ComputableInPolyTime.const 0)
  have hi1 : ComputableInPolyTime (fun q : QTy => decide (q.2 = 1)) encQ encBool :=
    ComputableInPolyTime.decide_eq' hq_i (ComputableInPolyTime.const 1)
  have hbody : ComputableInPolyTime (fun q : QTy =>
      if sign then
        if q.2 = 0 then 2 * q.1.2.getD 0 0 + q.1.2.getD 1 0
        else if q.2 = 1 then 2 * q.1.2.getD 0 0 + 2 * q.1.2.getD 1 0 + q.1.2.getD 2 0
        else q.1.2.getD (q.2 - 1) 0 + 2 * q.1.2.getD q.2 0 + q.1.2.getD (q.2 + 1) 0
      else
        if q.2 = 0 then 2 * q.1.2.getD 0 0 - q.1.2.getD 1 0
        else if q.2 = 1 then -(2 * q.1.2.getD 0 0) + 2 * q.1.2.getD 1 0 - q.1.2.getD 2 0
        else -(q.1.2.getD (q.2 - 1) 0) + 2 * q.1.2.getD q.2 0 - q.1.2.getD (q.2 + 1) 0)
      encQ encIntBin := by
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb0 := ComputableInPolyTime.intBin_sub' h2v0 hv1
      have hb1 := ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_neg.comp h2v0) h2v1) hv2
      have hb2 := ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_neg.comp hvm) h2vi) hvp
      simpa only [decide_eq_true_eq, Function.comp_def] using
        ComputableInPolyTime.ite hi0 hb0 (ComputableInPolyTime.ite hi1 hb1 hb2)
    · simp only [↓reduceIte]
      have hb0 := ComputableInPolyTime.intBin_add' h2v0 hv1
      have hb1 := ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_add' h2v0 h2v1) hv2
      have hb2 := ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_add' hvm h2vi) hvp
      simpa only [decide_eq_true_eq, Function.comp_def] using
        ComputableInPolyTime.ite hi0 hb0 (ComputableInPolyTime.ite hi1 hb1 hb2)
  unfold chebMulStep
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))

private theorem computableInPolyTime_bernChebStep :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => bernChebStep p.1 p.2)
      (encPair encUnary (encList (encList encIntBin))) (encList (encList encIntBin)) := by
  let encP := encPair encUnary (encList (encList encIntBin))
  let encQ := encPair encP encUnary
  let QTy := (ℕ × List (List ℤ)) × ℕ
  have hq_k : ComputableInPolyTime (fun q : QTy => q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hq_k1 : ComputableInPolyTime (fun q : QTy => q.1.1 + 1) encQ encUnary :=
    ComputableInPolyTime.unary_add' hq_k (ComputableInPolyTime.const 1)
  have hq_tab : ComputableInPolyTime (fun q : QTy => q.1.2) encQ (encList (encList encIntBin)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq_j : ComputableInPolyTime (fun q : QTy => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hj0 : ComputableInPolyTime (fun q : QTy => decide (q.2 = 0)) encQ encBool :=
    ComputableInPolyTime.decide_eq' hq_j (ComputableInPolyTime.const 0)
  have hprev := computableInPolyTime_listGetDListInt.comp
    (hq_tab.prod (ComputableInPolyTime.unary_sub' hq_j (ComputableInPolyTime.const 1)))
  have hcurr := computableInPolyTime_listGetDListInt.comp (hq_tab.prod hq_j)
  have hleft : ComputableInPolyTime (fun q : QTy =>
      if q.2 = 0 then ([] : List ℤ) else chebMulStep true (q.1.1 + 1) (q.1.2.getD (q.2 - 1) []))
      encQ (encList encIntBin) := by
    simpa only [decide_eq_true_eq, Function.comp_def] using ComputableInPolyTime.ite hj0
      (ComputableInPolyTime.const [])
      ((computableInPolyTime_chebMulStep true).comp (hq_k1.prod hprev))
  have hright := (computableInPolyTime_chebMulStep false).comp (hq_k1.prod hcurr)
  have hbody := computableInPolyTime_chebVecAdd.comp (hq_k1.prod (hleft.prod hright))
  unfold bernChebStep
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.const 1)))

private theorem computableInPolyTime_bernChebTable :
    ComputableInPolyTime bernChebTable encUnary (encList (encList encIntBin)) := by
  let encTab := encList (encList encIntBin)
  let Inv : ℕ → List ℕ → List (List ℤ) → Prop :=
    fun k consumed tab => tab = bernChebTableStep k consumed.length
  have hstep : ComputableInPolyTime (fun q : (ℕ × List (List ℤ)) × ℕ => bernChebStep q.1.1 q.1.2)
      (encPair (encPair encUnary encTab) encUnary) encTab :=
    computableInPolyTime_bernChebStep.comp (ComputableInPolyTime.fst _ _)
  have hk : PolyBounded (fun k : ℕ => (encUnary k).length) (fun k => k) :=
    PolyBounded.self.mono fun k => by simp [encUnary_apply]
  have hpoly : PolyBounded (fun k : ℕ => (encUnary k).length)
      (fun k => (k + 1) * (2 * ((k + 1) * (2 * (4 * k + 4) + 1)) + 1)) :=
    (hk.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul
          ((hk.add (PolyBounded.const 1)).mul
            (((PolyBounded.const 2).mul
                (((PolyBounded.const 4).mul hk).add (PolyBounded.const 4))).add
              (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encIn := encUnary) (encP := encUnary)
    (encA := encUnary) (encL := encList encUnary) (encB := encTab)
    (par := fun k => k) (list := List.range) (init := fun _ => [[(1 : ℤ)]])
    (step := fun k tab _ => bernChebStep k tab)
    (ComputableInPolyTime.id' : ComputableInPolyTime (fun k : ℕ => k) encUnary encUnary)
    ComputableInPolyTime.range (ComputableInPolyTime.const [[(1 : ℤ)]]) hstep Inv
    (fun k => rfl)
    (fun k consumed tab u _ hinv => by
      subst hinv
      dsimp only [Inv]
      simp [bernChebTableStep, List.length_append, List.range_succ, List.foldl_append])
    hpoly
    (fun k consumed tab hpref hinv => by
      subst hinv
      have hml : consumed.length ≤ k := by
        have := hpref.length_le; simpa using this
      obtain ⟨hlen, hvlen, _, _, _, habs⟩ := bernChebTableStep_spec k consumed.length hml
      have h1 := length_encList_le (encList encIntBin) (bernChebTableStep k consumed.length)
        (b := (k + 1) * (2 * (4 * k + 4) + 1)) (fun v hv => by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
          have hvle : (bernChebTableStep k consumed.length)[idx].length ≤ k + 1 := by
            have := hvlen idx
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using this
          have h2 := length_encList_le encIntBin _ (b := 4 * k + 4) (fun z hz => by
            have hzabs : |z| ≤ 10 ^ k := (habs _ (List.getElem_mem hidx) z hz).trans
              (pow_le_pow_right₀ (by norm_num) hml)
            exact length_encIntBin_le_of_abs_le hzabs)
          exact h2.trans (Nat.mul_le_mul_right _ hvle))
      exact h1.trans (Nat.mul_le_mul_right _ hlen))).1
  exact hfold

/-- Exact polynomial-time computability of the integer-scaled Chebyshev coefficient vector
`bernChebIntCoeffs k t` (with `(k, t)` in unary). -/
theorem computableInPolyTime_bernChebIntCoeffs :
    ComputableInPolyTime (fun p : ℕ × ℕ => bernChebIntCoeffs p.1 p.2)
      (encPair encUnary encUnary) (encList encIntBin) := by
  let encIn := encPair encUnary encUnary
  have htab : ComputableInPolyTime (fun p : ℕ × ℕ => (bernChebTable p.1).drop p.2)
      encIn (encList (encList encIntBin)) :=
    ComputableInPolyTime.listDropWithInput
      (computableInPolyTime_bernChebTable.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate (p.1 + 1) (0 : ℤ))
      encIn (encList encIntBin) :=
    ComputableInPolyTime.replicate
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const (0 : ℤ))
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℤ) × List ℤ => chebVecAdd (q.1.1.1 + 1) q.1.2 q.2)
      (encPair (encPair encIn (encList encIntBin)) (encList encIntBin)) (encList encIntBin) := by
    have hk1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × List ℤ => q.1.1.1 + 1)
        (encPair (encPair encIn (encList encIntBin)) (encList encIntBin)) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.fst encIn (encList encIntBin)).comp
            (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.const 1)
    have hacc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × List ℤ => q.1.2)
        (encPair (encPair encIn (encList encIntBin)) (encList encIntBin)) (encList encIntBin) :=
      (ComputableInPolyTime.snd encIn (encList encIntBin)).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List ℤ) × List ℤ => q.2)
        (encPair (encPair encIn (encList encIntBin)) (encList encIntBin)) (encList encIntBin) :=
      ComputableInPolyTime.snd _ _
    exact computableInPolyTime_chebVecAdd.comp (hk1.prod (hacc.prod hv))
  let Inv : (ℕ × ℕ) → List (List ℤ) → List ℤ → Prop := fun p consumed acc =>
    acc.length ≤ p.1 + 1 ∧ ∀ z ∈ acc, |z| ≤ (consumed.length : ℤ) * 10 ^ p.1
  have hk : PolyBounded (fun p : ℕ × ℕ => (encIn p).length) (fun p => p.1) :=
    PolyBounded.self.mono fun p => by simp [encIn, encUnary_apply]; omega
  have hpoly : PolyBounded (fun p : ℕ × ℕ => (encIn p).length)
      (fun p => (p.1 + 1) * (2 * (4 * (p.1 + p.1 + 2) + 4) + 1)) :=
    (hk.add (PolyBounded.const 1)).mul
      (((PolyBounded.const 2).mul
          (((PolyBounded.const 4).mul ((hk.add hk).add (PolyBounded.const 2))).add
            (PolyBounded.const 4))).add (PolyBounded.const 1))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encIn := encIn) (encP := encIn)
    (encA := encList encIntBin) (encL := encList (encList encIntBin)) (encB := encList encIntBin)
    (par := fun p => p) (list := fun p => (bernChebTable p.1).drop p.2)
    (init := fun p => List.replicate (p.1 + 1) (0 : ℤ))
    (step := fun p acc v => chebVecAdd (p.1 + 1) acc v)
    (ComputableInPolyTime.id' : ComputableInPolyTime (fun p : ℕ × ℕ => p) encIn encIn)
    htab hinit hstep Inv
    (fun p => ⟨by simp, fun z hz => by
      simp only [List.mem_replicate] at hz; rcases hz with ⟨_, rfl⟩; simp⟩)
    (fun p consumed acc v hpref hinv => by
      obtain ⟨hlen, hacc⟩ := hinv
      have hv_mem : v ∈ bernChebTable p.1 := by
        have hv_drop : v ∈ (bernChebTable p.1).drop p.2 :=
          hpref.subset (by simp)
        exact List.mem_of_mem_drop hv_drop
      have hv_abs : ∀ z ∈ v, |z| ≤ 10 ^ p.1 :=
        (bernChebTableStep_spec p.1 p.1 le_rfl).2.2.2.2.2 v hv_mem
      refine ⟨by simp [chebVecAdd], fun z hz => ?_⟩
      unfold chebVecAdd at hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      have h1 : |acc.getD i 0| ≤ (consumed.length : ℤ) * 10 ^ p.1 := by
        by_cases hi' : i < acc.length
        · have hmem : acc.getD i 0 ∈ acc := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            exact List.getElem_mem hi'
          exact hacc _ hmem
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi'), Option.getD_none]
          simp
      have h2 : |v.getD i 0| ≤ 10 ^ p.1 := by
        by_cases hi' : i < v.length
        · have hmem : v.getD i 0 ∈ v := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            exact List.getElem_mem hi'
          exact hv_abs _ hmem
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi'), Option.getD_none]
          simp
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      calc |acc.getD i 0 + v.getD i 0| ≤ |acc.getD i 0| + |v.getD i 0| := abs_add_le _ _
        _ ≤ (consumed.length : ℤ) * 10 ^ p.1 + 10 ^ p.1 := add_le_add h1 h2
        _ = ((consumed.length : ℤ) + 1) * 10 ^ p.1 := by ring)
    hpoly
    (fun p consumed acc hpref hinv => by
      obtain ⟨hlen, hacc⟩ := hinv
      have hclen : consumed.length ≤ p.1 + 1 := by
        have h1 := hpref.length_le
        have h2 : ((bernChebTable p.1).drop p.2).length ≤ (bernChebTable p.1).length := by
          rw [List.length_drop]; omega
        have h3 : (bernChebTable p.1).length ≤ p.1 + 1 :=
          (bernChebTableStep_spec p.1 p.1 le_rfl).1
        omega
      have h1 := length_encList_le encIntBin acc (b := 4 * (p.1 + p.1 + 2) + 4) (fun z hz => by
        have hz1 := hacc z hz
        have hpow_le : (consumed.length : ℤ) ≤ 10 ^ (p.1 + 2) := by
          have h1 : consumed.length ≤ 10 ^ (p.1 + 2) := by
            have h2 : p.1 + 1 ≤ 2 ^ (p.1 + 1) := Nat.lt_two_pow_self.le
            have h3 : 2 ^ (p.1 + 1) ≤ 10 ^ (p.1 + 1) := Nat.pow_le_pow_left (by omega) _
            have h4 : 10 ^ (p.1 + 1) ≤ 10 ^ (p.1 + 2) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact_mod_cast h1
        have hz2 : |z| ≤ 10 ^ (p.1 + p.1 + 2) := by
          calc |z| ≤ (consumed.length : ℤ) * 10 ^ p.1 := hz1
            _ ≤ 10 ^ (p.1 + 2) * 10 ^ p.1 :=
                mul_le_mul_of_nonneg_right hpow_le (by positivity)
            _ = 10 ^ (p.1 + p.1 + 2) := by rw [← pow_add]; congr 1; omega
        exact length_encIntBin_le_of_abs_le hz2)
      exact h1.trans (Nat.mul_le_mul_right _ hlen))).1
  exact hfold

/-- Exact polynomial-time computability of the rational Chebyshev coefficient
`bernChebRatCoeff k t d` (with `((k, t), d)` in unary). -/
theorem computableInPolyTime_bernChebRatCoeff :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => bernChebRatCoeff p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encRat := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
  have hp2 := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hp1
  have hnum : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => (bernChebIntCoeffs p.1.1 p.1.2).getD p.2 0) encIn encIntBin :=
    computableInPolyTime_listGetDInt.comp
      ((computableInPolyTime_bernChebIntCoeffs.comp hp1).prod hp2)
  have hden : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((4 : ℤ) ^ p.1.1)) encIn encIntBin := by
    have h2k : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1) encIn encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
    have hpow := ComputableInPolyTime.binary_two_pow.comp h2k
    have hcast := ComputableInPolyTime.intBin_natCast.comp hpow
    have heq : (fun p : (ℕ × ℕ) × ℕ => ((2 ^ (2 * p.1.1) : ℕ) : ℤ)) =
        (fun p : (ℕ × ℕ) × ℕ => (4 : ℤ) ^ p.1.1) := by
      funext p
      rw [pow_mul]
      norm_num
    rw [← heq]
    exact hcast
  unfold bernChebRatCoeff
  exact ComputableInPolyTime.rat_divInt' hnum hden

end BernsteinChebyshev

end Papers.arxiv_2411_02602
