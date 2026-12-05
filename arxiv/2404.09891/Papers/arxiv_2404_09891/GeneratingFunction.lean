module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadia Na Li, Wenchang Chu, "Convolution
   Identities of Stirling Numbers", arXiv:2404.09891 (v1), https://arxiv.org/abs/2404.09891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2404_09891.Polynomials

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generating Function and Single- and Double-Sum Representations of $Q_n(x, y, \lambda)$

This module formalizes the generating-function derivation and the first two explicit sum
representations in Section 2 of Nadia Na Li and Wenchang Chu, *Convolution Identities of Stirling
Numbers* (`arXiv:2404.09891v1`):

- **Lemma 1**: the rational generating function identity
  $(1 - x + x(1 - \tau)^y)\, Q(\tau) = (1 - \tau)^\lambda$ in $R\llbracket \tau \rrbracket$ for
  $Q(\tau) = \sum_{n=0}^{\infty} Q_n(x, y, \lambda) \tau^n$.
- **Proposition 2**: the infinite single-sum expansion
  $Q_n(x, y, \lambda) = \sum_{k=0}^{\infty} (-1)^{n+k} \binom{\lambda + ky}{n}
  \frac{x^k}{(1 - x)^{k+1}}$, established both in $K\llbracket X \rrbracket$ and analytically
  over $\mathbb{R}$ and $\mathbb{C}$ (any `RCLike` field) for $\|x\| < 1/2$.
- **Proposition 3**: the finite double-sum polynomial representation
  $Q_n(x, y, \lambda) = \sum_{m=0}^{n} \sum_{k=0}^{m} (-1)^{n+k} \binom{m}{k}
  \binom{\lambda + ky}{n} x^m$.

## Main declarations

- `Papers.arxiv_2404_09891.stirlingQSeries`, `Papers.arxiv_2404_09891.stirlingQDenomSeries`,
  `Papers.arxiv_2404_09891.stirlingQDenomSeries_mul_stirlingQSeries`,
  `Papers.arxiv_2404_09891.stirlingQSeries_eq`: Lemma 1.
- `Papers.arxiv_2404_09891.hasSum_stirlingQ_powerSeries`,
  `Papers.arxiv_2404_09891.hasSum_stirlingQ_rclike`: Proposition 2.
- `Papers.arxiv_2404_09891.stirlingQ_eq_double_sum`: Proposition 3.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.09891v1`, Section 2):

- `\label{Q-gf}` (lines 549--551): `stirlingQSeries`, `stirlingQDenomSeries`,
  `isUnit_stirlingQDenomSeries`, `stirlingQDenomSeries_mul_stirlingQSeries`, `stirlingQSeries_eq`.
- `\label{Q1s}` (lines 562--565): `hasSum_stirlingQ_powerSeries`, `hasSum_stirlingQ_rclike`.
- `\label{Q2s}` (lines 581--584): `stirlingQ_eq_double_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PowerSeries

namespace Papers.arxiv_2404_09891

/-! ### Lemma 1: Rational generating function of $\{Q_n(x, y, \lambda)\}_{n \ge 0}$ -/

section GeneratingSeries

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Ordinary generating function $Q(\tau) = \sum_{n=0}^{\infty} Q_n(x, y, \lambda)\, \tau^n$ in
$R\llbracket \tau \rrbracket$. -/
def stirlingQSeries (x y lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ stirlingQ n x y lam

/-- Denominator power series $1 - x + x(1 - \tau)^y$ in $R\llbracket \tau \rrbracket$. -/
noncomputable def stirlingQDenomSeries (x y : R) : R⟦X⟧ :=
  PowerSeries.C (1 - x) +
    PowerSeries.C x * PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R y)

/-- Coefficient of $\tau^n$ in `stirlingQSeries x y lam`. -/
@[simp]
theorem coeff_stirlingQSeries (x y lam : R) (n : ℕ) :
    PowerSeries.coeff n (stirlingQSeries x y lam) = stirlingQ n x y lam :=
  PowerSeries.coeff_mk n _

/-- Constant term of `stirlingQSeries x y lam` is $Q_0 = 1$. -/
@[simp]
theorem constantCoeff_stirlingQSeries (x y lam : R) :
    PowerSeries.constantCoeff (stirlingQSeries x y lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stirlingQSeries, stirlingQ_zero]

/-- Constant term of `stirlingQDenomSeries x y` is $(1 - x) + x \cdot 1 = 1$. -/
@[simp]
theorem constantCoeff_stirlingQDenomSeries (x y : R) :
    PowerSeries.constantCoeff (stirlingQDenomSeries x y) = 1 := by
  dsimp only [stirlingQDenomSeries]
  rw [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp

/-- `stirlingQDenomSeries x y` is a unit in $R\llbracket \tau \rrbracket$ for all $x, y \in R$. -/
theorem isUnit_stirlingQDenomSeries (x y : R) :
    IsUnit (stirlingQDenomSeries x y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_stirlingQDenomSeries]
  exact isUnit_one

/-- Generating function functional equation
$(1 - x + x(1 - \tau)^y)\, Q(\tau) = (1 - \tau)^\lambda$. -/
theorem stirlingQDenomSeries_mul_stirlingQSeries (x y lam : R) :
    stirlingQDenomSeries x y * stirlingQSeries x y lam =
      PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_stirlingQDenomSeries, constantCoeff_stirlingQSeries, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    simp
  | succ n =>
    dsimp only [stirlingQDenomSeries]
    rw [add_mul, map_add, PowerSeries.coeff_C_mul, coeff_stirlingQSeries, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul,
      mul_one, coeff_stirlingQSeries, stirlingQ_succ_range, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, Ring.choose_zero_right]
    ring

/-- Rational generating function formula
$Q(\tau) = (1 - \tau)^\lambda (1 - x + x(1 - \tau)^y)^{-1}$. -/
theorem stirlingQSeries_eq (x y lam : R) :
    stirlingQSeries x y lam =
      PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R lam) *
        ↑(isUnit_stirlingQDenomSeries x y).unit⁻¹ := by
  rw [← stirlingQDenomSeries_mul_stirlingQSeries x y lam, mul_comm (stirlingQDenomSeries x y),
    mul_assoc, IsUnit.mul_val_inv, mul_one]

end GeneratingSeries

/-! ### Forward differences of polynomials and Propositions 2--3 -/

section DoubleSum

private lemma fwdDiff_iter_natCast_pow_eq_zero {R : Type*} [CommRing R] :
    ∀ (d m : ℕ), d < m → (fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ (k : R) ^ d) = 0
  | 0, m, hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_succ_apply]
    have hconst : (fun k : ℕ ↦ (k : R) ^ 0) = fun _ ↦ (1 : R) := by ext; simp
    rw [hconst, fwdDiff_const]
    clear hconst
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      have h0 : fwdDiff (1 : ℕ) (fun _ : ℕ ↦ (0 : R)) = fun _ : ℕ ↦ (0 : R) := by
        ext; simp [fwdDiff]
      rw [h0]
      exact ih (by omega)
  | d + 1, m, hm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    rw [Function.iterate_succ_apply]
    have hstep : fwdDiff (1 : ℕ) (fun k : ℕ ↦ (k : R) ^ (d + 1)) =
        fun k : ℕ ↦ ∑ j ∈ Finset.range (d + 1),
          ((d + 1).choose j : R) * (k : R) ^ j := by
      ext k
      simp only [fwdDiff, Nat.cast_add, Nat.cast_one, add_pow, one_pow, mul_one,
        Finset.sum_range_succ, Nat.choose_self]
      simp_rw [mul_comm _ (((d + 1).choose _ : R))]
      ring
    rw [hstep]
    have hfun : (fun k : ℕ ↦ ∑ j ∈ Finset.range (d + 1), ((d + 1).choose j : R) * (k : R) ^ j) =
        ∑ j ∈ Finset.range (d + 1), (((d + 1).choose j : R) • fun k : ℕ ↦ (k : R) ^ j) := by
      ext k
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hfun, fwdDiff_iter_finsetSum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [fwdDiff_iter_const_smul, fwdDiff_iter_natCast_pow_eq_zero j m' (by omega), smul_zero]

private lemma fwdDiff_iter_eval_eq_zero {R : Type*} [CommRing R] (P : Polynomial R) (m : ℕ)
    (hm : P.natDegree < m) :
    (fwdDiff (1 : ℕ))^[m] (fun k : ℕ ↦ P.eval (k : R)) = 0 := by
  have heval : (fun k : ℕ ↦ P.eval (k : R)) =
      ∑ d ∈ Finset.range (P.natDegree + 1), (P.coeff d • fun k : ℕ ↦ (k : R) ^ d) := by
    ext k
    rw [Polynomial.eval_eq_sum_range]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heval, fwdDiff_iter_finsetSum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdm : d < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hm
  rw [fwdDiff_iter_const_smul, fwdDiff_iter_natCast_pow_eq_zero d m hdm, smul_zero]

private lemma alternating_choose_sum_eval_eq_zero {R : Type*} [CommRing R] (P : Polynomial R)
    (m : ℕ) (hm : P.natDegree < m) :
    ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (m - k) * (m.choose k : R) * P.eval (k : R) = 0 := by
  have h := congrFun (fwdDiff_iter_eval_eq_zero P m hm) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, smul_eq_mul, zero_add, zsmul_eq_mul, Nat.mul_one, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at h
  exact h

private lemma alternating_choose_sum_choose_eq_zero {R : Type*} [CommRing R] [BinomialRing R]
    (y lam : R) (n m : ℕ) (hnm : n < m) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : R) ^ k * (m.choose k : R) * Ring.choose (lam + (k : R) * y) n = 0 := by
  have := BinomialRing.toHasUniqueDiv (R := R)
  apply nsmul_right_injective (Nat.factorial_ne_zero n)
  dsimp only
  rw [smul_zero, Finset.smul_sum]
  let P : Polynomial R :=
    (descPochhammer R n).comp (Polynomial.C lam + Polynomial.X * Polynomial.C y)
  have hpoch_deg : ∀ d : ℕ, (descPochhammer R d).natDegree ≤ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [descPochhammer_succ_right]
      calc
        (descPochhammer R d * (Polynomial.X - (d : Polynomial R))).natDegree
            ≤ (descPochhammer R d).natDegree + (Polynomial.X - (d : Polynomial R)).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ d + 1 := by
          gcongr
          calc
            (Polynomial.X - (d : Polynomial R)).natDegree
                ≤ max Polynomial.X.natDegree (d : Polynomial R).natDegree :=
              Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by simp [Polynomial.natDegree_X_le]
  have hdeg : P.natDegree ≤ n := by
    calc
      P.natDegree ≤ (descPochhammer R n).natDegree *
          (Polynomial.C lam + Polynomial.X * Polynomial.C y).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ n * 1 := by
        refine Nat.mul_le_mul (hpoch_deg n) ?_
        calc
          (Polynomial.C lam + Polynomial.X * Polynomial.C y).natDegree
              ≤ max (Polynomial.C lam).natDegree (Polynomial.X * Polynomial.C y).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ ≤ max 0 (Polynomial.X.natDegree + (Polynomial.C y).natDegree) := by
            gcongr
            · simp
            · exact Polynomial.natDegree_mul_le
          _ ≤ 1 := by simp [Polynomial.natDegree_X_le]
      _ = n := mul_one n
  have hsum := alternating_choose_sum_eval_eq_zero P m (lt_of_le_of_lt hdeg hnm)
  have hsign :
      ∑ k ∈ Finset.range (m + 1),
          (-1 : R) ^ (m - k) * (m.choose k : R) * P.eval (k : R) =
        (-1 : R) ^ m * ∑ k ∈ Finset.range (m + 1),
          n.factorial • ((-1 : R) ^ k * (m.choose k : R) * Ring.choose (lam + (k : R) * y) n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : R) ^ (m - k) = (-1 : R) ^ m * (-1 : R) ^ k := by
      have h1 : (-1 : R) ^ m = (-1 : R) ^ (m - k) * (-1 : R) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have heval : P.eval (k : R) = (descPochhammer R n).eval (lam + (k : R) * y) := by
      simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    have hfact : n.factorial • Ring.choose (lam + (k : R) * y) n =
        (descPochhammer R n).eval (lam + (k : R) * y) := by
      rw [← Ring.descPochhammer_eq_factorial_smul_choose]
      clear hnm P hpoch_deg hdeg hsum heval
      induction n with
      | zero => simp
      | succ d ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_natCast]
        simp
    rw [heval, ← hfact, hpow]
    simp only [nsmul_eq_mul]
    ring
  rw [hsign] at hsum
  have hneg : (-1 : R) ^ m * ((-1 : R) ^ m *
      ∑ k ∈ Finset.range (m + 1),
        n.factorial • ((-1 : R) ^ k * (m.choose k : R) * Ring.choose (lam + (k : R) * y) n)) =
      (-1 : R) ^ m * 0 := congrArg ((-1 : R) ^ m * ·) hsum
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_zero] at hneg
  exact hneg

section PowerSeriesExpansion

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def stirlingQSeriesTerm (y lam : K) (k : ℕ) : (K⟦X⟧)⟦X⟧ :=
  PowerSeries.C ((-1 : K⟦X⟧) ^ k * (PowerSeries.X : K⟦X⟧) ^ k *
      ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) *
    PowerSeries.rescale (-1 : K⟦X⟧)
      (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam + (k : K⟦X⟧) * PowerSeries.C y))

private lemma coeff_stirlingQSeriesTerm (y lam : K) (k n : ℕ) :
    PowerSeries.coeff n (stirlingQSeriesTerm y lam k) =
      (-1 : K⟦X⟧) ^ (n + k) * PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
        ((PowerSeries.X : K⟦X⟧) ^ k * ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) := by
  simp only [stirlingQSeriesTerm, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul]
  have hchoose :
      Ring.choose (PowerSeries.C lam + (k : K⟦X⟧) * PowerSeries.C y) n =
        PowerSeries.C (Ring.choose (lam + (k : K) * y) n) := by
    have hmap := Ring.map_choose (PowerSeries.C (R := K)) (lam + (k : K) * y) n
    simpa [map_add, map_mul, map_natCast] using hmap.symm
  rw [hchoose, pow_add]
  ring

private lemma denom_mul_stirlingQSeriesTerm_zero (y lam : K) :
    stirlingQDenomSeries (PowerSeries.X : K⟦X⟧) (PowerSeries.C y) *
        stirlingQSeriesTerm y lam 0 =
      PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam)) +
        PowerSeries.C ((PowerSeries.X : K⟦X⟧) *
          ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧)) *
          PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam + PowerSeries.C y)) := by
  have hinv : (1 - (PowerSeries.X : K⟦X⟧)) *
      ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧) = 1 := by
    have h : ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧) *
        (1 - PowerSeries.X) ^ 1 = 1 := (PowerSeries.invOneSubPow K 1).mul_inv
    rw [pow_one, mul_comm] at h
    exact h
  have hres :
      PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C y)) *
        PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam)) =
      PowerSeries.rescale (-1 : K⟦X⟧)
        (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam + PowerSeries.C y)) := by
    rw [← map_mul, ← PowerSeries.binomialSeries_add, add_comm]
  dsimp only [stirlingQDenomSeries, stirlingQSeriesTerm]
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
  calc
    (PowerSeries.C (1 - (PowerSeries.X : K⟦X⟧)) +
          PowerSeries.C (PowerSeries.X : K⟦X⟧) *
            PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C y))) *
        (PowerSeries.C ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧) *
          PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam)))
        = (PowerSeries.C (1 - (PowerSeries.X : K⟦X⟧)) *
              PowerSeries.C ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧)) *
            PowerSeries.rescale (-1 : K⟦X⟧)
              (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam)) +
          (PowerSeries.C (PowerSeries.X : K⟦X⟧) *
              PowerSeries.C ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧)) *
            (PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C y)) *
              PowerSeries.rescale (-1 : K⟦X⟧)
                (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam))) := by ring
    _ = PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam)) +
          PowerSeries.C ((PowerSeries.X : K⟦X⟧) *
            ((PowerSeries.invOneSubPow K 1 : K⟦X⟧ˣ) : K⟦X⟧)) *
            PowerSeries.rescale (-1 : K⟦X⟧)
              (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam + PowerSeries.C y)) := by
          rw [← map_mul, hinv, map_one, one_mul, ← map_mul, hres]

private lemma denom_mul_stirlingQSeriesTerm_succ (y lam : K) (k : ℕ) :
    stirlingQDenomSeries (PowerSeries.X : K⟦X⟧) (PowerSeries.C y) *
        stirlingQSeriesTerm y lam (k + 1) =
      PowerSeries.C (-((-1 : K⟦X⟧) ^ k * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
        ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧))) *
        PowerSeries.rescale (-1 : K⟦X⟧)
          (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam + (k + 1 : ℕ) * PowerSeries.C y)) +
      PowerSeries.C ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 2) *
        ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) *
        PowerSeries.rescale (-1 : K⟦X⟧)
          (PowerSeries.binomialSeries (K⟦X⟧)
            (PowerSeries.C lam + (k + 2 : ℕ) * PowerSeries.C y)) := by
  have hinv : (1 - (PowerSeries.X : K⟦X⟧)) *
      ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧) =
      ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧) := by
    have h2 : ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧) *
        (1 - PowerSeries.X) ^ (k + 2) = 1 := (PowerSeries.invOneSubPow K (k + 2)).mul_inv
    have h3 : ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧) *
        (1 - PowerSeries.X) ^ (k + 1) = 1 := (PowerSeries.invOneSubPow K (k + 1)).mul_inv
    calc
      (1 - (PowerSeries.X : K⟦X⟧)) *
          ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)
          = ((1 - PowerSeries.X) * ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) *
              (((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧) *
                (1 - PowerSeries.X) ^ (k + 1)) := by rw [h3, mul_one]
      _ = (((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧) *
            (1 - PowerSeries.X) ^ (k + 2)) *
            ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧) := by
            rw [pow_succ']
            ring
      _ = ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧) := by rw [h2, one_mul]
  have hres :
      PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C y)) *
        PowerSeries.rescale (-1 : K⟦X⟧)
          (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam + (k + 1 : ℕ) * PowerSeries.C y)) =
      PowerSeries.rescale (-1 : K⟦X⟧)
        (PowerSeries.binomialSeries (K⟦X⟧)
          (PowerSeries.C lam + (k + 2 : ℕ) * PowerSeries.C y)) := by
    rw [← map_mul, ← PowerSeries.binomialSeries_add]
    congr 2
    push_cast
    ring
  have hleft :
      (1 - (PowerSeries.X : K⟦X⟧)) *
          ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
            ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) =
        -((-1 : K⟦X⟧) ^ k * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
          ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) := by
    calc
      (1 - (PowerSeries.X : K⟦X⟧)) *
          ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
            ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧))
          = (-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
              ((1 - PowerSeries.X) * ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) := by
            ring
      _ = (-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
            ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧) := by rw [hinv]
      _ = -((-1 : K⟦X⟧) ^ k * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
            ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) := by
          rw [pow_succ]
          ring
  have hright :
      (PowerSeries.X : K⟦X⟧) *
          ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
            ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) =
        (-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 2) *
          ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧) := by
    rw [pow_succ (PowerSeries.X : K⟦X⟧) (k + 1)]
    ring
  dsimp only [stirlingQDenomSeries, stirlingQSeriesTerm]
  calc
    (PowerSeries.C (1 - (PowerSeries.X : K⟦X⟧)) +
          PowerSeries.C (PowerSeries.X : K⟦X⟧) *
            PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C y))) *
        (PowerSeries.C ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
            ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) *
          PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧)
              (PowerSeries.C lam + (k + 1 : ℕ) * PowerSeries.C y)))
        = (PowerSeries.C (1 - (PowerSeries.X : K⟦X⟧)) *
              PowerSeries.C ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
                ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧))) *
            PowerSeries.rescale (-1 : K⟦X⟧)
              (PowerSeries.binomialSeries (K⟦X⟧)
                (PowerSeries.C lam + (k + 1 : ℕ) * PowerSeries.C y)) +
          (PowerSeries.C (PowerSeries.X : K⟦X⟧) *
              PowerSeries.C ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
                ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧))) *
            (PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C y)) *
              PowerSeries.rescale (-1 : K⟦X⟧)
                (PowerSeries.binomialSeries (K⟦X⟧)
                  (PowerSeries.C lam + (k + 1 : ℕ) * PowerSeries.C y))) := by ring
    _ = PowerSeries.C (-((-1 : K⟦X⟧) ^ k * (PowerSeries.X : K⟦X⟧) ^ (k + 1) *
          ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧))) *
          PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧)
              (PowerSeries.C lam + (k + 1 : ℕ) * PowerSeries.C y)) +
        PowerSeries.C ((-1 : K⟦X⟧) ^ (k + 1) * (PowerSeries.X : K⟦X⟧) ^ (k + 2) *
          ((PowerSeries.invOneSubPow K (k + 2) : K⟦X⟧ˣ) : K⟦X⟧)) *
          PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧)
              (PowerSeries.C lam + (k + 2 : ℕ) * PowerSeries.C y)) := by
          rw [← map_mul, hleft, ← map_mul, hright, hres]

private lemma denom_mul_sum_stirlingQSeriesTerm (y lam : K) (M : ℕ) :
    stirlingQDenomSeries (PowerSeries.X : K⟦X⟧) (PowerSeries.C y) *
        ∑ k ∈ Finset.range (M + 1), stirlingQSeriesTerm y lam k =
      PowerSeries.rescale (-1 : K⟦X⟧) (PowerSeries.binomialSeries (K⟦X⟧) (PowerSeries.C lam)) +
        PowerSeries.C ((-1 : K⟦X⟧) ^ M * (PowerSeries.X : K⟦X⟧) ^ (M + 1) *
          ((PowerSeries.invOneSubPow K (M + 1) : K⟦X⟧ˣ) : K⟦X⟧)) *
          PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧)
              (PowerSeries.C lam + (M + 1 : ℕ) * PowerSeries.C y)) := by
  induction M with
  | zero =>
    simpa using denom_mul_stirlingQSeriesTerm_zero y lam
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, denom_mul_stirlingQSeriesTerm_succ]
    simp only [map_neg, neg_mul]
    abel

private lemma coeff_stirlingQ_X_eq_sum_range (y lam : K) (n m : ℕ) :
    PowerSeries.coeff m (stirlingQ n (PowerSeries.X : K⟦X⟧) (PowerSeries.C y) (PowerSeries.C lam)) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n := by
  have hmul := denom_mul_sum_stirlingQSeriesTerm y lam m
  let uinv : (K⟦X⟧)⟦X⟧ :=
    ((isUnit_stirlingQDenomSeries (PowerSeries.X : K⟦X⟧) (PowerSeries.C y)).unit⁻¹ : ((K⟦X⟧)⟦X⟧)ˣ)
  have hinv := congrArg (· * uinv) hmul
  rw [mul_comm (stirlingQDenomSeries _ _), mul_assoc, IsUnit.mul_val_inv, mul_one,
    add_mul, ← stirlingQSeries_eq, mul_assoc (PowerSeries.C _)] at hinv
  have hcoeff_n := congrArg (PowerSeries.coeff n) hinv
  simp only [map_sum, coeff_stirlingQSeriesTerm, coeff_stirlingQSeries, map_add,
    PowerSeries.coeff_C_mul] at hcoeff_n
  have hcoeff_m := congrArg (PowerSeries.coeff m) hcoeff_n
  have hrem_zero :
      PowerSeries.coeff m (((-1 : K⟦X⟧) ^ m * (PowerSeries.X : K⟦X⟧) ^ (m + 1) *
        ((PowerSeries.invOneSubPow K (m + 1) : K⟦X⟧ˣ) : K⟦X⟧)) *
        PowerSeries.coeff n (PowerSeries.rescale (-1 : K⟦X⟧)
          (PowerSeries.binomialSeries (K⟦X⟧)
            (PowerSeries.C lam + (m + 1 : ℕ) * PowerSeries.C y)) * uinv)) = 0 := by
    have hmulX :
        ((-1 : K⟦X⟧) ^ m * (PowerSeries.X : K⟦X⟧) ^ (m + 1) *
          ((PowerSeries.invOneSubPow K (m + 1) : K⟦X⟧ˣ) : K⟦X⟧)) *
          PowerSeries.coeff n (PowerSeries.rescale (-1 : K⟦X⟧)
            (PowerSeries.binomialSeries (K⟦X⟧)
              (PowerSeries.C lam + (m + 1 : ℕ) * PowerSeries.C y)) * uinv) =
        (PowerSeries.X : K⟦X⟧) ^ (m + 1) *
          ((-1 : K⟦X⟧) ^ m * ((PowerSeries.invOneSubPow K (m + 1) : K⟦X⟧ˣ) : K⟦X⟧) *
            PowerSeries.coeff n (PowerSeries.rescale (-1 : K⟦X⟧)
              (PowerSeries.binomialSeries (K⟦X⟧)
                (PowerSeries.C lam + (m + 1 : ℕ) * PowerSeries.C y)) * uinv)) := by
      ring
    rw [hmulX, PowerSeries.coeff_X_pow_mul']
    simp
  rw [map_sum, map_add, hrem_zero, add_zero] at hcoeff_m
  rw [← hcoeff_m]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm :
      (-1 : K⟦X⟧) ^ (n + k) * PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
        ((PowerSeries.X : K⟦X⟧) ^ k * ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) =
      (PowerSeries.X : K⟦X⟧) ^ k *
        (PowerSeries.C ((-1 : K) ^ (n + k) * Ring.choose (lam + (k : K) * y) n) *
          ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) := by
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hterm, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun hnot ↦ absurd hkm hnot,
    PowerSeries.coeff_C_mul]
  simp only [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, Nat.add_sub_cancel' hkm]
  ring

section

open scoped PowerSeries.WithPiTopology

/-- Proposition 2 (`\label{Q1s}`, formal power series form): in the power series ring
$K\llbracket X \rrbracket$ over any characteristic-zero field $K$, $Q_n(X, y, \lambda)$
equals the infinite series
$\sum_{k=0}^{\infty} (-1)^{n+k} \binom{\lambda + ky}{n} X^k (1 - X)^{-(k+1)}$. -/
theorem hasSum_stirlingQ_powerSeries (y lam : K) (n : ℕ) :
    let : TopologicalSpace K := ⊥
    let : DiscreteTopology K := ⟨rfl⟩
    HasSum
      (fun k : ℕ ↦
        (-1 : K⟦X⟧) ^ (n + k) * PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
          ((PowerSeries.X : K⟦X⟧) ^ k * ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)))
      (stirlingQ n (PowerSeries.X : K⟦X⟧) (PowerSeries.C y) (PowerSeries.C lam)) := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  have hfin :
      HasSum
        (fun k : ℕ ↦
          PowerSeries.coeff m ((-1 : K⟦X⟧) ^ (n + k) *
            PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
            ((PowerSeries.X : K⟦X⟧) ^ k * ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧))))
        (∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff m ((-1 : K⟦X⟧) ^ (n + k) *
            PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
            ((PowerSeries.X : K⟦X⟧) ^ k *
              ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)))) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hmk : m < k := by
      simp only [Finset.mem_range, not_lt] at hk
      exact hk
    have hterm :
        (-1 : K⟦X⟧) ^ (n + k) * PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
          ((PowerSeries.X : K⟦X⟧) ^ k * ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) =
        (PowerSeries.X : K⟦X⟧) ^ k *
          ((-1 : K⟦X⟧) ^ (n + k) * PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
            ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) := by ring
    rw [hterm, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff]
    intro hle
    omega
  convert hfin using 1
  rw [coeff_stirlingQ_X_eq_sum_range, ← map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm :
      (-1 : K⟦X⟧) ^ (n + k) * PowerSeries.C (Ring.choose (lam + (k : K) * y) n) *
        ((PowerSeries.X : K⟦X⟧) ^ k * ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) =
      (PowerSeries.X : K⟦X⟧) ^ k *
        (PowerSeries.C ((-1 : K) ^ (n + k) * Ring.choose (lam + (k : K) * y) n) *
          ((PowerSeries.invOneSubPow K (k + 1) : K⟦X⟧ˣ) : K⟦X⟧)) := by
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hterm, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun hnot ↦ absurd hkm hnot,
    PowerSeries.coeff_C_mul]
  simp only [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, Nat.add_sub_cancel' hkm]
  ring

end

private lemma map_stirlingQ {R S : Type*} [CommRing R] [BinomialRing R]
    [CommRing S] [BinomialRing S] (φ : R →+* S) (n : ℕ) (x y lam : R) :
    φ (stirlingQ n x y lam) = stirlingQ n (φ x) (φ y) (φ lam) := by
  induction n using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [stirlingQ_succ, stirlingQ_succ]
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_sum, Ring.map_choose]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [ih (r + 1 - j) (by omega)]

/-- Proposition 3: double-sum polynomial representation
$Q_n(x, y, \lambda) = \sum_{m=0}^{n} \sum_{k=0}^{m} (-1)^{n+k} \binom{m}{k}
\binom{\lambda + ky}{n} x^m$ over any characteristic-zero field $K$. -/
theorem stirlingQ_eq_double_sum (n : ℕ) (x y lam : K) :
    stirlingQ n x y lam =
      ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n * x ^ m := by
  have hpoly :
      stirlingQ n (PowerSeries.X : K⟦X⟧) (PowerSeries.C y) (PowerSeries.C lam) =
        ((∑ m ∈ Finset.range (n + 1),
          Polynomial.C (∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n) *
          Polynomial.X ^ m : Polynomial K) : K⟦X⟧) := by
    ext m
    rw [coeff_stirlingQ_X_eq_sum_range, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ x_1 ∈ Finset.range (n + 1),
        (Polynomial.C (∑ k ∈ Finset.range (x_1 + 1),
          (-1 : K) ^ (n + k) * (x_1.choose k : K) * Ring.choose (lam + (k : K) * y) n) *
          Polynomial.X ^ x_1).coeff m =
        if m = x_1 then
          ∑ k ∈ Finset.range (x_1 + 1),
            (-1 : K) ^ (n + k) * (x_1.choose k : K) * Ring.choose (lam + (k : K) * y) n
        else 0 := fun x_1 _ ↦ by
      rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_congr rfl hcoeff]
    simp only [Finset.sum_ite_eq, Finset.mem_range, Order.lt_add_one_iff, left_eq_ite_iff, not_le]
    intro hnm
    simp_rw [pow_add, mul_assoc, ← Finset.mul_sum, ← mul_assoc]
    rw [alternating_choose_sum_choose_eq_zero y lam n m hnm, mul_zero]
  have hpolyeq :
      stirlingQ n Polynomial.X (Polynomial.C y) (Polynomial.C lam) =
        ∑ m ∈ Finset.range (n + 1),
          Polynomial.C (∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n) *
          Polynomial.X ^ m := by
    apply Polynomial.coe_injective
    have hmap := map_stirlingQ (Polynomial.coeToPowerSeries.ringHom (R := K))
      n Polynomial.X (Polynomial.C y) (Polynomial.C lam)
    simpa [Polynomial.coe_X, Polynomial.coe_C, hpoly] using hmap
  have heval := congrArg (Polynomial.eval x) hpolyeq
  have hcomm := map_stirlingQ (Polynomial.evalRingHom x)
    n Polynomial.X (Polynomial.C y) (Polynomial.C lam)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at hcomm
  rw [hcomm] at heval
  rw [heval]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]

end PowerSeriesExpansion

end DoubleSum

/-! ### Analytic convergence of Proposition 2 over `RCLike` fields -/

section AnalyticSingleSum

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma hasSum_choose_add_mul_pow {x : 𝕂} (hx : ‖x‖ < 1) :
    ∀ k : ℕ,
      HasSum (fun j : ℕ ↦ (Nat.choose (k + j) k : 𝕂) * x ^ j) ((1 - x)⁻¹ ^ (k + 1)) ∧
        Summable (fun j : ℕ ↦ ‖(Nat.choose (k + j) k : 𝕂) * x ^ j‖)
  | 0 => by
    refine ⟨by simpa using hasSum_geometric_of_norm_lt_one hx, ?_⟩
    simpa [RCLike.norm_natCast, norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
  | k + 1 => by
    obtain ⟨ih_has, ih_sum⟩ := hasSum_choose_add_mul_pow hx k
    have hg_has : HasSum (fun j : ℕ ↦ x ^ j) ((1 - x)⁻¹) := hasSum_geometric_of_norm_lt_one hx
    have hg_sum : Summable (fun j : ℕ ↦ ‖x ^ j‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
    have hmul_norm := ih_sum.mul_of_nonneg hg_sum
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        ((Nat.choose (k + p.1) k : 𝕂) * x ^ p.1) * x ^ p.2) := by
      refine Summable.of_norm ?_
      rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simpa [norm_mul] using hg_sum.mul_left ‖(Nat.choose (k + i) k : 𝕂) * x ^ i‖
      · have htsum : (fun i : ℕ ↦ ∑' j : ℕ,
            ‖(Nat.choose (k + i) k : 𝕂) * x ^ i * x ^ j‖) =
            fun i : ℕ ↦ ‖(Nat.choose (k + i) k : 𝕂) * x ^ i‖ * ∑' j : ℕ, ‖x ^ j‖ := by
          ext i
          simp_rw [norm_mul]
          exact hg_sum.tsum_mul_left _
        rw [htsum]
        exact ih_sum.mul_right _
    have hmul := ih_has.mul hg_has hprod_sum
    have hterm :
        (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
          ((Nat.choose (k + p.1) k : 𝕂) * x ^ p.1) * x ^ p.2) =
        (fun n : ℕ ↦ (Nat.choose (k + 1 + n) (k + 1) : 𝕂) * x ^ n) := by
      ext n
      have hch := Finset.sum_antidiagonal_choose_add (n := n) (d := k)
      calc
        ∑ p ∈ Finset.antidiagonal n, ((Nat.choose (k + p.1) k : 𝕂) * x ^ p.1) * x ^ p.2
            = (∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.1) k : 𝕂)) * x ^ n := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
              rw [mul_assoc, ← pow_add, hp_eq]
        _ = (∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.2) k : 𝕂)) * x ^ n := by
              rw [← Finset.Nat.sum_antidiagonal_swap
                (f := fun p : ℕ × ℕ ↦ (Nat.choose (k + p.1) k : 𝕂))]
              rfl
        _ = (Nat.choose (k + 1 + n) (k + 1) : 𝕂) * x ^ n := by
              have hcast := congrArg (Nat.cast (R := 𝕂)) hch
              simp only [Nat.cast_sum] at hcast
              rw [hcast]
              congr 3
              omega
    have hsigma : HasSum (fun p : Σ n : ℕ, Finset.antidiagonal n ↦
        ((Nat.choose (k + p.2.1.1) k : 𝕂) * x ^ p.2.1.1) * x ^ p.2.1.2)
        ((1 - x)⁻¹ ^ (k + 1) * (1 - x)⁻¹) :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hmul
    have hanti : HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
        ((Nat.choose (k + p.1) k : 𝕂) * x ^ p.1) * x ^ p.2)
        ((1 - x)⁻¹ ^ (k + 1) * (1 - x)⁻¹) := by
      refine hsigma.sigma fun n ↦ ?_
      convert hasSum_fintype (fun p : Finset.antidiagonal n ↦
        ((Nat.choose (k + p.1.1) k : 𝕂) * x ^ p.1.1) * x ^ p.1.2)
      exact (Finset.sum_coe_sort (Finset.antidiagonal n)
        (fun p : ℕ × ℕ ↦ ((Nat.choose (k + p.1) k : 𝕂) * x ^ p.1) * x ^ p.2)).symm
    rw [hterm, ← pow_succ] at hanti
    refine ⟨hanti, ?_⟩
    have hnorm_sigma : Summable (fun p : Σ n : ℕ, Finset.antidiagonal n ↦
        ‖(Nat.choose (k + p.2.1.1) k : 𝕂) * x ^ p.2.1.1‖ * ‖x ^ p.2.1.2‖) :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.mpr hmul_norm
    have hnorm_anti : Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
        ‖(Nat.choose (k + p.1) k : 𝕂) * x ^ p.1‖ * ‖x ^ p.2‖) := by
      refine ((summable_sigma_of_nonneg (fun _ ↦ by positivity)).mp hnorm_sigma).2.congr fun n ↦ ?_
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.antidiagonal n)
        (fun p : ℕ × ℕ ↦ ‖(Nat.choose (k + p.1) k : 𝕂) * x ^ p.1‖ * ‖x ^ p.2‖)
    refine hnorm_anti.congr fun n ↦ ?_
    have hch := Finset.sum_antidiagonal_choose_add (n := n) (d := k)
    calc
      ∑ p ∈ Finset.antidiagonal n,
          ‖(Nat.choose (k + p.1) k : 𝕂) * x ^ p.1‖ * ‖x ^ p.2‖
          = (∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.1) k : ℝ)) * ‖x‖ ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
            simp only [norm_mul, RCLike.norm_natCast, norm_pow]
            rw [mul_assoc, ← pow_add, hp_eq]
      _ = (∑ p ∈ Finset.antidiagonal n, (Nat.choose (k + p.2) k : ℝ)) * ‖x‖ ^ n := by
            rw [← Finset.Nat.sum_antidiagonal_swap
              (f := fun p : ℕ × ℕ ↦ (Nat.choose (k + p.1) k : ℝ))]
            rfl
      _ = ‖(Nat.choose (k + 1 + n) (k + 1) : 𝕂) * x ^ n‖ := by
            have hcast := congrArg (Nat.cast (R := ℝ)) hch
            simp only [Nat.cast_sum] at hcast
            rw [hcast, norm_mul, RCLike.norm_natCast, norm_pow]
            congr 3
            omega

private lemma norm_ring_choose_add_mul_le (y lam : 𝕂) (n k : ℕ) :
    ‖Ring.choose (lam + (k : 𝕂) * y) n‖ ≤
      ((‖lam‖ + ‖y‖ + (n : ℝ)) ^ n * ((k : ℝ) + 1) ^ n) / (n.factorial : ℝ) := by
  have hfact := Ring.descPochhammer_eq_factorial_smul_choose (lam + (k : 𝕂) * y) n
  rw [← Nat.cast_smul_eq_nsmul 𝕂, smul_eq_mul] at hfact
  have hfn : (n.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_eq : Ring.choose (lam + (k : 𝕂) * y) n =
      (descPochhammer ℤ n).smeval (lam + (k : 𝕂) * y) / (n.factorial : 𝕂) := by
    rw [eq_div_iff hfn, mul_comm, hfact]
  rw [hch_eq, norm_div, RCLike.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) n.factorial)
  clear hfact hfn hch_eq
  have hprod : (descPochhammer ℤ n).smeval (lam + (k : 𝕂) * y) =
      ∏ j ∈ Finset.range n, (lam + (k : 𝕂) * y - (j : 𝕂)) := by
    induction n with
    | zero => simp
    | succ d ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one,
        npow_zero, nsmul_one]
  rw [hprod, norm_prod]
  calc
    ∏ j ∈ Finset.range n, ‖lam + (k : 𝕂) * y - (j : 𝕂)‖
        ≤ ∏ _ ∈ Finset.range n, ((‖lam‖ + ‖y‖ + (n : ℝ)) * ((k : ℝ) + 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
          have hjn : (j : ℝ) ≤ (n : ℝ) :=
            Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          calc
            ‖lam + (k : 𝕂) * y - (j : 𝕂)‖
                ≤ ‖lam + (k : 𝕂) * y‖ + ‖(j : 𝕂)‖ := norm_sub_le _ _
            _ ≤ ‖lam‖ + ‖(k : 𝕂)‖ * ‖y‖ + (j : ℝ) := by
                rw [RCLike.norm_natCast]
                gcongr
                exact (norm_add_le _ _).trans (by rw [norm_mul])
            _ ≤ ‖lam‖ * ((k : ℝ) + 1) + ((k : ℝ) + 1) * ‖y‖ + (n : ℝ) * ((k : ℝ) + 1) := by
                rw [RCLike.norm_natCast]
                nlinarith [norm_nonneg lam, norm_nonneg y, Nat.cast_nonneg (α := ℝ) j]
            _ = (‖lam‖ + ‖y‖ + (n : ℝ)) * ((k : ℝ) + 1) := by ring
    _ = (‖lam‖ + ‖y‖ + (n : ℝ)) ^ n * ((k : ℝ) + 1) ^ n := by
          rw [Finset.prod_const, Finset.card_range, mul_pow]

private lemma summable_succ_pow_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r < 1) (n : ℕ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ n * (2 * r) ^ k := by
  by_cases hr : r = 0
  · rw [hr, mul_zero]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [hk0]
  · have h2r : ‖2 * r‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hr1
    have hbase : Summable (fun k : ℕ ↦ (k : ℝ) ^ n * (2 * r) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one n h2r
    have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ n * (2 * r) ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hbase
    refine (hshift.mul_right (2 * r)⁻¹).congr fun k ↦ ?_
    have h2r0 : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
    rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ h2r0]

private lemma summable_stirlingQ_prod (x y lam : 𝕂) (hx : ‖x‖ < 1 / 2) (n : ℕ) :
    Summable fun p : ℕ × ℕ ↦
      (-1 : 𝕂) ^ (n + p.1) * Ring.choose (lam + (p.1 : 𝕂) * y) n *
        (Nat.choose (p.1 + p.2) p.1 : 𝕂) * x ^ (p.1 + p.2) := by
  set C0 : ℝ := (‖lam‖ + ‖y‖ + (n : ℝ)) ^ n / (n.factorial : ℝ)
  set u : ℕ → ℝ := fun k ↦ C0 * (((k : ℝ) + 1) ^ n * (2 * ‖x‖) ^ k)
  set v : ℕ → ℝ := fun j ↦ (2 * ‖x‖) ^ j
  have hu : Summable u :=
    (summable_succ_pow_mul_geometric (norm_nonneg x) (by linarith) n).mul_left C0
  have hv : Summable v := summable_geometric_of_lt_one (by positivity) (by linarith)
  have huv : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (by dsimp only [u, C0]; positivity)
      (by dsimp only [v]; positivity))]
    refine ⟨fun k ↦ hv.mul_left (u k), ?_⟩
    have htsum : (fun k : ℕ ↦ ∑' j : ℕ, u k * v j) = fun k : ℕ ↦ u k * ∑' j : ℕ, v j := by
      ext k
      exact hv.tsum_mul_left (u k)
    rw [htsum]
    exact hu.mul_right _
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) huv)
  dsimp only [u, v, C0]
  have hch2 : (Nat.choose (p.1 + p.2) p.1 : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) := by
    exact_mod_cast Nat.choose_le_two_pow (p.1 + p.2) p.1
  calc
    ‖(-1 : 𝕂) ^ (n + p.1) * Ring.choose (lam + (p.1 : 𝕂) * y) n *
        (Nat.choose (p.1 + p.2) p.1 : 𝕂) * x ^ (p.1 + p.2)‖
        = ‖Ring.choose (lam + (p.1 : 𝕂) * y) n‖ *
            (Nat.choose (p.1 + p.2) p.1 : ℝ) * ‖x‖ ^ (p.1 + p.2) := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, RCLike.norm_natCast, norm_pow]
    _ ≤ (((‖lam‖ + ‖y‖ + (n : ℝ)) ^ n * ((p.1 : ℝ) + 1) ^ n) / (n.factorial : ℝ)) *
          (2 : ℝ) ^ (p.1 + p.2) * ‖x‖ ^ (p.1 + p.2) := by
          gcongr
          exact norm_ring_choose_add_mul_le y lam n p.1
    _ = ((‖lam‖ + ‖y‖ + (n : ℝ)) ^ n / (n.factorial : ℝ) * (((p.1 : ℝ) + 1) ^ n *
          (2 * ‖x‖) ^ p.1)) * (2 * ‖x‖) ^ p.2 := by
          rw [pow_add, pow_add, mul_pow, mul_pow]
          ring

/-- Proposition 2 (`\label{Q1s}`, analytic convergence over `ℝ` and `ℂ`): for $\|x\| < 1/2$,
$Q_n(x, y, \lambda) = \sum_{k=0}^{\infty} (-1)^{n+k} \binom{\lambda + ky}{n}
\frac{x^k}{(1 - x)^{k+1}}$. -/
theorem hasSum_stirlingQ_rclike (x y lam : 𝕂) (hx : ‖x‖ < 1 / 2) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        (-1 : 𝕂) ^ (n + k) * Ring.choose (lam + (k : 𝕂) * y) n * (x ^ k / (1 - x) ^ (k + 1)))
      (stirlingQ n x y lam) := by
  have hx1 : ‖x‖ < 1 := by linarith
  let g : ℕ × ℕ → 𝕂 := fun p ↦
    (-1 : 𝕂) ^ (n + p.1) * Ring.choose (lam + (p.1 : 𝕂) * y) n *
      (Nat.choose (p.1 + p.2) p.1 : 𝕂) * x ^ (p.1 + p.2)
  have hrow : ∀ k : ℕ, HasSum (fun j : ℕ ↦ g (k, j))
      ((-1 : 𝕂) ^ (n + k) * Ring.choose (lam + (k : 𝕂) * y) n * (x ^ k / (1 - x) ^ (k + 1))) := by
    intro k
    have h1 := (hasSum_choose_add_mul_pow hx1 k).1.mul_left
      ((-1 : 𝕂) ^ (n + k) * Ring.choose (lam + (k : 𝕂) * y) n * x ^ k)
    have hterm_eq : (fun j : ℕ ↦ g (k, j)) =
        (fun j : ℕ ↦ ((-1 : 𝕂) ^ (n + k) * Ring.choose (lam + (k : 𝕂) * y) n * x ^ k) *
          ((Nat.choose (k + j) k : 𝕂) * x ^ j)) := by
      ext j
      dsimp only [g]
      rw [pow_add]
      ring
    have hlim_eq :
        ((-1 : 𝕂) ^ (n + k) * Ring.choose (lam + (k : 𝕂) * y) n * x ^ k) *
          ((1 - x)⁻¹ ^ (k + 1)) =
        (-1 : 𝕂) ^ (n + k) * Ring.choose (lam + (k : 𝕂) * y) n * (x ^ k / (1 - x) ^ (k + 1)) := by
      rw [div_eq_mul_inv, inv_pow]
      ring
    rw [hterm_eq, ← hlim_eq]
    exact h1
  have hdiag : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal m, g p =
      if m ≤ n then
        ∑ k ∈ Finset.range (m + 1),
          (-1 : 𝕂) ^ (n + k) * (m.choose k : 𝕂) * Ring.choose (lam + (k : 𝕂) * y) n * x ^ m
      else 0 := by
    intro m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    split_ifs with hmn
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [g]
      rw [Nat.add_sub_cancel' hkm]
      ring
    · have hzero := alternating_choose_sum_choose_eq_zero y lam n m (not_le.mp hmn)
      calc
        ∑ k ∈ Finset.range (m + 1), g (k, m - k)
            = (∑ k ∈ Finset.range (m + 1),
                (-1 : 𝕂) ^ k * (m.choose k : 𝕂) * Ring.choose (lam + (k : 𝕂) * y) n) *
              ((-1 : 𝕂) ^ n * x ^ m) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              dsimp only [g]
              rw [Nat.add_sub_cancel' hkm, pow_add]
              ring
        _ = 0 := by rw [hzero, zero_mul]
  have hg_total : HasSum g (stirlingQ n x y lam) := by
    obtain ⟨L, hL⟩ := summable_stirlingQ_prod x y lam hx n
    have hsigma : HasSum (fun p : Σ m : ℕ, Finset.antidiagonal m ↦ g p.2) L :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hL
    have hanti_L : HasSum (fun m : ℕ ↦ ∑ p ∈ Finset.antidiagonal m, g p) L := by
      refine hsigma.sigma fun m ↦ ?_
      convert hasSum_fintype (fun p : Finset.antidiagonal m ↦ g p.1)
      exact (Finset.sum_coe_sort (Finset.antidiagonal m) g).symm
    have hanti_fin :
        HasSum (fun m : ℕ ↦ ∑ p ∈ Finset.antidiagonal m, g p)
          (∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m, g p) := by
      refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
      simp only [Finset.mem_range, not_lt] at hm
      rw [hdiag, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hm)]
    have hanti_Q : HasSum (fun m : ℕ ↦ ∑ p ∈ Finset.antidiagonal m, g p) (stirlingQ n x y lam) := by
      convert hanti_fin using 1
      rw [stirlingQ_eq_double_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hdiag, ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot]
    rwa [tendsto_nhds_unique hanti_L hanti_Q] at hL
  exact hg_total.prod_fiberwise hrow

end AnalyticSingleSum

end Papers.arxiv_2404_09891
