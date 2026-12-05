module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Karol Gryszka, "General
   convolution sums involving Fibonacci m-step numbers", arXiv:2403.19701 (v1),
   https://arxiv.org/abs/2403.19701. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Multistep
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Generating Functions and Composition-Sum Coefficient Bridges

This module sets up the generating-function framework in `PowerSeries ℤ` (`ℤ⟦X⟧`) for
`arXiv:2403.19701v1` (*General convolution sums involving Fibonacci $m$-step numbers* by
Robert Frontczak and Karol Gryszka). It connects the $m$-step Fibonacci, Fibonacci, Tribonacci,
Tetranacci, Pentanacci, Hexanacci, Heptanacci, Octanacci, Jacobsthal, and Pell sequences to their
ordinary generating functions, derives the fundamental rational-denominator polynomial identities
in `ℤ⟦X⟧`, and establishes exact coefficient extraction formulas over `Finset.Iic` and
`Finset.Nat.antidiagonalTuple` ($K(\ell, b)$).

## Main declarations

* `Papers.arxiv_2403_19701.fibStep`, `fib`, `trib`, `tetra`, `penta`, `hexa`, `hepta`, `octa`,
  `jacobsthal`, `pell`: canonical abbreviations on `ℕ` for $F_n^{(m)}$, $F_n$, $T_n$, $Q_n$,
  $P_n$, $s_n = F_n^{(6)}$, $S_n = F_n^{(7)}$, $\mathcal{O}_n = F_n^{(8)}$, $J_n$, and
  $\mathcal{P}_n$.
* `Papers.arxiv_2403_19701.FSeries`, `pow2Gen`, `jacobsthalGen`, `pellGen`: ordinary generating
  functions in `ℤ⟦X⟧`.
* `Papers.arxiv_2403_19701.FSeries_add_sub_eq`, `FSeries_succ_sub_eq`, `switch_genSeries`,
  `power2_genSeries`, `alternating_even_genSeries`, `alternating_odd_genSeries`,
  `jacobsthal_genSeries_rel`, `pell_genSeries_rel`: algebraic generating-function identities in
  `ℤ⟦X⟧`.
* `Papers.arxiv_2403_19701.coeff_mul_eq_sum_Iic`, `coeff_X_pow_mul_of_coeff_zero`,
  `coeff_prod_eq_sum_antidiagonalTuple`, `coeff_mul₃_eq_sum_antidiagonalTuple`,
  `coeff_mul₄_eq_sum_antidiagonalTuple`: coefficient extraction bridges for two-fold,
  three-fold, four-fold, and $\ell$-fold convolutions over $K(\ell, b)$.

## Source correspondence

From `main.tex` (`arXiv:2403.19701v1`):
* Section 1 (lines 149--180): sequence definitions and ordinary generating functions $F^{(m)}(x)$,
  $F(x)$, $T(x)$, $Q(x)$, $P(x)$.
* Section 2 (lines 204--219, 256--264, 394--407, 454--470, 562--581, 615--623, 662--670):
  generating-function identities for $F^{(m+1)} - F^{(m)}$, $F^{(m+p)} - F^{(m)}$, the switch
  relations with $F^{(m-2)}$ and $P_2(x) = x / (1 - 2x)$, the signed generating functions
  $F^{(2m)}(-x)$ and $F^{(2m+1)}(-x)$, and the Jacobsthal relation.
* Section 3 (lines 690--691, 707--719): composition set $K(\ell, b)$ represented by
  `Finset.Nat.antidiagonalTuple` and the Pell--Fibonacci generating-function identity.
-/

@[expose] public section

namespace Papers.arxiv_2403_19701

open PowerSeries

/-- The $m$-step Fibonacci sequence $F_n^{(m)}$. -/
abbrev fibStep (m n : ℕ) : ℕ := Nat.fibStep m n

/-- The Fibonacci sequence $F_n = F_n^{(2)}$. -/
abbrev fib (n : ℕ) : ℕ := Nat.fib n

/-- The Tribonacci sequence $T_n = F_n^{(3)}$ (`0, 1, 1, 2, 4, 7, ...`). -/
abbrev trib (n : ℕ) : ℕ := Nat.fibStep 3 n

/-- Unfolding equation for `trib`. -/
theorem trib_def (n : ℕ) : trib n = Nat.fibStep 3 n := rfl

theorem trib_zero : trib 0 = 0 := Nat.fibStep_zero_right 3
theorem trib_one : trib 1 = 1 := Nat.fibStep_one_right (by omega)
@[simp, grind =] theorem trib_two : trib 2 = 1 := by
  rw [trib_def, Nat.fibStep_add_two (by omega) 0]
  simp [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]

/-- Three-term recurrence `trib (n + 3) = trib (n + 2) + trib (n + 1) + trib n`. -/
@[simp, grind =]
theorem trib_add_three (n : ℕ) :
    trib (n + 3) = trib (n + 2) + trib (n + 1) + trib n := by
  rw [trib_def, Nat.fibStep_of_two_le (by omega) (by omega),
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp [trib_def, show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega, add_assoc]

/-- The Tetranacci sequence $Q_n = F_n^{(4)}$. -/
abbrev tetra (n : ℕ) : ℕ := Nat.tetranacci n

/-- The Pentanacci sequence $P_n = F_n^{(5)}$. -/
abbrev penta (n : ℕ) : ℕ := Nat.pentanacci n

/-- The Hexanacci sequence $s_n = F_n^{(6)}$. -/
abbrev hexa (n : ℕ) : ℕ := Nat.fibStep 6 n

/-- The Heptanacci sequence $S_n = F_n^{(7)}$. -/
abbrev hepta (n : ℕ) : ℕ := Nat.fibStep 7 n

/-- The Octanacci sequence $\mathcal{O}_n = F_n^{(8)}$. -/
abbrev octa (n : ℕ) : ℕ := Nat.fibStep 8 n

/-- The Jacobsthal sequence $J_n$. -/
abbrev jacobsthal (n : ℕ) : ℕ := Nat.jacobsthal n

/-- The Pell sequence $\mathcal{P}_n$. -/
abbrev pell (n : ℕ) : ℕ := Nat.pell n

/-- Ordinary generating function $F^{(m)}(X) = \sum_{n \ge 0} F_n^{(m)} X^n$ in `ℤ⟦X⟧`. -/
noncomputable abbrev FSeries (m : ℕ) : PowerSeries ℤ := PowerSeries.fibStepGenSeries ℤ m

/-- Ordinary generating function $F(X) = F^{(2)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev fibGen : PowerSeries ℤ := FSeries 2

/-- Ordinary generating function $T(X) = F^{(3)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev tribGen : PowerSeries ℤ := FSeries 3

/-- Ordinary generating function $Q(X) = F^{(4)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev tetraGen : PowerSeries ℤ := FSeries 4

/-- Ordinary generating function $P(X) = F^{(5)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev pentaGen : PowerSeries ℤ := FSeries 5

/-- Ordinary generating function $s(X) = F^{(6)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev hexaGen : PowerSeries ℤ := FSeries 6

/-- Ordinary generating function $S(X) = F^{(7)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev heptaGen : PowerSeries ℤ := FSeries 7

/-- Ordinary generating function $\mathcal{O}(X) = F^{(8)}(X)$ in `ℤ⟦X⟧`. -/
noncomputable abbrev octaGen : PowerSeries ℤ := FSeries 8

/-- Ordinary generating function $J(X)$ of the Jacobsthal numbers in `ℤ⟦X⟧`. -/
noncomputable abbrev jacobsthalGen : PowerSeries ℤ := PowerSeries.jacobsthalGenSeries ℤ

/-- Ordinary generating function $\mathcal{P}(X)$ of the Pell numbers in `ℤ⟦X⟧`. -/
noncomputable abbrev pellGen : PowerSeries ℤ := PowerSeries.pellGenSeries ℤ

/-- Generating function $P_2(X) = X / (1 - 2X) = \sum_{n \ge 1} 2^{n-1} X^n$ in `ℤ⟦X⟧`. -/
noncomputable def pow2Gen : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (2 : ℤ) ^ (n - 1)

/-- Coefficient formula for `pow2Gen`. -/
@[simp, grind =]
theorem coeff_pow2Gen (n : ℕ) :
    coeff n pow2Gen = if n = 0 then 0 else (2 : ℤ) ^ (n - 1) :=
  coeff_mk n _

/-- Polynomial-multiplier identity `(1 - 2 X) * P_2(X) = X` in `ℤ⟦X⟧`. -/
theorem one_sub_two_X_mul_pow2Gen :
    (1 - 2 * (X : PowerSeries ℤ)) * pow2Gen = X := by
  ext n
  rw [sub_mul, one_mul, two_mul, add_mul, map_sub, map_add,
    show (X : PowerSeries ℤ) * pow2Gen = X ^ 1 * pow2Gen by rw [pow_one],
    coeff_X_pow_mul' _ 1, coeff_pow2Gen]
  rcases n with _ | _ | k
  · simp
  · simp [coeff_one_X]
  · simp [coeff_X, show k + 1 + 1 = k + 2 by omega, pow_succ]
    ring

/-- Polynomial-multiplier identity `(1 - ∑_{j=1}^m X^j) * F^{(m)}(X) = X` in `ℤ⟦X⟧`. -/
theorem one_sub_sum_mul_FSeries {m : ℕ} (hm : 1 ≤ m) :
    (1 - ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j) * FSeries m = X :=
  PowerSeries.one_sub_sum_X_pow_mul_fibStepGenSeries ℤ hm

/-- General difference identity
`F^{(m+p)}(X) - F^{(m)}(X) = (∑_{k=0}^{p-1} X^{m+k}) * F^{(m)}(X) * F^{(m+p)}(X)` in `ℤ⟦X⟧`
for `1 ≤ m` and `p : ℕ`. -/
theorem FSeries_add_sub_eq {m : ℕ} (hm : 1 ≤ m) (p : ℕ) :
    FSeries (m + p) - FSeries m =
      (∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k)) * FSeries m * FSeries (m + p) := by
  apply PowerSeries.X_mul_cancel
  have h1 := one_sub_sum_mul_FSeries hm
  have h2 := one_sub_sum_mul_FSeries (show 1 ≤ m + p by omega)
  have hsplit :
      ∑ j ∈ Finset.Icc 1 (m + p), (X : PowerSeries ℤ) ^ j =
        (∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j) +
          ∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k + 1) := by
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (m + p)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    have hunion : Finset.Icc 1 (m + p) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (m + p) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    symm
    refine Finset.sum_bij (fun k _ ↦ m + k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc] at hj
      refine ⟨j - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
  have hcalc :
      X * (FSeries (m + p) - FSeries m) =
        ((1 - ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j) * FSeries m) * FSeries (m + p) -
          FSeries m * ((1 - ∑ j ∈ Finset.Icc 1 (m + p), (X : PowerSeries ℤ) ^ j) *
            FSeries (m + p)) := by
    rw [h1, h2]
    ring
  rw [hcalc, hsplit]
  have hpow :
      (X : PowerSeries ℤ) * ((∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k)) *
        FSeries m * FSeries (m + p)) =
      (∑ k ∈ Finset.range p, (X : PowerSeries ℤ) ^ (m + k + 1)) *
        FSeries m * FSeries (m + p) := by
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_succ']
  rw [hpow]
  ring

/-- Consecutive difference identity `F^{(m+1)}(X) - F^{(m)}(X) = X^m * F^{(m)}(X) * F^{(m+1)}(X)`
in `ℤ⟦X⟧` for `1 ≤ m`. -/
theorem FSeries_succ_sub_eq {m : ℕ} (hm : 1 ≤ m) :
    FSeries (m + 1) - FSeries m =
      (X : PowerSeries ℤ) ^ m * FSeries m * FSeries (m + 1) := by
  simpa using FSeries_add_sub_eq hm 1

/-- Switch-effect identity in `ℤ⟦X⟧`:
`F^{(m-2)}(X) * (F^{(m)}(X) - F^{(m-1)}(X)) = X * F^{(m)}(X) * (F^{(m-1)}(X) - F^{(m-2)}(X))`
for `3 ≤ m`. -/
theorem switch_genSeries {m : ℕ} (hm : 3 ≤ m) :
    FSeries (m - 2) * (FSeries m - FSeries (m - 1)) =
      X * FSeries m * (FSeries (m - 1) - FSeries (m - 2)) := by
  have hm2 : 1 ≤ m - 2 := by omega
  have hm1 : 1 ≤ m - 1 := by omega
  have h1 : FSeries (m - 1) - FSeries (m - 2) =
      (X : PowerSeries ℤ) ^ (m - 2) * FSeries (m - 2) * FSeries (m - 1) := by
    simpa [show m - 2 + 1 = m - 1 by omega] using FSeries_succ_sub_eq hm2
  have h2 : FSeries m - FSeries (m - 1) =
      (X : PowerSeries ℤ) ^ (m - 1) * FSeries (m - 1) * FSeries m := by
    simpa [show m - 1 + 1 = m by omega] using FSeries_succ_sub_eq hm1
  rw [h1, h2]
  have hpow : (X : PowerSeries ℤ) ^ (m - 1) = X * (X : PowerSeries ℤ) ^ (m - 2) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  rw [hpow]
  ring

/-- Powers-of-two switch identity in `ℤ⟦X⟧`:
`P_2(X) * F^{(m-1)}(X) = F^{(m)}(X) * F^{(m-1)}(X) + X * P_2(X) * F^{(m)}(X)` for `2 ≤ m`. -/
theorem power2_genSeries {m : ℕ} (hm : 2 ≤ m) :
    pow2Gen * FSeries (m - 1) =
      FSeries m * FSeries (m - 1) + X * pow2Gen * FSeries m := by
  apply PowerSeries.X_mul_cancel
  have hp2 := one_sub_two_X_mul_pow2Gen
  have hm1 := one_sub_sum_mul_FSeries (show 1 ≤ m - 1 by omega)
  have hmm := one_sub_sum_mul_FSeries (show 1 ≤ m by omega)
  have hsum :
      ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j =
        X + X * ∑ j ∈ Finset.Icc 1 (m - 1), (X : PowerSeries ℤ) ^ j := by
    have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one, Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_) (fun j _ ↦ by rw [← pow_succ'])
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  have hcalc :
      X * (pow2Gen * FSeries (m - 1)) - X * (FSeries m * FSeries (m - 1)) =
        ((1 - ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j) * FSeries m) *
          pow2Gen * FSeries (m - 1) -
        ((1 - 2 * (X : PowerSeries ℤ)) * pow2Gen) * FSeries m * FSeries (m - 1) := by
    rw [hmm, hp2]
    ring
  have hrhs :
      X * (X * pow2Gen * FSeries m) =
        X * ((1 - ∑ j ∈ Finset.Icc 1 (m - 1), (X : PowerSeries ℤ) ^ j) * FSeries (m - 1)) *
          pow2Gen * FSeries m := by
    rw [hm1]
    ring
  rw [sub_eq_iff_eq_add.mp hcalc, mul_add, hrhs, hsum]
  ring

/-- Alternating even-step generating-function identity in `ℤ⟦X⟧` for `2 ≤ m`:
`(F^{(2m)}(-X) - F^{(2m-2)}(-X)) * F^{(1)}(X) = X^{2m-1} * F^{(2m)}(-X) * F^{(2m-2)}(-X)`. -/
theorem alternating_even_genSeries {m : ℕ} (hm : 2 ≤ m) :
    (rescale (-1 : ℤ) (FSeries (2 * m)) - rescale (-1 : ℤ) (FSeries (2 * m - 2))) * FSeries 1 =
      (X : PowerSeries ℤ) ^ (2 * m - 1) *
        rescale (-1 : ℤ) (FSeries (2 * m)) * rescale (-1 : ℤ) (FSeries (2 * m - 2)) := by
  have h1 : (1 - (X : PowerSeries ℤ)) * FSeries 1 = X := by
    simpa using one_sub_sum_mul_FSeries (le_refl 1)
  have hresc : ∀ k : ℕ, 1 ≤ k →
      (1 - ∑ j ∈ Finset.Icc 1 k, (-(X : PowerSeries ℤ)) ^ j) *
        rescale (-1 : ℤ) (FSeries k) = -X := by
    intro k hk
    have h := congrArg (rescale (-1 : ℤ)) (one_sub_sum_mul_FSeries hk)
    simpa [map_sub, map_mul, map_sum, map_pow, rescale_X] using h
  have h2m := hresc (2 * m) (by omega)
  have h2m2 := hresc (2 * m - 2) (by omega)
  have hdiff :
      (∑ j ∈ Finset.Icc 1 (2 * m), (-(X : PowerSeries ℤ)) ^ j) -
        (∑ j ∈ Finset.Icc 1 (2 * m - 2), (-(X : PowerSeries ℤ)) ^ j) =
      -(X : PowerSeries ℤ) ^ (2 * m - 1) * (1 - X) := by
    have hIcc : Finset.Icc 1 (2 * m) =
        insert (2 * m) (insert (2 * m - 1) (Finset.Icc 1 (2 * m - 2))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hodd : (-(X : PowerSeries ℤ)) ^ (2 * m - 1) = -((X : PowerSeries ℤ) ^ (2 * m - 1)) := by
      rw [neg_pow, Odd.neg_one_pow ⟨m - 1, by omega⟩, neg_one_mul]
    have heven : (-(X : PowerSeries ℤ)) ^ (2 * m) = (X : PowerSeries ℤ) ^ (2 * m) := by
      rw [neg_pow, Even.neg_one_pow ⟨m, by omega⟩, one_mul]
    rw [hodd, heven, show (X : PowerSeries ℤ) ^ (2 * m) =
      (X : PowerSeries ℤ) ^ (2 * m - 1) * X by rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]]
    ring
  apply PowerSeries.X_mul_cancel
  have hmul :
      (-X) * ((rescale (-1 : ℤ) (FSeries (2 * m)) - rescale (-1 : ℤ) (FSeries (2 * m - 2))) *
        FSeries 1) =
      ((1 - ∑ j ∈ Finset.Icc 1 (2 * m - 2), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m - 2))) * rescale (-1 : ℤ) (FSeries (2 * m)) *
          FSeries 1 -
        ((1 - ∑ j ∈ Finset.Icc 1 (2 * m), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m))) * rescale (-1 : ℤ) (FSeries (2 * m - 2)) *
          FSeries 1 := by
    rw [h2m2, h2m]
    ring
  have hmul2 :
      (-X) * ((X : PowerSeries ℤ) ^ (2 * m - 1) *
        rescale (-1 : ℤ) (FSeries (2 * m)) * rescale (-1 : ℤ) (FSeries (2 * m - 2))) =
      -(X : PowerSeries ℤ) ^ (2 * m - 1) * ((1 - X) * FSeries 1) *
        rescale (-1 : ℤ) (FSeries (2 * m)) * rescale (-1 : ℤ) (FSeries (2 * m - 2)) := by
    rw [h1]
    ring
  apply neg_injective
  calc
    -((X : PowerSeries ℤ) *
        ((rescale (-1 : ℤ) (FSeries (2 * m)) - rescale (-1 : ℤ) (FSeries (2 * m - 2))) *
          FSeries 1))
      = (-X) * ((rescale (-1 : ℤ) (FSeries (2 * m)) - rescale (-1 : ℤ) (FSeries (2 * m - 2))) *
          FSeries 1) := by ring
    _ = ((1 - ∑ j ∈ Finset.Icc 1 (2 * m - 2), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m - 2))) * rescale (-1 : ℤ) (FSeries (2 * m)) *
          FSeries 1 -
        ((1 - ∑ j ∈ Finset.Icc 1 (2 * m), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m))) * rescale (-1 : ℤ) (FSeries (2 * m - 2)) *
          FSeries 1 := hmul
    _ = ((∑ j ∈ Finset.Icc 1 (2 * m), (-(X : PowerSeries ℤ)) ^ j) -
          (∑ j ∈ Finset.Icc 1 (2 * m - 2), (-(X : PowerSeries ℤ)) ^ j)) *
          FSeries 1 * rescale (-1 : ℤ) (FSeries (2 * m)) *
          rescale (-1 : ℤ) (FSeries (2 * m - 2)) := by ring
    _ = -(X : PowerSeries ℤ) ^ (2 * m - 1) * ((1 - X) * FSeries 1) *
          rescale (-1 : ℤ) (FSeries (2 * m)) *
          rescale (-1 : ℤ) (FSeries (2 * m - 2)) := by
        rw [hdiff]
        ring
    _ = (-X) * ((X : PowerSeries ℤ) ^ (2 * m - 1) *
          rescale (-1 : ℤ) (FSeries (2 * m)) * rescale (-1 : ℤ) (FSeries (2 * m - 2))) :=
        hmul2.symm
    _ = -((X : PowerSeries ℤ) * ((X : PowerSeries ℤ) ^ (2 * m - 1) *
          rescale (-1 : ℤ) (FSeries (2 * m)) * rescale (-1 : ℤ) (FSeries (2 * m - 2)))) := by
        ring

/-- Alternating odd-step generating-function identity in `ℤ⟦X⟧` for `1 ≤ m`:
`(F^{(2m-1)}(-X) - F^{(2m+1)}(-X)) * F^{(1)}(X) = X^{2m} * F^{(2m-1)}(-X) * F^{(2m+1)}(-X)`. -/
theorem alternating_odd_genSeries {m : ℕ} (hm : 1 ≤ m) :
    (rescale (-1 : ℤ) (FSeries (2 * m - 1)) - rescale (-1 : ℤ) (FSeries (2 * m + 1))) * FSeries 1 =
      (X : PowerSeries ℤ) ^ (2 * m) *
        rescale (-1 : ℤ) (FSeries (2 * m - 1)) * rescale (-1 : ℤ) (FSeries (2 * m + 1)) := by
  have h1 : (1 - (X : PowerSeries ℤ)) * FSeries 1 = X := by
    simpa using one_sub_sum_mul_FSeries (le_refl 1)
  have hresc : ∀ k : ℕ, 1 ≤ k →
      (1 - ∑ j ∈ Finset.Icc 1 k, (-(X : PowerSeries ℤ)) ^ j) *
        rescale (-1 : ℤ) (FSeries k) = -X := by
    intro k hk
    have h := congrArg (rescale (-1 : ℤ)) (one_sub_sum_mul_FSeries hk)
    simpa [map_sub, map_mul, map_sum, map_pow, rescale_X] using h
  have h2m1 := hresc (2 * m + 1) (by omega)
  have h2mm1 := hresc (2 * m - 1) (by omega)
  have hdiff :
      (∑ j ∈ Finset.Icc 1 (2 * m + 1), (-(X : PowerSeries ℤ)) ^ j) -
        (∑ j ∈ Finset.Icc 1 (2 * m - 1), (-(X : PowerSeries ℤ)) ^ j) =
      (X : PowerSeries ℤ) ^ (2 * m) * (1 - X) := by
    have hIcc : Finset.Icc 1 (2 * m + 1) =
        insert (2 * m + 1) (insert (2 * m) (Finset.Icc 1 (2 * m - 1))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have heven : (-(X : PowerSeries ℤ)) ^ (2 * m) = (X : PowerSeries ℤ) ^ (2 * m) := by
      rw [neg_pow, Even.neg_one_pow ⟨m, by omega⟩, one_mul]
    have hodd : (-(X : PowerSeries ℤ)) ^ (2 * m + 1) = -((X : PowerSeries ℤ) ^ (2 * m + 1)) := by
      rw [neg_pow, Odd.neg_one_pow ⟨m, by omega⟩, neg_one_mul]
    rw [heven, hodd, pow_succ]
    ring
  apply PowerSeries.X_mul_cancel
  have hmul :
      (-X) * ((rescale (-1 : ℤ) (FSeries (2 * m - 1)) - rescale (-1 : ℤ) (FSeries (2 * m + 1))) *
        FSeries 1) =
      ((1 - ∑ j ∈ Finset.Icc 1 (2 * m + 1), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m + 1))) * rescale (-1 : ℤ) (FSeries (2 * m - 1)) *
          FSeries 1 -
        ((1 - ∑ j ∈ Finset.Icc 1 (2 * m - 1), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m - 1))) * rescale (-1 : ℤ) (FSeries (2 * m + 1)) *
          FSeries 1 := by
    rw [h2m1, h2mm1]
    ring
  have hmul2 :
      (-X) * ((X : PowerSeries ℤ) ^ (2 * m) *
        rescale (-1 : ℤ) (FSeries (2 * m - 1)) * rescale (-1 : ℤ) (FSeries (2 * m + 1))) =
      -(X : PowerSeries ℤ) ^ (2 * m) * ((1 - X) * FSeries 1) *
        rescale (-1 : ℤ) (FSeries (2 * m - 1)) * rescale (-1 : ℤ) (FSeries (2 * m + 1)) := by
    rw [h1]
    ring
  apply neg_injective
  calc
    -((X : PowerSeries ℤ) *
        ((rescale (-1 : ℤ) (FSeries (2 * m - 1)) - rescale (-1 : ℤ) (FSeries (2 * m + 1))) *
          FSeries 1))
      = (-X) * ((rescale (-1 : ℤ) (FSeries (2 * m - 1)) - rescale (-1 : ℤ) (FSeries (2 * m + 1))) *
          FSeries 1) := by ring
    _ = ((1 - ∑ j ∈ Finset.Icc 1 (2 * m + 1), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m + 1))) * rescale (-1 : ℤ) (FSeries (2 * m - 1)) *
          FSeries 1 -
        ((1 - ∑ j ∈ Finset.Icc 1 (2 * m - 1), (-(X : PowerSeries ℤ)) ^ j) *
          rescale (-1 : ℤ) (FSeries (2 * m - 1))) * rescale (-1 : ℤ) (FSeries (2 * m + 1)) *
          FSeries 1 := hmul
    _ = -((∑ j ∈ Finset.Icc 1 (2 * m + 1), (-(X : PowerSeries ℤ)) ^ j) -
          (∑ j ∈ Finset.Icc 1 (2 * m - 1), (-(X : PowerSeries ℤ)) ^ j)) *
          FSeries 1 * rescale (-1 : ℤ) (FSeries (2 * m - 1)) *
          rescale (-1 : ℤ) (FSeries (2 * m + 1)) := by ring
    _ = -(X : PowerSeries ℤ) ^ (2 * m) * ((1 - X) * FSeries 1) *
          rescale (-1 : ℤ) (FSeries (2 * m - 1)) *
          rescale (-1 : ℤ) (FSeries (2 * m + 1)) := by
        rw [hdiff]
        ring
    _ = (-X) * ((X : PowerSeries ℤ) ^ (2 * m) *
          rescale (-1 : ℤ) (FSeries (2 * m - 1)) * rescale (-1 : ℤ) (FSeries (2 * m + 1))) :=
        hmul2.symm
    _ = -((X : PowerSeries ℤ) * ((X : PowerSeries ℤ) ^ (2 * m) *
          rescale (-1 : ℤ) (FSeries (2 * m - 1)) * rescale (-1 : ℤ) (FSeries (2 * m + 1)))) := by
        ring

/-- Jacobsthal--Fibonacci generating-function identity in `ℤ⟦X⟧` for `3 ≤ m`:
`F^{(m)}(X) * F^{(m-2)}(X) = J(X) * (F^{(m-2)}(X) - X^2 * F^{(m)}(X))`. -/
theorem jacobsthal_genSeries_rel {m : ℕ} (hm : 3 ≤ m) :
    FSeries m * FSeries (m - 2) =
      jacobsthalGen * (FSeries (m - 2) - X ^ 2 * FSeries m) := by
  apply PowerSeries.X_mul_cancel
  have hj := PowerSeries.one_sub_X_sub_two_X_sq_mul_jacobsthalGenSeries ℤ
  have hmm := one_sub_sum_mul_FSeries (show 1 ≤ m by omega)
  have hm2 := one_sub_sum_mul_FSeries (show 1 ≤ m - 2 by omega)
  have hsum :
      ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j =
        X + X ^ 2 + X ^ 2 * ∑ j ∈ Finset.Icc 1 (m - 2), (X : PowerSeries ℤ) ^ j := by
    have hIcc : Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one, Finset.mul_sum]
    have hshift :
        ∑ j ∈ Finset.Icc 1 (m - 2), (X : PowerSeries ℤ) ^ 2 * (X : PowerSeries ℤ) ^ j =
          ∑ k ∈ Finset.Icc 3 m, (X : PowerSeries ℤ) ^ k := by
      refine Finset.sum_bij (fun j _ ↦ j + 2) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ?_) (fun j _ ↦ by rw [← pow_add, add_comm 2 j])
      · simp only [Finset.mem_Icc] at hj ⊢
        omega
      · simp only [Finset.mem_Icc] at hk
        refine ⟨k - 2, Finset.mem_Icc.mpr (by omega), by omega⟩
    rw [hshift]
    ring
  have h1 :
      (1 - (X + X ^ 2 + X ^ 2 * ∑ j ∈ Finset.Icc 1 (m - 2), (X : PowerSeries ℤ) ^ j)) *
        FSeries m * jacobsthalGen * FSeries (m - 2) =
      X * jacobsthalGen * FSeries (m - 2) := by
    rw [← hsum, hmm]
  have h2 :
      ((1 - X - 2 * X ^ 2) * jacobsthalGen) * FSeries m * FSeries (m - 2) =
        X * FSeries m * FSeries (m - 2) := by
    rw [hj]
  have h3 :
      X ^ 2 * ((1 - ∑ j ∈ Finset.Icc 1 (m - 2), (X : PowerSeries ℤ) ^ j) * FSeries (m - 2)) *
        jacobsthalGen * FSeries m = X ^ 3 * jacobsthalGen * FSeries m := by
    rw [hm2]
    ring
  linear_combination h1 - h2 - h3

/-- Pell--Fibonacci generating-function identity in `ℤ⟦X⟧` for `2 ≤ m`:
`X * P(X) * F^{(m-1)}(X) * F^{(m)}(X) =
  F^{(m-1)}(X) * (P(X) - F^{(m)}(X)) - X * P(X) * F^{(m)}(X)`. -/
theorem pell_genSeries_rel {m : ℕ} (hm : 2 ≤ m) :
    X * pellGen * FSeries (m - 1) * FSeries m =
      FSeries (m - 1) * (pellGen - FSeries m) - X * pellGen * FSeries m := by
  apply PowerSeries.X_mul_cancel
  have hp := PowerSeries.one_sub_two_X_sub_X_sq_mul_pellGenSeries ℤ
  have hm1 := one_sub_sum_mul_FSeries (show 1 ≤ m - 1 by omega)
  have hmm := one_sub_sum_mul_FSeries (show 1 ≤ m by omega)
  have hsum :
      ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j =
        X + X * ∑ j ∈ Finset.Icc 1 (m - 1), (X : PowerSeries ℤ) ^ j := by
    have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), pow_one, Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_) (fun j _ ↦ by rw [← pow_succ'])
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc] at hk
      refine ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
  have h1 :
      ((1 - ∑ j ∈ Finset.Icc 1 m, (X : PowerSeries ℤ) ^ j) * FSeries m) *
        pellGen * FSeries (m - 1) = X * pellGen * FSeries (m - 1) := by
    rw [hmm]
  have h2 :
      ((1 - 2 * (X : PowerSeries ℤ) - X ^ 2) * pellGen) * FSeries (m - 1) * FSeries m =
        X * FSeries (m - 1) * FSeries m := by
    rw [hp]
  have h3 :
      X * ((1 - ∑ j ∈ Finset.Icc 1 (m - 1), (X : PowerSeries ℤ) ^ j) * FSeries (m - 1)) *
        pellGen * FSeries m = X ^ 2 * pellGen * FSeries m := by
    rw [hm1]
    ring
  rw [hsum] at h1
  linear_combination h1 - h2 - h3

/-- Coefficient of a product `f * g` in `ℤ⟦X⟧` written as a sum over `Finset.Iic n`. -/
theorem coeff_mul_eq_sum_Iic (f g : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * g) = ∑ j ∈ Finset.Iic n, coeff j f * coeff (n - j) g := by
  rw [coeff_mul]
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun j hj ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_Iic]
    omega
  · simp only [Finset.mem_antidiagonal] at hp₁ hp₂
    ext <;> omega
  · simp only [Finset.mem_Iic] at hj
    refine ⟨(j, n - j), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · simp only [Finset.mem_antidiagonal] at hp
    rw [show n - p.1 = p.2 by omega]

/-- When `coeff 0 f = 0`, `coeff n (X ^ k * f) = coeff (n - k) f` for all `n k : ℕ`. -/
theorem coeff_X_pow_mul_of_coeff_zero {f : PowerSeries ℤ} (hf : coeff 0 f = 0) (k n : ℕ) :
    coeff n ((X : PowerSeries ℤ) ^ k * f) = coeff (n - k) f := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rfl
  · have hzero : n - k = 0 := by omega
    rw [hzero, hf]

/-- General `l`-fold product coefficient formula over `Finset.Nat.antidiagonalTuple l n`
($K(\ell, n)$). -/
theorem coeff_prod_eq_sum_antidiagonalTuple :
    ∀ (l n : ℕ) (g : Fin l → PowerSeries ℤ),
      coeff n (∏ i : Fin l, g i) =
        ∑ k ∈ Finset.Nat.antidiagonalTuple l n, ∏ i : Fin l, coeff (k i) (g i)
  | 0, n, g => by
    rcases n with _ | m
    · simp [Finset.Nat.antidiagonalTuple_zero_zero]
    · simp [Finset.Nat.antidiagonalTuple_zero_succ]
  | l + 1, n, g => by
    rw [Fin.prod_univ_succ, coeff_mul]
    simp_rw [coeff_prod_eq_sum_antidiagonalTuple l _ (fun i ↦ g i.succ), Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun x _ ↦ Fin.cons x.1.1 x.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun k hk ↦ ?_)
      (fun x _ ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.Nat.mem_antidiagonalTuple] at hx ⊢
      rw [Fin.sum_univ_succ]
      simp [hx.1, hx.2]
    · have h0 : x₁.1.1 = x₂.1.1 := by
        simpa using congrFun h 0
      have htail : x₁.2 = x₂.2 := by
        ext i
        simpa using congrFun h i.succ
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      rcases x₁ with ⟨⟨a₁, b₁⟩, t₁⟩
      rcases x₂ with ⟨⟨a₂, b₂⟩, t₂⟩
      simp only at h0 htail hx₁ hx₂
      subst h0
      subst htail
      have hb : b₁ = b₂ := by omega
      subst hb
      rfl
    · simp only [Finset.Nat.mem_antidiagonalTuple] at hk
      rw [Fin.sum_univ_succ] at hk
      refine ⟨⟨(k 0, ∑ i : Fin l, k i.succ), fun i ↦ k i.succ⟩, ?_, ?_⟩
      · simp [Finset.Nat.mem_antidiagonalTuple, hk]
      · ext i
        cases i using Fin.cases <;> rfl
    · rw [Fin.prod_univ_succ]
      simp

/-- Three-fold product coefficient formula over `Finset.Nat.antidiagonalTuple 3 n` ($K(3, n)$). -/
theorem coeff_mul₃_eq_sum_antidiagonalTuple (f₁ f₂ f₃ : PowerSeries ℤ) (n : ℕ) :
    coeff n (f₁ * f₂ * f₃) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple 3 n,
        coeff (k 0) f₁ * coeff (k 1) f₂ * coeff (k 2) f₃ := by
  have h := coeff_prod_eq_sum_antidiagonalTuple 3 n ![f₁, f₂, f₃]
  simpa [Fin.prod_univ_three, mul_assoc] using h

/-- Four-fold product coefficient formula over `Finset.Nat.antidiagonalTuple 4 n` ($K(4, n)$). -/
theorem coeff_mul₄_eq_sum_antidiagonalTuple (f₁ f₂ f₃ f₄ : PowerSeries ℤ) (n : ℕ) :
    coeff n (f₁ * f₂ * f₃ * f₄) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple 4 n,
        coeff (k 0) f₁ * coeff (k 1) f₂ * coeff (k 2) f₃ * coeff (k 3) f₄ := by
  have h := coeff_prod_eq_sum_antidiagonalTuple 4 n ![f₁, f₂, f₃, f₄]
  simpa [Fin.prod_univ_four, mul_assoc] using h

end Papers.arxiv_2403_19701
