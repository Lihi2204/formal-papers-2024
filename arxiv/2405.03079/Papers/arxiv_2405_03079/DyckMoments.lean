module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger,
"Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths",
arXiv:2405.03079 (v1), https://arxiv.org/abs/2405.03079v1. Original paper copyright (c) 2024
AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2405_03079.Defs

import PaperLib.Combinatorics.LatticePath.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Moments and Polynomial-Catalan Structure for Dyck Path Area Power Sums

Formalization of Fact 1 (`exists_poly_dyckAreaPowerSum`) and the explicit closed-form expressions
for the first five area power sums $C_1(n), C_2(n), C_3(n), C_4(n), C_5(n)$ under Dyck excursions
from `(0, 0)` to `(2 * n, 0)`.

Starting from the binomial first-return recurrence `dyckAreaPowerSum_succ`, the generating series
$F_r(X) = \sum_{n \ge 0} C_r(n) X^n \in \mathbb{Q}\llbracket X \rrbracket$ satisfies the
differential-algebraic recursion
$$F_{m+1} = X (1 - 4X)^{-1/2} \sum_{\substack{s + i \le m + 1 \\ i \le m,\ m + 1 - s - i \le m}}
  \binom{m+1}{s} \binom{m+1-s}{i} \bigl((2 X \tfrac{d}{dX} + 1)^s F_i\bigr) F_{m+1-s-i}.$$
Scaling $F_r(X)$ by $4^{\max(2r - 1, 0)}$ places it in the $\mathbb{Z}$-span of
$\{C(X)\} \cup \{(1 - 4X)^{-k/2} : k \ge 1\}$, and extracting $[X^n]$ expresses $C_r(n)$ as
$P_1(n) C_n + P_2(n) 4^n$ for polynomials $P_1, P_2 \in \mathbb{Q}[X]$, yielding both Fact 1 for
all $r \in \mathbb{N}$ and the exact rational formulas for $1 \le r \le 5$.

## Main declarations

- `Papers.arxiv_2405_03079.exists_poly_dyckAreaPowerSum`: Fact 1 (`main.tex`, lines 83–92),
  existence of polynomials $P_1, P_2 \in \mathbb{Q}[X]$ with
  $C_r(n) = P_1(n) C_n + P_2(n) 4^n$ for every $r, n \in \mathbb{N}$.
- `Papers.arxiv_2405_03079.dyckAreaPowerSum_one_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_one_eq`: closed-form formula for $C_1(n)$.
- `Papers.arxiv_2405_03079.dyckAreaPowerSum_two_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_two_eq`: closed-form formula for $C_2(n)$.
- `Papers.arxiv_2405_03079.dyckAreaPowerSum_three_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_three_eq`: closed-form formula for $C_3(n)$.
- `Papers.arxiv_2405_03079.dyckAreaPowerSum_four_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_four_eq`: closed-form formula for $C_4(n)$.
- `Papers.arxiv_2405_03079.dyckAreaPowerSum_five_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_five_eq`: closed-form formula for $C_5(n)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`):

- Fact 1 (lines 83–92): `Papers.arxiv_2405_03079.exists_poly_dyckAreaPowerSum`.
- Explicit formula for $C_1(n)$ (line 135):
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_one_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_one_eq`.
- Explicit formula for $C_2(n)$ (line 139):
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_two_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_two_eq`.
- Explicit formula for $C_3(n)$ (line 143):
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_three_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_three_eq`.
- Explicit formula for $C_4(n)$ (lines 147–151):
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_four_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_four_eq`.
- Explicit formula for $C_5(n)$ (lines 155–159):
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_five_eq_catalan`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_five_eq`.
-/

public section

open scoped Nat

namespace Papers.arxiv_2405_03079

open Combinatorics
open scoped PowerSeries

/-! ### Algebraic and differential identities on $C(X)$ and $(1 - 4X)^{-1/2}$ -/

private noncomputable abbrev catSeriesQ : ℚ⟦X⟧ :=
  PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)

private abbrev invSqrtSeries : ℚ⟦X⟧ :=
  PowerSeries.invSqrtOneSubFourX

private lemma coeff_catSeriesQ (n : ℕ) :
    PowerSeries.coeff n catSeriesQ = (catalan n : ℚ) := by
  simp [catSeriesQ, PowerSeries.catalanSeries_coeff]

private lemma catSeriesQ_sq_mul_X_add_one :
    catSeriesQ ^ 2 * PowerSeries.X + 1 = catSeriesQ := by
  simpa [catSeriesQ] using
    congrArg (PowerSeries.map (Nat.castRingHom ℚ)) PowerSeries.catalanSeries_sq_mul_X_add_one

private lemma one_sub_two_X_cat_mul_invSqrt :
    (1 - 2 * PowerSeries.X * catSeriesQ) * invSqrtSeries = 1 :=
  PowerSeries.one_sub_two_mul_X_mul_catalanSeries_mul_invSqrtOneSubFourX

private lemma invSqrt_mul_catSeriesQ :
    invSqrtSeries * catSeriesQ = 2 * invSqrtSeries - catSeriesQ := by
  linear_combination
    invSqrtSeries * ((catSeriesQ - 2) * one_sub_two_X_cat_mul_invSqrt -
      2 * catSeriesQ_sq_mul_X_add_one) -
    (invSqrtSeries * catSeriesQ - (2 * invSqrtSeries - catSeriesQ)) *
      one_sub_two_X_cat_mul_invSqrt

private lemma four_X_invSqrt_mul_catSeriesQ_sq :
    4 * PowerSeries.X * invSqrtSeries * catSeriesQ ^ 2 =
      4 * invSqrtSeries - 4 * catSeriesQ := by
  linear_combination
    4 * invSqrtSeries * catSeriesQ_sq_mul_X_add_one + 4 * invSqrt_mul_catSeriesQ

private lemma four_X_invSqrt_sq_mul_catSeriesQ :
    4 * PowerSeries.X * invSqrtSeries ^ 2 * catSeriesQ =
      2 * invSqrtSeries ^ 2 - 2 * invSqrtSeries := by
  linear_combination -2 * invSqrtSeries * one_sub_two_X_cat_mul_invSqrt

private lemma four_X_invSqrt_cube :
    4 * PowerSeries.X * invSqrtSeries ^ 3 = invSqrtSeries ^ 3 - invSqrtSeries := by
  linear_combination
    -invSqrtSeries * PowerSeries.one_sub_four_mul_X_mul_invSqrtOneSubFourX_sq

private noncomputable def dyckDiffOp (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  2 * PowerSeries.X * d⁄dX f + f

private lemma dyckDiffOp_add (f g : ℚ⟦X⟧) :
    dyckDiffOp (f + g) = dyckDiffOp f + dyckDiffOp g := by
  simp only [dyckDiffOp, map_add]
  ring

private lemma dyckDiffOp_intCast_mul (z : ℤ) (f : ℚ⟦X⟧) :
    dyckDiffOp ((z : ℚ⟦X⟧) * f) = (z : ℚ⟦X⟧) * dyckDiffOp f := by
  rw [← map_intCast (PowerSeries.C : ℚ →+* ℚ⟦X⟧) z]
  simp only [dyckDiffOp, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul]
  ring

private lemma coeff_dyckDiffOp (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (dyckDiffOp f) = (2 * (n : ℚ) + 1) * PowerSeries.coeff n f := by
  cases n with
  | zero =>
    simp [dyckDiffOp, mul_assoc]
  | succ k =>
    rw [dyckDiffOp, map_add, mul_assoc, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma coeff_dyckDiffOp_iter (s : ℕ) (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (dyckDiffOp^[s] f) = (2 * (n : ℚ) + 1) ^ s * PowerSeries.coeff n f := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', coeff_dyckDiffOp, ih, pow_succ']
    ring

private lemma dyckDiffOp_catSeriesQ :
    dyckDiffOp catSeriesQ = 2 * invSqrtSeries - catSeriesQ := by
  have h := PowerSeries.invSqrtOneSubFourX_eq_X_mul_derivative_add_catalanSeries
  change invSqrtSeries = PowerSeries.X * d⁄dX catSeriesQ + catSeriesQ at h
  rw [dyckDiffOp]
  linear_combination -2 * h

private lemma dyckDiffOp_invSqrt_pow (k : ℕ) :
    dyckDiffOp (invSqrtSeries ^ k) =
      (k : ℚ⟦X⟧) * invSqrtSeries ^ (k + 2) - ((k : ℚ⟦X⟧) - 1) * invSqrtSeries ^ k := by
  cases k with
  | zero =>
    simp [dyckDiffOp]
  | succ m =>
    have hder : 2 * (PowerSeries.X * d⁄dX invSqrtSeries) =
        invSqrtSeries ^ 3 - invSqrtSeries := by
      have h := congrArg ((2 : ℚ) • ·) PowerSeries.X_mul_derivative_invSqrtOneSubFourX
      rwa [smul_smul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_smul, Algebra.smul_def,
        map_ofNat] at h
    rw [dyckDiffOp, PowerSeries.derivative_pow, Nat.add_one_sub_one]
    calc
      2 * PowerSeries.X * (((m + 1 : ℕ) : ℚ⟦X⟧) * invSqrtSeries ^ m * d⁄dX invSqrtSeries) +
          invSqrtSeries ^ (m + 1)
        = ((m + 1 : ℕ) : ℚ⟦X⟧) * invSqrtSeries ^ m *
            (2 * (PowerSeries.X * d⁄dX invSqrtSeries)) + invSqrtSeries ^ (m + 1) := by ring
      _ = ((m + 1 : ℕ) : ℚ⟦X⟧) * invSqrtSeries ^ m *
            (invSqrtSeries ^ 3 - invSqrtSeries) + invSqrtSeries ^ (m + 1) := by rw [hder]
      _ = ((m + 1 : ℕ) : ℚ⟦X⟧) * invSqrtSeries ^ (m + 1 + 2) -
            (((m + 1 : ℕ) : ℚ⟦X⟧) - 1) * invSqrtSeries ^ (m + 1) := by
          rw [show invSqrtSeries ^ (m + 1 + 2) = invSqrtSeries ^ m * invSqrtSeries ^ 3 by ring,
            show invSqrtSeries ^ (m + 1) = invSqrtSeries ^ m * invSqrtSeries by ring]
          ring

/-! ### Generating series $F_r(X)$ of Dyck area power sums and its recursion -/

private noncomputable def dyckAreaSeries (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (dyckAreaPowerSum r n : ℚ)

private lemma coeff_dyckAreaSeries (r n : ℕ) :
    PowerSeries.coeff n (dyckAreaSeries r) = (dyckAreaPowerSum r n : ℚ) :=
  PowerSeries.coeff_mk n _

private lemma dyckAreaSeries_zero : dyckAreaSeries 0 = catSeriesQ := by
  ext n
  rw [coeff_dyckAreaSeries, coeff_catSeriesQ, dyckAreaPowerSum_zero]

private lemma dyckAreaSeries_eq_X_mul_sum {r : ℕ} (hr : 1 ≤ r) :
    dyckAreaSeries r =
      PowerSeries.X * ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        PowerSeries.C ((r.choose s * (r - s).choose i : ℕ) : ℚ) *
          (dyckDiffOp^[s] (dyckAreaSeries i) * dyckAreaSeries (r - s - i)) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_dyckAreaSeries, dyckAreaPowerSum_zero_right hr, Nat.cast_zero,
      PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [coeff_dyckAreaSeries, dyckAreaPowerSum_succ, PowerSeries.coeff_succ_X_mul,
      Nat.cast_sum, map_sum]
    simp_rw [Nat.cast_sum, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_dyckDiffOp_iter,
      coeff_dyckAreaSeries]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring

private lemma dyckAreaSeries_succ (m : ℕ) :
    dyckAreaSeries (m + 1) =
      (∑ i ∈ Finset.range m,
        (((m + 1).choose (i + 1) : ℕ) : ℚ⟦X⟧) *
          (PowerSeries.X * invSqrtSeries *
            (dyckAreaSeries (i + 1) * dyckAreaSeries (m - i)))) +
      (∑ s ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - s + 1),
        ((((m + 1).choose (s + 1) * (m - s).choose i : ℕ) : ℚ⟦X⟧)) *
          (PowerSeries.X * invSqrtSeries *
            (dyckDiffOp^[s + 1] (dyckAreaSeries i) * dyckAreaSeries (m - s - i)))) := by
  have hraw := dyckAreaSeries_eq_X_mul_sum (Nat.succ_pos m)
  simp_rw [map_natCast] at hraw
  rw [Finset.sum_range_succ'] at hraw
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Function.iterate_zero, id_eq] at hraw
  have hs_sub : ∀ s, m + 1 - (s + 1) = m - s := fun s ↦ Nat.succ_sub_succ m s
  simp_rw [hs_sub] at hraw
  have h0 : (∑ i ∈ Finset.range (m + 1 + 1),
      (((m + 1).choose i : ℕ) : ℚ⟦X⟧) *
        (dyckAreaSeries i * dyckAreaSeries (m + 1 - i))) =
      (∑ i ∈ Finset.range m,
        (((m + 1).choose (i + 1) : ℕ) : ℚ⟦X⟧) *
          (dyckAreaSeries (i + 1) * dyckAreaSeries (m - i))) +
      2 * catSeriesQ * dyckAreaSeries (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, dyckAreaSeries_zero, Nat.succ_sub_succ]
    ring
  rw [h0] at hraw
  set S₁ : ℚ⟦X⟧ := ∑ i ∈ Finset.range m,
    (((m + 1).choose (i + 1) : ℕ) : ℚ⟦X⟧) *
      (dyckAreaSeries (i + 1) * dyckAreaSeries (m - i))
  set S₂ : ℚ⟦X⟧ := ∑ s ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - s + 1),
    ((((m + 1).choose (s + 1) * (m - s).choose i : ℕ) : ℚ⟦X⟧)) *
      (dyckDiffOp^[s + 1] (dyckAreaSeries i) * dyckAreaSeries (m - s - i))
  have hiso : dyckAreaSeries (m + 1) = PowerSeries.X * invSqrtSeries * (S₁ + S₂) := by
    change dyckAreaSeries (m + 1) = _ at hraw
    linear_combination
      invSqrtSeries * hraw - dyckAreaSeries (m + 1) * one_sub_two_X_cat_mul_invSqrt
  rw [hiso, mul_add]
  congr 1
  · dsimp only [S₁]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · dsimp only [S₂]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Computable integer-coefficient algebra for $4^{\max(2r - 1, 0)} F_r(X)$ -/

private def evalIntCoeffs {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + x * evalIntCoeffs x cs

private def addIntCoeffs : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addIntCoeffs xs ys

private def scaleIntCoeffs (q : ℤ) (a : List ℤ) : List ℤ :=
  a.map (q * ·)

private def mulIntCoeffs : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, b => addIntCoeffs (scaleIntCoeffs c b) (0 :: mulIntCoeffs cs b)

private lemma evalIntCoeffs_add {R : Type*} [CommRing R] (x : R) (a b : List ℤ) :
    evalIntCoeffs x (addIntCoeffs a b) = evalIntCoeffs x a + evalIntCoeffs x b := by
  induction a generalizing b with
  | nil => simp [addIntCoeffs, evalIntCoeffs]
  | cons c cs ih =>
    cases b with
    | nil => simp [addIntCoeffs, evalIntCoeffs]
    | cons d ds =>
      simp only [addIntCoeffs, evalIntCoeffs, Int.cast_add, ih]
      ring

private lemma evalIntCoeffs_scale {R : Type*} [CommRing R] (x : R) (q : ℤ) (a : List ℤ) :
    evalIntCoeffs x (scaleIntCoeffs q a) = (q : R) * evalIntCoeffs x a := by
  induction a with
  | nil => simp [scaleIntCoeffs, evalIntCoeffs]
  | cons c cs ih =>
    rw [scaleIntCoeffs, List.map_cons, ← scaleIntCoeffs, evalIntCoeffs, evalIntCoeffs,
      Int.cast_mul, ih]
    ring

private lemma evalIntCoeffs_mul {R : Type*} [CommRing R] (x : R) (a b : List ℤ) :
    evalIntCoeffs x (mulIntCoeffs a b) = evalIntCoeffs x a * evalIntCoeffs x b := by
  induction a with
  | nil => simp [mulIntCoeffs, evalIntCoeffs]
  | cons c cs ih =>
    simp only [mulIntCoeffs, evalIntCoeffs_add, evalIntCoeffs_scale, evalIntCoeffs,
      Int.cast_zero, zero_add, ih]
    ring

private noncomputable def evalIntSeriesPair (p : ℤ × List ℤ) : ℚ⟦X⟧ :=
  (p.1 : ℚ⟦X⟧) * catSeriesQ + invSqrtSeries * evalIntCoeffs invSqrtSeries p.2

private def addIntPair (p q : ℤ × List ℤ) : ℤ × List ℤ :=
  (p.1 + q.1, addIntCoeffs p.2 q.2)

private def scaleIntPair (c : ℤ) (p : ℤ × List ℤ) : ℤ × List ℤ :=
  (c * p.1, scaleIntCoeffs c p.2)

private def sumRangeIntPairs : ℕ → (ℕ → ℤ × List ℤ) → ℤ × List ℤ
  | 0, _ => (0, [])
  | n + 1, f => addIntPair (sumRangeIntPairs n f) (f n)

private lemma evalIntSeriesPair_add (p q : ℤ × List ℤ) :
    evalIntSeriesPair (addIntPair p q) = evalIntSeriesPair p + evalIntSeriesPair q := by
  simp only [evalIntSeriesPair, addIntPair, Int.cast_add, evalIntCoeffs_add]
  ring

private lemma evalIntSeriesPair_scale (c : ℤ) (p : ℤ × List ℤ) :
    evalIntSeriesPair (scaleIntPair c p) = (c : ℚ⟦X⟧) * evalIntSeriesPair p := by
  simp only [evalIntSeriesPair, scaleIntPair, Int.cast_mul, evalIntCoeffs_scale]
  ring

private lemma evalIntSeriesPair_sumRangeIntPairs (n : ℕ) (f : ℕ → ℤ × List ℤ) :
    evalIntSeriesPair (sumRangeIntPairs n f) =
      ∑ i ∈ Finset.range n, evalIntSeriesPair (f i) := by
  induction n with
  | zero => simp [sumRangeIntPairs, evalIntSeriesPair, evalIntCoeffs]
  | succ n ih =>
    rw [sumRangeIntPairs, evalIntSeriesPair_add, ih, Finset.sum_range_succ]

private def derivShiftedInt (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
      addIntCoeffs [-(((k : ℤ) - 1) * c), 0, (k : ℤ) * c]
        (0 :: derivShiftedInt (k + 1) cs)

private lemma dyckDiffOp_invSqrt_pow_mul_evalIntCoeffs (k : ℕ) (a : List ℤ) :
    dyckDiffOp (invSqrtSeries ^ k * evalIntCoeffs invSqrtSeries a) =
      invSqrtSeries ^ k * evalIntCoeffs invSqrtSeries (derivShiftedInt k a) := by
  induction a generalizing k with
  | nil =>
    rw [derivShiftedInt]
    simp [evalIntCoeffs, dyckDiffOp]
  | cons c cs ih =>
    have hsplit : invSqrtSeries ^ k * evalIntCoeffs invSqrtSeries (c :: cs) =
        (c : ℚ⟦X⟧) * invSqrtSeries ^ k +
          invSqrtSeries ^ (k + 1) * evalIntCoeffs invSqrtSeries cs := by
      simp only [evalIntCoeffs, pow_succ]
      ring
    rw [hsplit, dyckDiffOp_add, dyckDiffOp_intCast_mul, dyckDiffOp_invSqrt_pow, ih (k + 1)]
    simp only [derivShiftedInt, evalIntCoeffs_add, evalIntCoeffs]
    push_cast
    rw [show invSqrtSeries ^ (k + 2) = invSqrtSeries ^ k * invSqrtSeries ^ 2 by ring,
      show invSqrtSeries ^ (k + 1) = invSqrtSeries ^ k * invSqrtSeries by ring]
    ring

private def diffIntPair (p : ℤ × List ℤ) : ℤ × List ℤ :=
  (-p.1, addIntCoeffs [2 * p.1] (derivShiftedInt 1 p.2))

private lemma evalIntSeriesPair_diffIntPair (p : ℤ × List ℤ) :
    evalIntSeriesPair (diffIntPair p) = dyckDiffOp (evalIntSeriesPair p) := by
  have h1 := dyckDiffOp_invSqrt_pow_mul_evalIntCoeffs 1 p.2
  rw [pow_one] at h1
  rw [diffIntPair, evalIntSeriesPair, evalIntSeriesPair, dyckDiffOp_add,
    dyckDiffOp_intCast_mul, dyckDiffOp_catSeriesQ, h1]
  simp only [evalIntCoeffs_add, evalIntCoeffs]
  push_cast
  ring

private lemma evalIntSeriesPair_diffIntPair_iter (s : ℕ) (p : ℤ × List ℤ) :
    evalIntSeriesPair (diffIntPair^[s] p) = dyckDiffOp^[s] (evalIntSeriesPair p) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      evalIntSeriesPair_diffIntPair, ih]

private def mul4XuPair (p q : ℤ × List ℤ) : ℤ × List ℤ :=
  (-4 * p.1 * q.1,
    addIntCoeffs [4 * p.1 * q.1]
      (addIntCoeffs
        (mulIntCoeffs [-2, 2] (addIntCoeffs (scaleIntCoeffs p.1 q.2) (scaleIntCoeffs q.1 p.2)))
        (mulIntCoeffs [-1, 0, 1] (mulIntCoeffs p.2 q.2))))

private lemma evalIntSeriesPair_mul4XuPair (p q : ℤ × List ℤ) :
    evalIntSeriesPair (mul4XuPair p q) =
      4 * PowerSeries.X * invSqrtSeries * (evalIntSeriesPair p * evalIntSeriesPair q) := by
  set E₁ : ℚ⟦X⟧ := evalIntCoeffs invSqrtSeries p.2
  set E₂ : ℚ⟦X⟧ := evalIntCoeffs invSqrtSeries q.2
  have hexpand :
      4 * PowerSeries.X * invSqrtSeries * (evalIntSeriesPair p * evalIntSeriesPair q) =
        (p.1 : ℚ⟦X⟧) * (q.1 : ℚ⟦X⟧) * (4 * PowerSeries.X * invSqrtSeries * catSeriesQ ^ 2) +
          ((p.1 : ℚ⟦X⟧) * E₂ + (q.1 : ℚ⟦X⟧) * E₁) *
            (4 * PowerSeries.X * invSqrtSeries ^ 2 * catSeriesQ) +
          (E₁ * E₂) * (4 * PowerSeries.X * invSqrtSeries ^ 3) := by
    simp only [evalIntSeriesPair, E₁, E₂]
    ring
  rw [hexpand, four_X_invSqrt_mul_catSeriesQ_sq, four_X_invSqrt_sq_mul_catSeriesQ,
    four_X_invSqrt_cube]
  simp only [evalIntSeriesPair, mul4XuPair, evalIntCoeffs_add, evalIntCoeffs_mul,
    evalIntCoeffs_scale, evalIntCoeffs, E₁, E₂]
  push_cast
  ring

/-! ### Bottom-up integer table for $4^{\mathrm{pow4Exp}(r)} F_r(X)$ -/

private def pow4Exp : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * m + 1

private lemma pow4Exp_le_two_mul (k : ℕ) : pow4Exp k ≤ 2 * k := by
  cases k with
  | zero => simp [pow4Exp]
  | succ m => rw [pow4Exp]; omega

private lemma pow4Exp_add_zero_term {m i : ℕ} (hi : i < m) :
    pow4Exp (i + 1) + pow4Exp (m - i) + 1 = pow4Exp (m + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi
  have hmi : m - i = d + 1 := by omega
  rw [hmi]
  simp only [pow4Exp]
  omega

private lemma pow4Exp_add_le {m s i : ℕ} (hs : s < m + 1) (hi : i < m - s + 1) :
    pow4Exp i + pow4Exp (m - s - i) + 1 ≤ pow4Exp (m + 1) := by
  have h1 := pow4Exp_le_two_mul i
  have h2 := pow4Exp_le_two_mul (m - s - i)
  rw [pow4Exp]
  omega

private def getIntPair (tbl : List (ℤ × List ℤ)) (i : ℕ) : ℤ × List ℤ :=
  tbl.getD i (0, [])

private def nextDyckIntPair (tbl : List (ℤ × List ℤ)) (m : ℕ) : ℤ × List ℤ :=
  addIntPair
    (sumRangeIntPairs m fun i ↦
      scaleIntPair ((m + 1).choose (i + 1) : ℤ)
        (mul4XuPair (getIntPair tbl (i + 1)) (getIntPair tbl (m - i))))
    (sumRangeIntPairs (m + 1) fun s ↦
      sumRangeIntPairs (m - s + 1) fun i ↦
        let rem := pow4Exp (m + 1) - (pow4Exp i + pow4Exp (m - s - i) + 1)
        scaleIntPair (((m + 1).choose (s + 1) * (m - s).choose i * 4 ^ rem : ℕ) : ℤ)
          (mul4XuPair (diffIntPair^[s + 1] (getIntPair tbl i)) (getIntPair tbl (m - s - i))))

private def dyckIntTable : ℕ → List (ℤ × List ℤ)
  | 0 => [(1, [])]
  | m + 1 =>
      let tbl := dyckIntTable m
      tbl ++ [nextDyckIntPair tbl m]

private def dyckIntPair (r : ℕ) : ℤ × List ℤ :=
  getIntPair (dyckIntTable r) r

private lemma length_dyckIntTable (r : ℕ) : (dyckIntTable r).length = r + 1 := by
  induction r with
  | zero => rfl
  | succ m ih => simp [dyckIntTable, ih]

private lemma getIntPair_dyckIntTable_step {m i : ℕ} (hi : i ≤ m) :
    getIntPair (dyckIntTable (m + 1)) i = getIntPair (dyckIntTable m) i := by
  simp only [dyckIntTable, getIntPair]
  exact List.getD_append (dyckIntTable m) [nextDyckIntPair (dyckIntTable m) m] (0, []) i
    (by rw [length_dyckIntTable]; omega)

private lemma getIntPair_dyckIntTable_eq {r i : ℕ} (hi : i ≤ r) :
    getIntPair (dyckIntTable r) i = dyckIntPair i := by
  induction r with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · rw [getIntPair_dyckIntTable_step (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]

private lemma dyckIntPair_succ (m : ℕ) :
    dyckIntPair (m + 1) = nextDyckIntPair (dyckIntTable m) m := by
  simp only [dyckIntPair, dyckIntTable, getIntPair]
  rw [List.getD_append_right _ _ _ (m + 1) (by rw [length_dyckIntTable]),
    length_dyckIntTable, Nat.sub_self]
  rfl

private lemma dyckDiffOp_pow_four_mul (e s : ℕ) (f : ℚ⟦X⟧) :
    dyckDiffOp^[s] ((4 : ℚ⟦X⟧) ^ e * f) = (4 : ℚ⟦X⟧) ^ e * dyckDiffOp^[s] f := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcast : ((4 : ℚ⟦X⟧) ^ e) = (((4 ^ e : ℤ) : ℚ⟦X⟧)) := by push_cast; rfl
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcast,
      dyckDiffOp_intCast_mul]

private lemma evalIntSeriesPair_dyckIntPair (r : ℕ) :
    evalIntSeriesPair (dyckIntPair r) = (4 : ℚ⟦X⟧) ^ pow4Exp r * dyckAreaSeries r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      simp [dyckIntPair, dyckIntTable, getIntPair, evalIntSeriesPair, evalIntCoeffs,
        pow4Exp, dyckAreaSeries_zero]
    | succ m =>
      rw [dyckIntPair_succ, nextDyckIntPair, evalIntSeriesPair_add,
        evalIntSeriesPair_sumRangeIntPairs, evalIntSeriesPair_sumRangeIntPairs,
        dyckAreaSeries_succ, mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        rw [evalIntSeriesPair_scale, evalIntSeriesPair_mul4XuPair,
          getIntPair_dyckIntTable_eq (by omega : i + 1 ≤ m),
          getIntPair_dyckIntTable_eq (by omega : m - i ≤ m),
          ih (i + 1) (by omega), ih (m - i) (by omega),
          ← pow4Exp_add_zero_term him]
        push_cast
        simp only [pow_add, pow_one]
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsm : s < m + 1 := Finset.mem_range.mp hs
        rw [evalIntSeriesPair_sumRangeIntPairs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hims : i < m - s + 1 := Finset.mem_range.mp hi
        have hle := pow4Exp_add_le hsm hims
        have hexp : pow4Exp i + pow4Exp (m - s - i) + 1 +
            (pow4Exp (m + 1) - (pow4Exp i + pow4Exp (m - s - i) + 1)) = pow4Exp (m + 1) :=
          Nat.add_sub_cancel' hle
        rw [evalIntSeriesPair_scale, evalIntSeriesPair_mul4XuPair,
          evalIntSeriesPair_diffIntPair_iter,
          getIntPair_dyckIntTable_eq (by omega : i ≤ m),
          getIntPair_dyckIntTable_eq (by omega : m - s - i ≤ m),
          ih i (by omega), ih (m - s - i) (by omega),
          dyckDiffOp_pow_four_mul]
        nth_rw 2 [← hexp]
        push_cast
        simp only [pow_add, pow_one]
        ring

/-! ### Rational polynomial coefficient extraction from `dyckIntPair r` -/

private def evalRatCoeffs (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c + x * evalRatCoeffs x cs

private def addRatCoeffs : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addRatCoeffs xs ys

private def scaleRatCoeffs (q : ℚ) (a : List ℚ) : List ℚ :=
  a.map (q * ·)

private def mulRatCoeffs : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, b => addRatCoeffs (scaleRatCoeffs c b) (0 :: mulRatCoeffs cs b)

private lemma evalRatCoeffs_add (x : ℚ) (a b : List ℚ) :
    evalRatCoeffs x (addRatCoeffs a b) = evalRatCoeffs x a + evalRatCoeffs x b := by
  induction a generalizing b with
  | nil => simp [addRatCoeffs, evalRatCoeffs]
  | cons c cs ih =>
    cases b with
    | nil => simp [addRatCoeffs, evalRatCoeffs]
    | cons d ds =>
      simp only [addRatCoeffs, evalRatCoeffs, ih]
      ring

private lemma evalRatCoeffs_scale (x q : ℚ) (a : List ℚ) :
    evalRatCoeffs x (scaleRatCoeffs q a) = q * evalRatCoeffs x a := by
  induction a with
  | nil => simp [scaleRatCoeffs, evalRatCoeffs]
  | cons c cs ih =>
    rw [scaleRatCoeffs, List.map_cons, ← scaleRatCoeffs, evalRatCoeffs, evalRatCoeffs, ih]
    ring

private lemma evalRatCoeffs_mul (x : ℚ) (a b : List ℚ) :
    evalRatCoeffs x (mulRatCoeffs a b) = evalRatCoeffs x a * evalRatCoeffs x b := by
  induction a with
  | nil => simp [mulRatCoeffs, evalRatCoeffs]
  | cons c cs ih =>
    simp only [mulRatCoeffs, evalRatCoeffs_add, evalRatCoeffs_scale, evalRatCoeffs,
      zero_add, ih]
    ring

private def uPowCoeffPair : ℕ → List ℚ × List ℚ
  | 0 => ([], [])
  | 1 => ([1, 1], [])
  | 2 => ([], [1])
  | m + 3 =>
      let prev := uPowCoeffPair (m + 1)
      let factor := [1, 2 / ((m + 1 : ℕ) : ℚ)]
      (mulRatCoeffs factor prev.1, mulRatCoeffs factor prev.2)

private lemma coeff_invSqrt_pow_eq (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    PowerSeries.coeff n (invSqrtSeries ^ k) =
      evalRatCoeffs (n : ℚ) (uPowCoeffPair k).1 * (catalan n : ℚ) +
        evalRatCoeffs (n : ℚ) (uPowCoeffPair k).2 * (4 : ℚ) ^ n := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · omega
    · rw [pow_one, PowerSeries.coeff_invSqrtOneSubFourX]
      have hcb : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = (n.centralBinom : ℚ) := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom n
      rw [← hcb]
      simp only [uPowCoeffPair, evalRatCoeffs]
      push_cast
      ring
    · rw [PowerSeries.coeff_invSqrtOneSubFourX_sq]
      simp [uPowCoeffPair, evalRatCoeffs]
    · have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hrec := PowerSeries.coeff_invSqrtOneSubFourX_pow_add_two hm1 n
      change PowerSeries.coeff n (invSqrtSeries ^ (m + 3)) =
        ((2 * (n : ℚ) + ((m + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ)) *
          PowerSeries.coeff n (invSqrtSeries ^ (m + 1)) at hrec
      rw [hrec, ih (m + 1) (by omega) hm1]
      simp only [uPowCoeffPair, evalRatCoeffs_mul, evalRatCoeffs, mul_zero, add_zero]
      field_simp [hm_ne]
      ring

private def extractIntShifted (k : ℕ) : List ℤ → List ℚ × List ℚ
  | [] => ([], [])
  | c :: cs =>
      let cur := uPowCoeffPair k
      let rest := extractIntShifted (k + 1) cs
      (addRatCoeffs (scaleRatCoeffs (c : ℚ) cur.1) rest.1,
       addRatCoeffs (scaleRatCoeffs (c : ℚ) cur.2) rest.2)

private lemma coeff_invSqrt_pow_mul_evalIntCoeffs (k : ℕ) (hk : 1 ≤ k) (a : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (invSqrtSeries ^ k * evalIntCoeffs invSqrtSeries a) =
      evalRatCoeffs (n : ℚ) (extractIntShifted k a).1 * (catalan n : ℚ) +
        evalRatCoeffs (n : ℚ) (extractIntShifted k a).2 * (4 : ℚ) ^ n := by
  induction a generalizing k with
  | nil =>
    simp [extractIntShifted, evalIntCoeffs, evalRatCoeffs]
  | cons c cs ih =>
    have hsplit : invSqrtSeries ^ k * evalIntCoeffs invSqrtSeries (c :: cs) =
        PowerSeries.C (c : ℚ) * invSqrtSeries ^ k +
          invSqrtSeries ^ (k + 1) * evalIntCoeffs invSqrtSeries cs := by
      rw [map_intCast]
      simp only [evalIntCoeffs, pow_succ]
      ring
    rw [hsplit, map_add, PowerSeries.coeff_C_mul, coeff_invSqrt_pow_eq k hk n,
      ih (k + 1) (by omega)]
    simp only [extractIntShifted, evalRatCoeffs_add, evalRatCoeffs_scale]
    ring

private def extractScaledPair (e : ℕ) (p : ℤ × List ℤ) : List ℚ × List ℚ :=
  let uPart := extractIntShifted 1 p.2
  let invScale : ℚ := 1 / (4 : ℚ) ^ e
  (scaleRatCoeffs invScale (addRatCoeffs [(p.1 : ℚ)] uPart.1),
   scaleRatCoeffs invScale uPart.2)

private lemma dyckAreaPowerSum_eq_of_intPair {r : ℕ} {p : ℤ × List ℤ}
    (hp : dyckIntPair r = p) (n : ℕ) :
    (dyckAreaPowerSum r n : ℚ) =
      evalRatCoeffs (n : ℚ) (extractScaledPair (pow4Exp r) p).1 * (catalan n : ℚ) +
        evalRatCoeffs (n : ℚ) (extractScaledPair (pow4Exp r) p).2 * (4 : ℚ) ^ n := by
  have hser := evalIntSeriesPair_dyckIntPair r
  rw [hp] at hser
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  have h4cast : ((4 : ℚ⟦X⟧) ^ pow4Exp r) = PowerSeries.C ((4 : ℚ) ^ pow4Exp r) := by
    rw [map_pow, map_ofNat]
  have hp1cast : (p.1 : ℚ⟦X⟧) = PowerSeries.C (p.1 : ℚ) :=
    (map_intCast (PowerSeries.C : ℚ →+* ℚ⟦X⟧) p.1).symm
  rw [h4cast, PowerSeries.coeff_C_mul, coeff_dyckAreaSeries, evalIntSeriesPair, hp1cast, map_add,
    PowerSeries.coeff_C_mul, coeff_catSeriesQ] at hcoeff
  have hu := coeff_invSqrt_pow_mul_evalIntCoeffs 1 (le_refl 1) p.2 n
  rw [pow_one] at hu
  rw [hu] at hcoeff
  have h4ne : (4 : ℚ) ^ pow4Exp r ≠ 0 := by positivity
  simp only [extractScaledPair, evalRatCoeffs_scale, evalRatCoeffs_add, evalRatCoeffs,
    mul_zero, add_zero]
  field_simp [h4ne]
  linarith

private noncomputable def coeffsToPoly : List ℚ → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * coeffsToPoly cs

private lemma eval_coeffsToPoly (a : List ℚ) (x : ℚ) :
    (coeffsToPoly a).eval x = evalRatCoeffs x a := by
  induction a with
  | nil => simp [coeffsToPoly, evalRatCoeffs]
  | cons c cs ih => simp [coeffsToPoly, evalRatCoeffs, ih]

/-! ### Fact 1: Polynomial-Catalan decomposition for all $r \in \mathbb{N}$ -/

/-- **Fact 1** (`main.tex`, lines 83–92): for every moment order `r : ℕ`, there exist rational
polynomials `P₁, P₂ : Polynomial ℚ` such that for all `n : ℕ`, the `r`-th Dyck area power sum
satisfies `(dyckAreaPowerSum r n : ℚ) = P₁.eval (n : ℚ) * (catalan n : ℚ) + P₂.eval (n : ℚ) *
(4 : ℚ) ^ n`. -/
theorem exists_poly_dyckAreaPowerSum (r : ℕ) :
    ∃ P₁ P₂ : Polynomial ℚ, ∀ n : ℕ,
      (dyckAreaPowerSum r n : ℚ) =
        P₁.eval (n : ℚ) * (catalan n : ℚ) + P₂.eval (n : ℚ) * (4 : ℚ) ^ n := by
  let polys := extractScaledPair (pow4Exp r) (dyckIntPair r)
  refine ⟨coeffsToPoly polys.1, coeffsToPoly polys.2, fun n ↦ ?_⟩
  rw [eval_coeffsToPoly, eval_coeffsToPoly]
  exact dyckAreaPowerSum_eq_of_intPair rfl n

/-! ### Explicit closed-form expressions for $C_1(n), C_2(n), C_3(n), C_4(n), C_5(n)$ -/

/-- Explicit Catalan/$4^n$ formula for the first Dyck area power sum $C_1(n)$. -/
theorem dyckAreaPowerSum_one_eq_catalan (n : ℕ) :
    (dyckAreaPowerSum 1 n : ℚ) = (-2 * (n : ℚ) - 1) * (catalan n : ℚ) + (4 : ℚ) ^ n := by
  have hp : dyckIntPair 1 = (4, [-8, 4, 0]) := by decide
  rw [dyckAreaPowerSum_eq_of_intPair hp n]
  simp only [pow4Exp, extractScaledPair, extractIntShifted, uPowCoeffPair, addRatCoeffs,
    scaleRatCoeffs, mulRatCoeffs, List.map, evalRatCoeffs, Int.cast_neg, Int.cast_ofNat,
    Int.cast_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- Explicit factorial/$4^n$ formula for the first Dyck area power sum $C_1(n)$
(`main.tex`, line 135). -/
theorem dyckAreaPowerSum_one_eq (n : ℕ) :
    (dyckAreaPowerSum 1 n : ℚ) =
      ((2 * n)! : ℚ) * (-2 * (n : ℚ) - 1) / ((n ! : ℚ) * ((n + 1)! : ℚ)) + (4 : ℚ) ^ n := by
  rw [dyckAreaPowerSum_one_eq_catalan, catalan_cast_eq_factorial_div]
  ring

/-- Explicit Catalan/$4^n$ formula for the second Dyck area power sum $C_2(n)$. -/
theorem dyckAreaPowerSum_two_eq_catalan (n : ℕ) :
    (dyckAreaPowerSum 2 n : ℚ) =
      ((10 / 3 : ℚ) * (n : ℚ) ^ 3 + 11 * (n : ℚ) ^ 2 + (26 / 3 : ℚ) * (n : ℚ) + 2) *
        (catalan n : ℚ) + (-4 * (n : ℚ) - 2) * (4 : ℚ) ^ n := by
  have hp : dyckIntPair 2 = (64, [-128, 128, 32, -256, 160, 0, 0]) := by decide
  rw [dyckAreaPowerSum_eq_of_intPair hp n]
  simp only [pow4Exp, extractScaledPair, extractIntShifted, uPowCoeffPair, addRatCoeffs,
    scaleRatCoeffs, mulRatCoeffs, List.map, evalRatCoeffs, Int.cast_neg, Int.cast_ofNat,
    Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Explicit factorial/$4^n$ formula for the second Dyck area power sum $C_2(n)$
(`main.tex`, line 139). -/
theorem dyckAreaPowerSum_two_eq (n : ℕ) :
    (dyckAreaPowerSum 2 n : ℚ) =
      ((2 * n)! : ℚ) *
          ((10 / 3 : ℚ) * (n : ℚ) ^ 3 + 11 * (n : ℚ) ^ 2 + (26 / 3 : ℚ) * (n : ℚ) + 2) /
        ((n ! : ℚ) * ((n + 1)! : ℚ)) +
      (4 : ℚ) ^ n * (-4 * (n : ℚ) - 2) := by
  rw [dyckAreaPowerSum_two_eq_catalan, catalan_cast_eq_factorial_div]
  ring

/-- Explicit Catalan/$4^n$ formula for the third Dyck area power sum $C_3(n)$. -/
theorem dyckAreaPowerSum_three_eq_catalan (n : ℕ) :
    (dyckAreaPowerSum 3 n : ℚ) =
      (-20 * (n : ℚ) ^ 4 - 60 * (n : ℚ) ^ 3 - 61 * (n : ℚ) ^ 2 - 26 * (n : ℚ) - 4) *
        (catalan n : ℚ) +
      ((15 / 4 : ℚ) * (n : ℚ) ^ 3 + (75 / 4 : ℚ) * (n : ℚ) ^ 2 +
        (33 / 2 : ℚ) * (n : ℚ) + 4) * (4 : ℚ) ^ n := by
  have hp : dyckIntPair 3 =
      (1024, [-2048, 2560, -3072, -13824, 38400, -7680, -38400, 23040, 0, 0, 0]) := by decide
  rw [dyckAreaPowerSum_eq_of_intPair hp n]
  simp only [pow4Exp, extractScaledPair, extractIntShifted, uPowCoeffPair, addRatCoeffs,
    scaleRatCoeffs, mulRatCoeffs, List.map, evalRatCoeffs, Int.cast_neg, Int.cast_ofNat,
    Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Explicit factorial/$4^n$ formula for the third Dyck area power sum $C_3(n)$
(`main.tex`, line 143). -/
theorem dyckAreaPowerSum_three_eq (n : ℕ) :
    (dyckAreaPowerSum 3 n : ℚ) =
      ((2 * n)! : ℚ) *
          (-20 * (n : ℚ) ^ 4 - 60 * (n : ℚ) ^ 3 - 61 * (n : ℚ) ^ 2 - 26 * (n : ℚ) - 4) /
        ((n ! : ℚ) * ((n + 1)! : ℚ)) +
      (4 : ℚ) ^ n *
        ((15 / 4 : ℚ) * (n : ℚ) ^ 3 + (75 / 4 : ℚ) * (n : ℚ) ^ 2 +
          (33 / 2 : ℚ) * (n : ℚ) + 4) := by
  rw [dyckAreaPowerSum_three_eq_catalan, catalan_cast_eq_factorial_div]
  ring

/-- Explicit Catalan/$4^n$ formula for the fourth Dyck area power sum $C_4(n)$. -/
theorem dyckAreaPowerSum_four_eq_catalan (n : ℕ) :
    (dyckAreaPowerSum 4 n : ℚ) =
      ((884 / 63 : ℚ) * (n : ℚ) ^ 6 + (4568 / 35 : ℚ) * (n : ℚ) ^ 5 +
        (108043 / 315 : ℚ) * (n : ℚ) ^ 4 + (14016 / 35 : ℚ) * (n : ℚ) ^ 3 +
        (74332 / 315 : ℚ) * (n : ℚ) ^ 2 + (2416 / 35 : ℚ) * (n : ℚ) + 8) *
        (catalan n : ℚ) +
      (-30 * (n : ℚ) ^ 4 - 101 * (n : ℚ) ^ 3 - 111 * (n : ℚ) ^ 2 - 50 * (n : ℚ) - 8) *
        (4 : ℚ) ^ n := by
  have hp : dyckIntPair 4 =
      (16384, [-32768, 32768, -212992, 425984, 3254272, -8355840, -3348480, 19562496,
        -6334464, -11796480, 6789120, 0, 0, 0, 0]) := by decide
  rw [dyckAreaPowerSum_eq_of_intPair hp n]
  simp only [pow4Exp, extractScaledPair, extractIntShifted, uPowCoeffPair, addRatCoeffs,
    scaleRatCoeffs, mulRatCoeffs, List.map, evalRatCoeffs, Int.cast_neg, Int.cast_ofNat,
    Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Explicit factorial/$4^n$ formula for the fourth Dyck area power sum $C_4(n)$
(`main.tex`, lines 147–151). -/
theorem dyckAreaPowerSum_four_eq (n : ℕ) :
    (dyckAreaPowerSum 4 n : ℚ) =
      ((2 * n)! : ℚ) *
          ((884 / 63 : ℚ) * (n : ℚ) ^ 6 + (4568 / 35 : ℚ) * (n : ℚ) ^ 5 +
            (108043 / 315 : ℚ) * (n : ℚ) ^ 4 + (14016 / 35 : ℚ) * (n : ℚ) ^ 3 +
            (74332 / 315 : ℚ) * (n : ℚ) ^ 2 + (2416 / 35 : ℚ) * (n : ℚ) + 8) /
        ((n ! : ℚ) * ((n + 1)! : ℚ)) +
      (4 : ℚ) ^ n *
        (-30 * (n : ℚ) ^ 4 - 101 * (n : ℚ) ^ 3 - 111 * (n : ℚ) ^ 2 - 50 * (n : ℚ) - 8) := by
  rw [dyckAreaPowerSum_four_eq_catalan, catalan_cast_eq_factorial_div]
  ring

/-- Explicit Catalan/$4^n$ formula for the fifth Dyck area power sum $C_5(n)$. -/
theorem dyckAreaPowerSum_five_eq_catalan (n : ℕ) :
    (dyckAreaPowerSum 5 n : ℚ) =
      (-(8840 / 63 : ℚ) * (n : ℚ) ^ 7 - (53044 / 63 : ℚ) * (n : ℚ) ^ 6 -
        (128174 / 63 : ℚ) * (n : ℚ) ^ 5 - (162091 / 63 : ℚ) * (n : ℚ) ^ 4 -
        (116888 / 63 : ℚ) * (n : ℚ) ^ 3 - (48520 / 63 : ℚ) * (n : ℚ) ^ 2 -
        (3608 / 21 : ℚ) * (n : ℚ) - 16) * (catalan n : ℚ) +
      ((565 / 32 : ℚ) * (n : ℚ) ^ 6 + (6495 / 32 : ℚ) * (n : ℚ) ^ 5 +
        (18485 / 32 : ℚ) * (n : ℚ) ^ 4 + (22825 / 32 : ℚ) * (n : ℚ) ^ 3 +
        (7035 / 16 : ℚ) * (n : ℚ) ^ 2 + (535 / 4 : ℚ) * (n : ℚ) + 16) * (4 : ℚ) ^ n := by
  have hp : dyckIntPair 5 =
      (262144, [-524288, 262144, 0, 84541440, -186777600, -1232732160, 3078389760,
        3067084800, -11041996800, 31457280, 14120878080, -5278924800, -5974425600,
        3332505600, 0, 0, 0, 0, 0]) := by decide
  rw [dyckAreaPowerSum_eq_of_intPair hp n]
  simp only [pow4Exp, extractScaledPair, extractIntShifted, uPowCoeffPair, addRatCoeffs,
    scaleRatCoeffs, mulRatCoeffs, List.map, evalRatCoeffs, Int.cast_neg, Int.cast_ofNat,
    Int.cast_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Explicit factorial/$4^n$ formula for the fifth Dyck area power sum $C_5(n)$
(`main.tex`, lines 155–159). -/
theorem dyckAreaPowerSum_five_eq (n : ℕ) :
    (dyckAreaPowerSum 5 n : ℚ) =
      ((2 * n)! : ℚ) *
          (-(8840 / 63 : ℚ) * (n : ℚ) ^ 7 - (53044 / 63 : ℚ) * (n : ℚ) ^ 6 -
            (128174 / 63 : ℚ) * (n : ℚ) ^ 5 - (162091 / 63 : ℚ) * (n : ℚ) ^ 4 -
            (116888 / 63 : ℚ) * (n : ℚ) ^ 3 - (48520 / 63 : ℚ) * (n : ℚ) ^ 2 -
            (3608 / 21 : ℚ) * (n : ℚ) - 16) /
        ((n ! : ℚ) * ((n + 1)! : ℚ)) +
      (4 : ℚ) ^ n *
        ((565 / 32 : ℚ) * (n : ℚ) ^ 6 + (6495 / 32 : ℚ) * (n : ℚ) ^ 5 +
          (18485 / 32 : ℚ) * (n : ℚ) ^ 4 + (22825 / 32 : ℚ) * (n : ℚ) ^ 3 +
          (7035 / 16 : ℚ) * (n : ℚ) ^ 2 + (535 / 4 : ℚ) * (n : ℚ) + 16) := by
  rw [dyckAreaPowerSum_five_eq_catalan, catalan_cast_eq_factorial_div]
  ring

end Papers.arxiv_2405_03079
