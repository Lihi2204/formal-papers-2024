module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11528.ZeroColumn
public import Papers.arxiv_2412_11528.ColumnsAndRecurrences
public import Papers.arxiv_2412_11528.ColumnRecurrences
public import Papers.arxiv_2412_11528.DiagonalClosedForm
public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import PaperLib.Combinatorics.Enumerative.RiordanArray.Basic

/-!
# Bivariate Generating Function, Riordan Subtriangle, and Diagonal Generating Function

This module formalizes the bivariate generating function `\eqref{wcgf}` (Section 1), the deferred
proof of `\eqref{dgf}` (Section 2.2, `Theorem dp`), and all Riordan-array results of Section 3 of
Hopkins and Tangboonduangjit (`arXiv:2412.11528`, under standard Lean axioms):

- **Bivariate GF `\eqref{wcgf}`**: `wRowPoly`, `bivariateWaterCellsGF`,
  `bivariateWaterCellsGF_cleared`, `bivariateWaterCellsGF_eq`, and `z = 1` specialization to
  `1 / (1 - q - q^2)` (`fib_succ_gf`, `bivariateWaterCellsGF_eval_one`,
  `bivariateWaterCellsGF_eval_one_mul`).
- **Riordan subtriangle `\eqref{w1+}`**: `waterCellRiordan`, `isNormalized_waterCellRiordan`,
  `waterCellRiordan_entry`, `waterCellRiordan_d_eq`, and `waterCellRiordan_h_rec` linked to
  `Theorem wc2` (`w_col_rec`, `w_col_rec_from_riordan`, `waterCellRiordan_h_rec_iff_wc2`).
- **Row sums `\eqref{wrs}` and `\eqref{w0gf}`**: `waterCellRiordan_rowSums_eq`,
  `waterCellRiordan_rowSums_cleared`, `waterCellRiordan_rowSums_gf`,
  `waterCellRiordan_rowSums_initial`, `wZero_gf_from_riordan`, and `hopTang_line573_typo_ne`.
- **Diagonal sums `\eqref{wrd}` and `\eqref{dgf}`**: `waterCellRiordan_diagSums_eq`,
  `waterCellRiordan_diagSums_cleared`, `waterCellRiordan_diagSums_gf`,
  `waterCellRiordan_diagSums_initial`, `d_gf_cleared`, `d_gf`, and `hopTang_line587_typo_ne`.

## Source correspondence

- `HopTang25.tex`: Section 1 (`lines 205–209`, `\eqref{wcgf}`),
  Section 2.2 (`lines 451–454`, `\eqref{dgf}`), and Section 3 (`lines 553–588`).

## Formalization Notes

- `HopTang25.tex:573`: prints `(1 - x - t^2)` instead of `(1 - t - t^2)` and writes
  `1 - t - t^3` in the numerator of `\eqref{w0gf}` instead of `1 - t + t^3`
  (`hopTang_line573_typo_ne`).
- `HopTang25.tex:587`: repeats the numerator typo `1 - t - t^3` when summing `\eqref{w0gf}` and
  `\eqref{wrd}` (`hopTang_line587_typo_ne`).
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics
open scoped PowerSeries

/-! ### 1. Bivariate Generating Function `\eqref{wcgf}` and `z = 1` Specialization -/

/-- No `{1, 2}`-composition of `n` has strictly more than `n` water cells, so `w(n, k) = 0`
whenever `n < k`. -/
theorem w_eq_zero_of_row_lt {n k : ℕ} (h : n < k) : w n k = 0 := by
  rw [w_def, Fintype.card_eq_zero_iff]
  refine ⟨fun c ↦ ?_⟩
  have hle : waterCells c.1.toComposition ≤ n := waterCells_le_sum c.1
  have hceq : waterCells c.1.toComposition = k := c.2
  omega

/-- Row polynomial `∑ k ≤ n, w(n, k) z^k` over a commutative ring `R`. -/
@[expose] noncomputable def wRowPoly (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (w n k : R) * Polynomial.X ^ k

/-- Unfolding formula for `wRowPoly`. -/
theorem wRowPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    wRowPoly R n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (w n k : R) * Polynomial.X ^ k :=
  rfl

/-- The `k`-th coefficient of `wRowPoly R n` equals `(w n k : R)`. -/
@[simp]
theorem coeff_wRowPoly (R : Type*) [CommRing R] (n k : ℕ) :
    (wRowPoly R n).coeff k = (w n k : R) := by
  rw [wRowPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
      (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))))]
    simp
  · rw [w_eq_zero_of_row_lt (Nat.lt_of_not_ge hkn), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [ite_eq_right_iff]; intro hkj; subst hkj; exact absurd (Finset.mem_range.mp hj) (by omega)

/-- Evaluating `wRowPoly R n` at `1` yields the row sum `(Nat.fib (n + 1) : R)`. -/
@[simp]
theorem eval_one_wRowPoly (R : Type*) [CommRing R] (n : ℕ) :
    (wRowPoly R n).eval 1 = (Nat.fib (n + 1) : R) := by
  rw [wRowPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, ← Nat.cast_sum, sum_w_row]

/-- Bivariate generating function `∑_{n, k ≥ 0} w(n, k) q^n z^k` viewed in `(Polynomial R)⟦X⟧`,
with `q = PowerSeries.X` and `z = PowerSeries.C Polynomial.X`. -/
@[expose] noncomputable def bivariateWaterCellsGF (R : Type*) [CommRing R] :
    (Polynomial R)⟦X⟧ :=
  PowerSeries.mk (wRowPoly R)

/-- Unfolding formula for `bivariateWaterCellsGF`. -/
theorem bivariateWaterCellsGF_def (R : Type*) [CommRing R] :
    bivariateWaterCellsGF R = PowerSeries.mk (wRowPoly R) :=
  rfl

/-- The `n`-th `q`-coefficient of `bivariateWaterCellsGF R` is `wRowPoly R n`. -/
@[simp]
theorem coeff_bivariateWaterCellsGF (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (bivariateWaterCellsGF R) = wRowPoly R n := by
  rw [bivariateWaterCellsGF_def, PowerSeries.coeff_mk]

private lemma coeff_coeff_bivariate_mul_map (R : Type*) [CommRing R] (A : R⟦X⟧) (n k : ℕ) :
    ((PowerSeries.coeff n
        (bivariateWaterCellsGF R * PowerSeries.map (Polynomial.C : R →+* Polynomial R) A)).coeff
        k) =
      PowerSeries.coeff n ((PowerSeries.mk fun m ↦ (w m k : R)) * A) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.lcoeff_apply, coeff_bivariateWaterCellsGF, PowerSeries.coeff_map,
    Polynomial.coeff_mul_C, coeff_wRowPoly, PowerSeries.coeff_mk]

private lemma coeff_coeff_bivariate_mul_z_map (R : Type*) [CommRing R] (B : R⟦X⟧) (n k : ℕ) :
    ((PowerSeries.coeff n
        (bivariateWaterCellsGF R *
          (PowerSeries.C Polynomial.X *
            PowerSeries.map (Polynomial.C : R →+* Polynomial R) B))).coeff k) =
      match k with
      | 0 => 0
      | m + 1 => PowerSeries.coeff n ((PowerSeries.mk fun i ↦ (w i m : R)) * B) := by
  rw [← mul_assoc, mul_comm (bivariateWaterCellsGF R) (PowerSeries.C Polynomial.X), mul_assoc,
    PowerSeries.coeff_C_mul]
  cases k with
  | zero => rw [Polynomial.coeff_X_mul_zero]
  | succ m => rw [Polynomial.coeff_X_mul, coeff_coeff_bivariate_mul_map]

private lemma one_sub_X_sq_unit_cancel (R : Type*) [CommRing R] {φ ψ : R⟦X⟧} (m : ℕ)
    (h : φ * (1 - PowerSeries.X ^ 2) ^ m = ψ * (1 - PowerSeries.X ^ 2) ^ m) : φ = ψ := by
  let u2 : R⟦X⟧ˣ := PowerSeries.oneSubXPowUnit R 2 (by decide)
  rw [show (1 - PowerSeries.X ^ 2 : R⟦X⟧) ^ m = ((u2 ^ m : R⟦X⟧ˣ) : R⟦X⟧) by simp [u2]] at h
  exact (u2 ^ m).isUnit.mul_right_cancel h

/-- Denominator-cleared bivariate generating function `\eqref{wcgf}` over any commutative ring `R`:
with `q = PowerSeries.X` and `z = PowerSeries.C Polynomial.X`,
`(∑ w(n, k) q^n z^k) * ((1 - q)^2 * (1 - z * q - q^2)) = (1 - q) * (1 - z * q - q^2) +
q^2 * (1 - z * q)`. -/
theorem bivariateWaterCellsGF_cleared (R : Type*) [CommRing R] :
    bivariateWaterCellsGF R *
        ((1 - PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2)) =
      (1 - PowerSeries.X) *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2) +
        PowerSeries.X ^ 2 * (1 - PowerSeries.C Polynomial.X * PowerSeries.X) := by
  let emb : R⟦X⟧ →+* (Polynomial R)⟦X⟧ := PowerSeries.map (Polynomial.C : R →+* Polynomial R)
  let A : R⟦X⟧ := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
  let B : R⟦X⟧ := PowerSeries.X * (1 - PowerSeries.X) ^ 2
  let P₀ : R⟦X⟧ := 1 - PowerSeries.X + PowerSeries.X ^ 3
  let P₁ : R⟦X⟧ := PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hden :
      ((1 - PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2) :
          (Polynomial R)⟦X⟧) = emb A - PowerSeries.C Polynomial.X * emb B := by
    dsimp [emb, A, B]; simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X]; ring
  have hrhs :
      ((1 - PowerSeries.X) *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.X ^ 2) +
          PowerSeries.X ^ 2 * (1 - PowerSeries.C Polynomial.X * PowerSeries.X) :
          (Polynomial R)⟦X⟧) = emb P₀ - PowerSeries.C Polynomial.X * emb P₁ := by
    dsimp [emb, P₀, P₁]; simp only [map_add, map_sub, map_one, map_pow, PowerSeries.map_X]; ring
  have hcol1 : (PowerSeries.mk fun n ↦ (w n 1 : R)) * A -
      (PowerSeries.mk fun n ↦ (w n 0 : R)) * B = -P₁ := by
    refine one_sub_X_sq_unit_cancel R 1 ?_
    rw [pow_one, sub_mul, mul_assoc, show A * (1 - PowerSeries.X ^ 2) =
        (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (1 + 1) from by dsimp [A]; ring,
      wCol_gf_cleared R 1 le_rfl, mul_assoc, show B * (1 - PowerSeries.X ^ 2) =
        PowerSeries.X * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) from by
        dsimp [B]; ring,
      ← mul_assoc, mul_comm (PowerSeries.mk _) PowerSeries.X, mul_assoc, wZero_gf_cleared R]
    dsimp [P₁]; ring
  have hcol_ge : ∀ m : ℕ,
      (PowerSeries.mk fun n ↦ (w n (m + 2) : R)) * A -
        (PowerSeries.mk fun n ↦ (w n (m + 1) : R)) * B = 0 := by
    intro m
    refine one_sub_X_sq_unit_cancel R (m + 2) ?_
    rw [sub_mul, zero_mul, mul_assoc, show A * (1 - PowerSeries.X ^ 2) ^ (m + 2) =
        (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (m + 2 + 1) from by dsimp [A]; ring,
      wCol_gf_cleared R (m + 2) (by omega), mul_assoc, show B * (1 - PowerSeries.X ^ 2) ^ (m + 2) =
        PowerSeries.X * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (m + 1 + 1)) from by
        dsimp [B]; ring,
      ← mul_assoc, mul_comm (PowerSeries.mk _) PowerSeries.X, mul_assoc,
      wCol_gf_cleared R (m + 1) (by omega), ← pow_succ', sub_self]
  rw [hden, hrhs]
  ext n k
  rw [mul_sub, map_sub, Polynomial.coeff_sub, map_sub, Polynomial.coeff_sub,
    coeff_coeff_bivariate_mul_map, coeff_coeff_bivariate_mul_z_map,
    PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  rcases k with _ | _ | m
  · simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, sub_zero]
    rw [show A = (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) from rfl, wZero_gf_cleared R]
  · simp only [Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
    rw [← map_sub, hcol1, map_neg, zero_sub]
  · simp only [Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, sub_self]
    rw [← map_sub, hcol_ge m, map_zero]

/-- Explicit unit-inverse form of `\eqref{wcgf}` over any commutative ring `R`:
`∑ w(n, k) q^n z^k = (1 - q)⁻¹ + q^2 (1 - z * q) * (1 - q)⁻² * (1 - z * q - q^2)⁻¹`. -/
theorem bivariateWaterCellsGF_eq (R : Type*) [CommRing R] :
    let q : (Polynomial R)⟦X⟧ := PowerSeries.X
    let z : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X
    let u1 : (Polynomial R)⟦X⟧ˣ := PowerSeries.oneSubXPowUnit (Polynomial R) 1 one_ne_zero
    let uFib : (Polynomial R)⟦X⟧ˣ :=
      (show IsUnit (1 - z * q - q ^ 2) from
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [q, z])).unit
    bivariateWaterCellsGF R =
      ((u1⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) +
        q ^ 2 * (1 - z * q) *
          (((u1⁻¹ ^ 2 * uFib⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) := by
  intro q z u1 uFib
  have hu1 : (u1 : (Polynomial R)⟦X⟧) = 1 - q := by simp [u1, q]
  have huFib : (uFib : (Polynomial R)⟦X⟧) = 1 - z * q - q ^ 2 := IsUnit.unit_spec _
  have hcl : bivariateWaterCellsGF R * ((u1 ^ 2 * uFib : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) =
      (u1 : (Polynomial R)⟦X⟧) * (uFib : (Polynomial R)⟦X⟧) + q ^ 2 * (1 - z * q) := by
    simpa [q, z, hu1, huFib, Units.val_mul, Units.val_pow_eq_pow_val] using
      bivariateWaterCellsGF_cleared R
  have hmul := congrArg (· * (((u1⁻¹ ^ 2 * uFib⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧))) hcl
  have hinv : (u1 ^ 2 * uFib : (Polynomial R)⟦X⟧ˣ) * (u1⁻¹ ^ 2 * uFib⁻¹) = 1 := by
    calc (u1 ^ 2 * uFib) * (u1⁻¹ ^ 2 * uFib⁻¹)
        = (u1 ^ 2 * u1⁻¹ ^ 2) * (uFib * uFib⁻¹) := by ac_rfl
      _ = 1 := by simp
  have hterm1 : ((u1 : (Polynomial R)⟦X⟧) * (uFib : (Polynomial R)⟦X⟧)) *
      (((u1⁻¹ ^ 2 * uFib⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧)) =
      ((u1⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1
    calc (u1 * uFib) * (u1⁻¹ ^ 2 * uFib⁻¹)
        = (u1 * u1⁻¹) * u1⁻¹ * (uFib * uFib⁻¹) := by rw [pow_two]; ac_rfl
      _ = u1⁻¹ := by simp
  rwa [mul_assoc, ← Units.val_mul, hinv, Units.val_one, mul_one, add_mul, hterm1] at hmul

/-- Generating function for shifted Fibonacci numbers `F_{n+1}` over any commutative ring `R`:
`(∑ n, F_{n+1} X^n) * (1 - X - X^2) = 1`. -/
theorem fib_succ_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
  let F : R⟦X⟧ := PowerSeries.mk fun n ↦ (Nat.fib (n + 1) : R)
  change F * (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1
  rw [show F * (1 - PowerSeries.X - PowerSeries.X ^ 2) =
    F - PowerSeries.X * F - PowerSeries.X ^ 2 * F from by ring]
  ext n
  rcases n with _ | _ | m
  · simp [F]
  · simp only [map_sub, F, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    simp [Nat.fib_two, Nat.fib_one]
  · simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
      Nat.le_add_left, ↓reduceIte, PowerSeries.coeff_one, F, PowerSeries.coeff_mk]
    rw [show m + 2 - 2 = m by omega, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    have hfib : (Nat.fib (m + 3) : R) = (Nat.fib (m + 2) : R) + (Nat.fib (m + 1) : R) := by
      rw [← Nat.cast_add, Nat.fib_add_two, add_comm]
    rw [show m + 2 + 1 = m + 3 by omega, hfib]; ring

/-- Setting `z = 1` in `bivariateWaterCellsGF R` yields the shifted Fibonacci generating series
`∑ n, F_{n+1} q^n` (`HopTang25.tex:209`). -/
theorem bivariateWaterCellsGF_eval_one (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom 1) (bivariateWaterCellsGF R) =
      PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : R)) := by
  ext n; rw [PowerSeries.coeff_map, coeff_bivariateWaterCellsGF, Polynomial.coe_evalRingHom,
    eval_one_wRowPoly, PowerSeries.coeff_mk]

/-- Evaluating `\eqref{wcgf}` at `z = 1` produces the Fibonacci denominator identity
`(eval_{z=1} ∑ w(n, k) q^n z^k) * (1 - q - q^2) = 1`. -/
theorem bivariateWaterCellsGF_eval_one_mul (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom 1) (bivariateWaterCellsGF R) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
  rw [bivariateWaterCellsGF_eval_one, fib_succ_gf]

/-! ### 2. Section 3 Riordan Array Subtriangle `\eqref{w1+}` -/

private lemma constantCoeff_inv_oneSubXPowUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    PowerSeries.constantCoeff
        (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  have hmul : (((PowerSeries.oneSubXPowUnit R m hm : R⟦X⟧ˣ) : R⟦X⟧)) *
      (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, PowerSeries.val_oneSubXPowUnit] at hc
  rwa [show PowerSeries.constantCoeff (1 - PowerSeries.X ^ m : R⟦X⟧) = 1 by simp [hm],
    one_mul] at hc

private lemma one_sub_X_sq_mul_inv (R : Type*) [CommRing R] :
    (1 - PowerSeries.X ^ 2 : R⟦X⟧) *
        (((PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  rw [← PowerSeries.val_oneSubXPowUnit 2 (by decide), ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

/-- The Section 3 Riordan array `\eqref{w1+}` for compositions with positive water-cell count:
`(d(t), h(t)) = (1 / ((1 - t)^2 (1 - t^2)^2), 1 / (1 - t^2))`, represented in `RiordanArray R`
as `(g, f) = (d(X), X * h(X))`. -/
@[expose] noncomputable def waterCellRiordan (R : Type*) [CommRing R] : RiordanArray R where
  g := (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
    (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ ^ 2 : R⟦X⟧ˣ) : R⟦X⟧)
  f := PowerSeries.X * (((PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  isUnit_constantCoeff_g := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
      constantCoeff_inv_oneSubXPowUnit, one_pow, mul_one]
    exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv_oneSubXPowUnit]
    exact isUnit_one

/-- Unfolding formula for `waterCellRiordan`. -/
theorem waterCellRiordan_def (R : Type*) [CommRing R] :
    waterCellRiordan R =
      { g := (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
          (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ ^ 2 : R⟦X⟧ˣ) : R⟦X⟧)
        f := PowerSeries.X * (((PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
        isUnit_constantCoeff_g := (waterCellRiordan R).isUnit_constantCoeff_g
        constantCoeff_f := (waterCellRiordan R).constantCoeff_f
        isUnit_coeff_one_f := (waterCellRiordan R).isUnit_coeff_one_f } :=
  rfl

/-- Column-`0` generating series `d(t) = (1 - t)^{-2} (1 - t^2)^{-2}` of `waterCellRiordan R`. -/
@[simp]
theorem waterCellRiordan_g (R : Type*) [CommRing R] :
    (waterCellRiordan R).g =
      (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
        (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ ^ 2 : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

/-- Multiplier series `f(t) = t * h(t) = t * (1 - t^2)^{-1}` of `waterCellRiordan R`. -/
@[simp]
theorem waterCellRiordan_f (R : Type*) [CommRing R] :
    (waterCellRiordan R).f =
      PowerSeries.X * (((PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

/-- The water-cell Riordan array is normalized (`g(0) = 1`). -/
theorem isNormalized_waterCellRiordan (R : Type*) [CommRing R] :
    (waterCellRiordan R).IsNormalized := by
  rw [RiordanArray.isNormalized_iff, waterCellRiordan_g]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    constantCoeff_inv_oneSubXPowUnit, one_pow, mul_one]

/-- Every entry of `waterCellRiordan R` equals the corresponding positive-water-cell count:
`(waterCellRiordan R).entry r j = (w (r + 5) (j + 1) : R)` (`HopTang25.tex:559–563`). -/
theorem waterCellRiordan_entry (R : Type*) [CommRing R] (r j : ℕ) :
    (waterCellRiordan R).entry r j = (w (r + 5) (j + 1) : R) := by
  let u1 := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
  let u2 := PowerSeries.oneSubXPowUnit R 2 (by decide)
  have hpow : (waterCellRiordan R).g * (waterCellRiordan R).f ^ j =
      PowerSeries.X ^ j * ((u1⁻¹ ^ 2 * u2⁻¹ ^ (j + 2) : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [waterCellRiordan_g, waterCellRiordan_f, mul_pow]
    change (((u1⁻¹ ^ 2 * u2⁻¹ ^ 2 : R⟦X⟧ˣ) : R⟦X⟧)) *
        (PowerSeries.X ^ j * (((u2⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ j)) =
      PowerSeries.X ^ j * ((u1⁻¹ ^ 2 * u2⁻¹ ^ (j + 2) : R⟦X⟧ˣ) : R⟦X⟧)
    rw [← Units.val_pow_eq_pow_val, mul_left_comm, ← Units.val_mul]
    congr 2; rw [mul_assoc, ← pow_add, add_comm 2 j]
  have hcol := congrArg (PowerSeries.coeff (r + 5)) (wCol_gf R (j + 1) (Nat.succ_pos j))
  rw [PowerSeries.coeff_mk, show j + 1 + 4 = 5 + j by omega, pow_add, mul_assoc,
    PowerSeries.coeff_X_pow_mul'] at hcol
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hcol
  rw [RiordanArray.entry_def, hpow, ← hcol]

/-- Verification of `d(t)` (`HopTang25.tex:563`): `(waterCellRiordan R).g` equals the `k = 1`
column generating series shifted down by `t^5`. -/
theorem waterCellRiordan_d_eq (R : Type*) [CommRing R] :
    (waterCellRiordan R).g = PowerSeries.mk (fun r ↦ (w (r + 5) 1 : R)) ∧
      PowerSeries.X ^ 5 * (waterCellRiordan R).g = PowerSeries.mk (fun n ↦ (w n 1 : R)) := by
  have hg : (waterCellRiordan R).g = PowerSeries.mk (fun r ↦ (w (r + 5) 1 : R)) := by
    ext r; rw [PowerSeries.coeff_mk, ← waterCellRiordan_entry R r 0,
      RiordanArray.entry_def, pow_zero, mul_one]
  refine ⟨hg, ?_⟩
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hn : 5 ≤ n
  · simp only [hn, ↓reduceIte, hg, PowerSeries.coeff_mk, Nat.sub_add_cancel hn]
  · simp only [hn, ↓reduceIte]; rw [w_eq_zero_of_lt (k := 1) le_rfl (by omega), Nat.cast_zero]

/-- Verification of `h(t) = 1 / (1 - t^2)` (`HopTang25.tex:563`): the Riordan multiplier equation
`(1 - X^2) * f = X` yields the two-term vertical recurrence matching `Theorem wc2` (`w_col_rec`)
for `n = r + 7` and `k = j + 2`. -/
theorem waterCellRiordan_h_rec (R : Type*) [CommRing R] (r j : ℕ) :
    (waterCellRiordan R).entry (r + 2) (j + 1) =
      (waterCellRiordan R).entry (r + 1) j + (waterCellRiordan R).entry r (j + 1) := by
  have hf_rel : (1 - PowerSeries.X ^ 2) * (waterCellRiordan R).f = PowerSeries.X := by
    rw [waterCellRiordan_f, mul_left_comm, one_sub_X_sq_mul_inv, mul_one]
  have hf_eq : (waterCellRiordan R).f =
      PowerSeries.X + PowerSeries.X ^ 2 * (waterCellRiordan R).f := by linear_combination hf_rel
  have hgf : (waterCellRiordan R).g * (waterCellRiordan R).f ^ (j + 1) =
      PowerSeries.X * ((waterCellRiordan R).g * (waterCellRiordan R).f ^ j) +
        PowerSeries.X ^ 2 * ((waterCellRiordan R).g * (waterCellRiordan R).f ^ (j + 1)) := by
    rw [pow_succ']
    nth_rw 1 [hf_eq]
    rw [pow_succ']
    ring
  rw [RiordanArray.entry_def, hgf, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul']
  simp [RiordanArray.entry_def]

/-- Link between `waterCellRiordan_h_rec` and `Theorem wc2` (`w_col_rec`) at `n = r + 7`,
`k = j + 2`. -/
theorem w_col_rec_from_riordan (r j : ℕ) :
    w (r + 7) (j + 2) = w (r + 6) (j + 1) + w (r + 5) (j + 2) := by
  have h1 := waterCellRiordan_h_rec ℤ r j
  rw [waterCellRiordan_entry, waterCellRiordan_entry, waterCellRiordan_entry] at h1
  exact_mod_cast h1

/-- Equivalence between the Riordan `h(t)` vertical recurrence on `waterCellRiordan ℤ` and
`Theorem wc2` (`w_col_rec`) for `n ≥ 7`, together with the `n = 6` boundary identity
`entry 1 (j + 1) = entry 0 j` from `w_col_rec`. -/
theorem waterCellRiordan_h_rec_iff_wc2 :
    ((∀ r j : ℕ, (waterCellRiordan ℤ).entry (r + 2) (j + 1) =
        (waterCellRiordan ℤ).entry (r + 1) j + (waterCellRiordan ℤ).entry r (j + 1)) ↔
      (∀ n k : ℕ, 2 ≤ k → 7 ≤ n → w n k = w (n - 1) (k - 1) + w (n - 2) k)) ∧
      (∀ (R : Type*) [CommRing R] (j : ℕ),
        (waterCellRiordan R).entry 1 (j + 1) = (waterCellRiordan R).entry 0 j) := by
  refine ⟨⟨fun h n k hk hn ↦ ?_, fun h r j ↦ ?_⟩, fun R _ j ↦ ?_⟩
  · have h1 := h (n - 7) (k - 2)
    rw [waterCellRiordan_entry, waterCellRiordan_entry, waterCellRiordan_entry,
      show n - 7 + 2 + 5 = n by omega, show k - 2 + 1 + 1 = k by omega,
      show n - 7 + 1 + 5 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega,
      show n - 7 + 5 = n - 2 by omega] at h1
    exact_mod_cast h1
  · have h1 := h (r + 7) (j + 2) (by omega) (by omega)
    rw [waterCellRiordan_entry, waterCellRiordan_entry, waterCellRiordan_entry]
    exact_mod_cast h1
  · rw [waterCellRiordan_entry, waterCellRiordan_entry,
      w_col_rec (by omega : 2 ≤ j + 2) (by omega : 6 ≤ 6),
      w_eq_zero_of_lt (by omega : 1 ≤ j + 2) (by omega : 4 < (j + 2) + 4), add_zero]
    rfl

/-! ### 3. Row Sums `\eqref{wrs}` and Re-derivation of `\eqref{w0gf}` -/

private lemma subst_one_sub_mul_invOneSubX {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.HasSubst f) :
    (1 - f) * (Combinatorics.invOneSubX R).subst f = 1 := by
  have h1 := congrArg (PowerSeries.subst f) (Combinatorics.one_sub_X_mul_invOneSubX R)
  rw [PowerSeries.subst_mul hf, PowerSeries.subst_sub hf, ← PowerSeries.coe_substAlgHom hf,
    map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hf] at h1
  exact h1

private lemma waterCellRiordan_g_mul_den (R : Type*) [CommRing R] :
    (waterCellRiordan R).g * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2) = 1 := by
  let u1 := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
  let u2 := PowerSeries.oneSubXPowUnit R 2 (by decide)
  rw [waterCellRiordan_g,
    show (1 - PowerSeries.X : R⟦X⟧) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2 =
      ((u1 ^ 2 * u2 ^ 2 : R⟦X⟧ˣ) : R⟦X⟧) from by simp [u1, u2], ← Units.val_mul]
  have hunit : (u1⁻¹ ^ 2 * u2⁻¹ ^ 2 : R⟦X⟧ˣ) * (u1 ^ 2 * u2 ^ 2) = 1 := by
    calc (u1⁻¹ ^ 2 * u2⁻¹ ^ 2) * (u1 ^ 2 * u2 ^ 2)
        = (u1⁻¹ ^ 2 * u1 ^ 2) * (u2⁻¹ ^ 2 * u2 ^ 2) := by ac_rfl
      _ = 1 := by simp
  rw [hunit, Units.val_one]

private lemma coeff_mul_C_mul_X_pow {R : Type*} [CommRing R] (S : R⟦X⟧) (c : R) (k n : ℕ) :
    PowerSeries.coeff n (S * (PowerSeries.C c * PowerSeries.X ^ k)) =
      if k ≤ n then c * PowerSeries.coeff (n - k) S else 0 := by
  rw [mul_left_comm, mul_comm S (PowerSeries.X ^ k), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma eq_of_mul_unit_inv {R : Type*} [CommRing R] {S : R⟦X⟧} {u v : R⟦X⟧ˣ}
    (h : S * (u : R⟦X⟧) = 1) (huv : u * v = 1) : S = (v : R⟦X⟧) := by
  have hmul := congrArg (· * (v : R⟦X⟧)) h
  rwa [mul_assoc, ← Units.val_mul, huv, Units.val_one, mul_one, one_mul] at hmul

private lemma coeff_mul_deg6_eq {R : Type*} [CommRing R] (S : R⟦X⟧) (a b c d e f : R) (n : ℕ) :
    PowerSeries.coeff n (S * (1 + PowerSeries.C a * PowerSeries.X ^ 1 +
        PowerSeries.C b * PowerSeries.X ^ 2 + PowerSeries.C c * PowerSeries.X ^ 3 +
        PowerSeries.C d * PowerSeries.X ^ 4 + PowerSeries.C e * PowerSeries.X ^ 5 +
        PowerSeries.C f * PowerSeries.X ^ 6)) =
      PowerSeries.coeff n S +
      (if 1 ≤ n then a * PowerSeries.coeff (n - 1) S else 0) +
      (if 2 ≤ n then b * PowerSeries.coeff (n - 2) S else 0) +
      (if 3 ≤ n then c * PowerSeries.coeff (n - 3) S else 0) +
      (if 4 ≤ n then d * PowerSeries.coeff (n - 4) S else 0) +
      (if 5 ≤ n then e * PowerSeries.coeff (n - 5) S else 0) +
      (if 6 ≤ n then f * PowerSeries.coeff (n - 6) S else 0) := by
  simp only [mul_add, mul_one, map_add, coeff_mul_C_mul_X_pow]

private lemma initial_nine_of_mul_deg6 {R : Type*} [CommRing R] (S : R⟦X⟧)
    (a b c d e f v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℤ)
    (hS : S * (1 + PowerSeries.C (a : R) * PowerSeries.X ^ 1 +
        PowerSeries.C (b : R) * PowerSeries.X ^ 2 + PowerSeries.C (c : R) * PowerSeries.X ^ 3 +
        PowerSeries.C (d : R) * PowerSeries.X ^ 4 + PowerSeries.C (e : R) * PowerSeries.X ^ 5 +
        PowerSeries.C (f : R) * PowerSeries.X ^ 6) = 1)
    (hv0 : v0 = 1) (hv1 : v1 + a * v0 = 0) (hv2 : v2 + a * v1 + b * v0 = 0)
    (hv3 : v3 + a * v2 + b * v1 + c * v0 = 0) (hv4 : v4 + a * v3 + b * v2 + c * v1 + d * v0 = 0)
    (hv5 : v5 + a * v4 + b * v3 + c * v2 + d * v1 + e * v0 = 0)
    (hv6 : v6 + a * v5 + b * v4 + c * v3 + d * v2 + e * v1 + f * v0 = 0)
    (hv7 : v7 + a * v6 + b * v5 + c * v4 + d * v3 + e * v2 + f * v1 = 0)
    (hv8 : v8 + a * v7 + b * v6 + c * v5 + d * v4 + e * v3 + f * v2 = 0) :
    (List.range 9).map (fun r ↦ PowerSeries.coeff r S) =
      ([v0, v1, v2, v3, v4, v5, v6, v7, v8].map Int.cast : List R) := by
  have hc (n : ℕ) : PowerSeries.coeff n S +
      (if 1 ≤ n then (a : R) * PowerSeries.coeff (n - 1) S else 0) +
      (if 2 ≤ n then (b : R) * PowerSeries.coeff (n - 2) S else 0) +
      (if 3 ≤ n then (c : R) * PowerSeries.coeff (n - 3) S else 0) +
      (if 4 ≤ n then (d : R) * PowerSeries.coeff (n - 4) S else 0) +
      (if 5 ≤ n then (e : R) * PowerSeries.coeff (n - 5) S else 0) +
      (if 6 ≤ n then (f : R) * PowerSeries.coeff (n - 6) S else 0) = if n = 0 then 1 else 0 := by
    rw [← coeff_mul_deg6_eq, hS, PowerSeries.coeff_one]
  have hc0 : PowerSeries.constantCoeff S = (v0 : R) := by
    have h := hc 0; norm_num at h; rw [h, hv0, Int.cast_one]
  have h0 : PowerSeries.coeff 0 S = (v0 : R) := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 : PowerSeries.coeff 1 S = (v1 : R) := by
    have h := hc 1; norm_num at h; rw [hc0] at h
    have hz := congrArg (Int.cast : ℤ → R) hv1; push_cast at hz; linear_combination h - hz
  have h2 : PowerSeries.coeff 2 S = (v2 : R) := by
    have h := hc 2; norm_num at h; rw [hc0, h1] at h
    have hz := congrArg (Int.cast : ℤ → R) hv2; push_cast at hz; linear_combination h - hz
  have h3 : PowerSeries.coeff 3 S = (v3 : R) := by
    have h := hc 3; norm_num at h; rw [hc0, h1, h2] at h
    have hz := congrArg (Int.cast : ℤ → R) hv3; push_cast at hz; linear_combination h - hz
  have h4 : PowerSeries.coeff 4 S = (v4 : R) := by
    have h := hc 4; norm_num at h; rw [hc0, h1, h2, h3] at h
    have hz := congrArg (Int.cast : ℤ → R) hv4; push_cast at hz; linear_combination h - hz
  have h5 : PowerSeries.coeff 5 S = (v5 : R) := by
    have h := hc 5; norm_num at h; rw [hc0, h1, h2, h3, h4] at h
    have hz := congrArg (Int.cast : ℤ → R) hv5; push_cast at hz; linear_combination h - hz
  have h6 : PowerSeries.coeff 6 S = (v6 : R) := by
    have h := hc 6; norm_num at h; rw [hc0, h1, h2, h3, h4, h5] at h
    have hz := congrArg (Int.cast : ℤ → R) hv6; push_cast at hz; linear_combination h - hz
  have h7 : PowerSeries.coeff 7 S = (v7 : R) := by
    have h := hc 7; norm_num at h; rw [h1, h2, h3, h4, h5, h6] at h
    have hz := congrArg (Int.cast : ℤ → R) hv7; push_cast at hz; linear_combination h - hz
  have h8 : PowerSeries.coeff 8 S = (v8 : R) := by
    have h := hc 8; norm_num at h; rw [h2, h3, h4, h5, h6, h7] at h
    have hz := congrArg (Int.cast : ℤ → R) hv8; push_cast at hz; linear_combination h - hz
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- FTRA row-sum generating function of `waterCellRiordan R`:
`∑ r, (∑ j ≤ r, entry r j) X^r = g * (1 - X)⁻¹(f)` (`HopTang25.tex:564`). -/
theorem waterCellRiordan_rowSums_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j) =
      (waterCellRiordan R).g * (Combinatorics.invOneSubX R).subst (waterCellRiordan R).f := by
  have hftra := (waterCellRiordan R).mk_ltMulVec_toMatrix (Combinatorics.invOneSubX R)
  convert hftra using 2; ext r; simp [Matrix.ltMulVec_apply]

/-- Denominator-cleared row-sum generating function `\eqref{wrs}`:
`(∑ r, rowSum(r) X^r) * ((1 - X)^2 * (1 - X^2) * (1 - X - X^2)) = 1`. -/
theorem waterCellRiordan_rowSums_cleared (R : Type*) [CommRing R] :
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j) *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
          (1 - PowerSeries.X - PowerSeries.X ^ 2)) = 1 := by
  let D := waterCellRiordan R
  have hf_den : (1 - PowerSeries.X ^ 2) * (1 - D.f) = 1 - PowerSeries.X - PowerSeries.X ^ 2 := by
    change (1 - PowerSeries.X ^ 2) * (1 - (waterCellRiordan R).f) = _
    rw [waterCellRiordan_f, mul_sub, mul_one, mul_left_comm (1 - PowerSeries.X ^ 2) PowerSeries.X,
      one_sub_X_sq_mul_inv, mul_one]; ring
  rw [waterCellRiordan_rowSums_eq, show (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
    (1 - PowerSeries.X - PowerSeries.X ^ 2) =
    ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2) * (1 - D.f) by rw [← hf_den]; ring]
  change (D.g * (Combinatorics.invOneSubX R).subst D.f) * _ = 1
  rw [show (D.g * (Combinatorics.invOneSubX R).subst D.f) *
      (((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2) * (1 - D.f)) =
      (D.g * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2)) *
        ((1 - D.f) * (Combinatorics.invOneSubX R).subst D.f) from by ring,
    waterCellRiordan_g_mul_den R, subst_one_sub_mul_invOneSubX D.hasSubst_f, mul_one]

/-- Explicit unit-inverse form of `\eqref{wrs}`:
`∑ r, rowSum(r) X^r = ((1 - X)^2 (1 - X^2) (1 - X - X^2))⁻¹`. -/
theorem waterCellRiordan_rowSums_gf (R : Type*) [CommRing R] :
    let u1 : R⟦X⟧ˣ := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
    let u2 : R⟦X⟧ˣ := PowerSeries.oneSubXPowUnit R 2 (by decide)
    let uFib : R⟦X⟧ˣ :=
      (show IsUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : R⟦X⟧) from
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).unit
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j) =
      (((u1⁻¹ ^ 2 * u2⁻¹ * uFib⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  intro u1 u2 uFib
  refine eq_of_mul_unit_inv (u := u1 ^ 2 * u2 * uFib) ?_ ?_
  · have hcl := waterCellRiordan_rowSums_cleared R
    rwa [show (1 - PowerSeries.X : R⟦X⟧) ^ 2 * (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) = ((u1 ^ 2 * u2 * uFib : R⟦X⟧ˣ) : R⟦X⟧) by
      rw [show (1 - PowerSeries.X - PowerSeries.X ^ 2 : R⟦X⟧) = uFib from (IsUnit.unit_spec _).symm,
        show (1 - PowerSeries.X ^ 2 : R⟦X⟧) = u2 from by simp [u2],
        show (1 - PowerSeries.X : R⟦X⟧) = u1 from by simp [u1]]
      simp [Units.val_mul, Units.val_pow_eq_pow_val]] at hcl
  · calc (u1 ^ 2 * u2 * uFib) * (u1⁻¹ ^ 2 * u2⁻¹ * uFib⁻¹)
        = (u1 ^ 2 * u1⁻¹ ^ 2) * (u2 * u2⁻¹) * (uFib * uFib⁻¹) := by ac_rfl
      _ = 1 := by simp

/-- Verification of the first `9` row sums of `waterCellRiordan` (`HopTang25.tex:566`, A344004):
`1, 3, 8, 17, 34, 63, 113, 196, 334`. -/
theorem waterCellRiordan_rowSums_initial (R : Type*) [CommRing R] :
    (List.range 9).map
        (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j) =
      ([1, 3, 8, 17, 34, 63, 113, 196, 334] : List R) := by
  let S : R⟦X⟧ :=
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j)
  have hS : S * (1 + PowerSeries.C ((-3 : ℤ) : R) * PowerSeries.X ^ 1 +
      PowerSeries.C ((1 : ℤ) : R) * PowerSeries.X ^ 2 +
      PowerSeries.C ((4 : ℤ) : R) * PowerSeries.X ^ 3 +
      PowerSeries.C ((-3 : ℤ) : R) * PowerSeries.X ^ 4 +
      PowerSeries.C ((-1 : ℤ) : R) * PowerSeries.X ^ 5 +
      PowerSeries.C ((1 : ℤ) : R) * PowerSeries.X ^ 6) = 1 := by
    rw [show (1 + PowerSeries.C ((-3 : ℤ) : R) * PowerSeries.X ^ 1 +
        PowerSeries.C ((1 : ℤ) : R) * PowerSeries.X ^ 2 +
        PowerSeries.C ((4 : ℤ) : R) * PowerSeries.X ^ 3 +
        PowerSeries.C ((-3 : ℤ) : R) * PowerSeries.X ^ 4 +
        PowerSeries.C ((-1 : ℤ) : R) * PowerSeries.X ^ 5 +
        PowerSeries.C ((1 : ℤ) : R) * PowerSeries.X ^ 6 : R⟦X⟧) =
        (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
          (1 - PowerSeries.X - PowerSeries.X ^ 2) by
      push_cast; simp only [map_neg, map_one, map_ofNat]; ring]
    exact waterCellRiordan_rowSums_cleared R
  have hlist := initial_nine_of_mul_deg6 S (-3) 1 4 (-3) (-1) 1
    1 3 8 17 34 63 113 196 334 hS rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [S, PowerSeries.coeff_mk, List.map_cons, List.map_nil] at hlist
  push_cast at hlist; exact hlist

/-- Fibonacci partition relation between `w(n, 0)` and the row sums of `waterCellRiordan R`:
`∑ w(n, 0) X^n + X^5 * ∑ rowSum(r) X^r = ∑ F_{n+1} X^n`. -/
theorem wZero_add_rowSums_eq_fib (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (w n 0 : R)) +
        PowerSeries.X ^ 5 *
          PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j) =
      PowerSeries.mk (fun n ↦ (Nat.fib (n + 1) : R)) := by
  ext n
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    ← sum_w_row n, Finset.sum_range_succ']
  push_cast
  rw [add_comm (∑ j ∈ Finset.range n, (w n (j + 1) : R))]
  congr 1
  by_cases hn : 5 ≤ n
  · simp only [hn, ↓reduceIte, PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [waterCellRiordan_entry, Nat.sub_add_cancel hn]]
    refine Finset.sum_subset (Finset.range_mono (by omega : n - 5 + 1 ≤ n)) fun j hj hjnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj hjnot
    rw [w_eq_zero_of_lt (by omega) (by omega), Nat.cast_zero]
  · simp only [hn, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ by rw [w_eq_zero_of_lt (by omega) (by omega), Nat.cast_zero]

/-- Section 3 re-derivation of `\eqref{w0gf}` (`HopTang25.tex:572–574`) from the Riordan row sums
`\eqref{wrs}` and Fibonacci row sums `sum_w_row` (without invoking `ZeroColumn.wZero_gf_cleared`).
-/
theorem wZero_gf_from_riordan (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (w n 0 : R)) *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) *
          (1 - PowerSeries.X - PowerSeries.X ^ 2)) =
        (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) - PowerSeries.X ^ 5 ∧
      ((1 - PowerSeries.X : R⟦X⟧) ^ 2 * (1 - PowerSeries.X ^ 2) - PowerSeries.X ^ 5) =
        (1 - PowerSeries.X + PowerSeries.X ^ 3) * (1 - PowerSeries.X - PowerSeries.X ^ 2) ∧
      PowerSeries.mk (fun n ↦ (w n 0 : R)) *
          ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) =
        1 - PowerSeries.X + PowerSeries.X ^ 3 := by
  let W0 : R⟦X⟧ := PowerSeries.mk fun n ↦ (w n 0 : R)
  let S : R⟦X⟧ :=
    PowerSeries.mk fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry r j
  let F : R⟦X⟧ := PowerSeries.mk fun n ↦ (Nat.fib (n + 1) : R)
  let D12 : R⟦X⟧ := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
  let DFib : R⟦X⟧ := 1 - PowerSeries.X - PowerSeries.X ^ 2
  have hmul : W0 * (D12 * DFib) + PowerSeries.X ^ 5 * (S * (D12 * DFib)) = (F * DFib) * D12 := by
    rw [show W0 * (D12 * DFib) + PowerSeries.X ^ 5 * (S * (D12 * DFib)) =
      (W0 + PowerSeries.X ^ 5 * S) * (D12 * DFib) from by ring, wZero_add_rowSums_eq_fib]
    ring
  rw [waterCellRiordan_rowSums_cleared R, fib_succ_gf R, mul_one, one_mul] at hmul
  have h1 : W0 * (D12 * DFib) = D12 - PowerSeries.X ^ 5 := eq_sub_of_add_eq hmul
  have h2 : D12 - PowerSeries.X ^ 5 = (1 - PowerSeries.X + PowerSeries.X ^ 3) * DFib := by
    dsimp [D12, DFib]; ring
  refine ⟨h1, h2, ?_⟩
  have hunit : IsUnit DFib := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [show PowerSeries.constantCoeff DFib = 1 from by simp [DFib]]; exact isUnit_one)
  exact hunit.mul_right_cancel (by rw [mul_assoc, h1, h2])

/-- Counterexample refuting the numerator typo `1 - t - t^3` on `HopTang25.tex:573`:
the coefficient of `t^3` in `(∑ w(n, 0) t^n) * (1 - 2t + 2t^3 - t^4)` is `+1`, not `-1`. -/
theorem hopTang_line573_typo_ne :
    PowerSeries.mk (fun n ↦ (w n 0 : ℤ)) *
        (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4) ≠
      1 - PowerSeries.X - PowerSeries.X ^ 3 := by
  intro h
  rw [wZero_gf_cleared_expanded ℤ] at h
  have h3 := congrArg (PowerSeries.coeff 3) h
  simp [PowerSeries.coeff_X] at h3

/-! ### 4. Diagonal Sums `\eqref{wrd}` and Proof of `\eqref{dgf}` -/

/-- For `j ≤ r`, `PowerSeries.riordanEntry (waterCellRiordan R).g (waterCellRiordan R).f r j`
equals `(waterCellRiordan R).entry (r - j) j`, i.e., the diagonal entries of the subtriangle. -/
theorem riordanEntry_waterCellRiordan_eq (R : Type*) [CommRing R] {r j : ℕ} (hj : j ≤ r) :
    PaperLib.PowerSeries.riordanEntry (waterCellRiordan R).g (waterCellRiordan R).f r j =
      (waterCellRiordan R).entry (r - j) j := by
  rw [PaperLib.PowerSeries.riordanEntry_of_le _ _ hj, RiordanArray.entry_def]

/-- FTRA diagonal-sum generating function of `waterCellRiordan R`:
`∑ r, (∑ j ≤ r, entry (r - j) j) X^r = g * (1 - X)⁻¹(X * f)` (`HopTang25.tex:576`). -/
theorem waterCellRiordan_diagSums_eq (R : Type*) [CommRing R] :
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j) =
      (waterCellRiordan R).g *
        (Combinatorics.invOneSubX R).subst (PowerSeries.X * (waterCellRiordan R).f) := by
  rw [← PaperLib.PowerSeries.mk_sum_riordanEntry_mul_coeff (waterCellRiordan R).g
    (waterCellRiordan R).f (Combinatorics.invOneSubX R)]
  ext r; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [riordanEntry_waterCellRiordan_eq R (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    Combinatorics.coeff_invOneSubX, mul_one]

/-- Denominator-cleared diagonal-sum generating function `\eqref{wrd}`:
`(∑ r, diagSum(r) X^r) * ((1 - X)^3 * (1 + X) * (1 - 2 X^2)) = 1`. -/
theorem waterCellRiordan_diagSums_cleared (R : Type*) [CommRing R] :
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j) *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)) = 1 := by
  let D := waterCellRiordan R
  have hXf_sub : PowerSeries.HasSubst (PowerSeries.X * D.f) := .of_constantCoeff_zero' (by simp)
  have hXf_den : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X * D.f) =
      1 - 2 * PowerSeries.X ^ 2 := by
    change (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X * (waterCellRiordan R).f) = _
    rw [waterCellRiordan_f, mul_sub, mul_one, ← mul_assoc PowerSeries.X PowerSeries.X, ← pow_two,
      mul_left_comm (1 - PowerSeries.X ^ 2) (PowerSeries.X ^ 2), one_sub_X_sq_mul_inv, mul_one]
    ring
  rw [waterCellRiordan_diagSums_eq, show (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
    (1 - 2 * PowerSeries.X ^ 2) =
    ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2) * (1 - PowerSeries.X * D.f) by
    rw [← hXf_den]; ring]
  change (D.g * (Combinatorics.invOneSubX R).subst (PowerSeries.X * D.f)) * _ = 1
  rw [show (D.g * (Combinatorics.invOneSubX R).subst (PowerSeries.X * D.f)) *
      (((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2) * (1 - PowerSeries.X * D.f)) =
      (D.g * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ 2)) *
        ((1 - PowerSeries.X * D.f) *
          (Combinatorics.invOneSubX R).subst (PowerSeries.X * D.f)) from by ring,
    waterCellRiordan_g_mul_den R, subst_one_sub_mul_invOneSubX hXf_sub, mul_one]

/-- Explicit unit-inverse form of `\eqref{wrd}`:
`∑ r, diagSum(r) X^r = ((1 - X)^3 (1 + X) (1 - 2 X^2))⁻¹`. -/
theorem waterCellRiordan_diagSums_gf (R : Type*) [CommRing R] :
    let u1 : R⟦X⟧ˣ := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
    let uAdd1 : R⟦X⟧ˣ :=
      (show IsUnit (1 + PowerSeries.X : R⟦X⟧) from
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).unit
    let u2Sq : R⟦X⟧ˣ :=
      (show IsUnit (1 - 2 * PowerSeries.X ^ 2 : R⟦X⟧) from
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).unit
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j) =
      (((u1⁻¹ ^ 3 * uAdd1⁻¹ * u2Sq⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
  intro u1 uAdd1 u2Sq
  refine eq_of_mul_unit_inv (u := u1 ^ 3 * uAdd1 * u2Sq) ?_ ?_
  · have hcl := waterCellRiordan_diagSums_cleared R
    rwa [show (1 - PowerSeries.X : R⟦X⟧) ^ 3 * (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) =
        ((u1 ^ 3 * uAdd1 * u2Sq : R⟦X⟧ˣ) : R⟦X⟧) by
      rw [show (1 - 2 * PowerSeries.X ^ 2 : R⟦X⟧) = u2Sq from (IsUnit.unit_spec _).symm,
        show (1 + PowerSeries.X : R⟦X⟧) = uAdd1 from (IsUnit.unit_spec _).symm,
        show (1 - PowerSeries.X : R⟦X⟧) = u1 from by simp [u1]]
      simp [Units.val_mul, Units.val_pow_eq_pow_val]] at hcl
  · calc (u1 ^ 3 * uAdd1 * u2Sq) * (u1⁻¹ ^ 3 * uAdd1⁻¹ * u2Sq⁻¹)
        = (u1 ^ 3 * u1⁻¹ ^ 3) * (uAdd1 * uAdd1⁻¹) * (u2Sq * u2Sq⁻¹) := by ac_rfl
      _ = 1 := by simp

/-- Verification of the first `9` diagonal sums of `waterCellRiordan` (`HopTang25.tex:579`):
`1, 2, 6, 10, 21, 32, 58, 84, 141`. -/
theorem waterCellRiordan_diagSums_initial (R : Type*) [CommRing R] :
    (List.range 9).map
        (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j) =
      ([1, 2, 6, 10, 21, 32, 58, 84, 141] : List R) := by
  let S : R⟦X⟧ :=
    PowerSeries.mk (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j)
  have hS : S * (1 + PowerSeries.C ((-2 : ℤ) : R) * PowerSeries.X ^ 1 +
      PowerSeries.C ((-2 : ℤ) : R) * PowerSeries.X ^ 2 +
      PowerSeries.C ((6 : ℤ) : R) * PowerSeries.X ^ 3 +
      PowerSeries.C ((-1 : ℤ) : R) * PowerSeries.X ^ 4 +
      PowerSeries.C ((-4 : ℤ) : R) * PowerSeries.X ^ 5 +
      PowerSeries.C ((2 : ℤ) : R) * PowerSeries.X ^ 6) = 1 := by
    rw [show (1 + PowerSeries.C ((-2 : ℤ) : R) * PowerSeries.X ^ 1 +
        PowerSeries.C ((-2 : ℤ) : R) * PowerSeries.X ^ 2 +
        PowerSeries.C ((6 : ℤ) : R) * PowerSeries.X ^ 3 +
        PowerSeries.C ((-1 : ℤ) : R) * PowerSeries.X ^ 4 +
        PowerSeries.C ((-4 : ℤ) : R) * PowerSeries.X ^ 5 +
        PowerSeries.C ((2 : ℤ) : R) * PowerSeries.X ^ 6 : R⟦X⟧) =
        (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2) by
      push_cast; simp only [map_neg, map_one, map_ofNat]; ring]
    exact waterCellRiordan_diagSums_cleared R
  have hlist := initial_nine_of_mul_deg6 S (-2) (-2) 6 (-1) (-4) 2
    1 2 6 10 21 32 58 84 141 hS rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [S, PowerSeries.coeff_mk, List.map_cons, List.map_nil] at hlist
  push_cast at hlist; exact hlist

/-- Exact splitting of `d(n)` into `w(n, 0)` and the shifted diagonal sum of `waterCellRiordan`:
for `n < 6`, `d(n) = w(n, 0)`, while for `n ≥ 6`, `d(n) = w(n, 0) + ∑_{j=0}^{n-6} entry(n-6-j, j)`.
-/
theorem d_eq_wZero_add_diagSums (R : Type*) [CommRing R] (n : ℕ) :
    (d n : R) = (w n 0 : R) +
      if 6 ≤ n then ∑ j ∈ Finset.range (n - 5), (waterCellRiordan R).entry (n - 6 - j) j
      else 0 := by
  rw [d_def, Finset.sum_range_succ']
  push_cast
  rw [add_comm (∑ j ∈ Finset.range n, (w (n - (j + 1)) (j + 1) : R))]
  congr 1
  by_cases hn : 6 ≤ n
  · simp only [hn, ↓reduceIte]
    have hsum_eq :
        ∑ j ∈ Finset.range (n - 5), (waterCellRiordan R).entry (n - 6 - j) j =
          ∑ j ∈ Finset.range (n - 5), (w (n - (j + 1)) (j + 1) : R) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [waterCellRiordan_entry, show n - 6 - j + 5 = n - (j + 1) by omega]
    rw [hsum_eq]; symm
    refine Finset.sum_subset (Finset.range_mono (by omega : n - 5 ≤ n)) fun j hj hjnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj hjnot
    rw [w_eq_zero_of_lt (by omega) (by omega), Nat.cast_zero]
  · simp only [hn, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [w_eq_zero_of_lt (by omega) (by omega), Nat.cast_zero]

/-- Generating series decomposition `∑ d(n) X^n = ∑ w(n, 0) X^n + X^6 * ∑ diagSum(r) X^r`
(`HopTang25.tex:584–586`). -/
theorem d_series_eq_wZero_add_X_pow_six_mul_diagSums (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (d n : R)) =
      PowerSeries.mk (fun n ↦ (w n 0 : R)) +
        PowerSeries.X ^ 6 *
          PowerSeries.mk
            (fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j) := by
  ext n; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hn : 6 ≤ n
  · simp only [hn, ↓reduceIte, PowerSeries.coeff_mk, show n - 6 + 1 = n - 5 by omega]
    simpa [hn] using d_eq_wZero_add_diagSums R n
  · simp only [hn, ↓reduceIte]; simpa [hn] using d_eq_wZero_add_diagSums R n

/-- Denominator-cleared diagonal generating function `\eqref{dgf}` (`Theorem dp`,
`HopTang25.tex:451–454, 584–588`):
`(∑ n, d(n) q^n) * (1 - q - 2 q^2 + 2 q^3) = 1 - q^2 + q^3`. -/
theorem d_gf_cleared (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (d n : R)) *
        (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) =
      1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  let D_gf : R⟦X⟧ := PowerSeries.mk fun n ↦ (d n : R)
  let W0 : R⟦X⟧ := PowerSeries.mk fun n ↦ (w n 0 : R)
  let S_diag : R⟦X⟧ :=
    PowerSeries.mk fun r ↦ ∑ j ∈ Finset.range (r + 1), (waterCellRiordan R).entry (r - j) j
  let P : R⟦X⟧ := (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * (1 - 2 * PowerSeries.X ^ 2)
  let Q : R⟦X⟧ := (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)
  have hmul : D_gf * P =
      (W0 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2))) * (1 - 2 * PowerSeries.X ^ 2) +
        PowerSeries.X ^ 6 * (S_diag * P) := by
    rw [show D_gf = W0 + PowerSeries.X ^ 6 * S_diag from
      d_series_eq_wZero_add_X_pow_six_mul_diagSums R]
    dsimp [P]; ring
  rw [wZero_gf_cleared R, waterCellRiordan_diagSums_cleared R, mul_one,
    show (1 - PowerSeries.X + PowerSeries.X ^ 3 : R⟦X⟧) * (1 - 2 * PowerSeries.X ^ 2) +
        PowerSeries.X ^ 6 = (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * Q from by dsimp [Q]; ring,
    show P = (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * Q from by
      dsimp [P, Q]; ring, ← mul_assoc] at hmul
  have hQ_unit : IsUnit Q := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [show PowerSeries.constantCoeff Q = 1 from by simp [Q]]; exact isUnit_one)
  exact hQ_unit.mul_right_cancel hmul

/-- Explicit unit-inverse form of `\eqref{dgf}` (`Theorem dp`, `HopTang25.tex:451–454`):
`∑ n, d(n) q^n = (1 - q^2 + q^3) / (1 - q - 2 q^2 + 2 q^3)`. -/
theorem d_gf (R : Type*) [CommRing R] :
    let uDen : R⟦X⟧ˣ :=
      (show IsUnit
          (1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 : R⟦X⟧) from
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).unit
    PowerSeries.mk (fun n ↦ (d n : R)) =
      (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * ((uDen⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  intro uDen
  have hcl := d_gf_cleared R
  rw [← show (uDen : R⟦X⟧) = 1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 from
    IsUnit.unit_spec _] at hcl
  have hmul := congrArg (· * ((uDen⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) hcl
  rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul

/-- Counterexample refuting the numerator typo `1 - t - t^3` carried into `HopTang25.tex:587`:
replacing `1 - t + t^3` by `1 - t - t^3` gives coefficient `1 ≠ 3` at `t^3` when clearing
denominators against `(1 - t^2 + t^3) * (1 - t - t^2 + t^3)`. -/
theorem hopTang_line587_typo_ne :
    (1 - PowerSeries.X - PowerSeries.X ^ 3 : ℤ⟦X⟧) * (1 - 2 * PowerSeries.X ^ 2) +
        PowerSeries.X ^ 6 ≠
      (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  intro h
  have h3 := congrArg (PowerSeries.coeff 3) h
  rw [show (1 - PowerSeries.X - PowerSeries.X ^ 3 : ℤ⟦X⟧) * (1 - 2 * PowerSeries.X ^ 2) +
      PowerSeries.X ^ 6 = 1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 from by ring,
    show (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : ℤ⟦X⟧) *
      (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) =
      1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 -
        2 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 from by ring] at h3
  simp [PowerSeries.coeff_X] at h3

end Papers.arxiv_2412_11528
