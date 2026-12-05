module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "Prefixes of Stanley's Catalan paths with odd returns to the
   x-axis -- standard version and skew Catalan-Stanley paths", arXiv:2402.01429 (v1),
   https://arxiv.org/abs/2402.01429. Copyright (c) 2024 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Bivariate Kernel Method Infrastructure for Formal Power Series

Purely algebraic toolkit for the kernel method on iterated formal power series `R⟦X⟧⟦X⟧` over a
commutative ring `R`, where the outer indeterminate `X` represents `u` (marking the final level of
a lattice path) and the inner indeterminate `X` represents `z` (marking path length), with zero
topological assumptions on `R`.

## Main declarations

* **Zero-constant evaluation**: `PowerSeries.evalZeroConst`, `PowerSeries.evalZeroConst_def`,
  `PowerSeries.coeff_evalZeroConst`, `PowerSeries.evalZeroConst_C`, `PowerSeries.evalZeroConst_X`,
  `PowerSeries.evalZeroConst_monomial`, `PowerSeries.evalZeroConst_rescale_neg`.
* **Linear-factor division and cancellation**: `PowerSeries.divLinearZeroConst`,
  `PowerSeries.divLinearZeroConst_def`, `PowerSeries.coeff_divLinearZeroConst`,
  `PowerSeries.X_sub_C_mul_divLinearZeroConst_add_C`, `PowerSeries.X_sub_C_mul_divLinearZeroConst`,
  `PowerSeries.X_sub_C_dvd_iff_evalZeroConst_eq_zero`,
  `PowerSeries.X_sub_C_mul_cancel_of_constantCoeff_eq_zero`, `PowerSeries.divX`,
  `PowerSeries.divX_def`, `PowerSeries.coeff_divX`, `PowerSeries.X_mul_divX_add_C`,
  `PowerSeries.X_mul_divX`, `PowerSeries.mul_cancel_of_ne_zero`, `PowerSeries.X_sub_C_ne_zero`,
  `PowerSeries.X_sub_C_mul_cancel` (outer `X` cancellation is `PowerSeries.X_mul_cancel`).
* **Triangular series and general evaluation**: `PowerSeries.IsTriangular`,
  `PowerSeries.isTriangular_def`, `PowerSeries.isTriangular_iff`, `PowerSeries.evalTri`,
  `PowerSeries.evalTri_def`, `PowerSeries.coeff_evalTri`, `PowerSeries.evalTri_mul`,
  `PowerSeries.evalTri_pow`, `PowerSeries.evalTri_eq_evalZeroConst`, `PowerSeries.evalTri_one_eq`,
  `PowerSeries.bivarOfSeq`, `PowerSeries.isTriangular_bivarOfSeq`,
  `PowerSeries.isTriangular_bivarOfSeq_succ`, `PowerSeries.evalTri_one_bivarOfSeq`,
  `PowerSeries.evalTri_one_bivarOfSeq_succ`, `PowerSeries.evalTri_one_bivarOfSeq_succ_of_lt`.
* **Even/odd decomposition in outer `u`**: `PowerSeries.evenPartU`, `PowerSeries.oddPartU`,
  `PowerSeries.two_mul_evenPartU`, `PowerSeries.two_mul_oddPartU`,
  `PowerSeries.evenPartU_add_oddPartU`, `PowerSeries.isTriangular_evenPartU`,
  `PowerSeries.isTriangular_oddPartU`.
* **Geometric series in `u` and `u ^ 2`**: `PowerSeries.geomSeriesU`,
  `PowerSeries.one_sub_C_mul_X_mul_geomSeriesU`, `PowerSeries.isTriangular_geomSeriesU`,
  `PowerSeries.evenGeomSeriesU`, `PowerSeries.one_sub_C_mul_X_sq_mul_evenGeomSeriesU`,
  `PowerSeries.isTriangular_evenGeomSeriesU`, `PowerSeries.isTriangular_evenGeomSeriesU_sq`.

## Source correspondence

* `main.tex` (`arXiv:2402.01429v1`), Sections 1–3:
  * Substitution at `u = r_2(z)`, `u = z`, `u = 2z`, `u = 0`: `PowerSeries.evalZeroConst`.
  * Division/cancellation by `(u - r_2)`, `(u - z)`, `(u - 2z)`, `u`:
    `PowerSeries.divLinearZeroConst`, `PowerSeries.divX`, `PowerSeries.X_sub_C_mul_cancel`,
    `PowerSeries.mul_cancel_of_ne_zero`, and `PowerSeries.X_mul_cancel`.
  * Even/odd decomposition `G(u) ± G(-u)`: `PowerSeries.evenPartU` and `PowerSeries.oddPartU`.
  * Specialization at `u = 1` (`F(1) + G(1) + H(1)`, `E(1) + F(1) + G(1) + H(1) + K(1)`):
    `PowerSeries.IsTriangular`, `PowerSeries.evalTri`, `PowerSeries.bivarOfSeq`.
  * Geometric expansions in `u` and `u^2`: `PowerSeries.geomSeriesU` and
    `PowerSeries.evenGeomSeriesU`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

open PowerSeries

section PrivateHelpers

private lemma coeff_mul_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {c : R⟦X⟧}
    (hc : constantCoeff c = 0) (s : R⟦X⟧) {k m : ℕ} (hmk : m < k) :
    coeff m (s * c ^ k) = 0 :=
  coeff_mul_of_lt_order ((Nat.cast_lt.mpr hmk).trans_le
    (le_order_pow_of_constantCoeff_eq_zero k hc))

private lemma mk_sum_range_mul_mk_sum_range {R : Type*} [Semiring R] (A B : ℕ → R⟦X⟧)
    (hA : ∀ k m, m < k → coeff m (A k) = 0) (hB : ∀ k m, m < k → coeff m (B k) = 0) :
    (mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (A k)) *
        (mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (B k)) =
      mk fun m ↦ ∑ k ∈ Finset.range (m + 1),
        coeff m (∑ ij ∈ Finset.antidiagonal k, A ij.1 * B ij.2) := by
  ext m
  have hAB : ∀ i j, m < i + j → coeff m (A i * B j) = 0 := by
    intro i j hmij
    have hAi : (i : ℕ∞) ≤ (A i).order := nat_le_order (A i) i fun r hr ↦ hA i r hr
    have hBj : (j : ℕ∞) ≤ (B j).order := nat_le_order (B j) j fun r hr ↦ hB j r hr
    exact coeff_of_lt_order m <| (Nat.cast_lt.mpr hmij).trans_le
      ((by exact_mod_cast add_le_add hAi hBj :
        ((i + j : ℕ) : ℕ∞) ≤ (A i).order + (B j).order).trans (le_order_mul (A i) (B j)))
  have hLHS : coeff m ((mk fun p ↦ ∑ i ∈ Finset.range (p + 1), coeff p (A i)) *
      mk fun q ↦ ∑ j ∈ Finset.range (q + 1), coeff q (B j)) =
      coeff m ((∑ i ∈ Finset.range (m + 1), A i) * ∑ j ∈ Finset.range (m + 1), B j) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpqm : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
    simp only [coeff_mk, map_sum]
    have hAext : ∑ i ∈ Finset.range (pq.1 + 1), coeff pq.1 (A i) =
        ∑ i ∈ Finset.range (m + 1), coeff pq.1 (A i) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ by
        simp only [Finset.mem_range, not_lt] at hi1 hi2; exact hA i pq.1 (by omega)
    have hBext : ∑ j ∈ Finset.range (pq.2 + 1), coeff pq.2 (B j) =
        ∑ j ∈ Finset.range (m + 1), coeff pq.2 (B j) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 ↦ by
        simp only [Finset.mem_range, not_lt] at hj1 hj2; exact hB j pq.2 (by omega)
    rw [hAext, hBext]
  rw [hLHS, coeff_mk, Finset.sum_mul_sum, map_sum]
  simp only [map_sum]
  rw [← TauCeti.sum_range_add_antidiagonal_of_support (m + 1) (m + 1)
    (fun ij ↦ coeff m (A ij.1 * B ij.2)) (fun i j hij ↦ hAB i j (by omega)), Finset.sum_range_add]
  have htail : ∑ k ∈ Finset.range (m + 1),
      ∑ ij ∈ Finset.antidiagonal (m + 1 + k), coeff m (A ij.1 * B ij.2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun ij hij ↦
      hAB ij.1 ij.2 (by rw [Finset.mem_antidiagonal.mp hij]; omega)
  rw [htail, add_zero]

private lemma mk_sum_range_mul_pow_eq {R : Type*} [CommSemiring R] (a : R⟦X⟧) (F G : R⟦X⟧⟦X⟧)
    (hA : ∀ k m, m < k → coeff m (coeff k F * a ^ k) = 0)
    (hB : ∀ k m, m < k → coeff m (coeff k G * a ^ k) = 0) :
    (mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F * a ^ k)) *
        (mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k G * a ^ k)) =
      mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k (F * G) * a ^ k) := by
  rw [mk_sum_range_mul_mk_sum_range _ _ hA hB]
  ext m; simp only [coeff_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mul k F G, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring

end PrivateHelpers

section EvalTriBase

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Truncated algebraic evaluation `evalTri a F` of `F : R⟦X⟧⟦X⟧` at an arbitrary series
`a : R⟦X⟧`, summing over outer degrees `k ≤ m` at inner degree `m`. On triangular series, this
preserves multiplication and powers even when `constantCoeff a ≠ 0` (notably `a = 1`). -/
noncomputable def evalTri (a : R⟦X⟧) (F : R⟦X⟧⟦X⟧) : R⟦X⟧ :=
  mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F * a ^ k)

/-- Definitional expansion of `PowerSeries.evalTri`. -/
theorem evalTri_def (a : R⟦X⟧) (F : R⟦X⟧⟦X⟧) :
    evalTri a F = mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F * a ^ k) := rfl

@[simp, grind =] theorem coeff_evalTri (a : R⟦X⟧) (F : R⟦X⟧⟦X⟧) (m : ℕ) :
    coeff m (evalTri a F) = ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F * a ^ k) :=
  coeff_mk m _

@[simp] theorem evalTri_zero (a : R⟦X⟧) : evalTri a 0 = 0 := by ext m; simp
@[simp] theorem evalTri_one (a : R⟦X⟧) : evalTri a 1 = 1 := by
  ext m; rw [coeff_evalTri, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [coeff_one, hk0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
@[simp] theorem evalTri_C (a s : R⟦X⟧) : evalTri a (C s) = s := by
  ext m; rw [coeff_evalTri, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [coeff_C, hk0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- Evaluating `C s * X ^ n` via `evalTri a` yields `s * a ^ n` when `s` has order ≥ `n`. -/
theorem evalTri_C_mul_X_pow (a : R⟦X⟧) {s : R⟦X⟧} {n : ℕ}
    (hs : ∀ m < n, coeff m s = 0) : evalTri a (C s * X ^ n) = s * a ^ n := by
  ext m; rw [coeff_evalTri]
  by_cases hn : n ≤ m
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
  · have hord : (m : ℕ∞) < s.order :=
      (Nat.cast_lt.mpr (Nat.lt_of_not_le hn)).trans_le (nat_le_order s n hs)
    rw [mul_comm s, coeff_mul_of_lt_order hord, Finset.sum_eq_zero]
    intro k hk; have hkn : k ≠ n := by have hkm := Finset.mem_range.mp hk; omega
    simp [hkn]

/-- Evaluating `C s * X` via `evalTri a` yields `s * a` whenever `constantCoeff s = 0`. -/
theorem evalTri_C_mul_X (a : R⟦X⟧) {s : R⟦X⟧} (hs : constantCoeff s = 0) :
    evalTri a (C s * X) = s * a := by
  simpa using evalTri_C_mul_X_pow a (n := 1) fun m hm ↦ by
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; rwa [coeff_zero_eq_constantCoeff_apply]

@[simp] theorem evalTri_add (a : R⟦X⟧) (F G : R⟦X⟧⟦X⟧) :
    evalTri a (F + G) = evalTri a F + evalTri a G := by
  ext m; simp [add_mul, Finset.sum_add_distrib]
@[simp] theorem evalTri_smul (a : R⟦X⟧) (r : R) (F : R⟦X⟧⟦X⟧) :
    evalTri a (r • F) = r • evalTri a F := by ext m; simp [← Finset.mul_sum]

/-- Rescaling the outer variable of `F` by `r` evaluates via `evalTri a` to `evalTri (r * a) F`. -/
theorem evalTri_rescale (a r : R⟦X⟧) (F : R⟦X⟧⟦X⟧) :
    evalTri a (rescale r F) = evalTri (r * a) F := by
  ext m; simp only [coeff_evalTri, coeff_rescale]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring

/-- Explicit formula for `evalTri 1 F`. -/
theorem evalTri_one_eq (F : R⟦X⟧⟦X⟧) :
    evalTri 1 F = mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F) := by
  ext m; simp

/-- When `constantCoeff c = 0`, `evalTri c` preserves multiplication on all bivariate series. -/
theorem evalTri_mul_of_constantCoeff_eq_zero {c : R⟦X⟧} (hc : constantCoeff c = 0)
    (F G : R⟦X⟧⟦X⟧) : evalTri c (F * G) = evalTri c F * evalTri c G :=
  (mk_sum_range_mul_pow_eq c F G
    (fun k _ hmk ↦ coeff_mul_pow_eq_zero_of_lt hc (coeff k F) hmk)
    (fun k _ hmk ↦ coeff_mul_pow_eq_zero_of_lt hc (coeff k G) hmk)).symm
end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]

@[simp] theorem evalTri_X (a : R⟦X⟧) : evalTri a X = a - C (constantCoeff a) := by
  ext (_ | m)
  · simp
  · rw [coeff_evalTri, Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1; simp [coeff_X, hk1]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- On `X`, `evalTri a X = a` whenever `constantCoeff a = 0`. -/
theorem evalTri_X_of_constantCoeff_eq_zero {a : R⟦X⟧}
    (ha : constantCoeff a = 0) : evalTri a X = a := by simp [ha]

@[simp] theorem evalTri_neg (a : R⟦X⟧) (F : R⟦X⟧⟦X⟧) : evalTri a (-F) = -evalTri a F := by
  ext m; simp
@[simp] theorem evalTri_sub (a : R⟦X⟧) (F G : R⟦X⟧⟦X⟧) :
    evalTri a (F - G) = evalTri a F - evalTri a G := by
  ext m; simp [sub_mul, Finset.sum_sub_distrib]

/-- Evaluating `rescale (-1) F` at `a` equals `evalTri (-a) F`. -/
theorem evalTri_rescale_neg (a : R⟦X⟧) (F : R⟦X⟧⟦X⟧) :
    evalTri a (rescale (-1) F) = evalTri (-a) F := by simpa using evalTri_rescale a (-1) F
end CommRing

end EvalTriBase

section EvalZeroConst

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Purely algebraic evaluation of `F : R⟦X⟧⟦X⟧` at any `c : R⟦X⟧` with `constantCoeff c = 0`,
defined coefficientwise without topological assumptions on `R`. -/
noncomputable def evalZeroConst (c : R⟦X⟧) (hc : constantCoeff c = 0) :
    R⟦X⟧⟦X⟧ →+* R⟦X⟧ where
  toFun := evalTri c
  map_one' := evalTri_one c
  map_mul' := evalTri_mul_of_constantCoeff_eq_zero hc
  map_zero' := evalTri_zero c
  map_add' := evalTri_add c

/-- Definitional expansion of `PowerSeries.evalZeroConst`. -/
theorem evalZeroConst_def (c : R⟦X⟧) (hc : constantCoeff c = 0) (F : R⟦X⟧⟦X⟧) :
    evalZeroConst c hc F =
      mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F * c ^ k) := rfl

/-- When `constantCoeff a = 0`, `evalTri a` agrees with `evalZeroConst a ha`. -/
theorem evalTri_eq_evalZeroConst {a : R⟦X⟧} (ha : constantCoeff a = 0)
    (F : R⟦X⟧⟦X⟧) : evalTri a F = evalZeroConst a ha F := rfl

@[simp, grind =] theorem coeff_evalZeroConst (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) (m : ℕ) :
    coeff m (evalZeroConst c hc F) =
      ∑ k ∈ Finset.range (m + 1), coeff m (coeff k F * c ^ k) := coeff_evalTri c F m

@[simp] theorem evalZeroConst_C (c : R⟦X⟧) (hc : constantCoeff c = 0) (s : R⟦X⟧) :
    evalZeroConst c hc (C s) = s := evalTri_C c s
@[simp] theorem evalZeroConst_X (c : R⟦X⟧) (hc : constantCoeff c = 0) :
    evalZeroConst c hc X = c := by
  ext (_ | m)
  · rw [coeff_evalZeroConst, Finset.sum_range_one, coeff_zero_X, zero_mul, map_zero,
      coeff_zero_eq_constantCoeff_apply, hc]
  · rw [coeff_evalZeroConst, Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1; simp [coeff_X, hk1]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
@[simp] theorem evalZeroConst_monomial (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (n : ℕ) (s : R⟦X⟧) : evalZeroConst c hc (monomial n s) = s * c ^ n := by
  ext m; rw [coeff_evalZeroConst]
  by_cases hn : n ≤ m
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [coeff_monomial, hkn]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
  · rw [coeff_mul_pow_eq_zero_of_lt hc s (Nat.lt_of_not_le hn), Finset.sum_eq_zero]
    intro k hk; have hkn : k ≠ n := by have hkm := Finset.mem_range.mp hk; omega
    simp [coeff_monomial, hkn]
@[simp] theorem evalZeroConst_smul (c : R⟦X⟧) (hc : constantCoeff c = 0) (r : R)
    (F : R⟦X⟧⟦X⟧) : evalZeroConst c hc (r • F) = r • evalZeroConst c hc F := evalTri_smul c r F

/-- Evaluating at `0` recovers the outer constant coefficient. -/
theorem evalZeroConst_zero (F : R⟦X⟧⟦X⟧) :
    evalZeroConst (0 : R⟦X⟧) constantCoeff_zero F = constantCoeff F := by
  ext m; rw [coeff_evalZeroConst, Finset.sum_eq_single 0]
  · rw [← coeff_zero_eq_constantCoeff_apply]; simp
  · intro k _ hk0; simp [zero_pow hk0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- Evaluating `rescale r F` at `c` equals evaluating `F` at `r * c`. -/
theorem evalZeroConst_rescale (c : R⟦X⟧) (hc : constantCoeff c = 0) (r : R⟦X⟧)
    (F : R⟦X⟧⟦X⟧) :
    evalZeroConst c hc (rescale r F) = evalZeroConst (r * c) (by simp [hc]) F :=
  evalTri_rescale c r F
end CommSemiring

section CommRing
variable {R : Type*} [CommRing R]

@[simp] theorem evalZeroConst_rescale_neg (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) :
    evalZeroConst c hc (rescale (-1) F) = evalZeroConst (-c) (by simp [hc]) F := by
  simpa using evalZeroConst_rescale c hc (-1) F

/-- The linear factor `X - C c` vanishes under `evalZeroConst c hc`. -/
theorem evalZeroConst_X_sub_C (c : R⟦X⟧) (hc : constantCoeff c = 0) :
    evalZeroConst c hc (X - C c) = 0 := by simp
end CommRing

end EvalZeroConst

section Division

section DivLinear
variable {R : Type*} [CommSemiring R]

/-- Purely algebraic quotient of `F : R⟦X⟧⟦X⟧` on division by `X - C c` (`constantCoeff c = 0`):
its `n`-th coefficient is `evalZeroConst c hc` of `∑ k, coeff (n + 1 + k) F * X^k`. -/
noncomputable def divLinearZeroConst (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) : R⟦X⟧⟦X⟧ :=
  mk fun n ↦ evalZeroConst c hc (mk fun k ↦ coeff (n + 1 + k) F)

/-- Definitional expansion of `PowerSeries.divLinearZeroConst`. -/
theorem divLinearZeroConst_def (c : R⟦X⟧) (hc : constantCoeff c = 0) (F : R⟦X⟧⟦X⟧) :
    divLinearZeroConst c hc F =
      mk fun n ↦ evalZeroConst c hc (mk fun k ↦ coeff (n + 1 + k) F) := rfl

@[simp, grind =] theorem coeff_divLinearZeroConst (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (divLinearZeroConst c hc F) =
      evalZeroConst c hc (mk fun k ↦ coeff (n + 1 + k) F) := coeff_mk n _

@[simp] theorem divLinearZeroConst_zero (c : R⟦X⟧) (hc : constantCoeff c = 0) :
    divLinearZeroConst c hc 0 = 0 := by
  ext1 n; have hmk : (mk fun _ : ℕ ↦ (0 : R⟦X⟧)) = 0 := by ext1 k; simp
  simp [hmk]

@[simp] theorem divLinearZeroConst_C (c : R⟦X⟧) (hc : constantCoeff c = 0) (s : R⟦X⟧) :
    divLinearZeroConst c hc (C s) = 0 := by
  ext1 n
  have hmk : (mk fun k ↦ coeff (n + 1 + k) (C s : R⟦X⟧⟦X⟧)) = 0 := by ext1 k; simp [coeff_C]
  rw [coeff_divLinearZeroConst, hmk, map_zero, map_zero]

@[simp] theorem divLinearZeroConst_add (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F G : R⟦X⟧⟦X⟧) :
    divLinearZeroConst c hc (F + G) =
      divLinearZeroConst c hc F + divLinearZeroConst c hc G := by
  ext1 n
  have hmk : (mk fun k ↦ coeff (n + 1 + k) (F + G)) =
      (mk fun k ↦ coeff (n + 1 + k) F) + mk fun k ↦ coeff (n + 1 + k) G := by ext1 k; simp
  rw [coeff_divLinearZeroConst, hmk, map_add, map_add, coeff_divLinearZeroConst,
    coeff_divLinearZeroConst]
end DivLinear

section DivLinearRing
variable {R : Type*} [CommRing R]

private lemma evalZeroConst_mk_coeff_add (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) (n : ℕ) :
    evalZeroConst c hc (mk fun k ↦ coeff (n + k) F) =
      coeff n F + c * evalZeroConst c hc (mk fun k ↦ coeff (n + 1 + k) F) := by
  have htail : (mk fun k ↦ coeff (n + k) F) =
      X * (mk fun k ↦ coeff (n + 1 + k) F) + C (coeff n F) := by
    refine (eq_X_mul_shift_add_const _).trans ?_; simp [add_assoc, add_comm 1]
  simpa [add_comm] using congrArg (evalZeroConst c hc) htail

/-- Division identity by `X - C c` (`constantCoeff c = 0`):
`(X - C c) * divLinearZeroConst c hc F + C (evalZeroConst c hc F) = F`. -/
@[simp] theorem X_sub_C_mul_divLinearZeroConst_add_C (c : R⟦X⟧)
    (hc : constantCoeff c = 0) (F : R⟦X⟧⟦X⟧) :
    (X - C c) * divLinearZeroConst c hc F + C (evalZeroConst c hc F) = F := by
  have hF : (mk fun k ↦ coeff (0 + k) F) = F := by ext1 k; simp
  ext1 (_ | n)
  · have h := evalZeroConst_mk_coeff_add c hc F 0; rw [hF] at h
    rw [map_add, sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, zero_sub,
      coeff_divLinearZeroConst, coeff_zero_C, h, zero_add]; ring
  · simp [sub_mul, evalZeroConst_mk_coeff_add c hc F (n + 1)]

/-- Exact factorization `(X - C c) * divLinearZeroConst c hc F = F` when `evalZeroConst c hc F`
vanishes. -/
theorem X_sub_C_mul_divLinearZeroConst (c : R⟦X⟧) (hc : constantCoeff c = 0)
    {F : R⟦X⟧⟦X⟧} (hF : evalZeroConst c hc F = 0) :
    (X - C c) * divLinearZeroConst c hc F = F := by
  simpa [hF] using X_sub_C_mul_divLinearZeroConst_add_C c hc F
/-- Divisibility by `X - C c` (`constantCoeff c = 0`) is vanishing under `evalZeroConst`. -/
theorem X_sub_C_dvd_iff_evalZeroConst_eq_zero (c : R⟦X⟧)
    (hc : constantCoeff c = 0) (F : R⟦X⟧⟦X⟧) :
    (X - C c) ∣ F ↔ evalZeroConst c hc F = 0 :=
  ⟨fun ⟨Q, hQ⟩ ↦ by rw [hQ]; simp,
   fun hF ↦ ⟨divLinearZeroConst c hc F, (X_sub_C_mul_divLinearZeroConst c hc hF).symm⟩⟩
/-- Cancellation of `X - C c` over any commutative ring when `constantCoeff c = 0`. -/
theorem X_sub_C_mul_cancel_of_constantCoeff_eq_zero {c : R⟦X⟧}
    (hc : constantCoeff c = 0) {A B : R⟦X⟧⟦X⟧}
    (h : (X - C c) * A = (X - C c) * B) : A = B := by
  have hsub : (X - C c) * (A - B) = 0 := by rw [mul_sub, h, sub_self]
  set D := A - B
  have hrel : X * D = C c * D := by
    calc X * D = (X - C c) * D + C c * D := by ring
      _ = C c * D := by rw [hsub, zero_add]
  have hstep : ∀ n, coeff n D = c * coeff (n + 1) D := fun n ↦ by
    simpa [coeff_succ_X_mul, coeff_C_mul] using congrArg (coeff (n + 1)) hrel
  have hpow : ∀ k n, coeff n D = c ^ k * coeff (n + k) D := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n; rw [hstep n, ih (n + 1), ← mul_assoc, ← pow_succ', add_assoc, add_comm 1 k]
  have hD : D = 0 := by
    ext n m; rw [hpow (m + 1) n, map_zero, map_zero, mul_comm]
    exact coeff_mul_pow_eq_zero_of_lt hc _ (Nat.lt_succ_self m)
  exact sub_eq_zero.mp hD
@[simp] theorem divLinearZeroConst_neg (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) : divLinearZeroConst c hc (-F) = -divLinearZeroConst c hc F := by
  ext1 n
  have hmk : (mk fun k ↦ coeff (n + 1 + k) (-F)) = -mk fun k ↦ coeff (n + 1 + k) F := by
    ext1 k; simp
  rw [coeff_divLinearZeroConst, hmk, map_neg, map_neg, coeff_divLinearZeroConst]
@[simp] theorem divLinearZeroConst_sub (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F G : R⟦X⟧⟦X⟧) :
    divLinearZeroConst c hc (F - G) =
      divLinearZeroConst c hc F - divLinearZeroConst c hc G := by
  rw [sub_eq_add_neg, divLinearZeroConst_add, divLinearZeroConst_neg, ← sub_eq_add_neg]
@[simp] theorem divLinearZeroConst_X_sub_C_mul (c : R⟦X⟧) (hc : constantCoeff c = 0)
    (F : R⟦X⟧⟦X⟧) : divLinearZeroConst c hc ((X - C c) * F) = F :=
  X_sub_C_mul_cancel_of_constantCoeff_eq_zero hc
    (X_sub_C_mul_divLinearZeroConst c hc (by simp))
@[simp] theorem divLinearZeroConst_X (c : R⟦X⟧) (hc : constantCoeff c = 0) :
    divLinearZeroConst c hc X = 1 := by
  ext1 (_ | n)
  · have hmk : (mk fun k ↦ coeff (0 + 1 + k) (X : R⟦X⟧⟦X⟧)) = 1 := by
      ext1 (_ | k) <;> simp [coeff_X]
    simp [hmk]
  · have hmk : (mk fun k ↦ coeff (n + 1 + 1 + k) (X : R⟦X⟧⟦X⟧)) = 0 := by
      ext1 k
      have hne : n + 1 + 1 + k ≠ 1 := by omega
      simp [coeff_X, hne]
    simp [hmk, coeff_one]
/-- Dividing `X - C c` by `X - C c` yields `1`. -/
theorem divLinearZeroConst_X_sub_C (c : R⟦X⟧) (hc : constantCoeff c = 0) :
    divLinearZeroConst c hc (X - C c) = 1 := by simp
end DivLinearRing

section DivX
variable {R : Type*} [Semiring R]

/-- Shift / division by the outer indeterminate `X` on `R⟦X⟧⟦X⟧`. -/
noncomputable def divX (F : R⟦X⟧⟦X⟧) : R⟦X⟧⟦X⟧ := mk fun n ↦ coeff (n + 1) F

/-- Definitional expansion of `PowerSeries.divX`. -/
theorem divX_def (F : R⟦X⟧⟦X⟧) : divX F = mk fun n ↦ coeff (n + 1) F := rfl

@[simp, grind =] theorem coeff_divX (F : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (divX F) = coeff (n + 1) F := coeff_mk n _

/-- Splitting off the outer constant coefficient: `X * divX F + C (constantCoeff F) = F`. -/
@[simp] theorem X_mul_divX_add_C (F : R⟦X⟧⟦X⟧) : X * divX F + C (constantCoeff F) = F :=
  (eq_X_mul_shift_add_const F).symm

/-- Exact factorization `X * divX F = F` when `constantCoeff F = 0`. -/
theorem X_mul_divX {F : R⟦X⟧⟦X⟧} (hF : constantCoeff F = 0) : X * divX F = F := by
  simpa [hF] using X_mul_divX_add_C F

@[simp] theorem divX_zero : divX (0 : R⟦X⟧⟦X⟧) = 0 := by ext1 n; simp
@[simp] theorem divX_C (s : R⟦X⟧) : divX (C s : R⟦X⟧⟦X⟧) = 0 := by ext1 n; simp
@[simp] theorem divX_X : divX (X : R⟦X⟧⟦X⟧) = 1 := by ext1 (_ | n) <;> simp [coeff_X]
@[simp] theorem divX_add (F G : R⟦X⟧⟦X⟧) : divX (F + G) = divX F + divX G := by ext1 n; simp
@[simp] theorem divX_X_mul (F : R⟦X⟧⟦X⟧) : divX (X * F) = F := by ext1 n; simp
@[simp] theorem divX_mul_X (F : R⟦X⟧⟦X⟧) : divX (F * X) = F := by ext1 n; simp
@[simp] theorem divX_C_mul (s : R⟦X⟧) (F : R⟦X⟧⟦X⟧) : divX (C s * F) = C s * divX F := by
  ext1 n; simp
end DivX

section DivXRing
variable {R : Type*} [Ring R]

@[simp] theorem divX_neg (F : R⟦X⟧⟦X⟧) : divX (-F) = -divX F := by ext1 n; simp
@[simp] theorem divX_sub (F G : R⟦X⟧⟦X⟧) : divX (F - G) = divX F - divX G := by ext1 n; simp
end DivXRing

section DivXCommRing
variable {R : Type*} [CommRing R]

/-- `divX` agrees with `divLinearZeroConst` at `c = 0`. -/
theorem divX_eq_divLinearZeroConst_zero (F : R⟦X⟧⟦X⟧) :
    divX F = divLinearZeroConst (0 : R⟦X⟧) constantCoeff_zero F := by
  ext1 n
  rw [coeff_divX, coeff_divLinearZeroConst, evalZeroConst_zero, ← coeff_zero_eq_constantCoeff_apply]
  simp
end DivXCommRing

section DomainCancellation
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Left cancellation of any nonzero bivariate series in `R⟦X⟧⟦X⟧` over an integral domain `R`. -/
theorem mul_cancel_of_ne_zero {D A B : R⟦X⟧⟦X⟧} (hD : D ≠ 0) (h : D * A = D * B) : A = B :=
  mul_left_cancel₀ hD h

/-- Any linear polynomial `X - C c` in `R⟦X⟧⟦X⟧` is nonzero over an integral domain `R`. -/
theorem X_sub_C_ne_zero (c : R⟦X⟧) : (X - C c : R⟦X⟧⟦X⟧) ≠ 0 := by
  intro h; have h1 := congrArg (coeff 1) h; simp at h1

/-- Cancellation of `X - C c` for arbitrary `c : R⟦X⟧` over an integral domain `R`. -/
theorem X_sub_C_mul_cancel {c : R⟦X⟧} {A B : R⟦X⟧⟦X⟧}
    (h : (X - C c) * A = (X - C c) * B) : A = B :=
  mul_cancel_of_ne_zero (X_sub_C_ne_zero c) h
end DomainCancellation

end Division

section Triangular

section IsTriangularSemiring
variable {R : Type*} [Semiring R]

/-- A bivariate series `F : R⟦X⟧⟦X⟧` is triangular if for every `k`, `[u^k] F` has inner
`z`-order at least `k`, i.e., `coeff m (coeff k F) = 0` for all `m < k`. -/
def IsTriangular (F : R⟦X⟧⟦X⟧) : Prop := ∀ k m, m < k → coeff m (coeff k F) = 0

/-- Definitional equality for `PowerSeries.IsTriangular`. -/
theorem isTriangular_def (F : R⟦X⟧⟦X⟧) :
    IsTriangular F = ∀ k m, m < k → coeff m (coeff k F) = 0 := rfl
@[simp, grind =] theorem isTriangular_iff (F : R⟦X⟧⟦X⟧) :
    IsTriangular F ↔ ∀ k m, m < k → coeff m (coeff k F) = 0 := Iff.rfl
/-- Unpacking a triangularity hypothesis at indices `m < k`. -/
theorem IsTriangular.coeff_coeff_eq_zero {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F)
    {k m : ℕ} (hmk : m < k) : coeff m (coeff k F) = 0 := hF k m hmk
/-- In a triangular series `F`, the `k`-th outer coefficient has inner order at least `k`. -/
theorem IsTriangular.le_order_coeff {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F)
    (k : ℕ) : (k : ℕ∞) ≤ (coeff k F).order :=
  nat_le_order (coeff k F) k fun m hm ↦ hF k m hm
/-- The zero bivariate series is triangular. -/
theorem isTriangular_zero : IsTriangular (0 : R⟦X⟧⟦X⟧) := fun _ _ _ ↦ by simp
/-- The identity bivariate series `1` is triangular. -/
theorem isTriangular_one : IsTriangular (1 : R⟦X⟧⟦X⟧) := fun k _ hmk ↦ by
  have hne : k ≠ 0 := by omega
  simp [coeff_one, hne]
/-- Every constant series `C s` (independent of outer `u`) is triangular. -/
theorem isTriangular_C (s : R⟦X⟧) : IsTriangular (C s) := fun k _ hmk ↦ by
  have hne : k ≠ 0 := by omega
  simp [coeff_C, hne]
/-- `C a * X ^ n` is triangular whenever `a` has inner order at least `n`. -/
theorem isTriangular_C_mul_X_pow {a : R⟦X⟧} {n : ℕ}
    (ha : ∀ m < n, coeff m a = 0) : IsTriangular (C a * X ^ n) := by
  intro k m hmk; rw [coeff_C_mul_X_pow]
  split_ifs with hkn
  · subst hkn; exact ha m hmk
  · simp
/-- `C a * X` is triangular whenever `constantCoeff a = 0`. -/
theorem isTriangular_C_mul_X {a : R⟦X⟧} (ha : constantCoeff a = 0) :
    IsTriangular (C a * X) := by
  simpa using isTriangular_C_mul_X_pow (n := 1) fun m hm ↦ by
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; rwa [coeff_zero_eq_constantCoeff_apply]
/-- Sum of triangular series is triangular. -/
theorem IsTriangular.add {F G : R⟦X⟧⟦X⟧} (hF : IsTriangular F)
    (hG : IsTriangular G) : IsTriangular (F + G) := fun k m hmk ↦ by
  simp [hF k m hmk, hG k m hmk]
/-- Scalar multiple of a triangular series by `r : R` is triangular. -/
theorem IsTriangular.smul {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) (r : R) :
    IsTriangular (r • F) := fun k m hmk ↦ by simp [hF k m hmk]
/-- Product of triangular series is triangular. -/
theorem IsTriangular.mul {F G : R⟦X⟧⟦X⟧} (hF : IsTriangular F)
    (hG : IsTriangular G) : IsTriangular (F * G) := by
  intro k m hmk; rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hij_sum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpq_sum : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
  rcases Nat.lt_or_ge pq.1 ij.1 with h1 | h1
  · simp [hF ij.1 pq.1 h1]
  · have h2 : pq.2 < ij.2 := by omega
    simp [hG ij.2 pq.2 h2]
/-- Left multiplication by `C s` preserves triangularity. -/
theorem IsTriangular.C_mul {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) (s : R⟦X⟧) :
    IsTriangular (C s * F) := (isTriangular_C s).mul hF
/-- Right multiplication by `C s` preserves triangularity. -/
theorem IsTriangular.mul_C {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) (s : R⟦X⟧) :
    IsTriangular (F * C s) := hF.mul (isTriangular_C s)
/-- Powers of a triangular series are triangular. -/
theorem IsTriangular.pow {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) (n : ℕ) :
    IsTriangular (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isTriangular_one
  | succ n ih => rw [pow_succ]; exact ih.mul hF
/-- Dividing a triangular series by outer `X` (`divX`) preserves triangularity. -/
theorem IsTriangular.divX {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) :
    IsTriangular (divX F) := fun k m hmk ↦ by rw [coeff_divX]; exact hF (k + 1) m (by omega)
end IsTriangularSemiring

section IsTriangularCommSemiring
variable {R : Type*} [CommSemiring R]

/-- Rescaling the outer variable of a triangular series preserves triangularity. -/
theorem IsTriangular.rescale {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) (r : R⟦X⟧) :
    IsTriangular (rescale r F) := by
  intro k m hmk; rw [coeff_rescale, coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpq_sum : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
  simp [hF k pq.2 (by omega)]
/-- Dividing a triangular series by `X - C c` (`constantCoeff c = 0`) preserves triangularity. -/
theorem IsTriangular.divLinearZeroConst {c : R⟦X⟧} (hc : constantCoeff c = 0)
    {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) :
    IsTriangular (divLinearZeroConst c hc F) := by
  intro k m hmk; rw [coeff_divLinearZeroConst, coeff_evalZeroConst]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpq_sum : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
  simp [hF (k + 1 + j) pq.1 (by omega)]
end IsTriangularCommSemiring

section IsTriangularRing
variable {R : Type*} [Ring R]

/-- Negation of a triangular series is triangular. -/
theorem IsTriangular.neg {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) :
    IsTriangular (-F) := fun k m hmk ↦ by simp [hF k m hmk]
/-- Difference of triangular series is triangular. -/
theorem IsTriangular.sub {F G : R⟦X⟧⟦X⟧} (hF : IsTriangular F)
    (hG : IsTriangular G) : IsTriangular (F - G) := fun k m hmk ↦ by
  simp [hF k m hmk, hG k m hmk]
end IsTriangularRing

section EvalTriMul
variable {R : Type*} [CommSemiring R]

/-- `evalTri a` preserves multiplication on triangular series. -/
theorem evalTri_mul (a : R⟦X⟧) {F G : R⟦X⟧⟦X⟧} (hF : IsTriangular F)
    (hG : IsTriangular G) : evalTri a (F * G) = evalTri a F * evalTri a G := by
  have hA : ∀ k m, m < k → coeff m (coeff k F * a ^ k) = 0 := fun k _ hmk ↦ by
    rw [mul_comm]
    exact coeff_mul_of_lt_order ((Nat.cast_lt.mpr hmk).trans_le (hF.le_order_coeff k))
  have hB : ∀ k m, m < k → coeff m (coeff k G * a ^ k) = 0 := fun k _ hmk ↦ by
    rw [mul_comm]
    exact coeff_mul_of_lt_order ((Nat.cast_lt.mpr hmk).trans_le (hG.le_order_coeff k))
  exact (mk_sum_range_mul_pow_eq a F G hA hB).symm
/-- `evalTri a` sends `C s * F` to `s * evalTri a F` when `F` is triangular. -/
theorem evalTri_C_mul (a s : R⟦X⟧) {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) :
    evalTri a (C s * F) = s * evalTri a F := by
  rw [evalTri_mul a (isTriangular_C s) hF, evalTri_C]
/-- `evalTri a` preserves powers on triangular series. -/
theorem evalTri_pow (a : R⟦X⟧) {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) (n : ℕ) :
    evalTri a (F ^ n) = evalTri a F ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, evalTri_mul a (hF.pow n) hF, ih]
end EvalTriMul

section BivarOfSeq
section Raw
variable {R : Type*}

/-- Construct a bivariate power series `R⟦X⟧⟦X⟧` from a sequence `s : ℕ → R⟦X⟧`. -/
noncomputable def bivarOfSeq (s : ℕ → R⟦X⟧) : R⟦X⟧⟦X⟧ := mk s
/-- Definitional expansion of `PowerSeries.bivarOfSeq`. -/
theorem bivarOfSeq_def (s : ℕ → R⟦X⟧) : bivarOfSeq s = mk s := rfl
end Raw

section Semiring
variable {R : Type*} [Semiring R]

@[simp, grind =] theorem coeff_bivarOfSeq (s : ℕ → R⟦X⟧) (k : ℕ) :
    coeff k (bivarOfSeq s) = s k := coeff_mk k s
/-- If `coeff n (s i) = 0` whenever `n < i`, then `bivarOfSeq s` is triangular. -/
theorem isTriangular_bivarOfSeq {s : ℕ → R⟦X⟧}
    (hs : ∀ i n, n < i → coeff n (s i) = 0) : IsTriangular (bivarOfSeq s) := fun k m hmk ↦ by
  rw [coeff_bivarOfSeq]; exact hs k m hmk
/-- If `coeff n (s i) = 0` whenever `n < i`, then `bivarOfSeq (fun i ↦ s (i + 1))` is
triangular. -/
theorem isTriangular_bivarOfSeq_succ {s : ℕ → R⟦X⟧}
    (hs : ∀ i n, n < i → coeff n (s i) = 0) :
    IsTriangular (bivarOfSeq fun i ↦ s (i + 1)) := fun k m hmk ↦ by
  rw [coeff_bivarOfSeq]; exact hs (k + 1) m (by omega)
end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Evaluating `bivarOfSeq s` at `u = 1` sums `coeff m (s k)` over `k ≤ m`. -/
theorem evalTri_one_bivarOfSeq (s : ℕ → R⟦X⟧) :
    evalTri 1 (bivarOfSeq s) =
      mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (s k) := by ext m; simp
/-- Coefficientwise formula for `evalTri 1 (bivarOfSeq s)`. -/
theorem coeff_evalTri_one_bivarOfSeq (s : ℕ → R⟦X⟧) (m : ℕ) :
    coeff m (evalTri 1 (bivarOfSeq s)) = ∑ k ∈ Finset.range (m + 1), coeff m (s k) := by simp
/-- Evaluating `bivarOfSeq (fun i ↦ s (i + 1))` at `u = 1` sums `coeff m (s (k + 1))` over
`k ≤ m`. -/
theorem evalTri_one_bivarOfSeq_succ (s : ℕ → R⟦X⟧) :
    evalTri 1 (bivarOfSeq fun i ↦ s (i + 1)) =
      mk fun m ↦ ∑ k ∈ Finset.range (m + 1), coeff m (s (k + 1)) := by ext m; simp
/-- Coefficientwise formula for `evalTri 1 (bivarOfSeq (fun i ↦ s (i + 1)))`. -/
theorem coeff_evalTri_one_bivarOfSeq_succ (s : ℕ → R⟦X⟧) (m : ℕ) :
    coeff m (evalTri 1 (bivarOfSeq fun i ↦ s (i + 1))) =
      ∑ k ∈ Finset.range (m + 1), coeff m (s (k + 1)) := by simp
/-- Under `n < i → coeff n (s i) = 0`, `evalTri 1 (bivarOfSeq (fun i ↦ s (i + 1)))` sums
`coeff m (s (k + 1))` over `k < m`. -/
theorem evalTri_one_bivarOfSeq_succ_of_lt {s : ℕ → R⟦X⟧}
    (hs : ∀ i n, n < i → coeff n (s i) = 0) :
    evalTri 1 (bivarOfSeq fun i ↦ s (i + 1)) =
      mk fun m ↦ ∑ k ∈ Finset.range m, coeff m (s (k + 1)) := by
  ext m; rw [evalTri_one_bivarOfSeq_succ, coeff_mk, coeff_mk, Finset.sum_range_succ,
    hs (m + 1) m (Nat.lt_succ_self m), add_zero]
/-- Coefficientwise form of `evalTri_one_bivarOfSeq_succ_of_lt`. -/
theorem coeff_evalTri_one_bivarOfSeq_succ_of_lt {s : ℕ → R⟦X⟧}
    (hs : ∀ i n, n < i → coeff n (s i) = 0) (m : ℕ) :
    coeff m (evalTri 1 (bivarOfSeq fun i ↦ s (i + 1))) =
      ∑ k ∈ Finset.range m, coeff m (s (k + 1)) := by
  rw [evalTri_one_bivarOfSeq_succ_of_lt hs, coeff_mk]
end CommSemiring

end BivarOfSeq

end Triangular

section EvenOddU

section Semiring
variable {R : Type*} [Semiring R]

/-- The even part of `F : R⟦X⟧⟦X⟧` in the outer indeterminate `u`. -/
noncomputable def evenPartU (F : R⟦X⟧⟦X⟧) : R⟦X⟧⟦X⟧ :=
  mk fun k ↦ if Even k then coeff k F else 0

/-- Definitional expansion of `PowerSeries.evenPartU`. -/
theorem evenPartU_def (F : R⟦X⟧⟦X⟧) :
    evenPartU F = mk fun k ↦ if Even k then coeff k F else 0 := rfl

/-- The odd part of `F : R⟦X⟧⟦X⟧` in the outer indeterminate `u`. -/
noncomputable def oddPartU (F : R⟦X⟧⟦X⟧) : R⟦X⟧⟦X⟧ :=
  mk fun k ↦ if Odd k then coeff k F else 0

/-- Definitional expansion of `PowerSeries.oddPartU`. -/
theorem oddPartU_def (F : R⟦X⟧⟦X⟧) :
    oddPartU F = mk fun k ↦ if Odd k then coeff k F else 0 := rfl

@[simp, grind =] theorem coeff_evenPartU (F : R⟦X⟧⟦X⟧) (k : ℕ) :
    coeff k (evenPartU F) = if Even k then coeff k F else 0 := coeff_mk k _

@[simp, grind =] theorem coeff_oddPartU (F : R⟦X⟧⟦X⟧) (k : ℕ) :
    coeff k (oddPartU F) = if Odd k then coeff k F else 0 := coeff_mk k _

/-- Outer coefficient of `evenPartU F` at an even index. -/
theorem coeff_evenPartU_of_even (F : R⟦X⟧⟦X⟧) {k : ℕ} (hk : Even k) :
    coeff k (evenPartU F) = coeff k F := by simp [hk]
/-- Outer coefficient of `evenPartU F` at an odd index vanishes. -/
theorem coeff_evenPartU_of_odd (F : R⟦X⟧⟦X⟧) {k : ℕ} (hk : Odd k) :
    coeff k (evenPartU F) = 0 := by simp [Nat.not_even_iff_odd.mpr hk]
/-- Outer coefficient of `oddPartU F` at an odd index. -/
theorem coeff_oddPartU_of_odd (F : R⟦X⟧⟦X⟧) {k : ℕ} (hk : Odd k) :
    coeff k (oddPartU F) = coeff k F := by simp [hk]
/-- Outer coefficient of `oddPartU F` at an even index vanishes. -/
theorem coeff_oddPartU_of_even (F : R⟦X⟧⟦X⟧) {k : ℕ} (hk : Even k) :
    coeff k (oddPartU F) = 0 := by simp [Nat.not_odd_iff_even.mpr hk]
/-- Even-indexed outer coefficient of `evenPartU F`. -/
theorem coeff_two_mul_evenPartU (F : R⟦X⟧⟦X⟧) (k : ℕ) :
    coeff (2 * k) (evenPartU F) = coeff (2 * k) F := coeff_evenPartU_of_even F (even_two_mul k)
/-- Odd-indexed outer coefficient of `evenPartU F` vanishes. -/
theorem coeff_two_mul_add_one_evenPartU (F : R⟦X⟧⟦X⟧) (k : ℕ) :
    coeff (2 * k + 1) (evenPartU F) = 0 := coeff_evenPartU_of_odd F (odd_two_mul_add_one k)
/-- Even-indexed outer coefficient of `oddPartU F` vanishes. -/
theorem coeff_two_mul_oddPartU (F : R⟦X⟧⟦X⟧) (k : ℕ) :
    coeff (2 * k) (oddPartU F) = 0 := coeff_oddPartU_of_even F (even_two_mul k)
/-- Odd-indexed outer coefficient of `oddPartU F`. -/
theorem coeff_two_mul_add_one_oddPartU (F : R⟦X⟧⟦X⟧) (k : ℕ) :
    coeff (2 * k + 1) (oddPartU F) = coeff (2 * k + 1) F :=
  coeff_oddPartU_of_odd F (odd_two_mul_add_one k)

@[simp] theorem constantCoeff_evenPartU (F : R⟦X⟧⟦X⟧) :
    constantCoeff (evenPartU F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evenPartU]
  simp only [Even.zero, ↓reduceIte]; rw [coeff_zero_eq_constantCoeff_apply]
@[simp] theorem constantCoeff_oddPartU (F : R⟦X⟧⟦X⟧) :
    constantCoeff (oddPartU F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_oddPartU]; simp [Nat.not_odd_zero]
@[simp] theorem evenPartU_add_oddPartU (F : R⟦X⟧⟦X⟧) : evenPartU F + oddPartU F = F := by
  ext1 k; simp only [map_add, coeff_evenPartU, coeff_oddPartU]
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk, Nat.not_odd_iff_even.mpr hk]
  · simp [hk, Nat.not_even_iff_odd.mpr hk]

@[simp] theorem evenPartU_zero : evenPartU (0 : R⟦X⟧⟦X⟧) = 0 := by ext1 k; simp
@[simp] theorem oddPartU_zero : oddPartU (0 : R⟦X⟧⟦X⟧) = 0 := by ext1 k; simp
@[simp] theorem evenPartU_C (s : R⟦X⟧) : evenPartU (C s : R⟦X⟧⟦X⟧) = C s := by
  ext1 (_ | k) <;> simp
@[simp] theorem oddPartU_C (s : R⟦X⟧) : oddPartU (C s : R⟦X⟧⟦X⟧) = 0 := by
  ext1 (_ | k) <;> simp
@[simp] theorem evenPartU_X : evenPartU (X : R⟦X⟧⟦X⟧) = 0 := by
  ext1 (_ | _ | k) <;> simp [coeff_X]
@[simp] theorem oddPartU_X : oddPartU (X : R⟦X⟧⟦X⟧) = X := by
  ext1 (_ | _ | k) <;> simp [coeff_X]
@[simp] theorem evenPartU_add (F G : R⟦X⟧⟦X⟧) :
    evenPartU (F + G) = evenPartU F + evenPartU G := by
  ext1 k; simp only [coeff_evenPartU, map_add]; split_ifs <;> simp
@[simp] theorem oddPartU_add (F G : R⟦X⟧⟦X⟧) :
    oddPartU (F + G) = oddPartU F + oddPartU G := by
  ext1 k; simp only [coeff_oddPartU, map_add]; split_ifs <;> simp
@[simp] theorem evenPartU_evenPartU (F : R⟦X⟧⟦X⟧) :
    evenPartU (evenPartU F) = evenPartU F := by
  ext1 k; simp only [coeff_evenPartU]; split_ifs <;> rfl
@[simp] theorem oddPartU_oddPartU (F : R⟦X⟧⟦X⟧) :
    oddPartU (oddPartU F) = oddPartU F := by
  ext1 k; simp only [coeff_oddPartU]; split_ifs <;> rfl
@[simp] theorem evenPartU_oddPartU (F : R⟦X⟧⟦X⟧) : evenPartU (oddPartU F) = 0 := by
  ext1 k; simp only [coeff_evenPartU, coeff_oddPartU, map_zero]
  split_ifs with h1 h2
  · exact absurd h2 (Nat.not_odd_iff_even.mpr h1)
  · rfl
  · rfl
@[simp] theorem oddPartU_evenPartU (F : R⟦X⟧⟦X⟧) : oddPartU (evenPartU F) = 0 := by
  ext1 k; simp only [coeff_oddPartU, coeff_evenPartU, map_zero]
  split_ifs with h1 h2
  · exact absurd h1 (Nat.not_odd_iff_even.mpr h2)
  · rfl
  · rfl

/-- `evenPartU` preserves triangularity. -/
theorem isTriangular_evenPartU {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) :
    IsTriangular (evenPartU F) := fun k m hmk ↦ by by_cases hk : Even k <;> simp [hk, hF k m hmk]

/-- `oddPartU` preserves triangularity. -/
theorem isTriangular_oddPartU {F : R⟦X⟧⟦X⟧} (hF : IsTriangular F) :
    IsTriangular (oddPartU F) := fun k m hmk ↦ by by_cases hk : Odd k <;> simp [hk, hF k m hmk]
end Semiring

section CommRing
variable {R : Type*} [CommRing R]

@[simp] theorem evenPartU_neg (F : R⟦X⟧⟦X⟧) : evenPartU (-F) = -evenPartU F := by
  ext1 k; simp only [coeff_evenPartU, map_neg]; split_ifs <;> simp
@[simp] theorem oddPartU_neg (F : R⟦X⟧⟦X⟧) : oddPartU (-F) = -oddPartU F := by
  ext1 k; simp only [coeff_oddPartU, map_neg]; split_ifs <;> simp
@[simp] theorem evenPartU_sub (F G : R⟦X⟧⟦X⟧) :
    evenPartU (F - G) = evenPartU F - evenPartU G := by
  ext1 k; simp only [coeff_evenPartU, map_sub]; split_ifs <;> simp
@[simp] theorem oddPartU_sub (F G : R⟦X⟧⟦X⟧) :
    oddPartU (F - G) = oddPartU F - oddPartU G := by
  ext1 k; simp only [coeff_oddPartU, map_sub]; split_ifs <;> simp

/-- Twice the outer even part equals `F + F(-u)`. -/
theorem two_mul_evenPartU (F : R⟦X⟧⟦X⟧) : 2 * evenPartU F = F + rescale (-1) F := by
  ext1 k; simp only [coeff_ofNat_mul, coeff_evenPartU, map_add, coeff_rescale]
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk, hk.neg_one_pow, two_mul]
  · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]

/-- Twice the outer odd part equals `F - F(-u)`. -/
theorem two_mul_oddPartU (F : R⟦X⟧⟦X⟧) : 2 * oddPartU F = F - rescale (-1) F := by
  ext1 k; simp only [coeff_ofNat_mul, coeff_oddPartU, map_sub, coeff_rescale]
  rcases Nat.even_or_odd k with hk | hk
  · simp [Nat.not_odd_iff_even.mpr hk, hk.neg_one_pow]
  · simp [hk, hk.neg_one_pow, two_mul, sub_neg_eq_add]
end CommRing

end EvenOddU

section GeometricU

section Semiring
variable {R : Type*} [Semiring R]

/-- The geometric series `∑ k ≥ 0, r^k u^k` in `R⟦X⟧⟦X⟧`. -/
noncomputable def geomSeriesU (r : R⟦X⟧) : R⟦X⟧⟦X⟧ := mk fun k ↦ r ^ k

/-- Definitional expansion of `PowerSeries.geomSeriesU`. -/
theorem geomSeriesU_def (r : R⟦X⟧) : geomSeriesU r = mk fun k ↦ r ^ k := rfl

@[simp, grind =]
theorem coeff_geomSeriesU (r : R⟦X⟧) (k : ℕ) : coeff k (geomSeriesU r) = r ^ k := coeff_mk k _

@[simp] theorem constantCoeff_geomSeriesU (r : R⟦X⟧) :
    constantCoeff (geomSeriesU r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_geomSeriesU, pow_zero]

/-- `geomSeriesU r` is triangular whenever `constantCoeff r = 0`. -/
theorem isTriangular_geomSeriesU {r : R⟦X⟧} (hr : constantCoeff r = 0) :
    IsTriangular (geomSeriesU r) := fun k m hmk ↦ by
  rw [coeff_geomSeriesU]
  exact coeff_of_lt_order m
    ((Nat.cast_lt.mpr hmk).trans_le (le_order_pow_of_constantCoeff_eq_zero k hr))

/-- The even geometric series `∑ k ≥ 0, r^k u^(2k)` in `R⟦X⟧⟦X⟧`. -/
noncomputable def evenGeomSeriesU (r : R⟦X⟧) : R⟦X⟧⟦X⟧ :=
  mk fun k ↦ if Even k then r ^ (k / 2) else 0

/-- Definitional expansion of `PowerSeries.evenGeomSeriesU`. -/
theorem evenGeomSeriesU_def (r : R⟦X⟧) :
    evenGeomSeriesU r = mk fun k ↦ if Even k then r ^ (k / 2) else 0 := rfl

@[simp, grind =] theorem coeff_evenGeomSeriesU (r : R⟦X⟧) (k : ℕ) :
    coeff k (evenGeomSeriesU r) = if Even k then r ^ (k / 2) else 0 := coeff_mk k _

/-- Even-indexed outer coefficient of `evenGeomSeriesU r`. -/
theorem coeff_two_mul_evenGeomSeriesU (r : R⟦X⟧) (k : ℕ) :
    coeff (2 * k) (evenGeomSeriesU r) = r ^ k := by simp [even_two_mul k]

/-- Odd-indexed outer coefficient of `evenGeomSeriesU r` vanishes. -/
theorem coeff_two_mul_add_one_evenGeomSeriesU (r : R⟦X⟧) (k : ℕ) :
    coeff (2 * k + 1) (evenGeomSeriesU r) = 0 := by
  simp [Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)]

@[simp] theorem constantCoeff_evenGeomSeriesU (r : R⟦X⟧) :
    constantCoeff (evenGeomSeriesU r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evenGeomSeriesU]; simp [Even.zero]

/-- `evenGeomSeriesU r` is triangular whenever `constantCoeff r = 0` and `coeff 1 r = 0`. -/
theorem isTriangular_evenGeomSeriesU {r : R⟦X⟧} (hr0 : constantCoeff r = 0)
    (hr1 : coeff 1 r = 0) : IsTriangular (evenGeomSeriesU r) := by
  have hr2 : (2 : ℕ∞) ≤ r.order := by
    refine nat_le_order r 2 fun i hi ↦ ?_
    rcases i with _ | _ | i
    · rwa [coeff_zero_eq_constantCoeff_apply]
    · exact hr1
    · omega
  intro k m hmk; rw [coeff_evenGeomSeriesU]
  split_ifs with hk
  · rcases hk with ⟨j, rfl⟩
    rw [show (j + j) / 2 = j by omega]
    have hord : ((j + j : ℕ) : ℕ∞) ≤ (r ^ j).order := by
      have hmul : j • (2 : ℕ∞) ≤ j • r.order := nsmul_le_nsmul_right hr2 j
      refine le_trans ?_ (hmul.trans (le_order_pow r j))
      rw [nsmul_eq_mul, Nat.cast_add]; simp [mul_two]
    exact coeff_of_lt_order m ((Nat.cast_lt.mpr hmk).trans_le hord)
  · simp

/-- `evenGeomSeriesU (s ^ 2)` is triangular whenever `constantCoeff s = 0`. -/
theorem isTriangular_evenGeomSeriesU_sq {s : R⟦X⟧} (hs : constantCoeff s = 0) :
    IsTriangular (evenGeomSeriesU (s ^ 2)) :=
  isTriangular_evenGeomSeriesU (by simp [hs]) <|
    coeff_of_lt_order 1 ((by decide : (1 : ℕ∞) < 2).trans_le
      (le_order_pow_of_constantCoeff_eq_zero 2 hs))

/-- `evenGeomSeriesU (s ^ 2)` equals `evenPartU (geomSeriesU s)`. -/
theorem evenGeomSeriesU_sq_eq_evenPartU_geomSeriesU (s : R⟦X⟧) :
    evenGeomSeriesU (s ^ 2) = evenPartU (geomSeriesU s) := by
  ext1 k; rw [coeff_evenGeomSeriesU, coeff_evenPartU, coeff_geomSeriesU]
  split_ifs with hk
  · rw [← pow_mul, Nat.mul_div_cancel' hk.two_dvd]
  · rfl
end Semiring

section CommRing
variable {R : Type*} [CommRing R]

@[simp] theorem one_sub_C_mul_X_mul_geomSeriesU (r : R⟦X⟧) :
    (1 - C r * X) * geomSeriesU r = 1 := by
  ext1 (_ | k)
  · simp
  · simp [sub_mul, mul_assoc, pow_succ']
@[simp] theorem geomSeriesU_mul_one_sub_C_mul_X (r : R⟦X⟧) :
    geomSeriesU r * (1 - C r * X) = 1 := by
  rw [mul_comm, one_sub_C_mul_X_mul_geomSeriesU]
/-- Solving `(1 - C r * X) * F = G` in `R⟦X⟧⟦X⟧` via `geomSeriesU r`. -/
theorem eq_geomSeriesU_mul_of_mul_eq {r : R⟦X⟧} {F G : R⟦X⟧⟦X⟧}
    (h : (1 - C r * X) * F = G) : F = geomSeriesU r * G := by
  calc F = (geomSeriesU r * (1 - C r * X)) * F := by simp
    _ = geomSeriesU r * ((1 - C r * X) * F) := mul_assoc _ _ _
    _ = geomSeriesU r * G := by rw [h]
@[simp] theorem one_sub_C_mul_X_sq_mul_evenGeomSeriesU (r : R⟦X⟧) :
    (1 - C r * X ^ 2) * evenGeomSeriesU r = 1 := by
  ext1 k
  rcases k with _ | _ | k
  · simp [sub_mul, mul_assoc]
  · simp [sub_mul, mul_assoc, coeff_X_pow_mul']
  · have hadd : k + 1 + 1 = k + 2 := rfl
    have hne : k + 2 ≠ 0 := by omega
    simp only [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, hadd, coeff_X_pow_mul,
      coeff_evenGeomSeriesU, coeff_one, hne, ↓reduceIte, Nat.even_add, even_two, iff_true]
    split_ifs with hk
    · have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hdiv, pow_succ', sub_self]
    · simp
@[simp] theorem evenGeomSeriesU_mul_one_sub_C_mul_X_sq (r : R⟦X⟧) :
    evenGeomSeriesU r * (1 - C r * X ^ 2) = 1 := by
  rw [mul_comm, one_sub_C_mul_X_sq_mul_evenGeomSeriesU]
/-- Solving `(1 - C r * X ^ 2) * F = G` in `R⟦X⟧⟦X⟧` via `evenGeomSeriesU r`. -/
theorem eq_evenGeomSeriesU_mul_of_mul_eq {r : R⟦X⟧} {F G : R⟦X⟧⟦X⟧}
    (h : (1 - C r * X ^ 2) * F = G) : F = evenGeomSeriesU r * G := by
  calc F = (evenGeomSeriesU r * (1 - C r * X ^ 2)) * F := by simp
    _ = evenGeomSeriesU r * ((1 - C r * X ^ 2) * F) := mul_assoc _ _ _
    _ = evenGeomSeriesU r * G := by rw [h]
end CommRing
end GeometricU

end Papers.arxiv_2402_01429
