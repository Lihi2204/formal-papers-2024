module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Growth.GreenSeries
public import PaperLib.RingTheory.PowerSeries.DFiniteClosure

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Rational Substitution Series and `x`-Segment Generating Functions

This module establishes the rational formal power series `(1 + X²)⁻¹`, `X / (1 + X²)`,
`(1 - X²)⁻¹`, and the closed-form substitution identity for the `{x, x⁻¹}`-segment generating
series `xSegSeries a = ∑_{k ≥ 0} C(2k + a, k) X^{2k + a}` needed for the weighted
Bartholdi–Grigorchuk reduction in Corentin Bodart, *A virtually nilpotent group whose Green series
is not D-finite* (`arXiv:2409.13395`).

## Main declarations

* `Papers.arxiv_2409_13395.invOneAddXSq`, `Papers.arxiv_2409_13395.subX`,
  `Papers.arxiv_2409_13395.invOneSubXSq`,
  `Papers.arxiv_2409_13395.one_add_X_sq_mul_invOneAddXSq`,
  `Papers.arxiv_2409_13395.one_add_X_sq_mul_subX`,
  `Papers.arxiv_2409_13395.one_sub_X_sq_mul_invOneSubXSq`,
  `Papers.arxiv_2409_13395.isAlgebraic_of_poly_mul_eq`,
  `Papers.arxiv_2409_13395.isAlgebraic_invOneAddXSq`,
  `Papers.arxiv_2409_13395.isAlgebraic_subX`,
  `Papers.arxiv_2409_13395.isAlgebraic_invOneSubXSq`,
  `Papers.arxiv_2409_13395.isIntDFinite_invOneAddXSq`,
  `Papers.arxiv_2409_13395.isIntDFinite_invOneSubXSq`.
* `Papers.arxiv_2409_13395.xSegCount`, `Papers.arxiv_2409_13395.xSegSeries`,
  `Papers.arxiv_2409_13395.coeff_xSegSeries_eq_multisetWalkCount_intSymmetric`,
  `Papers.arxiv_2409_13395.two_mul_X_mul_xSegSeries_one`,
  `Papers.arxiv_2409_13395.xSegSeries_succ_eq`,
  `Papers.arxiv_2409_13395.subst_subX_xSegSeries`.

## Source correspondence

* `Source_files/sec3_proof.tex` (`\label{sec:main_proof}`):
  * Section 3.2 (substitution `z ↦ z / (1 + z²)` collapsing backtracking `{x, x⁻¹}`-segments):
    `Papers.arxiv_2409_13395.subX`, `Papers.arxiv_2409_13395.invOneAddXSq`,
    `Papers.arxiv_2409_13395.invOneSubXSq`,
    `Papers.arxiv_2409_13395.xSegSeries`, `Papers.arxiv_2409_13395.subst_subX_xSegSeries`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2409_13395

/-! ### Part 1: Rational Power Series and the `x`-Segment Substitution Lemma -/

section RationalSeries

/-- The formal power series `(1 + X²)⁻¹ = ∑_{k ≥ 0} (-1)^k X^{2k}` in `ℤ⟦X⟧`. -/
noncomputable def invOneAddXSq : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then (-1 : ℤ) ^ (n / 2) else 0

/-- Coefficient formula for `invOneAddXSq`. -/
@[simp]
theorem coeff_invOneAddXSq (n : ℕ) :
    PowerSeries.coeff n invOneAddXSq = if Even n then (-1 : ℤ) ^ (n / 2) else 0 :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `invOneAddXSq` is `1`. -/
@[simp]
theorem constantCoeff_invOneAddXSq : PowerSeries.constantCoeff invOneAddXSq = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invOneAddXSq]
  simp

/-- `(1 + X²) * invOneAddXSq = 1` in `ℤ⟦X⟧`. -/
theorem one_add_X_sq_mul_invOneAddXSq :
    (1 + PowerSeries.X ^ 2) * invOneAddXSq = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp
  · simp
  · by_cases hn : Even n
    · have hn2 : Even (n + 2) := hn.add even_two
      simp only [show n + 1 + 1 = n + 2 by ring, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel_right, coeff_invOneAddXSq, PowerSeries.coeff_one, Nat.succ_ne_zero]
      rw [ite_eq_left hn2, ite_eq_left hn, show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]
      ring
    · have hn2 : ¬ Even (n + 2) := fun h ↦ hn (by rw [Nat.even_iff] at h ⊢; omega)
      simp only [show n + 1 + 1 = n + 2 by ring, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel_right, coeff_invOneAddXSq, PowerSeries.coeff_one, Nat.succ_ne_zero]
      rw [ite_eq_right hn2, ite_eq_right hn, add_zero]

/-- The rational substitution series `subX = X / (1 + X²) = X * invOneAddXSq` in `ℤ⟦X⟧`. -/
noncomputable def subX : ℤ⟦X⟧ :=
  PowerSeries.X * invOneAddXSq

/-- Definitional unfolding of `Papers.arxiv_2409_13395.subX`. -/
theorem subX_def : subX = PowerSeries.X * invOneAddXSq := rfl

/-- The constant coefficient of `subX` is `0`. -/
@[simp]
theorem constantCoeff_subX : PowerSeries.constantCoeff subX = 0 := by
  rw [subX, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- `subX` admits formal power series substitution. -/
theorem hasSubst_subX : PowerSeries.HasSubst subX :=
  PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_subX

/-- `(1 + X²) * subX = X` in `ℤ⟦X⟧`. -/
theorem one_add_X_sq_mul_subX :
    (1 + PowerSeries.X ^ 2) * subX = PowerSeries.X := by
  calc (1 + PowerSeries.X ^ 2) * subX
      = PowerSeries.X * ((1 + PowerSeries.X ^ 2) * invOneAddXSq) := by rw [subX]; ring
    _ = PowerSeries.X := by rw [one_add_X_sq_mul_invOneAddXSq, mul_one]

/-- `subX` is nonzero in `ℤ⟦X⟧`. -/
theorem subX_ne_zero : subX ≠ 0 := by
  intro h
  have h1 := one_add_X_sq_mul_subX
  rw [h, mul_zero] at h1
  exact PowerSeries.X_ne_zero h1.symm

/-- The formal power series `(1 - X²)⁻¹ = ∑_{k ≥ 0} X^{2k}` in `ℤ⟦X⟧`. -/
noncomputable def invOneSubXSq : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then 1 else 0

/-- Coefficient formula for `invOneSubXSq`. -/
@[simp]
theorem coeff_invOneSubXSq (n : ℕ) :
    PowerSeries.coeff n invOneSubXSq = if Even n then 1 else 0 :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `invOneSubXSq` is `1`. -/
@[simp]
theorem constantCoeff_invOneSubXSq : PowerSeries.constantCoeff invOneSubXSq = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invOneSubXSq]
  simp

/-- `(1 - X²) * invOneSubXSq = 1` in `ℤ⟦X⟧`. -/
theorem one_sub_X_sq_mul_invOneSubXSq :
    (1 - PowerSeries.X ^ 2) * invOneSubXSq = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | n
  · simp
  · simp
  · by_cases hn : Even n
    · have hn2 : Even (n + 2) := hn.add even_two
      simp only [show n + 1 + 1 = n + 2 by ring, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel_right, coeff_invOneSubXSq, PowerSeries.coeff_one, Nat.succ_ne_zero]
      rw [ite_eq_left hn2, ite_eq_left hn, sub_self]
    · have hn2 : ¬ Even (n + 2) := fun h ↦ hn (by rw [Nat.even_iff] at h ⊢; omega)
      simp only [show n + 1 + 1 = n + 2 by ring, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel_right, coeff_invOneSubXSq, PowerSeries.coeff_one, Nat.succ_ne_zero]
      rw [ite_eq_right hn2, ite_eq_right hn, sub_self]

/-- `(1 - X²)^m * invOneSubXSq^m = 1` for every `m : ℕ`. -/
theorem one_sub_X_sq_pow_mul_invOneSubXSq_pow (m : ℕ) :
    (1 - PowerSeries.X ^ 2) ^ m * invOneSubXSq ^ m = 1 := by
  rw [← mul_pow, one_sub_X_sq_mul_invOneSubXSq, one_pow]

/-- Any integer power series satisfying a nontrivial linear polynomial relation `p * f = q` is
algebraic over `ℚ[X]` after mapping into `ℚ⟦X⟧`. -/
theorem isAlgebraic_of_poly_mul_eq {f : ℤ⟦X⟧} {p q : ℤ[X]} (hp : p ≠ 0)
    (heq : (p : ℤ⟦X⟧) * f = (q : ℤ⟦X⟧)) :
    IsAlgebraic ℚ[X] (f.map (Int.castRingHom ℚ)) := by
  let pq : ℚ[X] := p.map (Int.castRingHom ℚ)
  let qq : ℚ[X] := q.map (Int.castRingHom ℚ)
  have hpq : pq ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hp
  refine ⟨Polynomial.C pq * Polynomial.X - Polynomial.C qq, fun h0 ↦ ?_, ?_⟩
  · have h1 := congrArg (fun r : (ℚ[X])[X] ↦ r.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    exact hpq h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) heq
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at hmap
    have halg : ∀ r : ℚ[X], algebraMap ℚ[X] ℚ⟦X⟧ r = (r : ℚ⟦X⟧) := fun r ↦ by
      rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
      rfl
    rw [halg pq, halg qq, hmap, sub_self]

/-- The rational image of `invOneAddXSq` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_invOneAddXSq :
    IsAlgebraic ℚ[X] (invOneAddXSq.map (Int.castRingHom ℚ)) := by
  refine isAlgebraic_of_poly_mul_eq (p := 1 + Polynomial.X ^ 2) (q := 1) ?_ ?_
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp at h
  · simpa only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
      one_add_X_sq_mul_invOneAddXSq

/-- The rational image of `subX` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_subX :
    IsAlgebraic ℚ[X] (subX.map (Int.castRingHom ℚ)) := by
  refine isAlgebraic_of_poly_mul_eq (p := 1 + Polynomial.X ^ 2) (q := Polynomial.X) ?_ ?_
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp at h
  · simpa only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
      one_add_X_sq_mul_subX

/-- The rational image of `invOneSubXSq` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_invOneSubXSq :
    IsAlgebraic ℚ[X] (invOneSubXSq.map (Int.castRingHom ℚ)) := by
  refine isAlgebraic_of_poly_mul_eq (p := 1 - Polynomial.X ^ 2) (q := 1) ?_ ?_
  · intro h0
    have h := congrArg (fun r : ℤ[X] ↦ r.coeff 0) h0
    simp at h
  · simpa only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
      one_sub_X_sq_mul_invOneSubXSq

/-- `invOneAddXSq` is integer D-finite. -/
theorem isIntDFinite_invOneAddXSq : PowerSeries.IsIntDFinite invOneAddXSq :=
  PowerSeries.IsIntDFinite.of_isAlgebraic isAlgebraic_invOneAddXSq

/-- `invOneSubXSq` is integer D-finite. -/
theorem isIntDFinite_invOneSubXSq : PowerSeries.IsIntDFinite invOneSubXSq :=
  PowerSeries.IsIntDFinite.of_isAlgebraic isAlgebraic_invOneSubXSq

end RationalSeries

section XSegmentSeries

/-- Number of length-`n` words over `{x, x⁻¹}` with total exponent magnitude `a`: equals
`n.choose ((n - a) / 2)` when `a ≤ n` and `n - a` is even, and `0` otherwise. -/
def xSegCount (a n : ℕ) : ℕ :=
  if a ≤ n ∧ Even (n - a) then n.choose ((n - a) / 2) else 0

/-- Definitional unfolding of `Papers.arxiv_2409_13395.xSegCount`. -/
theorem xSegCount_def (a n : ℕ) :
    xSegCount a n = if a ≤ n ∧ Even (n - a) then n.choose ((n - a) / 2) else 0 := rfl

/-- Generating series `W_a(X) = ∑_{k ≥ 0} C(2k + a, k) X^{2k + a}` of `{x, x⁻¹}`-words with
exponent magnitude `a`. -/
noncomputable def xSegSeries (a : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (xSegCount a n : ℤ)

/-- Coefficient formula for `xSegSeries`. -/
@[simp]
theorem coeff_xSegSeries (a n : ℕ) :
    PowerSeries.coeff n (xSegSeries a) = (xSegCount a n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The `n`-th coefficient of `xSegSeries |a|` equals the length-`n` walk count from `1` to `a` in
`Multiplicative ℤ` with `{x, x⁻¹}`. -/
theorem coeff_xSegSeries_eq_multisetWalkCount_intSymmetric (n : ℕ) (a : ℤ) :
    PowerSeries.coeff n (xSegSeries a.natAbs) =
      (Group.multisetWalkCount Group.intSymmetricMultiset n (Multiplicative.ofAdd a) : ℤ) := by
  rw [coeff_xSegSeries, Group.multisetWalkCount_intSymmetric_eq, xSegCount]

/-- `xSegSeries 0` is the Green series of `Multiplicative ℤ` with `{x, x⁻¹}`. -/
theorem xSegSeries_zero_eq_intSymmetric_greenSeries :
    xSegSeries 0 = Group.multisetGreenSeries Group.intSymmetricMultiset := by
  ext n
  have h := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric n 0
  have h1 : Multiplicative.ofAdd (0 : ℤ) = (1 : Multiplicative ℤ) := rfl
  rw [Int.natAbs_zero, h1] at h
  rw [h, Group.coeff_multisetGreenSeries]

/-- Constant coefficient of `xSegSeries a`. -/
@[simp]
theorem constantCoeff_xSegSeries (a : ℕ) :
    PowerSeries.constantCoeff (xSegSeries a) = if a = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_xSegSeries, xSegCount]
  by_cases ha : a = 0
  · subst ha; simp
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    simp [ha, Nat.not_le.mpr hpos]

private theorem intSymmetric_step (n : ℕ) (a : ℤ) :
    Group.multisetWalkCount Group.intSymmetricMultiset (n + 1) (Multiplicative.ofAdd a) =
      Group.multisetWalkCount Group.intSymmetricMultiset n (Multiplicative.ofAdd (a - 1)) +
      Group.multisetWalkCount Group.intSymmetricMultiset n (Multiplicative.ofAdd (a + 1)) := by
  rw [Group.multisetWalkCount_succ, Group.intSymmetricMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  have h1 : Multiplicative.ofAdd a * (Multiplicative.ofAdd (1 : ℤ))⁻¹ =
      Multiplicative.ofAdd (a - 1) := by
    rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  have h2 : Multiplicative.ofAdd a * (Multiplicative.ofAdd (-1 : ℤ))⁻¹ =
      Multiplicative.ofAdd (a + 1) := by
    rw [← ofAdd_neg, neg_neg, ← ofAdd_add]
  rw [h1, h2]

/-- Base identity relating `xSegSeries 1` and `xSegSeries 0`:
`2 * X * xSegSeries 1 = xSegSeries 0 - 1`. -/
theorem two_mul_X_mul_xSegSeries_one :
    2 * PowerSeries.X * xSegSeries 1 = xSegSeries 0 - 1 := by
  ext n
  rw [mul_assoc, show (2 : ℤ⟦X⟧) * (PowerSeries.X * xSegSeries 1) =
    PowerSeries.C (2 : ℤ) * (PowerSeries.X * xSegSeries 1) by simp,
    PowerSeries.coeff_C_mul, map_sub]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_xSegSeries, PowerSeries.coeff_one]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      sub_zero]
    have h0 := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric (n + 1) 0
    have h1 := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric n 1
    have hm1 := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric n (-1)
    simp only [Int.natAbs_zero, Int.natAbs_one, Int.natAbs_neg] at h0 h1 hm1
    rw [h0, intSymmetric_step n 0, zero_sub, zero_add, Nat.cast_add, ← h1, ← hm1, two_mul]

/-- Pascal-step recurrence for `xSegSeries`:
`xSegSeries (a + 1) = X * xSegSeries a + X * xSegSeries (a + 2)`. -/
theorem xSegSeries_succ_eq (a : ℕ) :
    xSegSeries (a + 1) = PowerSeries.X * xSegSeries a + PowerSeries.X * xSegSeries (a + 2) := by
  ext n
  rw [map_add]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_xSegSeries]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    have hmid := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric (n + 1) ((a + 1 : ℕ) : ℤ)
    have hlo := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric n (a : ℤ)
    have hhi := coeff_xSegSeries_eq_multisetWalkCount_intSymmetric n ((a + 2 : ℕ) : ℤ)
    simp only [Int.natAbs_natCast] at hmid hlo hhi
    rw [hmid, intSymmetric_step n ((a + 1 : ℕ) : ℤ)]
    have hsub : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
    have hadd : ((a + 1 : ℕ) : ℤ) + 1 = ((a + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub, hadd, Nat.cast_add, ← hlo, ← hhi]

private theorem subst_subX_xSegSeries_zero :
    (xSegSeries 0).subst subX = (1 + PowerSeries.X ^ 2) * invOneSubXSq := by
  have hsq : (1 - 4 * PowerSeries.X ^ 2) * (xSegSeries 0) ^ 2 = 1 := by
    rw [xSegSeries_zero_eq_intSymmetric_greenSeries]
    exact Group.one_sub_four_X_sq_mul_intSymmetric_greenSeries_sq
  have hsub := congrArg (PowerSeries.substAlgHom hasSubst_subX) hsq
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hasSubst_subX] at hsub
  have hfactor : ((1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX) ^ 2 =
      (1 + PowerSeries.X ^ 2) ^ 2 := by
    have h1 := congrArg ((1 + PowerSeries.X ^ 2) ^ 2 * ·) hsub
    rw [mul_one] at h1
    have hid : (1 + PowerSeries.X ^ 2) ^ 2 * (1 - 4 * subX ^ 2) = (1 - PowerSeries.X ^ 2) ^ 2 := by
      calc (1 + PowerSeries.X ^ 2) ^ 2 * (1 - 4 * subX ^ 2)
          = (1 + PowerSeries.X ^ 2) ^ 2 - 4 * ((1 + PowerSeries.X ^ 2) * subX) ^ 2 := by ring
        _ = (1 + PowerSeries.X ^ 2) ^ 2 - 4 * PowerSeries.X ^ 2 := by rw [one_add_X_sq_mul_subX]
        _ = (1 - PowerSeries.X ^ 2) ^ 2 := by ring
    calc ((1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX) ^ 2
        = (1 - PowerSeries.X ^ 2) ^ 2 * ((xSegSeries 0).subst subX) ^ 2 := by ring
      _ = (1 + PowerSeries.X ^ 2) ^ 2 * ((1 - 4 * subX ^ 2) * ((xSegSeries 0).subst subX) ^ 2) :=
          by rw [← hid]; ring
      _ = (1 + PowerSeries.X ^ 2) ^ 2 := h1
  have hprod : ((1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX - (1 + PowerSeries.X ^ 2)) *
      ((1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX + (1 + PowerSeries.X ^ 2)) = 0 := by
    linear_combination hfactor
  have hne : (1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX + (1 + PowerSeries.X ^ 2) ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [map_add, map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by decide), sub_zero, add_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_subX, map_zero] at hc
    simp [xSegCount_def] at hc
  have hlin : (1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX = 1 + PowerSeries.X ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)
  calc (xSegSeries 0).subst subX
      = invOneSubXSq * ((1 - PowerSeries.X ^ 2) * (xSegSeries 0).subst subX) := by
          rw [← mul_assoc, mul_comm invOneSubXSq, one_sub_X_sq_mul_invOneSubXSq, one_mul]
    _ = (1 + PowerSeries.X ^ 2) * invOneSubXSq := by rw [hlin, mul_comm]

private theorem subst_subX_xSegSeries_one :
    (xSegSeries 1).subst subX = PowerSeries.X * (1 + PowerSeries.X ^ 2) * invOneSubXSq := by
  have hsub := congrArg (PowerSeries.substAlgHom hasSubst_subX) two_mul_X_mul_xSegSeries_one
  simp only [map_mul, map_sub, map_one, map_ofNat, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hasSubst_subX] at hsub
  rw [subst_subX_xSegSeries_zero] at hsub
  have hmul : (2 * PowerSeries.X) * ((1 - PowerSeries.X ^ 2) * (xSegSeries 1).subst subX -
      PowerSeries.X * (1 + PowerSeries.X ^ 2)) = 0 := by
    have h1 := congrArg ((1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) * ·) hsub
    have hL : (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
        (2 * subX * (xSegSeries 1).subst subX) =
        (2 * PowerSeries.X) * ((1 - PowerSeries.X ^ 2) * (xSegSeries 1).subst subX) := by
      calc (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
            (2 * subX * (xSegSeries 1).subst subX)
          = 2 * ((1 + PowerSeries.X ^ 2) * subX) *
              ((1 - PowerSeries.X ^ 2) * (xSegSeries 1).subst subX) := by ring
        _ = (2 * PowerSeries.X) * ((1 - PowerSeries.X ^ 2) * (xSegSeries 1).subst subX) := by
              rw [one_add_X_sq_mul_subX]
    have hR : (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
        ((1 + PowerSeries.X ^ 2) * invOneSubXSq - 1) =
        (2 * PowerSeries.X) * (PowerSeries.X * (1 + PowerSeries.X ^ 2)) := by
      calc (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
            ((1 + PowerSeries.X ^ 2) * invOneSubXSq - 1)
          = (1 + PowerSeries.X ^ 2) ^ 2 * ((1 - PowerSeries.X ^ 2) * invOneSubXSq) -
              (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) := by ring
        _ = (1 + PowerSeries.X ^ 2) ^ 2 * 1 -
              (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) := by
              rw [one_sub_X_sq_mul_invOneSubXSq]
        _ = (2 * PowerSeries.X) * (PowerSeries.X * (1 + PowerSeries.X ^ 2)) := by ring
    rw [hL, hR] at h1
    linear_combination h1
  have h2X : (2 * PowerSeries.X : ℤ⟦X⟧) ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [show (2 : ℤ⟦X⟧) * PowerSeries.X = PowerSeries.C (2 : ℤ) * PowerSeries.X by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, map_zero] at hc
    omega
  have hlin : (1 - PowerSeries.X ^ 2) * (xSegSeries 1).subst subX =
      PowerSeries.X * (1 + PowerSeries.X ^ 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2X)
  calc (xSegSeries 1).subst subX
      = invOneSubXSq * ((1 - PowerSeries.X ^ 2) * (xSegSeries 1).subst subX) := by
          rw [← mul_assoc, mul_comm invOneSubXSq, one_sub_X_sq_mul_invOneSubXSq, one_mul]
    _ = PowerSeries.X * (1 + PowerSeries.X ^ 2) * invOneSubXSq := by rw [hlin, mul_comm]

/-- **Binomial–Pascal substitution identity**: for every `a : ℕ`,
`(xSegSeries a).subst subX = Xᵃ * (1 + X²) * invOneSubXSq`. -/
theorem subst_subX_xSegSeries (a : ℕ) :
    (xSegSeries a).subst subX = PowerSeries.X ^ a * (1 + PowerSeries.X ^ 2) * invOneSubXSq := by
  suffices h : ∀ n : ℕ,
      (xSegSeries n).subst subX = PowerSeries.X ^ n * (1 + PowerSeries.X ^ 2) * invOneSubXSq ∧
      (xSegSeries (n + 1)).subst subX =
        PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) * invOneSubXSq from (h a).1
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa only [pow_zero, one_mul] using subst_subX_xSegSeries_zero
    · simpa only [zero_add, pow_one] using subst_subX_xSegSeries_one
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := congrArg (PowerSeries.substAlgHom hasSubst_subX) (xSegSeries_succ_eq n)
    simp only [map_add, map_mul, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hasSubst_subX] at hrec
    rw [ih.1, ih.2] at hrec
    have hmul : PowerSeries.X * ((1 - PowerSeries.X ^ 2) * (xSegSeries (n + 2)).subst subX -
        PowerSeries.X ^ (n + 2) * (1 + PowerSeries.X ^ 2)) = 0 := by
      have h1 := congrArg ((1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) * ·) hrec
      have hL : (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
          (PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) * invOneSubXSq) =
          PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) ^ 2 := by
        calc (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
              (PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) * invOneSubXSq)
            = PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) ^ 2 *
                ((1 - PowerSeries.X ^ 2) * invOneSubXSq) := by ring
          _ = PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) ^ 2 := by
                rw [one_sub_X_sq_mul_invOneSubXSq, mul_one]
      have hR : (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
          (subX * (PowerSeries.X ^ n * (1 + PowerSeries.X ^ 2) * invOneSubXSq) +
           subX * (xSegSeries (n + 2)).subst subX) =
          PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) +
          PowerSeries.X * ((1 - PowerSeries.X ^ 2) * (xSegSeries (n + 2)).subst subX) := by
        calc (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2) *
              (subX * (PowerSeries.X ^ n * (1 + PowerSeries.X ^ 2) * invOneSubXSq) +
               subX * (xSegSeries (n + 2)).subst subX)
            = ((1 + PowerSeries.X ^ 2) * subX) * PowerSeries.X ^ n * (1 + PowerSeries.X ^ 2) *
                ((1 - PowerSeries.X ^ 2) * invOneSubXSq) +
              ((1 + PowerSeries.X ^ 2) * subX) *
                ((1 - PowerSeries.X ^ 2) * (xSegSeries (n + 2)).subst subX) := by ring
          _ = PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) +
              PowerSeries.X * ((1 - PowerSeries.X ^ 2) * (xSegSeries (n + 2)).subst subX) := by
                rw [one_add_X_sq_mul_subX, one_sub_X_sq_mul_invOneSubXSq]; ring
      rw [hL, hR] at h1
      have hdiff : (PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) ^ 2 -
          PowerSeries.X ^ (n + 1) * (1 + PowerSeries.X ^ 2) : ℤ⟦X⟧) =
          PowerSeries.X * (PowerSeries.X ^ (n + 2) * (1 + PowerSeries.X ^ 2)) := by ring
      linear_combination -h1 - hdiff
    have hlin : (1 - PowerSeries.X ^ 2) * (xSegSeries (n + 2)).subst subX =
        PowerSeries.X ^ (n + 2) * (1 + PowerSeries.X ^ 2) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left PowerSeries.X_ne_zero)
    calc (xSegSeries (n + 2)).subst subX
        = invOneSubXSq * ((1 - PowerSeries.X ^ 2) * (xSegSeries (n + 2)).subst subX) := by
            rw [← mul_assoc, mul_comm invOneSubXSq, one_sub_X_sq_mul_invOneSubXSq, one_mul]
      _ = PowerSeries.X ^ (n + 2) * (1 + PowerSeries.X ^ 2) * invOneSubXSq := by
            rw [hlin, mul_comm]

end XSegmentSeries

end Papers.arxiv_2409_13395
