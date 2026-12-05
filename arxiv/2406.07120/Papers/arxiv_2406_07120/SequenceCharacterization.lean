module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Quasi-Riordan Arrays", arXiv:2406.07120 (v1), https://arxiv.org/abs/2406.07120.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07120.SpecialCases

import Mathlib.Analysis.Real.Sqrt

/-!
# Total Positivity of Quasi-Riordan Arrays: Section 3 Sequence Characterization

This module formalizes Section 3 of Tian-Xiao He and Roksana Słowik, *Total Positivity of
Quasi-Riordan Arrays* (`arXiv:2406.07120v1`), developing the `A`-, `Z`-, and `W`-series and
production matrix `J` of normalized proper quasi-Riordan arrays, total-positivity transfer
from `J` to `[g, f]` and `(g, f)`, the minor characterization of totally nonnegative
quasi-Riordan production matrices, the rational two-term family, and the concluding witness
and Pólya-frequency analysis, all proved under standard Lean axioms.

## Main declarations

- **Quasi-Riordan `A`-, `Z`-, and `W`-series and production matrix**: `quasiASeries`,
  `quasiASeq`, `quasiZSeries`, `quasiZSeq`, `quasiWSeries`, `quasiWSeq`, `productionMatrix`.
- **Production-matrix identity and TP transfer**: `toMatrix_ltMul_productionMatrix`,
  `leadPrincipal_mul_productionMatrix`, `isTotallyNonneg_of_ltMul_eq_shiftRow`,
  `isTotallyNonneg_of_productionMatrix`,
  `isTotallyNonneg_and_toRiordanArray_of_productionMatrix`.
- **Minor criterion and two-term rational family**:
  `isTotallyNonneg_quasiRiordanProductionMatrix_iff`, `isTotallyNonneg_productionMatrix_iff`,
  `isTotallyNonneg_twoTermQuasi`, `isTotallyNonneg_twoTermQuasiRiordanArray`.
- **Rational witness and Pólya-frequency analysis**: `example36Array`, `example36Array_coeffs`,
  `twoTermQuasiDenom_discriminant`, `exists_nonneg_twoTermQuasiDenom_eq_mul`,
  `isPolyaFreq_twoTermQuasiF`, `twoTermQuasi_z1_eq_zero`,
  `not_isPolyaFreq_twoTermQuasiG_of_pos`, `isPolyaFreq_twoTermQuasiG_iff`,
  `isPolyaFreq_twoTermQuasiG_cancellation_counterexample`.

## Source correspondence

- `\eqref{eq:A_Z_W-1}`–`\eqref{eq:A_Z_W-3}`, `\eqref{eq:2}` (`TP_of_quasi-Riordan_arrays.tex`,
  L308–325): `quasiASeries`, `quasiASeq`, `quasiZSeries`, `quasiZSeq`, `quasiWSeries`,
  `quasiWSeq`, `productionMatrix`, `quasiZSeries_mul_f`, `quasiWSeries_mul_f`,
  `quasiASeries_pascal`, `quasiZSeries_pascal`, `quasiWSeries_pascal`.
- `\label{pro:3.0}`, `\eqref{eq:3}` (L327–338): `toMatrix_ltMul_productionMatrix`,
  `leadPrincipal_mul_productionMatrix`.
- `\label{pro:general}` (L341–347) and `\label{pro:2.1}` (L349–356):
  `isTotallyNonneg_of_ltMul_eq_shiftRow`, `isTotallyNonneg_of_productionMatrix`,
  `isTotallyNonneg_and_toRiordanArray_of_productionMatrix`.
- `\eqref{eq:J_for_[g,f]}`, `\label{prop:minors}` (L358–443): `productionMatrix_apply_add_two`,
  `isTotallyNonneg_quasiRiordanProductionMatrix_iff`, `isTotallyNonneg_productionMatrix_iff`.
- `\label{cor:gf_TP}` (L447–474): `isTotallyNonneg_twoTermQuasi`,
  `quasiWSeq_twoTermQuasiRiordanArray`, `quasiZSeq_twoTermQuasiRiordanArray`,
  `isTotallyNonneg_twoTermQuasiRiordanArray`.
- Example 3.6 and remarks (L476–499): `example36Array`, `isTotallyNonneg_example36Array`,
  `isTotallyNonneg_riordan_example36Array`, `example36Array_coeffs`,
  `not_isPolyaFreq_example36G`, `twoTermQuasiDenom_discriminant`,
  `exists_nonneg_twoTermQuasiDenom_eq_mul`, `isPolyaFreq_twoTermQuasiF`,
  `coeff_twoTermQuasiG_nonneg`, `twoTermQuasi_z1_eq_zero`,
  `not_isPolyaFreq_twoTermQuasiG_of_pos`, `twoTermQuasiG_w1_eq_zero`,
  `isPolyaFreq_twoTermQuasiG_iff`, `isPolyaFreq_twoTermQuasiG_cancellation_counterexample`.

## Formalization Notes

In the remarks following Example 3.6 (`TP_of_quasi-Riordan_arrays.tex`, L498), the text asserts
that whenever `z₁ > 0` in Corollary 3.5, `g(t)` is not a Pólya frequency formal power series
because its numerator `1 - z₁ t` has a positive root. When `w₁ = 0`, however, the denominator
factors as `(1 - w₀ t)(1 - z₁ t)` and cancels `1 - z₁ t`, leaving `g(t) = 1 / (1 - w₀ t)`,
which is Pólya frequency (`twoTermQuasiG_w1_eq_zero` and
`isPolyaFreq_twoTermQuasiG_cancellation_counterexample` at `(w₀, w₁, z₀, z₁) = (1, 0, 1, 1)`).
Non-Pólya-frequency of `g(t)` holds whenever `0 < w₁` and `0 < z₀`
(`not_isPolyaFreq_twoTermQuasiG_of_pos`, `isPolyaFreq_twoTermQuasiG_iff`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07120

open PaperLib Combinatorics
open scoped PowerSeries Matrix BigOperators

/-! ### 1. `A`-, `Z`-, and `W`-Series and the Quasi-Riordan Production Matrix -/

/-- Canonical `A`-series `A(X) = 1` of a proper quasi-Riordan array over `R`. -/
noncomputable def quasiASeries (R : Type*) [CommRing R] : R⟦X⟧ := 1

/-- Unfolding formula for `quasiASeries`. -/
theorem quasiASeries_def (R : Type*) [CommRing R] : quasiASeries R = 1 := by rfl

/-- Canonical `A`-sequence `a_k = δ_{k, 0}` of a proper quasi-Riordan array over `R`. -/
def quasiASeq (R : Type*) [CommRing R] : ℕ → R := fun k ↦ if k = 0 then 1 else 0

/-- Unfolding formula for `quasiASeq`. -/
theorem quasiASeq_def (R : Type*) [CommRing R] :
    quasiASeq R = fun k ↦ if k = 0 then 1 else 0 := by rfl

/-- Term evaluation for `quasiASeq`. -/
@[simp, grind =] theorem quasiASeq_apply (R : Type*) [CommRing R] (k : ℕ) :
    quasiASeq R k = if k = 0 then 1 else 0 := by rfl

/-- Generating series of `quasiASeq` equals `quasiASeries`. -/
@[simp] theorem mk_quasiASeq (R : Type*) [CommRing R] :
    PowerSeries.mk (quasiASeq R) = quasiASeries R := by
  ext k; rw [PowerSeries.coeff_mk, quasiASeq_apply, quasiASeries_def, PowerSeries.coeff_one]

section CommRing

variable {R : Type*} [CommRing R]

/-- Canonical `Z`-series `Z(X) = (f(X) - f₁ X g(X)) / f(X) + f₁` of `Q = [g, f]`. -/
noncomputable def quasiZSeries (Q : QuasiRiordanArray R) : R⟦X⟧ :=
  PowerSeries.shift (Q.f - PowerSeries.coeff 1 Q.f • (PowerSeries.X * Q.g)) *
    (↑(Q.isUnit_shift_f.unit⁻¹) : R⟦X⟧) + PowerSeries.C (PowerSeries.coeff 1 Q.f)

/-- Unfolding formula for `quasiZSeries`. -/
theorem quasiZSeries_def (Q : QuasiRiordanArray R) :
    quasiZSeries Q = PowerSeries.shift (Q.f - PowerSeries.coeff 1 Q.f • (PowerSeries.X * Q.g)) *
      (↑(Q.isUnit_shift_f.unit⁻¹) : R⟦X⟧) + PowerSeries.C (PowerSeries.coeff 1 Q.f) := by rfl

/-- Canonical `Z`-sequence `z_n = [Xⁿ] Z(X)` of a proper quasi-Riordan array `Q`. -/
noncomputable def quasiZSeq (Q : QuasiRiordanArray R) (n : ℕ) : R :=
  PowerSeries.coeff n (quasiZSeries Q)

/-- Unfolding formula for `quasiZSeq`. -/
theorem quasiZSeq_def (Q : QuasiRiordanArray R) :
    quasiZSeq Q = fun n ↦ PowerSeries.coeff n (quasiZSeries Q) := by rfl

/-- Term evaluation for `quasiZSeq`. -/
@[simp, grind =] theorem quasiZSeq_apply (Q : QuasiRiordanArray R) (n : ℕ) :
    quasiZSeq Q n = PowerSeries.coeff n (quasiZSeries Q) := by rfl

/-- Generating series of `quasiZSeq Q` equals `quasiZSeries Q`. -/
@[simp] theorem mk_quasiZSeq (Q : QuasiRiordanArray R) :
    PowerSeries.mk (quasiZSeq Q) = quasiZSeries Q := by ext n; simp

/-- Canonical `W`-series `W(X) = ((1 - g₁ X) g(X) - 1) / f(X) + g₁` of `Q = [g, f]`. -/
noncomputable def quasiWSeries (Q : QuasiRiordanArray R) : R⟦X⟧ :=
  PowerSeries.shift ((1 - PowerSeries.coeff 1 Q.g • PowerSeries.X) * Q.g - 1) *
    (↑(Q.isUnit_shift_f.unit⁻¹) : R⟦X⟧) + PowerSeries.C (PowerSeries.coeff 1 Q.g)

/-- Unfolding formula for `quasiWSeries`. -/
theorem quasiWSeries_def (Q : QuasiRiordanArray R) :
    quasiWSeries Q =
      PowerSeries.shift ((1 - PowerSeries.coeff 1 Q.g • PowerSeries.X) * Q.g - 1) *
        (↑(Q.isUnit_shift_f.unit⁻¹) : R⟦X⟧) + PowerSeries.C (PowerSeries.coeff 1 Q.g) := by rfl

/-- Canonical `W`-sequence `w_n = [Xⁿ] W(X)` of a proper quasi-Riordan array `Q`. -/
noncomputable def quasiWSeq (Q : QuasiRiordanArray R) (n : ℕ) : R :=
  PowerSeries.coeff n (quasiWSeries Q)

/-- Unfolding formula for `quasiWSeq`. -/
theorem quasiWSeq_def (Q : QuasiRiordanArray R) :
    quasiWSeq Q = fun n ↦ PowerSeries.coeff n (quasiWSeries Q) := by rfl

/-- Term evaluation for `quasiWSeq`. -/
@[simp, grind =] theorem quasiWSeq_apply (Q : QuasiRiordanArray R) (n : ℕ) :
    quasiWSeq Q n = PowerSeries.coeff n (quasiWSeries Q) := by rfl

/-- Generating series of `quasiWSeq Q` equals `quasiWSeries Q`. -/
@[simp] theorem mk_quasiWSeq (Q : QuasiRiordanArray R) :
    PowerSeries.mk (quasiWSeq Q) = quasiWSeries Q := by ext n; simp

/-- Production matrix `J` of a proper quasi-Riordan array `Q`. -/
noncomputable def productionMatrix (Q : QuasiRiordanArray R) : Matrix ℕ ℕ R :=
  quasiRiordanProductionMatrix (quasiWSeq Q) (quasiZSeq Q) (quasiASeq R)

/-- Unfolding formula for `productionMatrix`. -/
theorem productionMatrix_def (Q : QuasiRiordanArray R) :
    productionMatrix Q =
      quasiRiordanProductionMatrix (quasiWSeq Q) (quasiZSeq Q) (quasiASeq R) := by rfl

/-- Column-`0` entry of `productionMatrix Q`. -/
@[simp, grind =] theorem productionMatrix_apply_zero (Q : QuasiRiordanArray R) (i : ℕ) :
    productionMatrix Q i 0 = quasiWSeq Q i := by
  rw [productionMatrix_def, quasiRiordanProductionMatrix_apply_zero]

/-- Column-`1` entry of `productionMatrix Q`. -/
@[simp, grind =] theorem productionMatrix_apply_one (Q : QuasiRiordanArray R) (i : ℕ) :
    productionMatrix Q i 1 = quasiZSeq Q i := by
  rw [productionMatrix_def, quasiRiordanProductionMatrix_apply_one]

/-- Column-`(k + 2)` subdiagonal indicator entry of `productionMatrix Q`. -/
@[simp, grind =] theorem productionMatrix_apply_add_two (Q : QuasiRiordanArray R) (i k : ℕ) :
    productionMatrix Q i (k + 2) = if i = k + 1 then 1 else 0 := by
  rw [productionMatrix_def, quasiRiordanProductionMatrix_apply_add_two, quasiASeq_apply]
  by_cases hle : k + 1 ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    by_cases heq : i = k + 1 <;> simp [heq, show i ≠ k + 1 → i - (k + 1) ≠ 0 by omega]
  · simp [hle, show i ≠ k + 1 by omega]

private theorem shift_mul_unitInv_mul_f (Q : QuasiRiordanArray R) {φ : R⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    PowerSeries.shift φ * (↑(Q.isUnit_shift_f.unit⁻¹) : R⟦X⟧) * Q.f = φ := by
  let u : R⟦X⟧ := ↑(Q.isUnit_shift_f.unit⁻¹)
  have hf : Q.f = PowerSeries.X * PowerSeries.shift Q.f :=
    (PowerSeries.X_mul_shift_of_constantCoeff_zero Q.constantCoeff_f).symm
  have hunit : PowerSeries.shift Q.f * u = 1 := Q.isUnit_shift_f.mul_val_inv
  change PowerSeries.shift φ * u * Q.f = φ
  calc
    PowerSeries.shift φ * u * Q.f
      = (PowerSeries.X * PowerSeries.shift φ) * (PowerSeries.shift Q.f * u) := by
        conv_lhs => rw [hf]
        ring
    _ = φ := by rw [PowerSeries.X_mul_shift_of_constantCoeff_zero hφ, hunit, mul_one]

private theorem eq_of_mul_f_eq (Q : QuasiRiordanArray R) {u v : R⟦X⟧}
    (h : u * Q.f = v * Q.f) : u = v := by
  have hf : Q.f = PowerSeries.X * PowerSeries.shift Q.f :=
    (PowerSeries.X_mul_shift_of_constantCoeff_zero Q.constantCoeff_f).symm
  have hx : PowerSeries.X * ((u - v) * PowerSeries.shift Q.f) = 0 := by
    calc
      PowerSeries.X * ((u - v) * PowerSeries.shift Q.f)
        = (u - v) * (PowerSeries.X * PowerSeries.shift Q.f) := by ring
      _ = u * Q.f - v * Q.f := by rw [← hf, sub_mul]
      _ = 0 := sub_eq_zero.mpr h
  have hsh := congrArg PowerSeries.shift hx
  rw [PowerSeries.shift_X_mul, PowerSeries.shift_zero] at hsh
  have hmul := congrArg (· * (↑(Q.isUnit_shift_f.unit⁻¹) : R⟦X⟧)) hsh
  rw [mul_assoc, Q.isUnit_shift_f.mul_val_inv, mul_one, zero_mul] at hmul
  exact sub_eq_zero.mp hmul

/-- Defining generating-series relation `Z(X) * f(X) = f(X) - f₁ X g(X) + f₁ f(X)`. -/
theorem quasiZSeries_mul_f (Q : QuasiRiordanArray R) :
    quasiZSeries Q * Q.f =
      Q.f - PowerSeries.coeff 1 Q.f • (PowerSeries.X * Q.g) +
        PowerSeries.coeff 1 Q.f • Q.f := by
  rw [quasiZSeries_def, add_mul, Algebra.smul_def (PowerSeries.coeff 1 Q.f) Q.f]
  congr 1; exact shift_mul_unitInv_mul_f Q (by simp [Q.constantCoeff_f])

/-- Defining generating-series relation `W(X) * f(X) = (1 - g₁ X) g(X) - 1 + g₁ f(X)` for a
normalized quasi-Riordan array `Q`. -/
theorem quasiWSeries_mul_f (Q : QuasiRiordanArray R) (hQ : Q.IsNormalized) :
    quasiWSeries Q * Q.f =
      (1 - PowerSeries.coeff 1 Q.g • PowerSeries.X) * Q.g - 1 +
        PowerSeries.coeff 1 Q.g • Q.f := by
  rw [quasiWSeries_def, add_mul, Algebra.smul_def (PowerSeries.coeff 1 Q.g) Q.f]
  congr 1; exact shift_mul_unitInv_mul_f Q (by simp [QuasiRiordanArray.isNormalized_iff.mp hQ])

/-- For a normalized quasi-Riordan array `Q`, `quasiZSeq Q 0 = [X¹] Q.f`. -/
theorem quasiZSeq_zero (Q : QuasiRiordanArray R) (hQ : Q.IsNormalized) :
    quasiZSeq Q 0 = PowerSeries.coeff 1 Q.f := by
  have hc1 : PowerSeries.coeff 0
      (PowerSeries.shift (Q.f - PowerSeries.coeff 1 Q.f • (PowerSeries.X * Q.g))) = 0 := by
    rw [PowerSeries.coeff_shift, map_sub, PowerSeries.coeff_smul,
      PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      QuasiRiordanArray.isNormalized_iff.mp hQ, smul_eq_mul, mul_one, sub_self]
  rw [quasiZSeq_apply, quasiZSeries_def, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc1, zero_mul, zero_add,
    PowerSeries.coeff_zero_C]

/-- For a normalized quasi-Riordan array `Q`, `quasiWSeq Q 0 = [X¹] Q.g`. -/
theorem quasiWSeq_zero (Q : QuasiRiordanArray R) (hQ : Q.IsNormalized) :
    quasiWSeq Q 0 = PowerSeries.coeff 1 Q.g := by
  have hc1 : PowerSeries.coeff 0
      (PowerSeries.shift ((1 - PowerSeries.coeff 1 Q.g • PowerSeries.X) * Q.g - 1)) = 0 := by
    rw [PowerSeries.coeff_shift, sub_mul, one_mul, smul_mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul 0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, QuasiRiordanArray.isNormalized_iff.mp hQ,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), smul_eq_mul,
      mul_one, sub_self, sub_zero]
  rw [quasiWSeq_apply, quasiWSeries_def, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc1, zero_mul, zero_add,
    PowerSeries.coeff_zero_C]

/-! ### 2. Production-Matrix Shift Identity and Total-Positivity Transfer -/

/-- **Quasi-Riordan production-matrix identity.** Every normalized proper quasi-Riordan array
`Q` satisfies `Q.toMatrix.ltMul (productionMatrix Q) = shiftRowMatrix Q.toMatrix`. -/
theorem toMatrix_ltMul_productionMatrix (Q : QuasiRiordanArray R) (hQ : Q.IsNormalized) :
    Q.toMatrix.ltMul (productionMatrix Q) = shiftRowMatrix Q.toMatrix := by
  rw [QuasiRiordanArray.toMatrix_def, productionMatrix_def, quasiASeq_def]
  refine quasiRiordanMatrix_ltMul_productionMatrix_of_mk_mul
    Q.constantCoeff_f (quasiWSeq_zero Q hQ) (quasiZSeq_zero Q hQ) ?_ ?_
  · rw [mk_quasiWSeq]; exact quasiWSeries_mul_f Q hQ
  · rw [mk_quasiZSeq]; exact quasiZSeries_mul_f Q

/-- Finite leading-principal form of `toMatrix_ltMul_productionMatrix`. -/
theorem leadPrincipal_mul_productionMatrix (Q : QuasiRiordanArray R) (hQ : Q.IsNormalized)
    (n : ℕ) : Q.leadPrincipal n * (productionMatrix Q).leadPrincipal n =
      (shiftRowMatrix Q.toMatrix).leadPrincipal n := by
  rw [QuasiRiordanArray.leadPrincipal_def, ← Q.isLowerTriangular_toMatrix.leadPrincipal_ltMul n,
    toMatrix_ltMul_productionMatrix Q hQ]

end CommRing

/-- The Pascal quasi-Riordan array `[1 / (1 - X), X / (1 - X)]` has `A(X) = 1`. -/
@[simp] theorem quasiASeries_pascal (R : Type*) [CommRing R] : quasiASeries R = 1 := by rfl

/-- The Pascal quasi-Riordan array `[1 / (1 - X), X / (1 - X)]` has `Z(X) = 1`. -/
@[simp] theorem quasiZSeries_pascal (R : Type*) [CommRing R] :
    quasiZSeries (QuasiRiordanArray.ofRiordanArray (RiordanArray.pascal R)) = 1 := by
  rw [quasiZSeries_def]
  simp only [QuasiRiordanArray.ofRiordanArray_g, QuasiRiordanArray.ofRiordanArray_f,
    RiordanArray.pascal_g, RiordanArray.pascal_f]
  have hf1 : PowerSeries.coeff 1 (PowerSeries.X * invOneSubX R) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul 0, coeff_invOneSubX]
  rw [hf1, one_smul, sub_self, PowerSeries.shift_zero, zero_mul, zero_add, map_one]

/-- The Pascal quasi-Riordan array `[1 / (1 - X), X / (1 - X)]` has `W(X) = 1`. -/
@[simp] theorem quasiWSeries_pascal (R : Type*) [CommRing R] :
    quasiWSeries (QuasiRiordanArray.ofRiordanArray (RiordanArray.pascal R)) = 1 := by
  rw [quasiWSeries_def]
  simp only [QuasiRiordanArray.ofRiordanArray_g, RiordanArray.pascal_g]
  rw [coeff_invOneSubX R 1, one_smul, one_sub_X_mul_invOneSubX, sub_self,
    PowerSeries.shift_zero, zero_mul, zero_add, map_one]

/-- **General production-matrix total-positivity transfer.** If `M : Matrix ℕ ℕ ℝ` is lower
triangular with `M 0 0 = 1` and `M.ltMul J = shiftRowMatrix M` for a totally nonnegative matrix
`J : Matrix ℕ ℕ ℝ`, then `M` is totally nonnegative. -/
theorem isTotallyNonneg_of_ltMul_eq_shiftRow {M J : Matrix ℕ ℕ ℝ}
    (hM : M.IsLowerTriangular) (hM0 : M 0 0 = 1)
    (hprod : M.ltMul J = shiftRowMatrix M) (hJ : J.IsTotallyNonneg) :
    M.IsTotallyNonneg := by
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal]
  intro n; induction n with
  | zero =>
    have h0 : M.leadPrincipal 0 = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.leadPrincipal_apply, hM0]
    rw [h0]; exact Matrix.IsTotallyNonneg.one
  | succ m ih =>
    let Jsub : Matrix (Fin (m + 1)) (Fin (m + 2)) ℝ := J.submatrix Fin.val Fin.val
    have hMrect : (M.leadPrincipal m).IsTotallyNonnegRect :=
      (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr ih
    have hJrect : Jsub.IsTotallyNonnegRect := fun _ _ _ hr hc ↦
      hJ (Fin.val_strictMono.comp hr) (Fin.val_strictMono.comp hc)
    have hprep := Matrix.IsTotallyNonneg.prependUnitRow (hMrect.mul hJrect)
    have hmul_lead := hM.leadPrincipal_ltMul (B := J) (m + 1)
    rw [hprod] at hmul_lead
    have heq : M.leadPrincipal (m + 1) =
        Matrix.of fun i j : Fin (m + 2) ↦
          if h : i = 0 then (if j.1 = 0 then 1 else 0)
          else (M.leadPrincipal m * Jsub) ⟨i.1 - 1, by
            have := Fin.val_ne_of_ne h; omega⟩ j := by
      ext i j; rw [Matrix.leadPrincipal_apply, Matrix.of_apply]
      split_ifs with hi hj
      · rw [Fin.val_eq_zero_iff.mpr hi, hj, hM0]
      · rw [Fin.val_eq_zero_iff.mpr hi]
        exact hM (OrderDual.toDual_lt_toDual.mpr (Nat.pos_of_ne_zero hj))
      · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
        let r : Fin (m + 1) := ⟨i.1 - 1, by have := i.isLt; omega⟩
        have hstep := congrArg (fun A ↦ A r.castSucc j) hmul_lead.symm
        rw [Matrix.leadPrincipal_apply, shiftRowMatrix_apply, Fin.val_castSucc,
          Nat.sub_add_cancel hipos] at hstep
        rw [← hstep, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hlast : M.leadPrincipal (m + 1) r.castSucc (Fin.last (m + 1)) = 0 :=
          hM (OrderDual.toDual_lt_toDual.mpr r.isLt)
        rw [hlast, zero_mul, add_zero]; rfl
    rw [← Matrix.isTotallyNonnegRect_iff_isTotallyNonneg, heq]; exact hprep

/-- If `productionMatrix Q` of a normalized quasi-Riordan array `Q` over `ℝ` is totally
nonnegative, then `Q.toMatrix` is totally nonnegative. -/
theorem isTotallyNonneg_of_productionMatrix (Q : QuasiRiordanArray ℝ)
    (hQ : Q.IsNormalized) (hJ : (productionMatrix Q).IsTotallyNonneg) :
    Q.toMatrix.IsTotallyNonneg := by
  have h00 : Q.toMatrix 0 0 = 1 := by
    rw [QuasiRiordanArray.toMatrix_apply, quasiRiordanMatrix_zero_zero]
    exact QuasiRiordanArray.isNormalized_iff.mp hQ
  exact isTotallyNonneg_of_ltMul_eq_shiftRow Q.isLowerTriangular_toMatrix h00
    (toMatrix_ltMul_productionMatrix Q hQ) hJ

/-- If `productionMatrix Q` is totally nonnegative for a normalized quasi-Riordan array `Q` over
`ℝ`, then both `Q.toMatrix` and `Q.toRiordanArray.toMatrix` are totally nonnegative. -/
theorem isTotallyNonneg_and_toRiordanArray_of_productionMatrix (Q : QuasiRiordanArray ℝ)
    (hQ : Q.IsNormalized) (hJ : (productionMatrix Q).IsTotallyNonneg) :
    Q.toMatrix.IsTotallyNonneg ∧ Q.toRiordanArray.toMatrix.IsTotallyNonneg := by
  have hQM := isTotallyNonneg_of_productionMatrix Q hQ hJ
  exact ⟨hQM, isTotallyNonneg_toRiordanArray_of_quasiRiordan Q hQM⟩

/-! ### 3. Minor Characterization of Totally Nonnegative Production Matrices -/

private lemma quasiRiordanProductionMatrix_apply_of_two_le {R : Type*} [Zero R] [One R]
    (w z : ℕ → R) (i : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0) i j =
      if i = j - 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [quasiRiordanProductionMatrix_apply_add_two, show k + 2 - 1 = k + 1 by omega]
  by_cases hle : k + 1 ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    by_cases heq : i = k + 1 <;> simp [heq, show i ≠ k + 1 → i - (k + 1) ≠ 0 by omega]
  · simp [hle, show i ≠ k + 1 by omega]

/-- **Total-positivity characterization of quasi-Riordan production matrices.** For sequences
`w, z : ℕ → ℝ`, `quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)` is totally
nonnegative if and only if `w k = z k = 0` for all `k ≥ 2`, `w 0, w 1, z 0, z 1 ≥ 0`, and
`0 ≤ w 0 * z 1 - w 1 * z 0`. -/
theorem isTotallyNonneg_quasiRiordanProductionMatrix_iff (w z : ℕ → ℝ) :
    (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)).IsTotallyNonneg ↔
      ((∀ k, 2 ≤ k → w k = 0 ∧ z k = 0) ∧ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ z 0 ∧ 0 ≤ z 1) ∧
        0 ≤ w 0 * z 1 - w 1 * z 0 := by
  let J := quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)
  change J.IsTotallyNonneg ↔ _
  constructor
  · intro hJ
    have hwnn : ∀ k, 0 ≤ w k := fun k ↦ by
      simpa [J] using entry_nonneg_of_isTotallyNonneg hJ k 0
    have hznn : ∀ k, 0 ≤ z k := fun k ↦ by
      simpa [J] using entry_nonneg_of_isTotallyNonneg hJ k 1
    have hdet2 : 0 ≤ w 0 * z 1 - w 1 * z 0 := by
      have hm := hJ (by decide : StrictMono (![0, 1] : Fin 2 → ℕ))
        (by decide : StrictMono (![0, 1] : Fin 2 → ℕ))
      rw [Matrix.det_fin_two] at hm
      simp only [J, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        quasiRiordanProductionMatrix_apply_zero, quasiRiordanProductionMatrix_apply_one] at hm
      linarith
    refine ⟨⟨fun k hk ↦ ?_, hwnn 0, hwnn 1, hznn 0, hznn 1⟩, hdet2⟩
    have hrk : StrictMono (![1, k] : Fin 2 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; omega
    have hJ12 : J 1 2 = 1 := by
      dsimp only [J]; rw [quasiRiordanProductionMatrix_apply_of_two_le w z 1 (le_refl 2)]; simp
    have hJk2 : J k 2 = 0 := by
      dsimp only [J]; rw [quasiRiordanProductionMatrix_apply_of_two_le w z k (le_refl 2)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hle0 : ∀ c : ℕ, c < 2 → J k c ≤ 0 := fun c hc ↦ by
      have hmc := hJ hrk (show StrictMono (![c, 2] : Fin 2 → ℕ) by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
      rw [Matrix.det_fin_two] at hmc
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hJ12,
        hJk2] at hmc
      linarith
    have hwk_le : w k ≤ 0 := quasiRiordanProductionMatrix_apply_zero w z _ k ▸ hle0 0 (by omega)
    have hzk_le : z k ≤ 0 := quasiRiordanProductionMatrix_apply_one w z _ k ▸ hle0 1 (by omega)
    exact ⟨le_antisymm hwk_le (hwnn k), le_antisymm hzk_le (hznn k)⟩
  · rintro ⟨⟨hwz, hw0, hw1, hz0, hz1⟩, hdet2⟩ r
    induction r with
    | zero => intro rows cols _ _; simp
    | succ m ih =>
      intro rows cols hr hc
      let S := J.submatrix rows cols
      change 0 ≤ S.det
      by_cases hzr : 2 ≤ rows (Fin.last m) ∧ cols (Fin.last m) ≤ rows (Fin.last m)
      · rw [Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) fun b ↦ by
          dsimp only [S, J, Matrix.submatrix_apply]
          have hcb := hc.monotone (Fin.le_last b)
          rcases hcb_eq : cols b with _ | _ | k
          · rw [quasiRiordanProductionMatrix_apply_zero]; exact (hwz _ hzr.1).1
          · rw [quasiRiordanProductionMatrix_apply_one]; exact (hwz _ hzr.1).2
          · rw [hcb_eq] at hcb
            rw [quasiRiordanProductionMatrix_apply_of_two_le w z _ (by omega : 2 ≤ k + 2)]
            exact ite_eq_right_iff.mpr fun heq ↦ by omega]
      · by_cases hcol : 2 ≤ cols (Fin.last m)
        · by_cases hlt : rows (Fin.last m) < cols (Fin.last m) - 1
          · rw [Matrix.det_eq_zero_of_column_eq_zero (Fin.last m) fun a ↦ by
              dsimp only [S, J, Matrix.submatrix_apply]
              rw [quasiRiordanProductionMatrix_apply_of_two_le w z (rows a) hcol]
              have := hr.monotone (Fin.le_last a)
              exact ite_eq_right_iff.mpr fun heq ↦ by omega]
          · have heq_last : rows (Fin.last m) = cols (Fin.last m) - 1 := by omega
            rw [Matrix.det_succ_column S (Fin.last m), Finset.sum_eq_single (Fin.last m)]
            · have hsign : (-1 : ℝ) ^ ((Fin.last m).1 + (Fin.last m).1) = 1 := by
                rw [Fin.val_last]; exact Even.neg_one_pow ⟨m, rfl⟩
              have hSlast : S (Fin.last m) (Fin.last m) = 1 := by
                dsimp only [S, J, Matrix.submatrix_apply]
                rw [quasiRiordanProductionMatrix_apply_of_two_le w z _ hcol,
                  ite_eq_left_iff.mpr fun h ↦ absurd heq_last h]
              have hsub : S.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
                  J.submatrix (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) := by
                ext a b; simp [S]
              rw [hsign, one_mul, hSlast, one_mul, hsub]
              exact ih (hr.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
                (hc.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
            · intro i _ hi
              have hri : rows i < cols (Fin.last m) - 1 :=
                heq_last ▸ hr (lt_of_le_of_ne (Fin.le_last i) hi)
              have hSi : S i (Fin.last m) = 0 := by
                dsimp only [S, J, Matrix.submatrix_apply]
                rw [quasiRiordanProductionMatrix_apply_of_two_le w z _ hcol]
                exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hri)
              rw [hSi, mul_zero, zero_mul]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ (Fin.last m)))
        · have hcol1 : cols (Fin.last m) ≤ 1 := by omega
          have hrow1 : rows (Fin.last m) ≤ 1 := by omega
          rcases m with _ | _ | m'
          · rw [Matrix.det_fin_one]; dsimp only [S, J, Matrix.submatrix_apply]
            have hr0 : rows 0 ≤ 1 := hrow1; have hc0 : cols 0 ≤ 1 := hcol1
            rcases hce : cols 0 with _ | _ | _
            · rw [quasiRiordanProductionMatrix_apply_zero]
              rcases hre : rows 0 with _ | _ | _ <;> [exact hw0; exact hw1; omega]
            · rw [quasiRiordanProductionMatrix_apply_one]
              rcases hre : rows 0 with _ | _ | _ <;> [exact hz0; exact hz1; omega]
            · omega
          · have hr01 : rows 0 < rows 1 := hr (by decide : (0 : Fin 2) < 1)
            have hc01 : cols 0 < cols 1 := hc (by decide : (0 : Fin 2) < 1)
            have hr1 : rows 1 ≤ 1 := hrow1; have hc1 : cols 1 ≤ 1 := hcol1
            rw [Matrix.det_fin_two]; dsimp only [S, J, Matrix.submatrix_apply]
            rw [show rows 0 = 0 by omega, show rows 1 = 1 by omega,
              show cols 0 = 0 by omega, show cols 1 = 1 by omega]
            simp only [quasiRiordanProductionMatrix_apply_zero,
              quasiRiordanProductionMatrix_apply_one]; linarith
          · let i0 : Fin (m' + 3) := ⟨0, by omega⟩
            let i1 : Fin (m' + 3) := ⟨1, by omega⟩
            let i2 : Fin (m' + 3) := ⟨2, by omega⟩
            have hc01 : cols i0 < cols i1 := hc (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
            have hc12 : cols i1 < cols i2 := hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self 1))
            have hc2_le : cols i2 ≤ 1 := le_trans (hc.monotone (Fin.le_last i2)) hcol1
            omega

/-- Specialization of `isTotallyNonneg_quasiRiordanProductionMatrix_iff` to `productionMatrix Q`
for a proper quasi-Riordan array `Q` over `ℝ`. -/
theorem isTotallyNonneg_productionMatrix_iff (Q : QuasiRiordanArray ℝ) :
    (productionMatrix Q).IsTotallyNonneg ↔
      ((∀ k, 2 ≤ k → quasiWSeq Q k = 0 ∧ quasiZSeq Q k = 0) ∧
        0 ≤ quasiWSeq Q 0 ∧ 0 ≤ quasiWSeq Q 1 ∧ 0 ≤ quasiZSeq Q 0 ∧ 0 ≤ quasiZSeq Q 1) ∧
        0 ≤ quasiWSeq Q 0 * quasiZSeq Q 1 - quasiWSeq Q 1 * quasiZSeq Q 0 := by
  rw [productionMatrix_def, quasiASeq_def, isTotallyNonneg_quasiRiordanProductionMatrix_iff]

/-! ### 4. Rational Two-Term Quasi-Riordan Family -/

/-- **Total nonnegativity of the rational two-term quasi-Riordan matrix.** If
`w₀, w₁, z₀, z₁ ≥ 0` and `0 ≤ w₀ * z₁ - w₁ * z₀`, then `quasiRiordanMatrix
(twoTermQuasiG w₀ w₁ z₀ z₁) (twoTermQuasiF w₀ w₁ z₀ z₁)` is totally nonnegative. -/
theorem isTotallyNonneg_twoTermQuasi {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁)
    (hdet : 0 ≤ w₀ * z₁ - w₁ * z₀) :
    (quasiRiordanMatrix (twoTermQuasiG w₀ w₁ z₀ z₁)
      (twoTermQuasiF w₀ w₁ z₀ z₁)).IsTotallyNonneg := by
  have hJ : (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq z₀ z₁)
      (fun k ↦ if k = 0 then 1 else 0)).IsTotallyNonneg := by
    rw [isTotallyNonneg_quasiRiordanProductionMatrix_iff]
    simp only [twoTermSeq_zero, twoTermSeq_one]
    refine ⟨⟨fun k hk ↦ ?_, hw₀, hw₁, hz₀, hz₁⟩, hdet⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨twoTermSeq_add_two w₀ w₁ m, twoTermSeq_add_two z₀ z₁ m⟩
  refine isTotallyNonneg_of_ltMul_eq_shiftRow
    (isLowerTriangular_quasiRiordanMatrix _ (constantCoeff_twoTermQuasiF w₀ w₁ z₀ z₁)) ?_
    (quasiRiordanMatrix_twoTermQuasi_ltMul_productionMatrix w₀ w₁ z₀ z₁) hJ
  rw [quasiRiordanMatrix_zero_zero, constantCoeff_twoTermQuasiG]

/-- Canonical `W`-sequence of `twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀` equals
`twoTermSeq w₀ w₁`. -/
theorem quasiWSeq_twoTermQuasiRiordanArray {R : Type*} [CommRing R]
    (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    quasiWSeq (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀) = twoTermSeq w₀ w₁ := by
  let Q := twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀
  have hser : quasiWSeries Q = PowerSeries.mk (twoTermSeq w₀ w₁) := by
    refine eq_of_mul_f_eq Q ?_
    rw [quasiWSeries_mul_f Q (isNormalized_twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀),
      mk_twoTermSeq, add_mul, show PowerSeries.C w₀ * Q.f = w₀ • Q.f from
        (Algebra.smul_def w₀ Q.f).symm]
    simp only [Q, twoTermQuasiRiordanArray_g, twoTermQuasiRiordanArray_f,
      coeff_one_twoTermQuasiG, one_sub_smul_X_mul_twoTermQuasiG_sub_one]; ring
  ext n; rw [quasiWSeq_apply, hser, PowerSeries.coeff_mk]

/-- Canonical `Z`-sequence of `twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀` equals
`twoTermSeq z₀ z₁`. -/
theorem quasiZSeq_twoTermQuasiRiordanArray {R : Type*} [CommRing R]
    (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    quasiZSeq (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀) = twoTermSeq z₀ z₁ := by
  let Q := twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀
  have hser : quasiZSeries Q = PowerSeries.mk (twoTermSeq z₀ z₁) := by
    refine eq_of_mul_f_eq Q ?_
    rw [quasiZSeries_mul_f Q, mk_twoTermSeq, add_mul,
      show PowerSeries.C z₀ * Q.f = z₀ • Q.f from (Algebra.smul_def z₀ Q.f).symm]
    have hid := twoTermQuasiF_sub_smul_X_mul_twoTermQuasiG w₀ w₁ z₀ z₁
    rw [smul_mul_assoc] at hid
    simp only [Q, twoTermQuasiRiordanArray_g, twoTermQuasiRiordanArray_f,
      coeff_one_twoTermQuasiF, hid]; ring
  ext n; rw [quasiZSeq_apply, hser, PowerSeries.coeff_mk]

/-- Production matrix of `twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀`. -/
theorem productionMatrix_twoTermQuasiRiordanArray {R : Type*} [CommRing R]
    (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    productionMatrix (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀) =
      quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq z₀ z₁) (quasiASeq R) := by
  rw [productionMatrix_def, quasiWSeq_twoTermQuasiRiordanArray,
    quasiZSeq_twoTermQuasiRiordanArray]

/-- Bundled proper quasi-Riordan and Riordan total nonnegativity for `twoTermQuasiRiordanArray`
over `ℝ` when `z₀ ≠ 0`. -/
theorem isTotallyNonneg_twoTermQuasiRiordanArray {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 ≤ z₀) (hz₀_ne : z₀ ≠ 0) (hz₁ : 0 ≤ z₁)
    (hdet : 0 ≤ w₀ * z₁ - w₁ * z₀) :
    (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁
        (isUnit_iff_ne_zero.mpr hz₀_ne)).toMatrix.IsTotallyNonneg ∧
      (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁
        (isUnit_iff_ne_zero.mpr hz₀_ne)).toRiordanArray.toMatrix.IsTotallyNonneg := by
  let Q := twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ (isUnit_iff_ne_zero.mpr hz₀_ne)
  have hQM : Q.toMatrix.IsTotallyNonneg := by
    rw [QuasiRiordanArray.toMatrix_def, twoTermQuasiRiordanArray_g, twoTermQuasiRiordanArray_f]
    exact isTotallyNonneg_twoTermQuasi hw₀ hw₁ hz₀ hz₁ hdet
  exact ⟨hQM, isTotallyNonneg_toRiordanArray_of_quasiRiordan Q hQM⟩

/-! ### 5. Concrete Rational Witness and Pólya-Frequency Analysis -/

private theorem coeff_succ_twoTermQuasiG {R : Type*} [CommRing R] (w₀ w₁ z₀ z₁ : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (twoTermQuasiG w₀ w₁ z₀ z₁) =
      w₀ * PowerSeries.coeff n (twoTermQuasiG w₀ w₁ z₀ z₁) +
        w₁ * PowerSeries.coeff n (twoTermQuasiF w₀ w₁ z₀ z₁) := by
  have hid := congrArg (PowerSeries.coeff (n + 1))
    (one_sub_smul_X_mul_twoTermQuasiG_sub_one w₀ w₁ z₀ z₁)
  rw [sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_sub,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
    smul_eq_mul, smul_eq_mul, sub_zero] at hid
  linear_combination hid

private theorem coeff_succ_twoTermQuasiF {R : Type*} [CommRing R] (w₀ w₁ z₀ z₁ : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (twoTermQuasiF w₀ w₁ z₀ z₁) =
      z₀ * PowerSeries.coeff n (twoTermQuasiG w₀ w₁ z₀ z₁) +
        z₁ * PowerSeries.coeff n (twoTermQuasiF w₀ w₁ z₀ z₁) := by
  have hid := congrArg (PowerSeries.coeff (n + 1))
    (twoTermQuasiF_sub_smul_X_mul_twoTermQuasiG w₀ w₁ z₀ z₁)
  rw [smul_mul_assoc, smul_mul_assoc, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, smul_eq_mul, smul_eq_mul] at hid
  linear_combination hid

/-- Quadratic coefficient `[X²] g = w₀² + w₁ z₀` of `twoTermQuasiG w₀ w₁ z₀ z₁`. -/
theorem coeff_two_twoTermQuasiG {R : Type*} [CommRing R] (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.coeff 2 (twoTermQuasiG w₀ w₁ z₀ z₁) = w₀ ^ 2 + w₁ * z₀ := by
  rw [coeff_succ_twoTermQuasiG w₀ w₁ z₀ z₁ 1, coeff_one_twoTermQuasiG, coeff_one_twoTermQuasiF,
    sq]

/-- Normalized proper quasi-Riordan array `[(1 - 3X) / (1 - 4X + X²), X / (1 - 4X + X²)]`
associated with two-term production parameters `(w₀, w₁, z₀, z₁) = (1, 2, 1, 3)`. -/
noncomputable def example36Array : QuasiRiordanArray ℝ :=
  twoTermQuasiRiordanArray 1 2 1 3 isUnit_one

/-- Unfolding formula for `example36Array`. -/
theorem example36Array_def :
    example36Array = twoTermQuasiRiordanArray 1 2 1 3 isUnit_one := by rfl

/-- Column-`0` generating series of `example36Array`. -/
@[simp, grind =] theorem example36Array_g : example36Array.g = twoTermQuasiG 1 2 1 3 := by
  rw [example36Array_def, twoTermQuasiRiordanArray_g]

/-- Column-`1` generating series of `example36Array`. -/
@[simp, grind =] theorem example36Array_f : example36Array.f = twoTermQuasiF 1 2 1 3 := by
  rw [example36Array_def, twoTermQuasiRiordanArray_f]

/-- `[(1 - 3X) / (1 - 4X + X²), X / (1 - 4X + X²)]` is totally nonnegative. -/
theorem isTotallyNonneg_example36Array : example36Array.toMatrix.IsTotallyNonneg := by
  rw [example36Array_def]
  exact (isTotallyNonneg_twoTermQuasiRiordanArray (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1

/-- `((1 - 3X) / (1 - 4X + X²), X / (1 - 4X + X²))` is totally nonnegative. -/
theorem isTotallyNonneg_riordan_example36Array :
    example36Array.toRiordanArray.toMatrix.IsTotallyNonneg := by
  rw [example36Array_def]
  exact (isTotallyNonneg_twoTermQuasiRiordanArray (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2

/-- Initial coefficients of `example36Array`: `g` starts `1, 1, 3, 11, 41` and `f` starts
`0, 1, 4, 15, 56`. -/
theorem example36Array_coeffs :
    (PowerSeries.coeff 0 example36Array.g = 1 ∧ PowerSeries.coeff 1 example36Array.g = 1 ∧
      PowerSeries.coeff 2 example36Array.g = 3 ∧ PowerSeries.coeff 3 example36Array.g = 11 ∧
      PowerSeries.coeff 4 example36Array.g = 41) ∧
    (PowerSeries.coeff 0 example36Array.f = 0 ∧ PowerSeries.coeff 1 example36Array.f = 1 ∧
      PowerSeries.coeff 2 example36Array.f = 4 ∧ PowerSeries.coeff 3 example36Array.f = 15 ∧
      PowerSeries.coeff 4 example36Array.f = 56) := by
  simp only [example36Array_g, example36Array_f]
  have hg1 : PowerSeries.coeff 1 (twoTermQuasiG (1 : ℝ) 2 1 3) = 1 := by simp
  have hf1 : PowerSeries.coeff 1 (twoTermQuasiF (1 : ℝ) 2 1 3) = 1 := by simp
  have hg2 : PowerSeries.coeff 2 (twoTermQuasiG (1 : ℝ) 2 1 3) = 3 := by
    rw [coeff_succ_twoTermQuasiG 1 2 1 3 1, hg1, hf1]; norm_num
  have hf2 : PowerSeries.coeff 2 (twoTermQuasiF (1 : ℝ) 2 1 3) = 4 := by
    rw [coeff_succ_twoTermQuasiF 1 2 1 3 1, hg1, hf1]; norm_num
  have hg3 : PowerSeries.coeff 3 (twoTermQuasiG (1 : ℝ) 2 1 3) = 11 := by
    rw [coeff_succ_twoTermQuasiG 1 2 1 3 2, hg2, hf2]; norm_num
  have hf3 : PowerSeries.coeff 3 (twoTermQuasiF (1 : ℝ) 2 1 3) = 15 := by
    rw [coeff_succ_twoTermQuasiF 1 2 1 3 2, hg2, hf2]; norm_num
  refine ⟨⟨by simp, hg1, hg2, hg3, ?_⟩, ⟨by simp, hf1, hf2, hf3, ?_⟩⟩
  · rw [coeff_succ_twoTermQuasiG 1 2 1 3 3, hg3, hf3]; norm_num
  · rw [coeff_succ_twoTermQuasiF 1 2 1 3 3, hg3, hf3]; norm_num

/-- Discriminant identity `(w₀ + z₁)² - 4 (w₀ z₁ - w₁ z₀) = (w₀ - z₁)² + 4 w₁ z₀`. -/
theorem twoTermQuasiDenom_discriminant {R : Type*} [CommRing R] (w₀ w₁ z₀ z₁ : R) :
    (w₀ + z₁) ^ 2 - 4 * (w₀ * z₁ - w₁ * z₀) = (w₀ - z₁) ^ 2 + 4 * w₁ * z₀ := by ring

/-- Linear-factor splitting `D(X) = (1 - β₁ X) (1 - β₂ X)` with `0 ≤ β₁, β₂` whenever
`w₀, w₁, z₀, z₁ ≥ 0` and `0 ≤ w₀ * z₁ - w₁ * z₀`. -/
theorem exists_nonneg_twoTermQuasiDenom_eq_mul {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁)
    (hdet : 0 ≤ w₀ * z₁ - w₁ * z₀) :
    ∃ β₁ β₂ : ℝ, 0 ≤ β₁ ∧ 0 ≤ β₂ ∧
      twoTermQuasiDenom w₀ w₁ z₀ z₁ =
        (1 - β₁ • PowerSeries.X) * (1 - β₂ • PowerSeries.X) := by
  let b := w₀ + z₁; let c := w₀ * z₁ - w₁ * z₀; let Δ := b ^ 2 - 4 * c
  have hb : 0 ≤ b := add_nonneg hw₀ hz₁
  have hΔ : 0 ≤ Δ := by
    change 0 ≤ (w₀ + z₁) ^ 2 - 4 * (w₀ * z₁ - w₁ * z₀)
    rw [twoTermQuasiDenom_discriminant]; positivity
  have hsqrt_le : Real.sqrt Δ ≤ b := Real.sqrt_le_iff.mpr ⟨hb, by dsimp only [Δ]; linarith⟩
  refine ⟨(b + Real.sqrt Δ) / 2, (b - Real.sqrt Δ) / 2, by positivity, by linarith, ?_⟩
  have hsum : (b + Real.sqrt Δ) / 2 + (b - Real.sqrt Δ) / 2 = w₀ + z₁ := by dsimp only [b]; ring
  have hprod : ((b + Real.sqrt Δ) / 2) * ((b - Real.sqrt Δ) / 2) = w₀ * z₁ - w₁ * z₀ := by
    rw [show ((b + Real.sqrt Δ) / 2) * ((b - Real.sqrt Δ) / 2) =
      (b ^ 2 - Real.sqrt Δ ^ 2) / 4 by ring, Real.sq_sqrt hΔ]
    dsimp only [Δ, c]; ring
  rw [twoTermQuasiDenom_def, ← hsum, ← hprod]
  simp only [Algebra.smul_def, map_add, map_mul]; ring

/-- Under the hypotheses of `isTotallyNonneg_twoTermQuasi`, `twoTermQuasiF w₀ w₁ z₀ z₁` is a
Pólya frequency formal power series. -/
theorem isPolyaFreq_twoTermQuasiF {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁)
    (hdet : 0 ≤ w₀ * z₁ - w₁ * z₀) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoTermQuasiF w₀ w₁ z₀ z₁)) :=
  isPolyaFreq_of_isTotallyNonneg_quasiRiordanMatrix
    (constantCoeff_twoTermQuasiF w₀ w₁ z₀ z₁)
    (isTotallyNonneg_twoTermQuasi hw₀ hw₁ hz₀ hz₁ hdet)

/-- Under the hypotheses of `isTotallyNonneg_twoTermQuasi`, every coefficient `[Xⁿ] g` of
`twoTermQuasiG w₀ w₁ z₀ z₁` is nonnegative. -/
theorem coeff_twoTermQuasiG_nonneg {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁)
    (hdet : 0 ≤ w₀ * z₁ - w₁ * z₀) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (twoTermQuasiG w₀ w₁ z₀ z₁) :=
  coeff_g_nonneg_of_isTotallyNonneg_quasiRiordanMatrix
    (isTotallyNonneg_twoTermQuasi hw₀ hw₁ hz₀ hz₁ hdet) n

/-- When `w₁ = 0`, the factor `1 - z₁ X` cancels from the numerator and denominator of
`twoTermQuasiG w₀ 0 z₀ z₁`, yielding `(1 - w₀ X)⁻¹`. -/
theorem twoTermQuasiG_w1_eq_zero (w₀ z₀ z₁ : ℝ) :
    twoTermQuasiG w₀ 0 z₀ z₁ = invOneSubSmulX w₀ := by
  have hm : (1 - w₀ • PowerSeries.X) * twoTermQuasiG w₀ 0 z₀ z₁ = 1 :=
    sub_eq_zero.mp (by simpa using one_sub_smul_X_mul_twoTermQuasiG_sub_one w₀ 0 z₀ z₁)
  calc
    twoTermQuasiG w₀ 0 z₀ z₁
      = (invOneSubSmulX w₀ * (1 - w₀ • PowerSeries.X)) * twoTermQuasiG w₀ 0 z₀ z₁ := by
        rw [invOneSubSmulX_mul_one_sub_smul_X, one_mul]
    _ = invOneSubSmulX w₀ := by rw [mul_assoc, hm, mul_one]

/-- Degenerate `z₁ = 0` case: if `w₀, w₁ ≥ 0`, `0 < z₀`, `z₁ = 0`, and
`0 ≤ w₀ * z₁ - w₁ * z₀`, then `w₁ = 0`, `g(X) = (1 - w₀ X)⁻¹`, `f(X) = z₀ X (1 - w₀ X)⁻¹`, and
both `g` and `f` are Pólya frequency formal power series. -/
theorem twoTermQuasi_z1_eq_zero {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 < z₀) (hz₁ : z₁ = 0)
    (hdet : 0 ≤ w₀ * z₁ - w₁ * z₀) :
    w₁ = 0 ∧ twoTermQuasiG w₀ w₁ z₀ z₁ = invOneSubSmulX w₀ ∧
      twoTermQuasiF w₀ w₁ z₀ z₁ = z₀ • geomShiftSeries w₀ ∧
      IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoTermQuasiG w₀ w₁ z₀ z₁)) ∧
      IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoTermQuasiF w₀ w₁ z₀ z₁)) := by
  subst hz₁; have hw₁_zero : w₁ = 0 := by nlinarith
  subst hw₁_zero
  have hg := twoTermQuasiG_w1_eq_zero w₀ z₀ 0
  have hinv : twoTermQuasiDenomInv w₀ 0 z₀ 0 = invOneSubSmulX w₀ := by
    simpa [twoTermQuasiG_def] using hg
  have hf : twoTermQuasiF w₀ 0 z₀ 0 = z₀ • geomShiftSeries w₀ := by
    rw [twoTermQuasiF_def, hinv, smul_mul_assoc, geomShiftSeries_def]
  have hsmul : (fun n ↦ PowerSeries.coeff n (z₀ • geomShiftSeries w₀)) =
      z₀ • fun n ↦ PowerSeries.coeff n (geomShiftSeries w₀) := by ext n; simp
  refine ⟨rfl, hg, hf, hg ▸ isPolyaFreq_coeff_invOneSubSmulX hw₀, ?_⟩
  rw [hf, hsmul]; exact (isPolyaFreq_coeff_geomShiftSeries hw₀).smul (le_of_lt hz₀)

/-- Whenever `0 < w₁` and `0 < z₀`, `twoTermQuasiG w₀ w₁ z₀ z₁` violates log-concavity at index
`1` (`g₀ g₂ = w₀² + w₁ z₀ > w₀² = g₁²`) and is not a Pólya frequency formal power series. -/
theorem not_isPolyaFreq_twoTermQuasiG_of_pos {w₀ w₁ z₀ z₁ : ℝ}
    (hw₁ : 0 < w₁) (hz₀ : 0 < z₀) :
    ¬ IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoTermQuasiG w₀ w₁ z₀ z₁)) := by
  intro hpf
  have hlc := hpf.logConcave (le_refl 1)
  rw [show (1 : ℕ) - 1 = 0 from rfl, show 1 + 1 = 2 from rfl,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_twoTermQuasiG,
    coeff_two_twoTermQuasiG, coeff_one_twoTermQuasiG, one_mul] at hlc
  nlinarith [mul_pos hw₁ hz₀]

/-- Column-`0` series `example36Array.g` is not a Pólya frequency formal power series, even
though both `example36Array.toMatrix` and `example36Array.toRiordanArray.toMatrix` are totally
nonnegative. -/
theorem not_isPolyaFreq_example36G :
    ¬ IsPolyaFreq (fun n ↦ PowerSeries.coeff n example36Array.g) := by
  rw [example36Array_g]; exact not_isPolyaFreq_twoTermQuasiG_of_pos (by norm_num) (by norm_num)

/-- Exact Pólya-frequency criterion for `twoTermQuasiG w₀ w₁ z₀ z₁` when `0 ≤ w₀`, `0 ≤ w₁`,
and `0 < z₀`: `twoTermQuasiG` is Pólya frequency if and only if `w₁ = 0`. -/
theorem isPolyaFreq_twoTermQuasiG_iff {w₀ w₁ z₀ z₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hz₀ : 0 < z₀) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoTermQuasiG w₀ w₁ z₀ z₁)) ↔ w₁ = 0 := by
  refine ⟨fun hpf ↦ ?_, ?_⟩
  · by_contra hne
    exact not_isPolyaFreq_twoTermQuasiG_of_pos (lt_of_le_of_ne hw₁ (Ne.symm hne)) hz₀ hpf
  · rintro rfl; rw [twoTermQuasiG_w1_eq_zero]; exact isPolyaFreq_coeff_invOneSubSmulX hw₀

/-- Cancellation witness at `(w₀, w₁, z₀, z₁) = (1, 0, 1, 1)`: all hypotheses of the two-term
criterion hold alongside `0 < z₁`, yet `twoTermQuasiG 1 0 1 1 = (1 - X)⁻¹` is a Pólya frequency
formal power series because `1 - X` cancels from `(1 - X) / (1 - X)²`. -/
theorem isPolyaFreq_twoTermQuasiG_cancellation_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 * 1 - 0 * 1 ∧
      (twoTermQuasiRiordanArray (1 : ℝ) 0 1 1 isUnit_one).toMatrix.IsTotallyNonneg ∧
      twoTermQuasiG (1 : ℝ) 0 1 1 = invOneSubSmulX 1 ∧
      IsPolyaFreq (fun n ↦ PowerSeries.coeff n (twoTermQuasiG (1 : ℝ) 0 1 1)) := by
  refine ⟨zero_lt_one, by norm_num, ?_, twoTermQuasiG_w1_eq_zero 1 1 1, ?_⟩
  · exact (isTotallyNonneg_twoTermQuasiRiordanArray zero_le_one (le_refl 0) zero_le_one
      one_ne_zero zero_le_one (by norm_num)).1
  · rw [twoTermQuasiG_w1_eq_zero]; exact isPolyaFreq_coeff_invOneSubSmulX zero_le_one

end Papers.arxiv_2406_07120
