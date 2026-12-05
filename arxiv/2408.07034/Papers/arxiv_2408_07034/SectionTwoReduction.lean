module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2408_07034.MatrixPrelims
public import Papers.arxiv_2408_07034.QuadraticFieldParams

import PaperLib.LinearAlgebra.Determinant.Pfaffian

/-!
# Section 2 Reductions and the Base Case `p = 3`

This module formalizes Section 2 (together with the `p = 3` base case from Section 1) of
Liu, Sun, and Wang (`arXiv:2408.07034`), reducing the full four-parameter determinant evaluation
(Theorem 1) to the single-parameter determinant `\eqref{simple}`:

1. **Canonical matrices**: `legendreComboMatrix p x y z w` of size `(p - 3) / 2 + 1` and
   `legendreSimpleMatrix p x` of size `(p - 1) / 2` over any commutative ring `R`, together with
   their ring-homomorphism naturality and identification at `y = z = w = 0`.
2. **Linearity in `x` (`\eqref{linear}`) and integer transfer**: via
   `det_const_add_eq_det_add_mul` (Lemma 2.1), `(legendreSimpleMatrix p x).det` is a degree-1
   integer-coefficient polynomial `m₀ + x * m₁` over every commutative ring `R`
   (`det_legendreSimpleMatrix_linear`, `det_legendreSimpleMatrix_eq_int_add_mul`), allowing `ℚ` or
   `ℂ` evaluations at `x = 0, 1` to lift to arbitrary commutative rings.
3. **Reductions for `p ≡ 1 (mod 4)`**: establishing `\eqref{no-w}`, `\eqref{-w}`,
   `theorem1_part1_commRing_of_simple`, and `theorem1_part1_field_of_simple` from `\eqref{simple}`
   using the characteristic-free identities `det_add_legendreLinear_zero` and
   `det_add_legendreQuad_eq`.
4. **Reductions for `p ≡ 3 (mod 4)` and `p = 3`**: proving `\eqref{zero}`
   (`det_legendreDiff_half_eq_zero_of_mod_four_eq_three`), vanishing of the auxiliary odd-order
   skew-symmetric matrix `[c_{ij}]_{2 ≤ i,j ≤ (p-3)/2}`, full `(y, z, w)`-independence of
   `(legendreComboMatrix p x y z w).det` when `p ≡ 3 (mod 4)`,
   `theorem1_part2_commRing_of_simple`, and the unconditional `p = 3` evaluation
   `theorem1_part2_three`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2408_07034.legendreComboMatrix`,
  `Papers.arxiv_2408_07034.legendreSimpleMatrix`
* `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_linear`,
  `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_eq_int_add_mul`,
  `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_commRing_of_charZero`
* `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_x`,
  `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_w_of_simple`,
  `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_xw_of_simple_mod_four_eq_one`
* `Papers.arxiv_2408_07034.theorem1_part1_commRing_of_simple`,
  `Papers.arxiv_2408_07034.theorem1_part1_field_of_simple`
* `Papers.arxiv_2408_07034.det_legendreDiff_half_eq_zero_of_mod_four_eq_three`,
  `Papers.arxiv_2408_07034.det_legendreSkewCubic_eq_zero_of_mod_four_eq_three`,
  `Papers.arxiv_2408_07034.theorem1_part2_commRing_of_simple`,
  `Papers.arxiv_2408_07034.theorem1_part2_three`

## Source correspondence

* Section 1 (`p = 3` base case for `\eqref{main3}`): `theorem1_part2_three`.
* Section 2, `\eqref{linear}`: `det_legendreSimpleMatrix_linear`,
  `det_legendreSimpleMatrix_eq_int_add_mul`.
* Section 2, `\eqref{-w}` and `\eqref{no-w}`: `det_legendreComboMatrix_zero_w_of_simple`,
  `det_legendreComboMatrix_zero_xw_of_simple_mod_four_eq_one`.
* Section 2, Theorem 1.1(i) reduction from `\eqref{simple}`:
  `theorem1_part1_commRing_of_simple`, `theorem1_part1_field_of_simple`.
* Section 2, Theorem 1.1(ii) reduction from `\eqref{simple}` (`[c_{ij}]`, `w`-independence) and
  Section 3 `\eqref{zero}`: `det_legendreDiff_half_eq_zero_of_mod_four_eq_three`,
  `det_legendreSkewCubic_eq_zero_of_mod_four_eq_three`,
  `det_legendreComboMatrix_eq_det_legendreSimpleMatrix_of_mod_four_eq_three`,
  `theorem1_part2_commRing_of_simple`.
-/

public section

namespace Papers.arxiv_2408_07034

open Matrix

/-! ### 1. Canonical Legendre Combination and Simple Matrices -/

/-- The `((p - 3) / 2 + 1) × ((p - 3) / 2 + 1)` matrix with `(i, j)`-entry
`x + ((i - j) / p) + (i / p) y + (j / p) z + (i * j / p) w` for `0 ≤ i, j ≤ (p - 3) / 2`. -/
def legendreComboMatrix (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (x y z w : R) :
    Matrix (Fin ((p - 3) / 2 + 1)) (Fin ((p - 3) / 2 + 1)) R :=
  Matrix.of fun i j ↦
    x + (legendreSym p ((i.val : ℤ) - j.val) : R) +
      (legendreSym p i.val : R) * y + (legendreSym p j.val : R) * z +
      (legendreSym p (i.val * j.val) : R) * w

/-- Definitional unfolding of `legendreComboMatrix`. -/
theorem legendreComboMatrix_def (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (x y z w : R) :
    legendreComboMatrix p x y z w =
      Matrix.of fun i j ↦
        x + (legendreSym p ((i.val : ℤ) - j.val) : R) +
          (legendreSym p i.val : R) * y + (legendreSym p j.val : R) * z +
          (legendreSym p (i.val * j.val) : R) * w := by
  rfl

/-- Entrywise evaluation of `legendreComboMatrix`. -/
@[simp, grind =]
theorem legendreComboMatrix_apply (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (x y z w : R)
    (i j : Fin ((p - 3) / 2 + 1)) :
    legendreComboMatrix p x y z w i j =
      x + (legendreSym p ((i.val : ℤ) - j.val) : R) +
        (legendreSym p i.val : R) * y + (legendreSym p j.val : R) * z +
        (legendreSym p (i.val * j.val) : R) * w := by
  rfl

/-- Ring-homomorphism naturality for `legendreComboMatrix`. -/
theorem ringHom_mapMatrix_legendreComboMatrix (p : ℕ) [Fact p.Prime] {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (x y z w : R) :
    φ.mapMatrix (legendreComboMatrix p x y z w) =
      legendreComboMatrix p (φ x) (φ y) (φ z) (φ w) := by
  ext i j
  simp

/-- The `((p - 1) / 2) × ((p - 1) / 2)` matrix with `(i, j)`-entry `x + ((i - j) / p)` for
`1 ≤ i, j ≤ (p - 1) / 2` (modeled with `0`-based indices `i, j : Fin ((p - 1) / 2)` via
`i.val + 1` and `j.val + 1`). -/
def legendreSimpleMatrix (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (x : R) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) R :=
  Matrix.of fun i j ↦ x + (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R)

/-- Definitional unfolding of `legendreSimpleMatrix`. -/
theorem legendreSimpleMatrix_def (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (x : R) :
    legendreSimpleMatrix p x =
      Matrix.of fun i j ↦ x + (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) := by
  rfl

/-- Entrywise evaluation of `legendreSimpleMatrix`. -/
@[simp, grind =]
theorem legendreSimpleMatrix_apply (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (x : R)
    (i j : Fin ((p - 1) / 2)) :
    legendreSimpleMatrix p x i j =
      x + (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) := by
  rfl

/-- Ring-homomorphism naturality for `legendreSimpleMatrix`. -/
theorem ringHom_mapMatrix_legendreSimpleMatrix (p : ℕ) [Fact p.Prime] {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    φ.mapMatrix (legendreSimpleMatrix p x) = legendreSimpleMatrix p (φ x) := by
  ext i j
  simp

/-- For `3 ≤ p`, `legendreSimpleMatrix p x` and `legendreComboMatrix p x 0 0 0` have the same
determinant. -/
theorem det_legendreSimpleMatrix_eq_det_legendreComboMatrix {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det = (legendreComboMatrix p x 0 0 0).det := by
  let e : Fin ((p - 1) / 2) ≃ Fin ((p - 3) / 2 + 1) := finCongr (by omega)
  rw [← det_reindex_self e (legendreSimpleMatrix p x)]
  congr 1
  ext i j
  simp only [reindex_apply, submatrix_apply, legendreSimpleMatrix_apply,
    legendreComboMatrix_apply, mul_zero, add_zero]
  have hi : ((e.symm i).val : ℤ) = (i.val : ℤ) := rfl
  have hj : ((e.symm j).val : ℤ) = (j.val : ℤ) := rfl
  rw [hi, hj, add_sub_add_right_eq_sub]

/-! ### 2. Constant-Shift Linearity (`\eqref{linear}`) and Integer Transfer -/

private lemma odd_prime_three_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : 3 ≤ p := by
  have hp2' : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

private lemma odd_prime_mod_four {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hp_odd
  omega

private lemma legendreSym_neg_one_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) ^ 2 = 1 := by
  rcases odd_prime_mod_four hp2 with hp | hp
  · rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]
    ring
  · rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
    ring

/-- **Equation `\eqref{linear}`** (Lemma 2.1 applied to `legendreSimpleMatrix`): over any
commutative ring `R`, `(legendreSimpleMatrix p x).det` is linear in `x` with integer-matrix
determinant coefficients. -/
theorem det_legendreSimpleMatrix_linear {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det =
      (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : R)).det +
      x * (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
        (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
          (legendreSym p (i.val + 1 : ℤ) : R) -
          (legendreSym p (-(j.val + 1 : ℤ)) : R)).det := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp2
  rw [det_legendreSimpleMatrix_eq_det_legendreComboMatrix hp3]
  let A : Matrix (Fin ((p - 3) / 2 + 1)) (Fin ((p - 3) / 2 + 1)) R :=
    Matrix.of fun i j ↦ (legendreSym p ((i.val : ℤ) - j.val) : R)
  have hmat : legendreComboMatrix p x 0 0 0 = Matrix.of fun i j ↦ x + A i j := by
    ext i j
    simp [A]
  have hsub :
      (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
          A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0) =
        Matrix.of fun i j : Fin ((p - 3) / 2) ↦
          (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
            (legendreSym p (i.val + 1 : ℤ) : R) -
            (legendreSym p (-(j.val + 1 : ℤ)) : R) := by
    ext i j
    simp only [A, of_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.val_zero,
      Nat.cast_zero, sub_self, legendreSym.at_zero, Int.cast_zero, add_zero, sub_zero, zero_sub]
  rw [hmat, det_const_add_eq_det_add_mul x A, hsub]

/-- Canonical integer-coefficient linear decomposition of `(legendreSimpleMatrix p x).det` over
any commutative ring `R`, expressing it as `(m₀ : R) + x * (m₁ : R)` for canonical integer
matrices `m₀, m₁ : ℤ`. -/
theorem det_legendreSimpleMatrix_eq_int_add_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det =
      ((Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        legendreSym p ((i.val : ℤ) - j.val)).det : R) +
      x * ((Matrix.of fun i j : Fin ((p - 3) / 2) ↦
        legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) -
          legendreSym p (i.val + 1 : ℤ) -
          legendreSym p (-(j.val + 1 : ℤ))).det : R) := by
  rw [det_legendreSimpleMatrix_linear hp2 x]
  let φ : ℤ →+* R := Int.castRingHom R
  have h1 : (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)) =
      φ.mapMatrix (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        legendreSym p ((i.val : ℤ) - j.val)) := by
    ext i j; rfl
  have h2 : (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
      (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
        (legendreSym p (i.val + 1 : ℤ) : R) -
        (legendreSym p (-(j.val + 1 : ℤ)) : R)) =
      φ.mapMatrix (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
        legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) -
          legendreSym p (i.val + 1 : ℤ) -
          legendreSym p (-(j.val + 1 : ℤ))) := by
    ext i j
    simp [φ]
  rw [h1, h2, ← φ.map_det, ← φ.map_det]
  rfl

/-- Linearity of `(legendreSimpleMatrix p x).det` in terms of its `ℤ`-determinants at `x = 0` and
`x = 1`, valid over every commutative ring `R`. -/
theorem det_legendreSimpleMatrix_eq_int_eval_add_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det =
      ((legendreSimpleMatrix p (0 : ℤ)).det : R) +
        x * (((legendreSimpleMatrix p (1 : ℤ)).det -
          (legendreSimpleMatrix p (0 : ℤ)).det : ℤ) : R) := by
  have h0 := det_legendreSimpleMatrix_eq_int_add_mul (p := p) hp2 (R := ℤ) 0
  have h1 := det_legendreSimpleMatrix_eq_int_add_mul (p := p) hp2 (R := ℤ) 1
  simp only [Int.cast_id, zero_mul, add_zero, one_mul] at h0 h1
  rw [det_legendreSimpleMatrix_eq_int_add_mul hp2 x, ← h0, show
    (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
      legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) -
        legendreSym p (i.val + 1 : ℤ) -
        legendreSym p (-(j.val + 1 : ℤ))).det =
      (legendreSimpleMatrix p (1 : ℤ)).det - (legendreSimpleMatrix p (0 : ℤ)).det by
    linear_combination -h1 + h0]

/-- Lifting evaluations of `(legendreSimpleMatrix p ·).det` at `0` and `1` from any
characteristic-zero commutative ring `S` (such as `ℚ` or `ℂ`) to every commutative ring `R` and
every `x : R`. -/
theorem det_legendreSimpleMatrix_commRing_of_charZero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {S : Type*} [CommRing S] [CharZero S] (a b : ℤ)
    (h0 : (legendreSimpleMatrix p (0 : S)).det = (a : S))
    (h1 : (legendreSimpleMatrix p (1 : S)).det = ((a + b : ℤ) : S))
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det = (a : R) + x * (b : R) := by
  have hz0 : (legendreSimpleMatrix p (0 : ℤ)).det = a := by
    apply Int.cast_injective (α := S)
    have hmap := (Int.castRingHom S).map_det (legendreSimpleMatrix p (0 : ℤ))
    rw [ringHom_mapMatrix_legendreSimpleMatrix] at hmap
    simpa [h0] using hmap
  have hz1 : (legendreSimpleMatrix p (1 : ℤ)).det = a + b := by
    apply Int.cast_injective (α := S)
    have hmap := (Int.castRingHom S).map_det (legendreSimpleMatrix p (1 : ℤ))
    rw [ringHom_mapMatrix_legendreSimpleMatrix] at hmap
    simpa [h1] using hmap
  rw [det_legendreSimpleMatrix_eq_int_eval_add_mul hp2 x, hz0, hz1]
  have hsub : (a + b - a : ℤ) = b := by ring
  rw [hsub]

/-! ### 3. Zero-Shift Reductions and `p ≡ 1 (mod 4)` Reductions -/

/-- Exact evaluation of `legendreComboMatrix p 0 y z w` for any odd prime `p` over any commutative
ring `R` (Sun [S24, Theorem 1.2(i) / Theorem 2.1(i)]), showing in particular `w`-independence. -/
theorem det_legendreComboMatrix_zero_x {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (y z w : R) :
    (legendreComboMatrix p 0 y z w).det =
      (1 + y) * (1 + (legendreSym p (-1) : R) * z) *
        (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
          (legendreSym p ((i.val : ℤ) - j.val) : R)).det := by
  let M₀ : Matrix (Fin ((p - 3) / 2 + 1)) (Fin ((p - 3) / 2 + 1)) R :=
    Matrix.of fun i j ↦ (legendreSym p ((i.val : ℤ) - j.val) : R)
  let v : Fin ((p - 3) / 2 + 1) → R := fun i ↦ (legendreSym p (i.val : ℤ) : R)
  let ε : R := (legendreSym p (-1) : R)
  have hε : ε ^ 2 = 1 := by
    have h := congrArg (fun n : ℤ ↦ (n : R)) (legendreSym_neg_one_sq hp2)
    simpa [ε] using h
  have hv0 : v 0 = 0 := by simp [v]
  have hcol : ∀ i, M₀ i 0 = v i := by
    intro i
    simp [M₀, v]
  have hrow : ∀ j, M₀ 0 j = ε * v j := by
    intro j
    have hneg : (0 : ℤ) - (j.val : ℤ) = (-1 : ℤ) * (j.val : ℤ) := by ring
    simp only [M₀, v, ε, of_apply, Fin.val_zero, Nat.cast_zero, hneg, legendreSym.mul,
      Int.cast_mul]
  have hmat : legendreComboMatrix p 0 y z w =
      Matrix.of fun i j ↦ M₀ i j + v i * y + v j * z + (v i * v j) * w := by
    ext i j
    simp only [legendreComboMatrix_apply, M₀, v, of_apply, zero_add, legendreSym.mul,
      Int.cast_mul]
  rw [hmat]
  exact det_add_legendreLinear_zero hε hv0 hcol hrow y z w

/-- Independence of `w` at `x = 0` for any odd prime `p` over any commutative ring `R`
(the middle equality of `\eqref{no-w}`). -/
theorem det_legendreComboMatrix_zero_x_eq_zero_xw {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (y z w : R) :
    (legendreComboMatrix p 0 y z w).det = (legendreComboMatrix p 0 y z 0).det := by
  rw [det_legendreComboMatrix_zero_x hp2 y z w, det_legendreComboMatrix_zero_x hp2 y z 0]

/-- Sun [S24, Theorem 1.2(ii)] identity for `(legendreComboMatrix p x y z 0).det` over any
commutative ring `R`. -/
theorem det_legendreComboMatrix_zero_w_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (x y z : R) :
    (legendreSym p (-1) : R) * (legendreComboMatrix p x y z 0).det =
      (y + 1) * (z + (legendreSym p (-1) : R)) *
          (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
            (legendreSym p ((i.val : ℤ) - j.val) : R)).det +
        (legendreSym p (-1) : R) * x *
          (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
            (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
              (legendreSym p (i.val + 1 : ℤ) : R) -
              (legendreSym p (-(j.val + 1 : ℤ)) : R)).det := by
  let A : Matrix (Fin ((p - 3) / 2 + 1)) (Fin ((p - 3) / 2 + 1)) R :=
    legendreComboMatrix p 0 y z 0
  have hmat : legendreComboMatrix p x y z 0 = Matrix.of fun i j ↦ x + A i j := by
    ext i j
    simp only [legendreComboMatrix_apply, A, of_apply, zero_add, mul_zero, add_zero]
    ring
  have hcorner :
      (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
          A i.succ j.succ - A i.succ 0 - A 0 j.succ + A 0 0) =
        Matrix.of fun i j : Fin ((p - 3) / 2) ↦
          (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
            (legendreSym p (i.val + 1 : ℤ) : R) -
            (legendreSym p (-(j.val + 1 : ℤ)) : R) := by
    ext i j
    simp only [A, of_apply, legendreComboMatrix_apply, Fin.val_succ, Fin.val_zero, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero, zero_add, mul_zero, add_zero, sub_self, legendreSym.at_zero,
      Int.cast_zero, sub_zero, zero_sub]
    ring
  have hε : (legendreSym p (-1) : R) ^ 2 = 1 := by
    have h := congrArg (fun n : ℤ ↦ (n : R)) (legendreSym_neg_one_sq hp2)
    simpa using h
  rw [hmat, det_const_add_eq_det_add_mul x A, hcorner,
    show A.det = (legendreComboMatrix p 0 y z 0).det from rfl,
    det_legendreComboMatrix_zero_x hp2 y z 0]
  linear_combination (y + 1) * z *
    (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det * hε

/-- **Equation `\eqref{no-w}`**: assuming `\eqref{simple}` for a prime `p ≡ 1 (mod 4)`,
`(legendreComboMatrix p 0 y z w).det = (y + 1) * (z + 1) * (2 / p) * b_p'` over every commutative
ring `R`. -/
theorem det_legendreComboMatrix_zero_xw_of_simple_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1)
    (hsimple : ∀ k : ℤ, (legendreSimpleMatrix p (k : ℤ)).det =
      (legendreSym p 2 : ℤ) * realQuadBPrimeInt p - realQuadAPrimeInt p * k)
    {R : Type*} [CommRing R] (y z w : R) :
    (legendreComboMatrix p 0 y z w).det =
      (y + 1) * (z + 1) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]
  have h0_Z : (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
      legendreSym p ((i.val : ℤ) - j.val)).det =
      legendreSym p 2 * realQuadBPrimeInt p := by
    have hlin := det_legendreSimpleMatrix_linear (p := p) hp2 (R := ℤ) 0
    have h0 := hsimple 0
    simp only [Int.cast_id, zero_mul, add_zero, mul_zero, sub_zero] at hlin h0
    rw [← hlin, h0]
  have h0_R : (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det =
      (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) := by
    let φ : ℤ →+* R := Int.castRingHom R
    have hmat : (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : R)) =
        φ.mapMatrix (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
          legendreSym p ((i.val : ℤ) - j.val)) := by
      ext i j; rfl
    rw [hmat, ← φ.map_det, h0_Z]
    simp [φ]
  rw [det_legendreComboMatrix_zero_x hp2 y z w, hneg1, h0_R]
  simp only [Int.cast_one, one_mul]
  ring

/-- **Section 2 reduction of Theorem 1(i) (`\eqref{main1}`)** from `\eqref{simple}` over an
arbitrary commutative ring `R`, using the integer coordinates `realQuadAPrimeInt p` and
`realQuadBPrimeInt p`. -/
theorem theorem1_part1_commRing_of_simple {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (hsimple : ∀ x : ℤ, (legendreSimpleMatrix p (x : ℤ)).det =
      (legendreSym p 2 : ℤ) * realQuadBPrimeInt p - realQuadAPrimeInt p * x)
    {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix p x y z w).det =
      ((y + 1) * (z + 1) - w * x) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) -
        (realQuadAPrimeInt p : R) * x := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]
  let M₀ : Matrix (Fin ((p - 3) / 2 + 1)) (Fin ((p - 3) / 2 + 1)) R :=
    Matrix.of fun i j ↦ (legendreSym p ((i.val : ℤ) - j.val) : R)
  let v : Fin ((p - 3) / 2 + 1) → R := fun i ↦ (legendreSym p (i.val : ℤ) : R)
  have hv0 : v 0 = 0 := by simp [v]
  have hcol : ∀ i, M₀ i 0 = v i := by
    intro i
    simp [M₀, v]
  have hrow : ∀ j, M₀ 0 j = v j := by
    intro j
    simp only [M₀, v, of_apply, Fin.val_zero, Nat.cast_zero, zero_sub]
    rw [show -(j.val : ℤ) = (-1 : ℤ) * j.val by ring, legendreSym.mul, hneg1, one_mul]
  have hmat : legendreComboMatrix p x y z w =
      Matrix.of fun i j ↦ x + M₀ i j + v i * y + v j * z + (v i * v j) * w := by
    ext i j
    simp only [legendreComboMatrix_apply, M₀, v, of_apply, legendreSym.mul, Int.cast_mul]
  let C₀ : Matrix (Fin ((p - 3) / 2)) (Fin ((p - 3) / 2)) R :=
    Matrix.of fun i j ↦ M₀ i.succ j.succ - v i.succ - v j.succ
  have hquad : (legendreComboMatrix p x y z w).det =
      ((y + 1) * (z + 1) - w * x) * M₀.det + x * C₀.det := by
    rw [hmat]
    exact det_add_legendreQuad_eq hv0 hcol hrow x y z w
  have hC₀_corner : C₀ = Matrix.of fun i j : Fin ((p - 3) / 2) ↦
      (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
        (legendreSym p (i.val + 1 : ℤ) : R) -
        (legendreSym p (-(j.val + 1 : ℤ)) : R) := by
    ext i j
    have hneg : -(j.val + 1 : ℤ) = (-1 : ℤ) * (j.val + 1 : ℤ) := by ring
    simp only [C₀, M₀, v, of_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [hneg, legendreSym.mul, hneg1, one_mul]
  have hlin_Z0 := det_legendreSimpleMatrix_linear (p := p) hp2 (R := ℤ) 0
  have hlin_Z1 := det_legendreSimpleMatrix_linear (p := p) hp2 (R := ℤ) 1
  simp only [Int.cast_id, zero_mul, add_zero, one_mul] at hlin_Z0 hlin_Z1
  have hM₀_Z : (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
      legendreSym p ((i.val : ℤ) - j.val)).det =
      legendreSym p 2 * realQuadBPrimeInt p := by
    have h0 := hsimple 0
    simp only [mul_zero, sub_zero] at h0
    rw [← hlin_Z0, h0]
  have hC₀_Z : (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
      legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) -
        legendreSym p (i.val + 1 : ℤ) -
        legendreSym p (-(j.val + 1 : ℤ))).det = -realQuadAPrimeInt p := by
    have h1 := hsimple 1
    simp only [mul_one] at h1
    rw [hlin_Z1, hM₀_Z] at h1
    linarith
  let φ : ℤ →+* R := Int.castRingHom R
  have hM₀_R : M₀.det = (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) := by
    have hm : M₀ = φ.mapMatrix (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        legendreSym p ((i.val : ℤ) - j.val)) := by
      ext i j; rfl
    rw [hm, ← φ.map_det, hM₀_Z]
    simp [φ]
  have hC₀_R : C₀.det = -(realQuadAPrimeInt p : R) := by
    have hc : C₀ = φ.mapMatrix (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
        legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) -
          legendreSym p (i.val + 1 : ℤ) -
          legendreSym p (-(j.val + 1 : ℤ))) := by
      rw [hC₀_corner]
      ext i j
      simp [φ]
    rw [hc, ← φ.map_det, hC₀_Z]
    simp [φ]
  rw [hquad, hM₀_R, hC₀_R]
  ring

/-- **Section 2 reduction of Theorem 1(i) (`\eqref{main1}`)** from `\eqref{simple}` over an
arbitrary field `F`, stated directly with the rational coordinates `realQuadAPrime p` and
`realQuadBPrime p`. -/
theorem theorem1_part1_field_of_simple {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (hsimple : ∀ x : ℤ, (legendreSimpleMatrix p (x : ℤ)).det =
      (legendreSym p 2 : ℤ) * realQuadBPrimeInt p - realQuadAPrimeInt p * x)
    {F : Type*} [Field F] (x y z w : F) :
    (legendreComboMatrix p x y z w).det =
      ((y + 1) * (z + 1) - w * x) * (legendreSym p 2 : F) * (realQuadBPrime p : F) -
        (realQuadAPrime p : F) * x := by
  rw [theorem1_part1_commRing_of_simple hp hsimple x y z w, ← intCast_realQuadBPrimeInt hp,
    ← intCast_realQuadAPrimeInt hp, Rat.cast_intCast, Rat.cast_intCast]

/-! ### 4. Skew-Symmetric Vanishing, `p ≡ 3 (mod 4)` Reduction, and `p = 3` Base Case -/

/-- **Equation `\eqref{zero}`**: for any prime `p ≡ 3 (mod 4)` over any commutative ring `R`, the
skew-symmetric odd-order matrix `[(i - j) / p]_{1 ≤ i, j ≤ (p - 1) / 2}` has determinant `0`. -/
theorem det_legendreDiff_half_eq_zero_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {R : Type*} [CommRing R] :
    (Matrix.of fun i j : Fin ((p - 1) / 2) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
  let M : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
    Matrix.of fun i j ↦ legendreSym p ((i.val : ℤ) - j.val)
  have hM_skew : Mᵀ = -M := by
    ext i j
    have hsub : (j.val : ℤ) - i.val = (-1 : ℤ) * ((i.val : ℤ) - j.val) := by ring
    simp only [transpose_apply, Matrix.neg_apply, M, of_apply]
    rw [hsub, legendreSym.mul, hneg1, neg_one_mul]
  have hodd : Odd (Fintype.card (Fin ((p - 1) / 2))) := by
    rw [Fintype.card_fin]
    exact ⟨(p - 3) / 4, by omega⟩
  have hM_det : M.det = 0 :=
    Matrix.det_eq_zero_of_transpose_eq_neg_of_odd (fun x hx ↦ by omega) hM_skew hodd
  let φ : ℤ →+* R := Int.castRingHom R
  have hmap : (Matrix.of fun i j : Fin ((p - 1) / 2) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)) = φ.mapMatrix M := by
    ext i j; rfl
  rw [hmap, ← φ.map_det, hM_det, map_zero]

/-- For any prime `p ≡ 3 (mod 4)`, proving `(legendreSimpleMatrix p (1 : ℤ)).det = 1` suffices to
establish `(legendreSimpleMatrix p x).det = x` over every commutative ring `R` and `x : R`. -/
theorem det_legendreSimpleMatrix_commRing_of_at_one_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) (h1 : (legendreSimpleMatrix p (1 : ℤ)).det = 1)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det = x := by
  have hp2 : p ≠ 2 := by omega
  have h0_Z : (legendreSimpleMatrix p (0 : ℤ)).det = 0 := by
    have hlin := det_legendreSimpleMatrix_linear (p := p) hp2 (R := ℤ) 0
    simp only [Int.cast_id, zero_mul, add_zero] at hlin
    have hzero := det_legendreDiff_half_eq_zero_of_mod_four_eq_three hp (R := ℤ)
    simp only [Int.cast_id] at hzero
    let e : Fin ((p - 3) / 2 + 1) ≃ Fin ((p - 1) / 2) := finCongr (by omega)
    have hmat : reindex e e (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        legendreSym p ((i.val : ℤ) - j.val)) =
        Matrix.of fun i j : Fin ((p - 1) / 2) ↦
          legendreSym p ((i.val : ℤ) - j.val) := by
      ext i j
      simp [e]
    rw [hlin, ← det_reindex_self e, hmat, hzero]
  rw [det_legendreSimpleMatrix_eq_int_eval_add_mul hp2 x, h0_Z, h1]
  simp

/-- **Equation `\eqref{-w}`**: assuming `\eqref{simple}` for an odd prime `p`,
`(legendreComboMatrix p x y z 0).det` equals `(y + 1)(z + 1)(2/p)b_p' - a_p' x` when
`p ≡ 1 (mod 4)`, and `x` when `p ≡ 3 (mod 4)`, over any commutative ring `R`. -/
theorem det_legendreComboMatrix_zero_w_of_simple {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hsimple : ∀ k : ℤ, (legendreSimpleMatrix p (k : ℤ)).det =
      if p % 4 = 1 then
        (legendreSym p 2 : ℤ) * realQuadBPrimeInt p - realQuadAPrimeInt p * k
      else k)
    {R : Type*} [CommRing R] (x y z : R) :
    (legendreComboMatrix p x y z 0).det =
      if p % 4 = 1 then
        (y + 1) * (z + 1) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) -
          (realQuadAPrimeInt p : R) * x
      else x := by
  rcases odd_prime_mod_four hp2 with hp | hp
  · simp only [hp, ↓reduceIte] at hsimple ⊢
    simpa only [zero_mul, sub_zero] using
      theorem1_part1_commRing_of_simple hp hsimple x y z 0
  · have hne : p % 4 ≠ 1 := by omega
    simp only [hne, ↓reduceIte] at hsimple ⊢
    have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
    have hzero_R : (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : R)).det = 0 := by
      let e : Fin ((p - 3) / 2 + 1) ≃ Fin ((p - 1) / 2) := finCongr (by omega)
      rw [← det_reindex_self e]
      have hmat : reindex e e (Matrix.of fun i j : Fin ((p - 3) / 2 + 1) ↦
          (legendreSym p ((i.val : ℤ) - j.val) : R)) =
          Matrix.of fun i j : Fin ((p - 1) / 2) ↦
            (legendreSym p ((i.val : ℤ) - j.val) : R) := by
        ext i j
        simp [e]
      rw [hmat]
      exact det_legendreDiff_half_eq_zero_of_mod_four_eq_three hp
    have hlin := det_legendreSimpleMatrix_linear (p := p) hp2 (R := R) x
    rw [hzero_R, zero_add] at hlin
    have hw := det_legendreComboMatrix_zero_w_eq hp2 (R := R) x y z
    rw [hzero_R, mul_zero, zero_add, mul_assoc, ← hlin, hneg1, Int.cast_neg, Int.cast_one] at hw
    have hsimp_eq : (legendreComboMatrix p x y z 0).det = (legendreSimpleMatrix p x).det := by
      linear_combination -hw
    rw [hsimp_eq]
    exact det_legendreSimpleMatrix_commRing_of_at_one_mod_four_eq_three hp (hsimple 1) x

/-- Vanishing of the auxiliary Section 2 skew-symmetric matrix `[c_{ij}]_{2 ≤ i, j ≤ (p - 3) / 2}`
of odd order `(p - 5) / 2` for primes `p > 3` with `p ≡ 3 (mod 4)` over any commutative
ring `R`. -/
theorem det_legendreSkewCubic_eq_zero_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hp : p % 4 = 3) {R : Type*} [CommRing R] :
    (Matrix.of fun i j : Fin ((p - 5) / 2) ↦
      (legendreSym p ((i.val + 2 : ℤ) * (j.val + 2 : ℤ) *
          ((i.val + 2 : ℤ) - (j.val + 2 : ℤ))) : R) -
        (legendreSym p ((i.val + 2 : ℤ) * ((i.val + 2 : ℤ) - 1)) : R) -
        (legendreSym p ((j.val + 2 : ℤ) * (1 - (j.val + 2 : ℤ))) : R)).det = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
  let C : Matrix (Fin ((p - 5) / 2)) (Fin ((p - 5) / 2)) ℤ :=
    Matrix.of fun i j ↦
      legendreSym p ((i.val + 2 : ℤ) * (j.val + 2 : ℤ) *
          ((i.val + 2 : ℤ) - (j.val + 2 : ℤ))) -
        legendreSym p ((i.val + 2 : ℤ) * ((i.val + 2 : ℤ) - 1)) -
        legendreSym p ((j.val + 2 : ℤ) * (1 - (j.val + 2 : ℤ)))
  have hC_skew : Cᵀ = -C := by
    ext i j
    have h1 : (j.val + 2 : ℤ) * (i.val + 2 : ℤ) * ((j.val + 2 : ℤ) - (i.val + 2 : ℤ)) =
        (-1 : ℤ) * ((i.val + 2 : ℤ) * (j.val + 2 : ℤ) *
          ((i.val + 2 : ℤ) - (j.val + 2 : ℤ))) := by
      ring
    have h2 : (j.val + 2 : ℤ) * ((j.val + 2 : ℤ) - 1) =
        (-1 : ℤ) * ((j.val + 2 : ℤ) * (1 - (j.val + 2 : ℤ))) := by
      ring
    have h3 : (i.val + 2 : ℤ) * (1 - (i.val + 2 : ℤ)) =
        (-1 : ℤ) * ((i.val + 2 : ℤ) * ((i.val + 2 : ℤ) - 1)) := by
      ring
    have hs1 : legendreSym p ((j.val + 2 : ℤ) * (i.val + 2 : ℤ) *
        ((j.val + 2 : ℤ) - (i.val + 2 : ℤ))) =
        -legendreSym p ((i.val + 2 : ℤ) * (j.val + 2 : ℤ) *
          ((i.val + 2 : ℤ) - (j.val + 2 : ℤ))) := by
      rw [h1, legendreSym.mul, hneg1, neg_one_mul]
    have hs2 : legendreSym p ((j.val + 2 : ℤ) * ((j.val + 2 : ℤ) - 1)) =
        -legendreSym p ((j.val + 2 : ℤ) * (1 - (j.val + 2 : ℤ))) := by
      rw [h2, legendreSym.mul, hneg1, neg_one_mul]
    have hs3 : legendreSym p ((i.val + 2 : ℤ) * (1 - (i.val + 2 : ℤ))) =
        -legendreSym p ((i.val + 2 : ℤ) * ((i.val + 2 : ℤ) - 1)) := by
      rw [h3, legendreSym.mul, hneg1, neg_one_mul]
    simp only [transpose_apply, Matrix.neg_apply, C, of_apply]
    rw [hs1, hs2, hs3]
    ring
  have hodd : Odd (Fintype.card (Fin ((p - 5) / 2))) := by
    rw [Fintype.card_fin]
    have hp7 : 7 ≤ p := by omega
    exact ⟨(p - 7) / 4, by omega⟩
  have hC_det : C.det = 0 :=
    Matrix.det_eq_zero_of_transpose_eq_neg_of_odd (fun x hx ↦ by omega) hC_skew hodd
  let φ : ℤ →+* R := Int.castRingHom R
  have hmap : (Matrix.of fun i j : Fin ((p - 5) / 2) ↦
      (legendreSym p ((i.val + 2 : ℤ) * (j.val + 2 : ℤ) *
          ((i.val + 2 : ℤ) - (j.val + 2 : ℤ))) : R) -
        (legendreSym p ((i.val + 2 : ℤ) * ((i.val + 2 : ℤ) - 1)) : R) -
        (legendreSym p ((j.val + 2 : ℤ) * (1 - (j.val + 2 : ℤ))) : R)) = φ.mapMatrix C := by
    ext i j
    simp [C, φ]
  rw [hmap, ← φ.map_det, hC_det, map_zero]

private lemma det_legendreComboMatrix_eq_x_mul_reduced_of_mod_four_eq_three
    {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp : p % 4 = 3)
    {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix p x y z w).det =
      x * (reindex (finCongr (by omega : (p - 3) / 2 = (p - 5) / 2 + 1))
        (finCongr (by omega : (p - 3) / 2 = (p - 5) / 2 + 1))
        (Matrix.of fun i j : Fin ((p - 3) / 2) ↦
          (legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ) *
              ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) : R) -
            (legendreSym p (j.val + 1 : ℤ) : R) -
            (legendreSym p (-(i.val + 1 : ℤ)) : R))).det := by
  have hp2 : p ≠ 2 := by omega
  let m := (p - 3) / 2
  let n := (p - 5) / 2
  have hm_eq : m = n + 1 := by omega
  let aMat : Matrix (Fin (m + 1)) (Fin (m + 1)) R := legendreComboMatrix p 0 y z w
  have hzero_R : (Matrix.of fun i j : Fin (m + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det = 0 := by
    let e : Fin (m + 1) ≃ Fin ((p - 1) / 2) := finCongr (by omega)
    rw [← det_reindex_self e]
    have hmat : reindex e e (Matrix.of fun i j : Fin (m + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : R)) =
        Matrix.of fun i j : Fin ((p - 1) / 2) ↦
          (legendreSym p ((i.val : ℤ) - j.val) : R) := by
      ext i j; simp [e]
    rw [hmat]
    exact det_legendreDiff_half_eq_zero_of_mod_four_eq_three hp
  have haMat_det : aMat.det = 0 := by
    rw [show aMat = legendreComboMatrix p 0 y z w from rfl,
      det_legendreComboMatrix_zero_x hp2 y z w, hzero_R, mul_zero]
  have hcombo_mat : legendreComboMatrix p x y z w = Matrix.of fun i j ↦ x + aMat i j := by
    ext i j
    simp only [legendreComboMatrix_apply, aMat, of_apply, zero_add]
    ring
  let B : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦
    aMat i.succ j.succ - aMat i.succ 0 - aMat 0 j.succ + aMat 0 0
  have hstep1 : (legendreComboMatrix p x y z w).det = x * B.det := by
    rw [hcombo_mat, det_const_add_eq_det_add_mul x aMat, haMat_det, zero_add]
  have hB_entry (i j : Fin m) : B i j =
      (legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
        (legendreSym p (i.val + 1 : ℤ) : R) -
        (legendreSym p (-(j.val + 1 : ℤ)) : R) +
        (legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ)) : R) * w := by
    simp only [B, of_apply, aMat, legendreComboMatrix_apply, Fin.val_succ, Fin.val_zero,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_zero, sub_self, mul_zero,
      zero_mul, sub_zero, zero_sub, legendreSym.at_zero, Int.cast_zero]
    ring1
  let u : Fin m → R := fun i ↦ (legendreSym p (i.val + 1 : ℤ) : R)
  have hu_sq (i : Fin m) : u i ^ 2 = 1 := by
    have hne : ((i.val + 1 : ℤ) : ZMod p) ≠ 0 := by
      rw [show (i.val + 1 : ℤ) = ((i.val + 1 : ℕ) : ℤ) by push_cast; rfl,
        Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hlt : i.val + 1 < p := by have := i.isLt; omega
      have hle : p ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      omega
    have hsq := congrArg (fun k : ℤ ↦ (k : R)) (legendreSym.sq_one p hne)
    simpa [u] using hsq
  let D : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦
    (legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ) *
        ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) : R) -
      (legendreSym p (j.val + 1 : ℤ) : R) -
      (legendreSym p (-(i.val + 1 : ℤ)) : R)
  let Btilde : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ w + D i j
  have hBtilde_eq : Btilde = Matrix.of fun i j ↦ u i * (u j * B i j) := by
    ext i j
    simp only [Btilde, D, of_apply, hB_entry, u]
    have hmul1 : legendreSym p (i.val + 1 : ℤ) *
        (legendreSym p (j.val + 1 : ℤ) *
          legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) =
        legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ) *
          ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) := by
      rw [← legendreSym.mul, ← legendreSym.mul, mul_assoc]
    have hmul2 : legendreSym p (i.val + 1 : ℤ) * legendreSym p (-(j.val + 1 : ℤ)) =
        legendreSym p (-(i.val + 1 : ℤ)) * legendreSym p (j.val + 1 : ℤ) := by
      rw [← legendreSym.mul, ← legendreSym.mul, mul_neg, neg_mul]
    have hmul3 : legendreSym p (i.val + 1 : ℤ) *
        (legendreSym p (j.val + 1 : ℤ) *
          legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ))) =
        (legendreSym p (i.val + 1 : ℤ)) ^ 2 * (legendreSym p (j.val + 1 : ℤ)) ^ 2 := by
      rw [legendreSym.mul]
      ring
    have hmul1R := congrArg (fun k : ℤ ↦ (k : R)) hmul1
    have hmul2R := congrArg (fun k : ℤ ↦ (k : R)) hmul2
    have hmul3R := congrArg (fun k : ℤ ↦ (k : R)) hmul3
    push_cast at hmul1R hmul2R hmul3R
    have hsq1 : (legendreSym p (i.val + 1 : ℤ) : R) ^ 2 = 1 := hu_sq i
    have hsq2 : (legendreSym p (j.val + 1 : ℤ) : R) ^ 2 = 1 := hu_sq j
    calc
      w + ((legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ) *
          ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) : R) -
          (legendreSym p (j.val + 1 : ℤ) : R) -
          (legendreSym p (-(i.val + 1 : ℤ)) : R))
          = (legendreSym p (i.val + 1 : ℤ) : R) ^ 2 *
              (legendreSym p (j.val + 1 : ℤ) : R) ^ 2 * w +
            (legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ) *
              ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) : R) -
            (legendreSym p (i.val + 1 : ℤ) : R) ^ 2 * (legendreSym p (j.val + 1 : ℤ) : R) -
            (legendreSym p (-(i.val + 1 : ℤ)) : R) * (legendreSym p (j.val + 1 : ℤ) : R) ^ 2 := by
        rw [hsq1, hsq2]
        ring
      _ = (legendreSym p (i.val + 1 : ℤ) : R) * ((legendreSym p (j.val + 1 : ℤ) : R) *
            ((legendreSym p ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) : R) -
              (legendreSym p (i.val + 1 : ℤ) : R) -
              (legendreSym p (-(j.val + 1 : ℤ)) : R) +
              (legendreSym p ((i.val + 1 : ℤ) * (j.val + 1 : ℤ)) : R) * w)) := by
        rw [← hmul1R, ← hmul3R,
          show (legendreSym p (-(i.val + 1 : ℤ)) : R) * (legendreSym p (j.val + 1 : ℤ) : R) ^ 2 =
              ((legendreSym p (-(i.val + 1 : ℤ)) : R) * (legendreSym p (j.val + 1 : ℤ) : R)) *
                (legendreSym p (j.val + 1 : ℤ) : R) by ring,
          ← hmul2R]
        ring
  have hB_eq_Btilde : B.det = Btilde.det := by
    have hcol : (Matrix.of fun i j ↦ u i * (u j * B i j)).det =
        (∏ i : Fin m, u i) * (Matrix.of fun i j ↦ u j * B i j).det :=
      det_mul_column u (Matrix.of fun i j ↦ u j * B i j)
    have hrow : (Matrix.of fun i j ↦ u j * B i j).det = (∏ j : Fin m, u j) * B.det :=
      det_mul_row u B
    have hprod : (∏ i : Fin m, u i) * (∏ j : Fin m, u j) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← sq, hu_sq i]
    rw [hBtilde_eq, hcol, hrow, ← mul_assoc, hprod, one_mul]
  let e : Fin m ≃ Fin (n + 1) := finCongr hm_eq
  let D' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := reindex e e D
  let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ w + D' i j
  have hB'_eq : B' = reindex e e Btilde := by
    ext i j
    simp [B', D', Btilde]
  have hcorner_eq :
      (Matrix.of fun i j : Fin n ↦ D' i.succ j.succ - D' i.succ 0 - D' 0 j.succ + D' 0 0) =
        Matrix.of fun i j : Fin n ↦
          (legendreSym p ((i.val + 2 : ℤ) * (j.val + 2 : ℤ) *
              ((i.val + 2 : ℤ) - (j.val + 2 : ℤ))) : R) -
            (legendreSym p ((i.val + 2 : ℤ) * ((i.val + 2 : ℤ) - 1)) : R) -
            (legendreSym p ((j.val + 2 : ℤ) * (1 - (j.val + 2 : ℤ))) : R) := by
    ext i j
    simp only [D', reindex_apply, submatrix_apply, D, of_apply, e, finCongr_symm,
      finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, zero_add]
    have h10 : (1 : ℤ) * (1 : ℤ) * ((1 : ℤ) - 1) = 0 := by ring
    have h1_i (a : ℤ) : (a + 1 + 1) * 1 * (a + 1 + 1 - 1) = (a + 2) * (a + 2 - 1) := by ring
    have h1_j (b : ℤ) : 1 * (b + 1 + 1) * (1 - (b + 1 + 1)) = (b + 2) * (1 - (b + 2)) := by ring
    have hij (a b : ℤ) :
        (a + 1 + 1) * (b + 1 + 1) * (a + 1 + 1 - (b + 1 + 1)) =
          (a + 2) * (b + 2) * (a + 2 - (b + 2)) := by ring
    rw [hij, h1_i, h1_j, h10, legendreSym.at_zero, legendreSym.at_one]
    simp only [Int.cast_zero, Int.cast_one, zero_sub]
    ring
  have hB_det : B.det = D'.det := by
    rw [hB_eq_Btilde, ← det_reindex_self e Btilde, ← hB'_eq]
    change (Matrix.of fun i j : Fin (n + 1) ↦ w + D' i j).det = D'.det
    rw [det_const_add_eq_det_add_mul w D', hcorner_eq,
      det_legendreSkewCubic_eq_zero_of_mod_four_eq_three hp3 hp, mul_zero, add_zero]
  rw [hstep1, hB_det]

/-- For every prime `p ≡ 3 (mod 4)` (including `p = 3`), `(legendreComboMatrix p x y z w).det` is
unconditionally independent of `y`, `z`, and `w` and equals `(legendreSimpleMatrix p x).det` over
every commutative ring `R`. -/
theorem det_legendreComboMatrix_eq_det_legendreSimpleMatrix_of_mod_four_eq_three
    {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix p x y z w).det = (legendreSimpleMatrix p x).det := by
  have hp2 : p ≠ 2 := by omega
  have hp3_le : 3 ≤ p := odd_prime_three_le hp2
  rcases eq_or_lt_of_le hp3_le with rfl | hp3
  · simp [legendreComboMatrix_def, legendreSimpleMatrix_def]
  · rw [det_legendreComboMatrix_eq_x_mul_reduced_of_mod_four_eq_three hp3 hp x y z w,
      det_legendreSimpleMatrix_eq_det_legendreComboMatrix hp3_le,
      det_legendreComboMatrix_eq_x_mul_reduced_of_mod_four_eq_three hp3 hp x 0 0 0]

/-- **Section 2 reduction of Theorem 1(ii) (`\eqref{main3}`)** from `\eqref{simple}` for
`p > 3`, `p ≡ 3 (mod 4)` over any commutative ring `R`. -/
theorem theorem1_part2_commRing_of_simple {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp : p % 4 = 3)
    (hsimple : ∀ x : ℤ, (legendreSimpleMatrix p (x : ℤ)).det = x)
    {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix p x y z w).det = x := by
  have hp2 : p ≠ 2 := by omega
  rw [det_legendreComboMatrix_eq_x_mul_reduced_of_mod_four_eq_three hp3 hp x y z w]
  have h1 := det_legendreComboMatrix_eq_x_mul_reduced_of_mod_four_eq_three hp3 hp (1 : R) 0 0 0
  rw [one_mul] at h1
  rw [← h1, ← det_legendreSimpleMatrix_eq_det_legendreComboMatrix (odd_prime_three_le hp2),
    det_legendreSimpleMatrix_commRing_of_at_one_mod_four_eq_three hp (hsimple 1) 1, mul_one]

/-- **Section 1 base case (`p = 3`) of Theorem 1(ii) (`\eqref{main3}`)**:
`(legendreComboMatrix 3 x y z w).det = x` over any commutative ring `R`. -/
theorem theorem1_part2_three {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix 3 x y z w).det = x := by
  simp [legendreComboMatrix_def]

end Papers.arxiv_2408_07034
