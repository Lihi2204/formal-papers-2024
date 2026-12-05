module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, Aritram Dhar, "New
   Borwein-type conjectures", arXiv:2407.13788, https://arxiv.org/abs/2407.13788, DOI:
   https://doi.org/10.1080/10586458.2025.2471935. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.Multisection
public import PaperLib.NumberTheory.QSeries.BorweinPoly
public import PaperLib.NumberTheory.QSeries.BorweinConjectures

/-!
# Modulo-3 Trisection Duality Identities for Borwein Polynomial Powers

Formalizes the modulo-3 trisection decomposition `(2.1)`, palindromicity `(2.2)` of $X_{n,i}(q)$,
reciprocal duality `(2.3)` between $Y_{n,i}(q)$ and $Z_{n,i}(q)$, and the sign-pattern reversal
consequences of Remark 1 over commutative rings, fields, and $\mathbb{Z}$.

## Main declarations

* `Papers.«arxiv-2407.13788».polyX`, `Papers.«arxiv-2407.13788».polyY`,
  `Papers.«arxiv-2407.13788».polyZ`: modulo-3 trisection components of
  `(QSeries.borweinPoly R n 3) ^ i`, with `_def`, `coeff_poly*`, `map_poly*`, reconstruction
  `borweinPoly_three_pow_eq_trisect`, uniqueness `eq_polyX_polyY_polyZ_of_eq`, and degree bounds
  `natDegree_poly*_le`.
* `Papers.«arxiv-2407.13788».isReciprocalAt_polyX`, `Papers.«arxiv-2407.13788».toLaurent_polyX`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyX`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyX`, `Papers.«arxiv-2407.13788».coeff_polyX_sub`,
  `Papers.«arxiv-2407.13788».reflect_polyY_eq_polyZ`,
  `Papers.«arxiv-2407.13788».reflect_polyZ_eq_polyY`,
  `Papers.«arxiv-2407.13788».toLaurent_polyZ_eq`,
  `Papers.«arxiv-2407.13788».toLaurent_polyY_eq`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyY`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyZ`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyY`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyZ`,
  `Papers.«arxiv-2407.13788».coeff_polyZ_eq_coeff_polyY_sub`,
  `Papers.«arxiv-2407.13788».coeff_polyY_eq_coeff_polyZ_sub`:
  palindromicity of `polyX` and reciprocal duality between `polyY` and `polyZ`.
* `Papers.«arxiv-2407.13788».coeff_borweinPoly_three_pow_one_mod_eq`,
  `Papers.«arxiv-2407.13788».remark1_sign_pattern_of_threshold`: coefficient symmetry and
  sign-pattern reversal from `3 * m + 2` to `3 * m + 1`.
* `Papers.«arxiv-2407.13788».trisect_borweinPoly_one_four`: concrete non-vacuity and
  asymmetric-duality witness at `(n = 1, i = 4)`.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * `\label{eq21}`: `polyX`, `polyY`, `polyZ`, `borweinPoly_three_pow_eq_trisect`,
    `eq_polyX_polyY_polyZ_of_eq`.
  * `\label{eq22}`: `isReciprocalAt_polyX`, `toLaurent_polyX`, `pow_mul_eval_unit_inv_polyX`,
    `pow_mul_eval_inv_polyX`, `coeff_polyX_sub`.
  * `\label{eq23}`: `reflect_polyY_eq_polyZ`, `reflect_polyZ_eq_polyY`, `toLaurent_polyZ_eq`,
    `toLaurent_polyY_eq`, `pow_mul_eval_unit_inv_polyY`, `pow_mul_eval_unit_inv_polyZ`,
    `pow_mul_eval_inv_polyY`, `pow_mul_eval_inv_polyZ`, `coeff_polyZ_eq_coeff_polyY_sub`,
    `coeff_polyY_eq_coeff_polyZ_sub`.
  * `\label{rmk1}`: `coeff_borweinPoly_three_pow_one_mod_eq`, `remark1_sign_pattern_of_threshold`.
-/

public section

namespace Papers.arxiv_2407_13788

open PaperLib
open scoped Polynomial

section Helpers

private lemma isReciprocalAt_three_pow_mul (R : Type*) [CommRing R] (n i : ℕ) :
    ((QSeries.borweinPoly R n 3) ^ i).IsReciprocalAt (3 * (i * n ^ 2)) := by
  simpa only [mul_assoc] using QSeries.isReciprocalAt_borweinPoly_three_pow R n i

private lemma sign_pattern_of_threshold_of_duality {k r s D : ℕ} {T : ℝ}
    {p : ℤ[X]} (hT : QSeries.HasSingleNonnegNonposThreshold (fun m ↦ p.coeff (k * m + s)) T)
    (hdeg : (p.multisect k r).natDegree ≤ D) (hk : 0 < k) (hrk : r < k)
    (hdual : ∀ m ≤ D, p.coeff (k * m + r) = p.coeff (k * (D - m) + s)) :
    (∀ m : ℕ, (m : ℝ) < (D : ℝ) - T → p.coeff (k * m + r) ≤ 0) ∧
      (∀ m : ℕ, (D : ℝ) - T ≤ (m : ℝ) → 0 ≤ p.coeff (k * m + r)) := by
  refine hT.dual_reversed (D := D) hdual fun m hm ↦ ?_
  have hm_eq : p.coeff (k * m + r) = (p.multisect k r).coeff m := by
    rw [Polynomial.coeff_multisect, ite_eq_left ⟨hk, hrk⟩]
  rw [hm_eq]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hm)

end Helpers

section ModThreeTrisection

/-- The `0 mod 3` trisection component `X_{n,i}` of `(QSeries.borweinPoly R n 3) ^ i`. -/
noncomputable def polyX (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 3) ^ i).multisect 3 0

/-- The `1 mod 3` trisection component `Y_{n,i}` of `(QSeries.borweinPoly R n 3) ^ i`. -/
noncomputable def polyY (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 3) ^ i).multisect 3 1

/-- The `2 mod 3` trisection component `Z_{n,i}` of `(QSeries.borweinPoly R n 3) ^ i`. -/
noncomputable def polyZ (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 3) ^ i).multisect 3 2

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyX`. -/
theorem polyX_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyX R n i = ((QSeries.borweinPoly R n 3) ^ i).multisect 3 0 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyY`. -/
theorem polyY_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyY R n i = ((QSeries.borweinPoly R n 3) ^ i).multisect 3 1 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyZ`. -/
theorem polyZ_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyZ R n i = ((QSeries.borweinPoly R n 3) ^ i).multisect 3 2 := by rfl

/-- The `j`-th coefficient of `polyX R n i` equals the `(3 * j)`-th coefficient of
`(QSeries.borweinPoly R n 3) ^ i`. -/
@[simp, grind =]
theorem coeff_polyX (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyX R n i).coeff j = ((QSeries.borweinPoly R n 3) ^ i).coeff (3 * j) := by
  rw [polyX_def, Polynomial.coeff_multisect, ite_eq_left (by decide), add_zero]

/-- The `j`-th coefficient of `polyY R n i` equals the `(3 * j + 1)`-th coefficient of
`(QSeries.borweinPoly R n 3) ^ i`. -/
@[simp, grind =]
theorem coeff_polyY (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyY R n i).coeff j = ((QSeries.borweinPoly R n 3) ^ i).coeff (3 * j + 1) := by
  rw [polyY_def, Polynomial.coeff_multisect, ite_eq_left (by decide)]

/-- The `j`-th coefficient of `polyZ R n i` equals the `(3 * j + 2)`-th coefficient of
`(QSeries.borweinPoly R n 3) ^ i`. -/
@[simp, grind =]
theorem coeff_polyZ (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyZ R n i).coeff j = ((QSeries.borweinPoly R n 3) ^ i).coeff (3 * j + 2) := by
  rw [polyZ_def, Polynomial.coeff_multisect, ite_eq_left (by decide)]

/-- Mapping `polyX` along a ring homomorphism `f : R →+* S` yields `polyX` over `S`. -/
@[simp, grind =]
theorem map_polyX {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyX R n i).map f = polyX S n i := by
  rw [polyX_def, polyX_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Mapping `polyY` along a ring homomorphism `f : R →+* S` yields `polyY` over `S`. -/
@[simp, grind =]
theorem map_polyY {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyY R n i).map f = polyY S n i := by
  rw [polyY_def, polyY_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Mapping `polyZ` along a ring homomorphism `f : R →+* S` yields `polyZ` over `S`. -/
@[simp, grind =]
theorem map_polyZ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyZ R n i).map f = polyZ S n i := by
  rw [polyZ_def, polyZ_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Trisection reconstruction of `(QSeries.borweinPoly R n 3) ^ i` in terms of `polyX`, `polyY`,
and `polyZ`. -/
theorem borweinPoly_three_pow_eq_trisect (R : Type*) [CommRing R] (n i : ℕ) :
    (QSeries.borweinPoly R n 3) ^ i =
      (polyX R n i).comp (Polynomial.X ^ 3) +
        Polynomial.X * (polyY R n i).comp (Polynomial.X ^ 3) +
        Polynomial.X ^ 2 * (polyZ R n i).comp (Polynomial.X ^ 3) := by
  have h := Polynomial.sum_X_pow_mul_comp_multisect (by decide : 0 < 3)
    ((QSeries.borweinPoly R n 3) ^ i)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [polyX_def, polyY_def, polyZ_def] using h.symm

/-- Uniqueness of the modulo-3 trisection decomposition of `(QSeries.borweinPoly R n 3) ^ i`. -/
theorem eq_polyX_polyY_polyZ_of_eq {R : Type*} [CommRing R] {n i : ℕ} {A B C : R[X]}
    (h : (QSeries.borweinPoly R n 3) ^ i =
      A.comp (Polynomial.X ^ 3) + Polynomial.X * B.comp (Polynomial.X ^ 3) +
        Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3)) :
    A = polyX R n i ∧ B = polyY R n i ∧ C = polyZ R n i := by
  simpa [polyX_def, polyY_def, polyZ_def] using Polynomial.eq_multisect_three_of_eq h

/-- Degree bound for `polyX R n i`: `(polyX R n i).natDegree ≤ i * n ^ 2`. -/
theorem natDegree_polyX_le (R : Type*) [CommRing R] (n i : ℕ) :
    (polyX R n i).natDegree ≤ i * n ^ 2 := by
  rw [polyX_def]
  exact Polynomial.natDegree_multisect_zero_le_of_le
    (isReciprocalAt_three_pow_mul R n i).natDegree_le (by decide)

/-- Degree bound for `polyY R n i` when `0 < n` and `0 < i`:
`(polyY R n i).natDegree ≤ i * n ^ 2 - 1`. -/
theorem natDegree_polyY_le (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyY R n i).natDegree ≤ i * n ^ 2 - 1 := by
  rw [polyY_def]
  exact (isReciprocalAt_three_pow_mul R n i).natDegree_multisect_le (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Degree bound for `polyZ R n i` when `0 < n` and `0 < i`:
`(polyZ R n i).natDegree ≤ i * n ^ 2 - 1`. -/
theorem natDegree_polyZ_le (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyZ R n i).natDegree ≤ i * n ^ 2 - 1 := by
  rw [polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).natDegree_multisect_le (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide)

end ModThreeTrisection

section ModThreeDuality

/-- The `0 mod 3` trisection component `polyX R n i` is reciprocal at formal degree
`i * n ^ 2`. -/
theorem isReciprocalAt_polyX (R : Type*) [CommRing R] (n i : ℕ) :
    (polyX R n i).IsReciprocalAt (i * n ^ 2) := by
  rw [polyX_def]
  exact (isReciprocalAt_three_pow_mul R n i).multisect_zero (by decide)

/-- Laurent polynomial reciprocity for `polyX R n i` at degree `i * n ^ 2`. -/
theorem toLaurent_polyX (R : Type*) [CommRing R] (n i : ℕ) :
    (polyX R n i).toLaurent =
      LaurentPolynomial.T ((i * n ^ 2 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyX R n i).toLaurent := by
  rw [polyX_def]
  exact (isReciprocalAt_three_pow_mul R n i).toLaurent_multisect_zero_eq (by decide)

/-- Unit evaluation functional equation for `polyX R n i` at formal degree `i * n ^ 2`. -/
theorem pow_mul_eval_unit_inv_polyX {R : Type*} [CommRing R] (n i : ℕ) (u : Rˣ) :
    (u : R) ^ (i * n ^ 2) * (polyX R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyX R n i).eval (u : R) :=
  (isReciprocalAt_polyX R n i).pow_mul_eval_unit_inv u

/-- Field evaluation functional equation for `polyX K n i` at any nonzero `q : K`. -/
theorem pow_mul_eval_inv_polyX {K : Type*} [Field K] (n i : ℕ) {q : K} (hq : q ≠ 0) :
    q ^ (i * n ^ 2) * (polyX K n i).eval q⁻¹ = (polyX K n i).eval q :=
  (isReciprocalAt_polyX K n i).pow_mul_eval_inv hq

/-- Coefficient symmetry of `polyX R n i` around formal degree `i * n ^ 2`. -/
theorem coeff_polyX_sub (R : Type*) [CommRing R] (n i : ℕ) {m : ℕ} (hm : m ≤ i * n ^ 2) :
    (polyX R n i).coeff m = (polyX R n i).coeff (i * n ^ 2 - m) :=
  (isReciprocalAt_polyX R n i).coeff_sub hm

/-- Polynomial reflection at degree `i * n ^ 2 - 1` sends `polyY R n i` to `polyZ R n i` when
`0 < n` and `0 < i`. -/
theorem reflect_polyY_eq_polyZ (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyY R n i).reflect (i * n ^ 2 - 1) = polyZ R n i := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).reflect_multisect (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Polynomial reflection at degree `i * n ^ 2 - 1` sends `polyZ R n i` to `polyY R n i` when
`0 < n` and `0 < i`. -/
theorem reflect_polyZ_eq_polyY (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyZ R n i).reflect (i * n ^ 2 - 1) = polyY R n i := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).reflect_multisect (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Laurent polynomial duality expressing `(polyZ R n i).toLaurent` in terms of
`invert (polyY R n i).toLaurent` when `0 < n` and `0 < i`. -/
theorem toLaurent_polyZ_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyZ R n i).toLaurent =
      LaurentPolynomial.T ((i * n ^ 2 - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyY R n i).toLaurent := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).toLaurent_multisect_eq (r := 1) (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Laurent polynomial duality expressing `(polyY R n i).toLaurent` in terms of
`invert (polyZ R n i).toLaurent` when `0 < n` and `0 < i`. -/
theorem toLaurent_polyY_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyY R n i).toLaurent =
      LaurentPolynomial.T ((i * n ^ 2 - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyZ R n i).toLaurent := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).toLaurent_multisect_eq (r := 2) (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Unit evaluation duality relating `polyY R n i` at `u⁻¹` and `polyZ R n i` at `u` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_unit_inv_polyY {R : Type*} [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (u : Rˣ) :
    (u : R) ^ (i * n ^ 2 - 1) * (polyY R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyZ R n i).eval (u : R) := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).pow_mul_eval_unit_inv_multisect (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide) u

/-- Unit evaluation duality relating `polyZ R n i` at `u⁻¹` and `polyY R n i` at `u` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_unit_inv_polyZ {R : Type*} [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (u : Rˣ) :
    (u : R) ^ (i * n ^ 2 - 1) * (polyZ R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyY R n i).eval (u : R) := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).pow_mul_eval_unit_inv_multisect (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide) u

/-- Field evaluation duality relating `polyY K n i` at `q⁻¹` and `polyZ K n i` at nonzero `q` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_inv_polyY {K : Type*} [Field K] {n i : ℕ} (hn : 0 < n) (hi : 0 < i)
    {q : K} (hq : q ≠ 0) :
    q ^ (i * n ^ 2 - 1) * (polyY K n i).eval q⁻¹ = (polyZ K n i).eval q := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul K n i).pow_mul_eval_inv_multisect (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide) hq

/-- Field evaluation duality relating `polyZ K n i` at `q⁻¹` and `polyY K n i` at nonzero `q` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_inv_polyZ {K : Type*} [Field K] {n i : ℕ} (hn : 0 < n) (hi : 0 < i)
    {q : K} (hq : q ≠ 0) :
    q ^ (i * n ^ 2 - 1) * (polyZ K n i).eval q⁻¹ = (polyY K n i).eval q := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul K n i).pow_mul_eval_inv_multisect (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide) hq

/-- Coefficient duality between `polyZ R n i` and `polyY R n i` for `m ≤ i * n ^ 2 - 1` when
`0 < n` and `0 < i`. -/
theorem coeff_polyZ_eq_coeff_polyY_sub (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ i * n ^ 2 - 1) :
    (polyZ R n i).coeff m = (polyY R n i).coeff (i * n ^ 2 - 1 - m) := by
  rw [polyZ_def, polyY_def]
  exact (isReciprocalAt_three_pow_mul R n i).coeff_multisect_eq (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide) hm

/-- Coefficient duality between `polyY R n i` and `polyZ R n i` for `m ≤ i * n ^ 2 - 1` when
`0 < n` and `0 < i`. -/
theorem coeff_polyY_eq_coeff_polyZ_sub (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ i * n ^ 2 - 1) :
    (polyY R n i).coeff m = (polyZ R n i).coeff (i * n ^ 2 - 1 - m) := by
  rw [polyY_def, polyZ_def]
  exact (isReciprocalAt_three_pow_mul R n i).coeff_multisect_eq (by decide)
    (mul_pos hi (sq_pos_of_pos hn)) (by decide) (by decide) hm

end ModThreeDuality

section RemarkOne

/-- Coefficient symmetry between the `1 mod 3` and `2 mod 3` arithmetic progressions of
`(QSeries.borweinPoly R n 3) ^ i` for `0 < n`, `0 < i`, and `m ≤ i * n ^ 2 - 1`. -/
theorem coeff_borweinPoly_three_pow_one_mod_eq (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ i * n ^ 2 - 1) :
    ((QSeries.borweinPoly R n 3) ^ i).coeff (3 * m + 1) =
      ((QSeries.borweinPoly R n 3) ^ i).coeff (3 * (i * n ^ 2 - 1 - m) + 2) := by
  rw [← coeff_polyY, coeff_polyY_eq_coeff_polyZ_sub R hn hi hm, coeff_polyZ]

/-- Any nonnegative-then-nonpositive sign-change threshold `T` on the `2 mod 3` coefficients of
`(QSeries.borweinPoly ℤ n 3) ^ i` yields a reversed nonpositive-then-nonnegative sign pattern on
the `1 mod 3` coefficients with threshold `(i * n ^ 2 - 1 : ℕ) - T`. -/
theorem remark1_sign_pattern_of_threshold {n i : ℕ} {T : ℝ} (hn : 0 < n) (hi : 0 < i)
    (hT : QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 2)) T) :
    (∀ m : ℕ, (m : ℝ) < (i * n ^ 2 - 1 : ℕ) - T →
      ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 1) ≤ 0) ∧
    (∀ m : ℕ, (i * n ^ 2 - 1 : ℕ) - T ≤ (m : ℝ) →
      0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 1)) :=
  sign_pattern_of_threshold_of_duality hT (by simpa [polyY_def] using natDegree_polyY_le ℤ hn hi)
    (by decide) (by decide) fun m hm ↦ coeff_borweinPoly_three_pow_one_mod_eq ℤ hn hi hm

end RemarkOne

section Witnesses

private lemma hasThreshold_zero_of_cubic {k r : ℕ} {p : ℤ[X]} {a b c d : ℤ}
    (hq : p.multisect k r =
      Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C d * Polynomial.X ^ 3)
    (hk : 0 < k) (hrk : r < k) (ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0) (hd : d ≤ 0) :
    QSeries.HasSingleNonnegNonposThreshold (fun m ↦ p.coeff (k * m + r)) 0 := by
  have hcoeff : ∀ m : ℕ, p.coeff (k * m + r) =
      (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C d * Polynomial.X ^ 3).coeff m := fun m ↦ by
    rw [← hq, Polynomial.coeff_multisect, ite_eq_left ⟨hk, hrk⟩]
  rw [QSeries.hasSingleNonnegNonposThreshold_iff]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · obtain rfl : m = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rfl
      · exfalso
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
        linarith
    rw [hcoeff 0]
    simpa [Polynomial.coeff_X] using ha
  · have hm1 : 1 ≤ m := by
      by_contra hlt
      obtain rfl : m = 0 := by omega
      simp at hm
    rw [hcoeff m]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    rcases m with _ | _ | _ | _ | m
    · omega
    · norm_num; exact hb
    · norm_num; exact hc
    · norm_num; exact hd
    · norm_num

/-- Concrete trisection, asymmetry, and sign-pattern witness for `(QSeries.borweinPoly ℤ 1 3) ^ 4`
(degree `12`): `polyY ≠ polyZ`, `(polyX).IsReciprocalAt 4`, `(polyY).reflect 3 = polyZ`, and
threshold `T = 0` on `3 * m + 2` reverses to the nonpositive-then-nonnegative sign pattern on
`3 * m + 1`. -/
theorem trisect_borweinPoly_one_four :
    polyX ℤ 1 4 =
        1 + 12 * Polynomial.X + 28 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 +
          Polynomial.X ^ 4 ∧
      polyY ℤ 1 4 =
        -4 - 17 * Polynomial.X - 8 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 ∧
      polyZ ℤ 1 4 =
        2 - 8 * Polynomial.X - 17 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 ∧
      polyY ℤ 1 4 ≠ polyZ ℤ 1 4 ∧
      (polyX ℤ 1 4).IsReciprocalAt 4 ∧
      (polyY ℤ 1 4).reflect 3 = polyZ ℤ 1 4 ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 1 3) ^ 4).coeff (3 * m + 2)) 0 ∧
      (∀ m : ℕ, (m : ℝ) < 3 → ((QSeries.borweinPoly ℤ 1 3) ^ 4).coeff (3 * m + 1) ≤ 0) ∧
      (∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) →
        0 ≤ ((QSeries.borweinPoly ℤ 1 3) ^ 4).coeff (3 * m + 1)) := by
  have hsplit := eq_polyX_polyY_polyZ_of_eq (R := ℤ) (n := 1) (i := 4)
    (A := 1 + 12 * Polynomial.X + 28 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4)
    (B := -4 - 17 * Polynomial.X - 8 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3)
    (C := 2 - 8 * Polynomial.X - 17 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3) (by
      rw [QSeries.borweinPoly_one_three]
      simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.neg_comp,
        Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp,
        Polynomial.pow_comp]
      ring)
  rcases hsplit with ⟨hX, hY, hZ⟩
  have hne : polyY ℤ 1 4 ≠ polyZ ℤ 1 4 := fun h ↦ by
    have hc : (-4 : ℤ) = 2 := by
      simpa using congrArg (fun p : ℤ[X] ↦ p.eval 0) (hY.trans (h.trans hZ.symm))
    omega
  have hT : QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ 1 3) ^ 4).coeff (3 * m + 2)) 0 :=
    hasThreshold_zero_of_cubic (a := 2) (b := -8) (c := -17) (d := -4)
      (by rw [← polyZ_def, ← hZ]; simp only [map_ofNat, map_neg]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsig := remark1_sign_pattern_of_threshold (n := 1) (i := 4) (by decide) (by decide) hT
  simp only [one_pow, mul_one, show (4 - 1 : ℕ) = 3 by decide, Nat.cast_ofNat, sub_zero] at hsig
  exact ⟨hX.symm, hY.symm, hZ.symm, hne,
    by simpa using isReciprocalAt_polyX ℤ 1 4,
    by simpa using reflect_polyY_eq_polyZ ℤ (n := 1) (i := 4) (by decide) (by decide),
    hT, hsig.1, hsig.2⟩

end Witnesses

end Papers.arxiv_2407_13788
