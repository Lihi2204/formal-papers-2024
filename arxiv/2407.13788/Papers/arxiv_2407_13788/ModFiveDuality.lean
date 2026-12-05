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
# Modulo-5 Five-Section Duality Identities for Borwein Polynomial Powers

Formalizes the modulo-5 five-section decomposition `(2.4)`, palindromicity `(2.5)` of $A_{n,i}(q)$,
reciprocal duality `(2.6)` between $C_{n,i}(q)$ and $D_{n,i}(q)$, reciprocal duality `(2.7)`
between $B_{n,i}(q)$ and $E_{n,i}(q)$, and the sign-pattern reversal consequences of Remark 2 over
commutative rings, fields, and $\mathbb{Z}$.

## Main declarations

* `Papers.«arxiv-2407.13788».polyA`, `Papers.«arxiv-2407.13788».polyB`,
  `Papers.«arxiv-2407.13788».polyC`, `Papers.«arxiv-2407.13788».polyD`,
  `Papers.«arxiv-2407.13788».polyE`: modulo-5 five-section components of
  `(QSeries.borweinPoly R n 5) ^ i`, with `_def`, `coeff_poly*`, `map_poly*`, reconstruction
  `borweinPoly_five_pow_eq_fivesect`, uniqueness `eq_polyA_to_polyE_of_eq`, and degree bounds
  `natDegree_poly*_le`.
* `Papers.«arxiv-2407.13788».isReciprocalAt_polyA`, `Papers.«arxiv-2407.13788».toLaurent_polyA`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyA`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyA`, `Papers.«arxiv-2407.13788».coeff_polyA_sub`,
  `Papers.«arxiv-2407.13788».reflect_polyC_eq_polyD`,
  `Papers.«arxiv-2407.13788».reflect_polyD_eq_polyC`,
  `Papers.«arxiv-2407.13788».toLaurent_polyD_eq`,
  `Papers.«arxiv-2407.13788».toLaurent_polyC_eq`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyC`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyD`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyC`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyD`,
  `Papers.«arxiv-2407.13788».coeff_polyD_eq_coeff_polyC_sub`,
  `Papers.«arxiv-2407.13788».coeff_polyC_eq_coeff_polyD_sub`,
  `Papers.«arxiv-2407.13788».reflect_polyB_eq_polyE`,
  `Papers.«arxiv-2407.13788».reflect_polyE_eq_polyB`,
  `Papers.«arxiv-2407.13788».toLaurent_polyE_eq`,
  `Papers.«arxiv-2407.13788».toLaurent_polyB_eq`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyB`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_unit_inv_polyE`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyB`,
  `Papers.«arxiv-2407.13788».pow_mul_eval_inv_polyE`,
  `Papers.«arxiv-2407.13788».coeff_polyE_eq_coeff_polyB_sub`,
  `Papers.«arxiv-2407.13788».coeff_polyB_eq_coeff_polyE_sub`:
  palindromicity of `polyA` and reciprocal duality for `(polyC, polyD)` and `(polyB, polyE)`.
* `Papers.«arxiv-2407.13788».coeff_borweinPoly_five_pow_two_mod_eq`,
  `Papers.«arxiv-2407.13788».coeff_borweinPoly_five_pow_one_mod_eq`,
  `Papers.«arxiv-2407.13788».remark2_sign_pattern_two_of_threshold`,
  `Papers.«arxiv-2407.13788».remark2_sign_pattern_one_of_threshold`: coefficient symmetries and
  sign-pattern reversals from `5 * m + 3` to `5 * m + 2` and from `5 * m + 4` to `5 * m + 1`.
* `Papers.«arxiv-2407.13788».fivesect_borweinPoly_one_two`: concrete non-vacuity and
  asymmetric-duality witness at `(n = 1, i = 2)`.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * `\label{eq24}`: `polyA`, `polyB`, `polyC`, `polyD`, `polyE`,
    `borweinPoly_five_pow_eq_fivesect`, `eq_polyA_to_polyE_of_eq`.
  * `\label{eq25}`: `isReciprocalAt_polyA`, `toLaurent_polyA`, `pow_mul_eval_unit_inv_polyA`,
    `pow_mul_eval_inv_polyA`, `coeff_polyA_sub`.
  * `\label{eq26}`: `reflect_polyC_eq_polyD`, `reflect_polyD_eq_polyC`, `toLaurent_polyD_eq`,
    `toLaurent_polyC_eq`, `pow_mul_eval_unit_inv_polyC`, `pow_mul_eval_unit_inv_polyD`,
    `pow_mul_eval_inv_polyC`, `pow_mul_eval_inv_polyD`, `coeff_polyD_eq_coeff_polyC_sub`,
    `coeff_polyC_eq_coeff_polyD_sub`.
  * `\label{eq27}`: `reflect_polyB_eq_polyE`, `reflect_polyE_eq_polyB`, `toLaurent_polyE_eq`,
    `toLaurent_polyB_eq`, `pow_mul_eval_unit_inv_polyB`, `pow_mul_eval_unit_inv_polyE`,
    `pow_mul_eval_inv_polyB`, `pow_mul_eval_inv_polyE`, `coeff_polyE_eq_coeff_polyB_sub`,
    `coeff_polyB_eq_coeff_polyE_sub`.
  * `\label{rmk2}`: `coeff_borweinPoly_five_pow_two_mod_eq`,
    `coeff_borweinPoly_five_pow_one_mod_eq`, `remark2_sign_pattern_two_of_threshold`,
    `remark2_sign_pattern_one_of_threshold`.
-/

public section

namespace Papers.arxiv_2407_13788

open PaperLib
open scoped Polynomial

section Helpers

private lemma isReciprocalAt_five_pow_mul (R : Type*) [CommRing R] (n i : ℕ) :
    ((QSeries.borweinPoly R n 5) ^ i).IsReciprocalAt (5 * (2 * i * n ^ 2)) := by
  have h := QSeries.isReciprocalAt_borweinPoly_five_pow R n i
  rwa [show 10 * i * n ^ 2 = 5 * (2 * i * n ^ 2) by ring] at h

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

section ModFiveFivesection

/-- The `0 mod 5` five-section component `A_{n,i}` of `(QSeries.borweinPoly R n 5) ^ i`. -/
noncomputable def polyA (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 5) ^ i).multisect 5 0

/-- The `1 mod 5` five-section component `B_{n,i}` of `(QSeries.borweinPoly R n 5) ^ i`. -/
noncomputable def polyB (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 5) ^ i).multisect 5 1

/-- The `2 mod 5` five-section component `C_{n,i}` of `(QSeries.borweinPoly R n 5) ^ i`. -/
noncomputable def polyC (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 5) ^ i).multisect 5 2

/-- The `3 mod 5` five-section component `D_{n,i}` of `(QSeries.borweinPoly R n 5) ^ i`. -/
noncomputable def polyD (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 5) ^ i).multisect 5 3

/-- The `4 mod 5` five-section component `E_{n,i}` of `(QSeries.borweinPoly R n 5) ^ i`. -/
noncomputable def polyE (R : Type*) [CommRing R] (n i : ℕ) : R[X] :=
  ((QSeries.borweinPoly R n 5) ^ i).multisect 5 4

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyA`. -/
theorem polyA_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyA R n i = ((QSeries.borweinPoly R n 5) ^ i).multisect 5 0 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyB`. -/
theorem polyB_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyB R n i = ((QSeries.borweinPoly R n 5) ^ i).multisect 5 1 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyC`. -/
theorem polyC_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyC R n i = ((QSeries.borweinPoly R n 5) ^ i).multisect 5 2 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyD`. -/
theorem polyD_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyD R n i = ((QSeries.borweinPoly R n 5) ^ i).multisect 5 3 := by rfl

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».polyE`. -/
theorem polyE_def (R : Type*) [CommRing R] (n i : ℕ) :
    polyE R n i = ((QSeries.borweinPoly R n 5) ^ i).multisect 5 4 := by rfl

/-- The `j`-th coefficient of `polyA R n i` equals the `(5 * j)`-th coefficient of
`(QSeries.borweinPoly R n 5) ^ i`. -/
@[simp, grind =]
theorem coeff_polyA (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyA R n i).coeff j = ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * j) := by
  rw [polyA_def, Polynomial.coeff_multisect, ite_eq_left (by decide), add_zero]

/-- The `j`-th coefficient of `polyB R n i` equals the `(5 * j + 1)`-th coefficient of
`(QSeries.borweinPoly R n 5) ^ i`. -/
@[simp, grind =]
theorem coeff_polyB (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyB R n i).coeff j = ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * j + 1) := by
  rw [polyB_def, Polynomial.coeff_multisect, ite_eq_left (by decide)]

/-- The `j`-th coefficient of `polyC R n i` equals the `(5 * j + 2)`-th coefficient of
`(QSeries.borweinPoly R n 5) ^ i`. -/
@[simp, grind =]
theorem coeff_polyC (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyC R n i).coeff j = ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * j + 2) := by
  rw [polyC_def, Polynomial.coeff_multisect, ite_eq_left (by decide)]

/-- The `j`-th coefficient of `polyD R n i` equals the `(5 * j + 3)`-th coefficient of
`(QSeries.borweinPoly R n 5) ^ i`. -/
@[simp, grind =]
theorem coeff_polyD (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyD R n i).coeff j = ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * j + 3) := by
  rw [polyD_def, Polynomial.coeff_multisect, ite_eq_left (by decide)]

/-- The `j`-th coefficient of `polyE R n i` equals the `(5 * j + 4)`-th coefficient of
`(QSeries.borweinPoly R n 5) ^ i`. -/
@[simp, grind =]
theorem coeff_polyE (R : Type*) [CommRing R] (n i j : ℕ) :
    (polyE R n i).coeff j = ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * j + 4) := by
  rw [polyE_def, Polynomial.coeff_multisect, ite_eq_left (by decide)]

/-- Mapping `polyA` along a ring homomorphism `f : R →+* S` yields `polyA` over `S`. -/
@[simp, grind =]
theorem map_polyA {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyA R n i).map f = polyA S n i := by
  rw [polyA_def, polyA_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Mapping `polyB` along a ring homomorphism `f : R →+* S` yields `polyB` over `S`. -/
@[simp, grind =]
theorem map_polyB {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyB R n i).map f = polyB S n i := by
  rw [polyB_def, polyB_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Mapping `polyC` along a ring homomorphism `f : R →+* S` yields `polyC` over `S`. -/
@[simp, grind =]
theorem map_polyC {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyC R n i).map f = polyC S n i := by
  rw [polyC_def, polyC_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Mapping `polyD` along a ring homomorphism `f : R →+* S` yields `polyD` over `S`. -/
@[simp, grind =]
theorem map_polyD {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyD R n i).map f = polyD S n i := by
  rw [polyD_def, polyD_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Mapping `polyE` along a ring homomorphism `f : R →+* S` yields `polyE` over `S`. -/
@[simp, grind =]
theorem map_polyE {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n i : ℕ) :
    (polyE R n i).map f = polyE S n i := by
  rw [polyE_def, polyE_def, ← Polynomial.multisect_map, Polynomial.map_pow,
    QSeries.map_borweinPoly]

/-- Five-section reconstruction of `(QSeries.borweinPoly R n 5) ^ i` in terms of `polyA`, `polyB`,
`polyC`, `polyD`, and `polyE`. -/
theorem borweinPoly_five_pow_eq_fivesect (R : Type*) [CommRing R] (n i : ℕ) :
    (QSeries.borweinPoly R n 5) ^ i =
      (polyA R n i).comp (Polynomial.X ^ 5) +
        Polynomial.X * (polyB R n i).comp (Polynomial.X ^ 5) +
        Polynomial.X ^ 2 * (polyC R n i).comp (Polynomial.X ^ 5) +
        Polynomial.X ^ 3 * (polyD R n i).comp (Polynomial.X ^ 5) +
        Polynomial.X ^ 4 * (polyE R n i).comp (Polynomial.X ^ 5) := by
  have h := Polynomial.sum_X_pow_mul_comp_multisect (by decide : 0 < 5)
    ((QSeries.borweinPoly R n 5) ^ i)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [polyA_def, polyB_def, polyC_def, polyD_def, polyE_def] using h.symm

/-- Uniqueness of the modulo-5 five-section decomposition of
`(QSeries.borweinPoly R n 5) ^ i`. -/
theorem eq_polyA_to_polyE_of_eq {R : Type*} [CommRing R] {n i : ℕ} {A B C D E : R[X]}
    (h : (QSeries.borweinPoly R n 5) ^ i =
      A.comp (Polynomial.X ^ 5) + Polynomial.X * B.comp (Polynomial.X ^ 5) +
        Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 5) +
        Polynomial.X ^ 3 * D.comp (Polynomial.X ^ 5) +
        Polynomial.X ^ 4 * E.comp (Polynomial.X ^ 5)) :
    A = polyA R n i ∧ B = polyB R n i ∧ C = polyC R n i ∧
      D = polyD R n i ∧ E = polyE R n i := by
  simpa [polyA_def, polyB_def, polyC_def, polyD_def, polyE_def] using
    Polynomial.eq_multisect_five_of_eq h

/-- Degree bound for `polyA R n i`: `(polyA R n i).natDegree ≤ 2 * i * n ^ 2`. -/
theorem natDegree_polyA_le (R : Type*) [CommRing R] (n i : ℕ) :
    (polyA R n i).natDegree ≤ 2 * i * n ^ 2 := by
  rw [polyA_def]
  exact Polynomial.natDegree_multisect_zero_le_of_le
    (isReciprocalAt_five_pow_mul R n i).natDegree_le (by decide)

private lemma natDegree_fivesect_pos_le {R : Type*} [CommRing R] {n i r : ℕ}
    (hn : 0 < n) (hi : 0 < i) (hr1 : 1 ≤ r) (hr5 : r < 5) :
    (((QSeries.borweinPoly R n 5) ^ i).multisect 5 r).natDegree ≤ 2 * i * n ^ 2 - 1 :=
  (isReciprocalAt_five_pow_mul R n i).natDegree_multisect_le (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) hr1 hr5

/-- Degree bound for `polyB R n i` when `0 < n` and `0 < i`:
`(polyB R n i).natDegree ≤ 2 * i * n ^ 2 - 1`. -/
theorem natDegree_polyB_le (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyB R n i).natDegree ≤ 2 * i * n ^ 2 - 1 := by
  rw [polyB_def]; exact natDegree_fivesect_pos_le hn hi (by decide) (by decide)

/-- Degree bound for `polyC R n i` when `0 < n` and `0 < i`:
`(polyC R n i).natDegree ≤ 2 * i * n ^ 2 - 1`. -/
theorem natDegree_polyC_le (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyC R n i).natDegree ≤ 2 * i * n ^ 2 - 1 := by
  rw [polyC_def]; exact natDegree_fivesect_pos_le hn hi (by decide) (by decide)

/-- Degree bound for `polyD R n i` when `0 < n` and `0 < i`:
`(polyD R n i).natDegree ≤ 2 * i * n ^ 2 - 1`. -/
theorem natDegree_polyD_le (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyD R n i).natDegree ≤ 2 * i * n ^ 2 - 1 := by
  rw [polyD_def]; exact natDegree_fivesect_pos_le hn hi (by decide) (by decide)

/-- Degree bound for `polyE R n i` when `0 < n` and `0 < i`:
`(polyE R n i).natDegree ≤ 2 * i * n ^ 2 - 1`. -/
theorem natDegree_polyE_le (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyE R n i).natDegree ≤ 2 * i * n ^ 2 - 1 := by
  rw [polyE_def]; exact natDegree_fivesect_pos_le hn hi (by decide) (by decide)

end ModFiveFivesection

section ModFiveDuality

/-- The `0 mod 5` five-section component `polyA R n i` is reciprocal at formal degree
`2 * i * n ^ 2`. -/
theorem isReciprocalAt_polyA (R : Type*) [CommRing R] (n i : ℕ) :
    (polyA R n i).IsReciprocalAt (2 * i * n ^ 2) := by
  rw [polyA_def]
  exact (isReciprocalAt_five_pow_mul R n i).multisect_zero (by decide)

/-- Laurent polynomial reciprocity for `polyA R n i` at degree `2 * i * n ^ 2`. -/
theorem toLaurent_polyA (R : Type*) [CommRing R] (n i : ℕ) :
    (polyA R n i).toLaurent =
      LaurentPolynomial.T ((2 * i * n ^ 2 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyA R n i).toLaurent := by
  rw [polyA_def]
  exact (isReciprocalAt_five_pow_mul R n i).toLaurent_multisect_zero_eq (by decide)

/-- Unit evaluation functional equation for `polyA R n i` at formal degree `2 * i * n ^ 2`. -/
theorem pow_mul_eval_unit_inv_polyA {R : Type*} [CommRing R] (n i : ℕ) (u : Rˣ) :
    (u : R) ^ (2 * i * n ^ 2) * (polyA R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyA R n i).eval (u : R) :=
  (isReciprocalAt_polyA R n i).pow_mul_eval_unit_inv u

/-- Field evaluation functional equation for `polyA K n i` at any nonzero `q : K`. -/
theorem pow_mul_eval_inv_polyA {K : Type*} [Field K] (n i : ℕ) {q : K} (hq : q ≠ 0) :
    q ^ (2 * i * n ^ 2) * (polyA K n i).eval q⁻¹ = (polyA K n i).eval q :=
  (isReciprocalAt_polyA K n i).pow_mul_eval_inv hq

/-- Coefficient symmetry of `polyA R n i` around formal degree `2 * i * n ^ 2`. -/
theorem coeff_polyA_sub (R : Type*) [CommRing R] (n i : ℕ) {m : ℕ}
    (hm : m ≤ 2 * i * n ^ 2) :
    (polyA R n i).coeff m = (polyA R n i).coeff (2 * i * n ^ 2 - m) :=
  (isReciprocalAt_polyA R n i).coeff_sub hm

/-- Polynomial reflection at degree `2 * i * n ^ 2 - 1` sends `polyC R n i` to `polyD R n i` when
`0 < n` and `0 < i`. -/
theorem reflect_polyC_eq_polyD (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyC R n i).reflect (2 * i * n ^ 2 - 1) = polyD R n i := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).reflect_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Polynomial reflection at degree `2 * i * n ^ 2 - 1` sends `polyD R n i` to `polyC R n i` when
`0 < n` and `0 < i`. -/
theorem reflect_polyD_eq_polyC (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyD R n i).reflect (2 * i * n ^ 2 - 1) = polyC R n i := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).reflect_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Laurent polynomial duality expressing `(polyD R n i).toLaurent` in terms of
`invert (polyC R n i).toLaurent` when `0 < n` and `0 < i`. -/
theorem toLaurent_polyD_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyD R n i).toLaurent =
      LaurentPolynomial.T ((2 * i * n ^ 2 - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyC R n i).toLaurent := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).toLaurent_multisect_eq (r := 2) (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Laurent polynomial duality expressing `(polyC R n i).toLaurent` in terms of
`invert (polyD R n i).toLaurent` when `0 < n` and `0 < i`. -/
theorem toLaurent_polyC_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyC R n i).toLaurent =
      LaurentPolynomial.T ((2 * i * n ^ 2 - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyD R n i).toLaurent := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).toLaurent_multisect_eq (r := 3) (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Unit evaluation duality relating `polyC R n i` at `u⁻¹` and `polyD R n i` at `u` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_unit_inv_polyC {R : Type*} [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (u : Rˣ) :
    (u : R) ^ (2 * i * n ^ 2 - 1) * (polyC R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyD R n i).eval (u : R) := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).pow_mul_eval_unit_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) u

/-- Unit evaluation duality relating `polyD R n i` at `u⁻¹` and `polyC R n i` at `u` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_unit_inv_polyD {R : Type*} [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (u : Rˣ) :
    (u : R) ^ (2 * i * n ^ 2 - 1) * (polyD R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyC R n i).eval (u : R) := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).pow_mul_eval_unit_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) u

/-- Field evaluation duality relating `polyC K n i` at `q⁻¹` and `polyD K n i` at nonzero `q` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_inv_polyC {K : Type*} [Field K] {n i : ℕ} (hn : 0 < n) (hi : 0 < i)
    {q : K} (hq : q ≠ 0) :
    q ^ (2 * i * n ^ 2 - 1) * (polyC K n i).eval q⁻¹ = (polyD K n i).eval q := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul K n i).pow_mul_eval_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hq

/-- Field evaluation duality relating `polyD K n i` at `q⁻¹` and `polyC K n i` at nonzero `q` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_inv_polyD {K : Type*} [Field K] {n i : ℕ} (hn : 0 < n) (hi : 0 < i)
    {q : K} (hq : q ≠ 0) :
    q ^ (2 * i * n ^ 2 - 1) * (polyD K n i).eval q⁻¹ = (polyC K n i).eval q := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul K n i).pow_mul_eval_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hq

/-- Coefficient duality between `polyD R n i` and `polyC R n i` for `m ≤ 2 * i * n ^ 2 - 1` when
`0 < n` and `0 < i`. -/
theorem coeff_polyD_eq_coeff_polyC_sub (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ 2 * i * n ^ 2 - 1) :
    (polyD R n i).coeff m = (polyC R n i).coeff (2 * i * n ^ 2 - 1 - m) := by
  rw [polyD_def, polyC_def]
  exact (isReciprocalAt_five_pow_mul R n i).coeff_multisect_eq (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hm

/-- Coefficient duality between `polyC R n i` and `polyD R n i` for `m ≤ 2 * i * n ^ 2 - 1` when
`0 < n` and `0 < i`. -/
theorem coeff_polyC_eq_coeff_polyD_sub (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ 2 * i * n ^ 2 - 1) :
    (polyC R n i).coeff m = (polyD R n i).coeff (2 * i * n ^ 2 - 1 - m) := by
  rw [polyC_def, polyD_def]
  exact (isReciprocalAt_five_pow_mul R n i).coeff_multisect_eq (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hm

/-- Polynomial reflection at degree `2 * i * n ^ 2 - 1` sends `polyB R n i` to `polyE R n i` when
`0 < n` and `0 < i`. -/
theorem reflect_polyB_eq_polyE (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyB R n i).reflect (2 * i * n ^ 2 - 1) = polyE R n i := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).reflect_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Polynomial reflection at degree `2 * i * n ^ 2 - 1` sends `polyE R n i` to `polyB R n i` when
`0 < n` and `0 < i`. -/
theorem reflect_polyE_eq_polyB (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyE R n i).reflect (2 * i * n ^ 2 - 1) = polyB R n i := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).reflect_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Laurent polynomial duality expressing `(polyE R n i).toLaurent` in terms of
`invert (polyB R n i).toLaurent` when `0 < n` and `0 < i`. -/
theorem toLaurent_polyE_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyE R n i).toLaurent =
      LaurentPolynomial.T ((2 * i * n ^ 2 - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyB R n i).toLaurent := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).toLaurent_multisect_eq (r := 1) (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Laurent polynomial duality expressing `(polyB R n i).toLaurent` in terms of
`invert (polyE R n i).toLaurent` when `0 < n` and `0 < i`. -/
theorem toLaurent_polyB_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (polyB R n i).toLaurent =
      LaurentPolynomial.T ((2 * i * n ^ 2 - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (polyE R n i).toLaurent := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).toLaurent_multisect_eq (r := 4) (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide)

/-- Unit evaluation duality relating `polyB R n i` at `u⁻¹` and `polyE R n i` at `u` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_unit_inv_polyB {R : Type*} [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (u : Rˣ) :
    (u : R) ^ (2 * i * n ^ 2 - 1) * (polyB R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyE R n i).eval (u : R) := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).pow_mul_eval_unit_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) u

/-- Unit evaluation duality relating `polyE R n i` at `u⁻¹` and `polyB R n i` at `u` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_unit_inv_polyE {R : Type*} [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) (u : Rˣ) :
    (u : R) ^ (2 * i * n ^ 2 - 1) * (polyE R n i).eval ((u⁻¹ : Rˣ) : R) =
      (polyB R n i).eval (u : R) := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).pow_mul_eval_unit_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) u

/-- Field evaluation duality relating `polyB K n i` at `q⁻¹` and `polyE K n i` at nonzero `q` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_inv_polyB {K : Type*} [Field K] {n i : ℕ} (hn : 0 < n) (hi : 0 < i)
    {q : K} (hq : q ≠ 0) :
    q ^ (2 * i * n ^ 2 - 1) * (polyB K n i).eval q⁻¹ = (polyE K n i).eval q := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul K n i).pow_mul_eval_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hq

/-- Field evaluation duality relating `polyE K n i` at `q⁻¹` and `polyB K n i` at nonzero `q` when
`0 < n` and `0 < i`. -/
theorem pow_mul_eval_inv_polyE {K : Type*} [Field K] {n i : ℕ} (hn : 0 < n) (hi : 0 < i)
    {q : K} (hq : q ≠ 0) :
    q ^ (2 * i * n ^ 2 - 1) * (polyE K n i).eval q⁻¹ = (polyB K n i).eval q := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul K n i).pow_mul_eval_inv_multisect (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hq

/-- Coefficient duality between `polyE R n i` and `polyB R n i` for `m ≤ 2 * i * n ^ 2 - 1` when
`0 < n` and `0 < i`. -/
theorem coeff_polyE_eq_coeff_polyB_sub (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ 2 * i * n ^ 2 - 1) :
    (polyE R n i).coeff m = (polyB R n i).coeff (2 * i * n ^ 2 - 1 - m) := by
  rw [polyE_def, polyB_def]
  exact (isReciprocalAt_five_pow_mul R n i).coeff_multisect_eq (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hm

/-- Coefficient duality between `polyB R n i` and `polyE R n i` for `m ≤ 2 * i * n ^ 2 - 1` when
`0 < n` and `0 < i`. -/
theorem coeff_polyB_eq_coeff_polyE_sub (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ 2 * i * n ^ 2 - 1) :
    (polyB R n i).coeff m = (polyE R n i).coeff (2 * i * n ^ 2 - 1 - m) := by
  rw [polyB_def, polyE_def]
  exact (isReciprocalAt_five_pow_mul R n i).coeff_multisect_eq (by decide)
    (mul_pos (mul_pos (by decide) hi) (sq_pos_of_pos hn)) (by decide) (by decide) hm

end ModFiveDuality

section RemarkTwo

/-- Coefficient symmetry between the `2 mod 5` and `3 mod 5` arithmetic progressions of
`(QSeries.borweinPoly R n 5) ^ i` for `0 < n`, `0 < i`, and `m ≤ 2 * i * n ^ 2 - 1`. -/
theorem coeff_borweinPoly_five_pow_two_mod_eq (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ 2 * i * n ^ 2 - 1) :
    ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * m + 2) =
      ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * (2 * i * n ^ 2 - 1 - m) + 3) := by
  rw [← coeff_polyC, coeff_polyC_eq_coeff_polyD_sub R hn hi hm, coeff_polyD]

/-- Coefficient symmetry between the `1 mod 5` and `4 mod 5` arithmetic progressions of
`(QSeries.borweinPoly R n 5) ^ i` for `0 < n`, `0 < i`, and `m ≤ 2 * i * n ^ 2 - 1`. -/
theorem coeff_borweinPoly_five_pow_one_mod_eq (R : Type*) [CommRing R] {n i : ℕ}
    (hn : 0 < n) (hi : 0 < i) {m : ℕ} (hm : m ≤ 2 * i * n ^ 2 - 1) :
    ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * m + 1) =
      ((QSeries.borweinPoly R n 5) ^ i).coeff (5 * (2 * i * n ^ 2 - 1 - m) + 4) := by
  rw [← coeff_polyB, coeff_polyB_eq_coeff_polyE_sub R hn hi hm, coeff_polyE]

/-- Any nonnegative-then-nonpositive sign-change threshold `T` on the `3 mod 5` coefficients of
`(QSeries.borweinPoly ℤ n 5) ^ i` yields a reversed nonpositive-then-nonnegative sign pattern on
the `2 mod 5` coefficients with threshold `(2 * i * n ^ 2 - 1 : ℕ) - T`. -/
theorem remark2_sign_pattern_two_of_threshold {n i : ℕ} {T : ℝ} (hn : 0 < n) (hi : 0 < i)
    (hT : QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 3)) T) :
    (∀ m : ℕ, (m : ℝ) < (2 * i * n ^ 2 - 1 : ℕ) - T →
      ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 2) ≤ 0) ∧
    (∀ m : ℕ, (2 * i * n ^ 2 - 1 : ℕ) - T ≤ (m : ℝ) →
      0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 2)) :=
  sign_pattern_of_threshold_of_duality hT (by simpa [polyC_def] using natDegree_polyC_le ℤ hn hi)
    (by decide) (by decide) fun m hm ↦ coeff_borweinPoly_five_pow_two_mod_eq ℤ hn hi hm

/-- Any nonnegative-then-nonpositive sign-change threshold `T` on the `4 mod 5` coefficients of
`(QSeries.borweinPoly ℤ n 5) ^ i` yields a reversed nonpositive-then-nonnegative sign pattern on
the `1 mod 5` coefficients with threshold `(2 * i * n ^ 2 - 1 : ℕ) - T`. -/
theorem remark2_sign_pattern_one_of_threshold {n i : ℕ} {T : ℝ} (hn : 0 < n) (hi : 0 < i)
    (hT : QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 4)) T) :
    (∀ m : ℕ, (m : ℝ) < (2 * i * n ^ 2 - 1 : ℕ) - T →
      ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 1) ≤ 0) ∧
    (∀ m : ℕ, (2 * i * n ^ 2 - 1 : ℕ) - T ≤ (m : ℝ) →
      0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 1)) :=
  sign_pattern_of_threshold_of_duality hT (by simpa [polyB_def] using natDegree_polyB_le ℤ hn hi)
    (by decide) (by decide) fun m hm ↦ coeff_borweinPoly_five_pow_one_mod_eq ℤ hn hi hm

end RemarkTwo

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

/-- Concrete five-section, asymmetry, and sign-pattern witness for `(QSeries.borweinPoly ℤ 1 5) ^ 2`
(degree `20`): `polyB ≠ polyE`, `polyC ≠ polyD`, `(polyA).IsReciprocalAt 4`,
`(polyC).reflect 3 = polyD`, `(polyB).reflect 3 = polyE`, and thresholds `T = 0` on `5 * m + 3`
and `5 * m + 4` reverse to the sign patterns on `5 * m + 2` and `5 * m + 1`. -/
theorem fivesect_borweinPoly_one_two :
    polyA ℤ 1 2 =
        1 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
          Polynomial.X ^ 4 ∧
      polyB ℤ 1 2 = -2 - 4 * Polynomial.X + Polynomial.X ^ 3 ∧
      polyC ℤ 1 2 = -1 - 4 * Polynomial.X - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 ∧
      polyD ℤ 1 2 = 2 - 2 * Polynomial.X - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3 ∧
      polyE ℤ 1 2 = 1 - 4 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 ∧
      polyB ℤ 1 2 ≠ polyE ℤ 1 2 ∧
      polyC ℤ 1 2 ≠ polyD ℤ 1 2 ∧
      (polyA ℤ 1 2).IsReciprocalAt 4 ∧
      (polyC ℤ 1 2).reflect 3 = polyD ℤ 1 2 ∧
      (polyB ℤ 1 2).reflect 3 = polyE ℤ 1 2 ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 3)) 0 ∧
      QSeries.HasSingleNonnegNonposThreshold
        (fun m ↦ ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 4)) 0 ∧
      ((∀ m : ℕ, (m : ℝ) < 3 → ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 2) ≤ 0) ∧
        ∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) →
          0 ≤ ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 2)) ∧
      ((∀ m : ℕ, (m : ℝ) < 3 → ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 1) ≤ 0) ∧
        ∀ m : ℕ, (3 : ℝ) ≤ (m : ℝ) →
          0 ≤ ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 1)) := by
  have hsplit := eq_polyA_to_polyE_of_eq (R := ℤ) (n := 1) (i := 2)
    (A := 1 + 4 * Polynomial.X + 10 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4)
    (B := -2 - 4 * Polynomial.X + Polynomial.X ^ 3)
    (C := -1 - 4 * Polynomial.X - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3)
    (D := 2 - 2 * Polynomial.X - 4 * Polynomial.X ^ 2 - Polynomial.X ^ 3)
    (E := 1 - 4 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3) (by
      rw [QSeries.borweinPoly_five_eq_prod, Finset.Icc_self, Finset.prod_singleton]
      simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.neg_comp,
        Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.one_comp, Polynomial.X_comp,
        Polynomial.pow_comp]
      ring)
  rcases hsplit with ⟨hA, hB, hC, hD, hE⟩
  have hBE : polyB ℤ 1 2 ≠ polyE ℤ 1 2 := fun h ↦ by
    have hc : (-2 : ℤ) = 1 := by
      simpa using congrArg (fun p : ℤ[X] ↦ p.eval 0) (hB.trans (h.trans hE.symm))
    omega
  have hCD : polyC ℤ 1 2 ≠ polyD ℤ 1 2 := fun h ↦ by
    have hc : (-1 : ℤ) = 2 := by
      simpa using congrArg (fun p : ℤ[X] ↦ p.eval 0) (hC.trans (h.trans hD.symm))
    omega
  have hTD : QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 3)) 0 :=
    hasThreshold_zero_of_cubic (a := 2) (b := -2) (c := -4) (d := -1)
      (by rw [← polyD_def, ← hD]; simp only [map_ofNat, map_neg, map_one]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTE : QSeries.HasSingleNonnegNonposThreshold
      (fun m ↦ ((QSeries.borweinPoly ℤ 1 5) ^ 2).coeff (5 * m + 4)) 0 :=
    hasThreshold_zero_of_cubic (a := 1) (b := 0) (c := -4) (d := -2)
      (by rw [← polyE_def, ← hE]; simp only [map_ofNat, map_neg, map_one, map_zero]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsig2 := remark2_sign_pattern_two_of_threshold (n := 1) (i := 2) (by decide) (by decide) hTD
  have hsig1 := remark2_sign_pattern_one_of_threshold (n := 1) (i := 2) (by decide) (by decide) hTE
  simp only [one_pow, mul_one, show (2 * 2 - 1 : ℕ) = 3 by decide, Nat.cast_ofNat,
    sub_zero] at hsig2 hsig1
  exact ⟨hA.symm, hB.symm, hC.symm, hD.symm, hE.symm, hBE, hCD,
    by simpa using isReciprocalAt_polyA ℤ 1 2,
    by simpa using reflect_polyC_eq_polyD ℤ (n := 1) (i := 2) (by decide) (by decide),
    by simpa using reflect_polyB_eq_polyE ℤ (n := 1) (i := 2) (by decide) (by decide),
    hTD, hTE, hsig2, hsig1⟩

end Witnesses

end Papers.arxiv_2407_13788
