module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14019.GammaQuotient
public import Papers.arxiv_2407_14019.QuotientProduct

import Mathlib.Tactic.Ring

/-!
# Product Formulas in `\Gamma_k` (`5 ≤ k`)

This module formalizes the multiplication formulas in `GammaGroup R k hk2`
(`\Gamma_k = \mathcal{J}_k^{c_k}(R) / H_k`) for `5 ≤ k` from the second half of the Appendix
(Section 4) of `arXiv:2407.14019` (`v1`), over an arbitrary commutative ring `[CommRing R]` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_14019.gammaCoeff`: canonical coordinate extractor on `GammaGroup R k hk2`.
* `Papers.arxiv_2407_14019.gammaMul_exactCoeff_of_le_two_mul_sub_two` through
  `Papers.arxiv_2407_14019.gammaMul_modTwoCoeff_three_mul_add_three`: exact and modulo-`2R`
  multiplication coefficient formulas in `GammaGroup R k hk2` for `5 ≤ k`.
* `Papers.arxiv_2407_14019.gammaMulCoeff` and
  `Papers.arxiv_2407_14019.gammaMul_ofCoeffs_eq`: canonical representative formula for products.

## Source correspondence

* Section 4 (`arXiv:2407.14019v1`, lines 1475–1504): Product formulas `(a)`–`(h)` in `\Gamma_k`
  for `k ≥ 5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14019

/-! ### Arithmetic bounds and modulo-`2R` algebraic helpers -/

section Helpers

/-- For `5 ≤ k`, `reductionBound k ≤ 3 * k - 3`. -/
theorem reductionBound_le_three_mul_sub_three {k : ℕ} (hk : 5 ≤ k) :
    reductionBound k ≤ 3 * k - 3 := by
  rw [reductionBound_def]; split_ifs <;> omega

/-- For `5 ≤ k`, `2 * k - 1 < reductionBound k`. -/
theorem two_mul_sub_one_lt_reductionBound {k : ℕ} (hk : 5 ≤ k) :
    2 * k - 1 < reductionBound k := by
  have := (reductionBound_bounds k).1; omega

/-- For `5 ≤ k` and odd `k`, `reductionBound k ≤ 3 * k - 2`. -/
theorem reductionBound_le_three_mul_sub_two_of_odd {k : ℕ} (hk : 5 ≤ k)
    (hk_odd : k % 2 = 1) : reductionBound k ≤ 3 * k - 2 :=
  (reductionBound_le_three_mul_sub_three hk).trans (by omega)

/-- For `5 ≤ k` and even `k`, `reductionBound k ≤ 3 * k - 1`. -/
theorem reductionBound_le_three_mul_sub_one_of_even {k : ℕ} (hk : 5 ≤ k)
    (hk_even : k % 2 = 0) : reductionBound k ≤ 3 * k - 1 :=
  (reductionBound_le_three_mul_sub_three hk).trans (by omega)

/-- For `5 ≤ k` and odd `k`, `reductionBound k ≤ 3 * k`. -/
theorem reductionBound_le_three_mul_of_odd {k : ℕ} (hk : 5 ≤ k)
    (hk_odd : k % 2 = 1) : reductionBound k ≤ 3 * k :=
  (reductionBound_le_three_mul_sub_three hk).trans (by omega)

/-- For `5 ≤ k` and even `k`, `reductionBound k ≤ 3 * k + 1`. -/
theorem reductionBound_le_three_mul_add_one_of_even {k : ℕ} (hk : 5 ≤ k)
    (hk_even : k % 2 = 0) : reductionBound k ≤ 3 * k + 1 :=
  (reductionBound_le_three_mul_sub_three hk).trans (by omega)

/-- For `5 ≤ k` with `k % 4 = 0`, `reductionBound k ≤ 3 * k + 3`. -/
theorem reductionBound_le_three_mul_add_three_of_mod_four {k : ℕ} (hk : 5 ≤ k)
    (hk_mod : k % 4 = 0) : reductionBound k ≤ 3 * k + 3 :=
  (reductionBound_le_three_mul_sub_three hk).trans (by omega)

private theorem natCast_choose_two_mod_two_of_mod_four_one {n : ℕ} (hn : n % 4 = 1) :
    (n.choose 2) % 2 = 0 := by
  set m := n / 4
  have h1 : n = 4 * m + 1 := by omega
  have h2 : n - 1 = 4 * m := by omega
  rw [Nat.choose_two_right, h2, h1, show (4 * m + 1) * (4 * m) = 2 * (2 * ((4 * m + 1) * m)) by
    ring, Nat.mul_div_cancel_left _ (by decide)]
  omega

private theorem natCast_choose_two_mod_two_of_mod_four_three {n : ℕ} (hn : n % 4 = 3) :
    (n.choose 2) % 2 = 1 := by
  set m := n / 4
  have h1 : n = 4 * m + 3 := by omega
  have h2 : n - 1 = 4 * m + 2 := by omega
  rw [Nat.choose_two_right, h2, h1, show (4 * m + 3) * (4 * m + 2) =
    2 * ((4 * m + 3) * (2 * m + 1)) by ring, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod,
    show (4 * m + 3) % 2 = 1 by omega, show (2 * m + 1) % 2 = 1 by omega]

private theorem mk_two_eq_zero {R : Type*} [CommRing R] :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (2 : R) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private theorem mk_nat_mul_pred_eq_zero {R : Type*} [CommRing R] (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) ((n * (n - 1) : ℕ) : R) = 0 := by
  obtain ⟨m, hm⟩ := Nat.even_mul_pred_self n
  rw [show (n * (n - 1) : ℕ) = 2 * m by omega, Nat.cast_mul, Nat.cast_ofNat, map_mul,
    mk_two_eq_zero, zero_mul]

private theorem mk_nat_mul_pred_cast_eq_zero {R : Type*} [CommRing R] (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) ((n : R) * ((n - 1 : ℕ) : R)) = 0 := by
  simpa only [← Nat.cast_mul] using mk_nat_mul_pred_eq_zero (R := R) n

private theorem mk_nat_even_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : n % 2 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (n : R) = 0 := by
  rw [show n = 2 * (n / 2) by omega, Nat.cast_mul, Nat.cast_ofNat, map_mul, mk_two_eq_zero,
    zero_mul]

private theorem mk_nat_odd_eq_one {R : Type*} [CommRing R] {n : ℕ} (hn : n % 2 = 1) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (n : R) = 1 := by
  rw [show n = 2 * (n / 2) + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, map_add, map_mul, mk_two_eq_zero, zero_mul, zero_add, map_one]

/-- Every Type-C sum `∑ t ∈ typeCTriples k d, t_1 (t_1 - 1) α_{t_1} β_{t_2} β_{t_3}` vanishes
modulo `2R`. -/
theorem mk_typeC_sum_eq_zero {R : Type*} [CommRing R] {k d : ℕ} (hk : 5 ≤ k) (α β : ℕ → R) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)})
      (∑ t ∈ typeCTriples k d, (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht1 : 1 ≤ t.1 := by have := (mem_typeCTriples_iff.mp ht).1.1; omega
  rw [show (t.1 : R) * (t.1 - 1) * α t.1 * β t.2.1 * β t.2.2 =
      ((t.1 : R) * ((t.1 - 1 : ℕ) : R)) * (α t.1 * β t.2.1 * β t.2.2) by
    rw [Nat.cast_sub ht1, Nat.cast_one]; ring,
    map_mul, mk_nat_mul_pred_cast_eq_zero, zero_mul]

private theorem mk_choose_two_mod_four_zero_add_one {R : Type*} [CommRing R] {k : ℕ}
    (hk : k % 4 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 1).choose 2 : ℕ) : R) = 0 :=
  mk_nat_even_eq_zero (natCast_choose_two_mod_two_of_mod_four_one (by omega))

private theorem mk_choose_two_mod_four_zero_add_three {R : Type*} [CommRing R] {k : ℕ}
    (hk : k % 4 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 3).choose 2 : ℕ) : R) = 1 :=
  mk_nat_odd_eq_one (natCast_choose_two_mod_two_of_mod_four_three (n := k + 3) (by omega))

private theorem mk_choose_two_mod_four_zero_add_five {R : Type*} [CommRing R] {k : ℕ}
    (hk : k % 4 = 0) :
    Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 5).choose 2 : ℕ) : R) = 0 :=
  mk_nat_even_eq_zero (natCast_choose_two_mod_two_of_mod_four_one (by omega))

end Helpers

/-! ### Canonical coefficient lookup on `GammaGroup R k hk2` -/

/-- Canonical exact-degree coefficient extractor on `GammaGroup R k hk2`: returns
`GammaGroup.exactCoeff hk2 i hi x` when `k ≤ i` and `hi : i < reductionBound k`, and `0`
otherwise. -/
noncomputable def gammaCoeff {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (x : GammaGroup R k hk2) (i : ℕ) : R :=
  if hi : k ≤ i ∧ i < reductionBound k then GammaGroup.exactCoeff hk2 i hi.2 x else 0

/-- Explicit unfolding of `gammaCoeff`. -/
theorem gammaCoeff_def {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (x : GammaGroup R k hk2) (i : ℕ) :
    gammaCoeff hk2 x i =
      if hi : k ≤ i ∧ i < reductionBound k then GammaGroup.exactCoeff hk2 i hi.2 x else 0 := rfl

@[simp, grind =]
theorem gammaCoeff_of_lt {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (x : GammaGroup R k hk2) {i : ℕ} (hik : k ≤ i) (hi : i < reductionBound k) :
    gammaCoeff hk2 x i = GammaGroup.exactCoeff hk2 i hi x := by
  rw [gammaCoeff_def, dite_eq_left ⟨hik, hi⟩]

@[simp, grind =]
theorem gammaCoeff_of_not_mem {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (x : GammaGroup R k hk2) {i : ℕ} (hi : ¬(k ≤ i ∧ i < reductionBound k)) :
    gammaCoeff hk2 x i = 0 := by
  rw [gammaCoeff_def, dite_eq_right hi]

/-- Evaluating `gammaCoeff` on `GammaGroup.ofCoeffs R k hk2 α` at `k ≤ i < reductionBound k`
recovers `α i`. -/
theorem gammaCoeff_ofCoeffs {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (α : ℕ → R) {i : ℕ} (hik : k ≤ i) (hi : i < reductionBound k) :
    gammaCoeff hk2 (GammaGroup.ofCoeffs R k hk2 α) i = α i := by
  rw [gammaCoeff_of_lt hk2 _ hik hi, GammaGroup.exactCoeff_ofCoeffs hk2 α hik hi]

private theorem exactCoeff_mul_ofCoeffs {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (α β : ℕ → R) {i : ℕ} (hi : i < reductionBound k) :
    GammaGroup.exactCoeff hk2 i hi
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      JenningsQuot.coeff (i := i) (hi.trans_le (reductionBound_bounds k).2)
        (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α *
          JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β) hk2 (le_commutatorBound k) := by
  rw [GammaGroup.ofCoeffs_def, GammaGroup.ofCoeffs_def, ← map_mul,
    GammaGroup.exactCoeff_gammaMk]

private theorem modTwoCoeff_mul_ofCoeffs {R : Type*} [CommRing R] {k : ℕ} (hk2 : 2 ≤ k)
    (α β : ℕ → R) {i : ℕ} (hid : reductionBound k ≤ i) (hic : i < commutatorBound k)
    (hodd : i % 2 = 1) :
    GammaGroup.modTwoCoeff hk2 i hid hic hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (JenningsQuot.coeff i hic
          (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α *
            JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β)
          hk2 (le_commutatorBound k)) := by
  rw [GammaGroup.ofCoeffs_def, GammaGroup.ofCoeffs_def, ← map_mul,
    GammaGroup.modTwoCoeff_gammaMk]

private theorem quotCoeff_sum_ofCoeffs {R : Type*} [CommRing R] {k m s : ℕ} (hk2 : 2 ≤ k)
    (α β : ℕ → R) (hm_lt : m < commutatorBound k) (hs_lo : m + k ≤ s)
    (hs_hi : s < k + commutatorBound k) :
    (∑ i ∈ Finset.Icc k m,
        (i : R) * quotCoeff hk2 (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α) i *
          quotCoeff hk2 (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β) (s - i)) =
      ∑ i ∈ Finset.Icc k m, (i : R) * α i * β (s - i) := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
  rw [quotCoeff_ofCoeffs hk2 α hik (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega)]

private theorem quotCoeff_typeCSum_ofCoeffs {R : Type*} [CommRing R] {k d : ℕ} (hk2 : 2 ≤ k)
    (α β : ℕ → R) :
    (∑ t ∈ typeCTriples k d,
        (t.1 : R) * (t.1 - 1) *
          quotCoeff hk2 (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α) t.1 *
          quotCoeff hk2 (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β) t.2.1 *
          quotCoeff hk2 (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β) t.2.2) =
      ∑ t ∈ typeCTriples k d, (t.1 * (t.1 - 1) : R) * α t.1 * β t.2.1 * β t.2.2 := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := mem_typeCTriples_iff.mp ht
  rw [quotCoeff_ofCoeffs hk2 α ht'.1.1 (by omega),
    quotCoeff_ofCoeffs hk2 β ht'.2.1.1 (by omega),
    quotCoeff_ofCoeffs hk2 β (by omega) (by omega)]

/-! ### Product formulas in `GammaGroup R k hk2` (`5 ≤ k`) -/

section ProductFormulas

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and `k ≤ l ≤ 2 * k - 2` (item `(a)`):
the `l`-th exact coefficient of `ofCoeffs α * ofCoeffs β` is `α l + β l`. -/
theorem gammaMul_exactCoeff_of_le_two_mul_sub_two (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ 2 * k - 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hl_d : l < reductionBound k := hl.trans_lt (by have := (reductionBound_bounds k).1; omega)
    GammaGroup.exactCoeff hk2 l hl_d
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) = α l + β l := by
  intro hk2 hl_d
  rw [exactCoeff_mul_ofCoeffs hk2 α β hl_d]
  have hq := coeff_mul_of_le_two_mul_sub_two hk hkl hl
    (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α)
    (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β)
  rw [hq, JenningsQuot.coeff_ofCoeffs hk2 (le_commutatorBound k) α hkl,
    JenningsQuot.coeff_ofCoeffs hk2 (le_commutatorBound k) β hkl]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and `2 * k - 1 ≤ l < reductionBound k`
(item `(b)`): the `l`-th exact coefficient of `ofCoeffs α * ofCoeffs β` is
`α l + β l + ∑ i ∈ Icc k (l - k + 1), i * α i * β (l - i + 1)`. -/
theorem gammaMul_exactCoeff_of_le_reductionBound_sub_one (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ}
    (hl_lo : 2 * k - 1 ≤ l) (hl_hi : l < reductionBound k) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 l hl_hi
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      α l + β l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1) := by
  intro hk2
  rw [exactCoeff_mul_ofCoeffs hk2 α β hl_hi]
  have hl_3 : l ≤ 3 * k - 3 := by have := reductionBound_le_three_mul_sub_three hk; omega
  have hq := coeff_mul_of_le_three_mul_sub_three hk hl_lo hl_3
    (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α)
    (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β)
  dsimp only at hq
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) (hl_hi.trans_le (reductionBound_bounds k).2),
    quotCoeff_ofCoeffs hk2 β (by omega) (hl_hi.trans_le (reductionBound_bounds k).2)]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
  have hc := (commutatorBound_bounds k).1
  rw [quotCoeff_ofCoeffs hk2 α hik (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega)]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `reductionBound k ≤ l ≤ 3 * k - 3`
(item `(c)`): `modTwoCoeff` of `ofCoeffs α * ofCoeffs β` equals the class modulo `2R` of
`α l + β l + ∑ i ∈ Icc k (l - k + 1), i * α i * β (l - i + 1)`. -/
theorem gammaMul_modTwoCoeff_of_le_three_mul_sub_three (hk : 5 ≤ k) (α β : ℕ → R) {l : ℕ}
    (hld : reductionBound k ≤ l) (hl3 : l ≤ 3 * k - 3) (hodd : l % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hlc : l < commutatorBound k := lt_commutatorBound_of_le_three_mul (hl3.trans (by omega))
    GammaGroup.modTwoCoeff hk2 l hld hlc hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α l + β l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)) := by
  intro hk2 hlc
  rw [modTwoCoeff_mul_ofCoeffs hk2 α β hld hlc hodd]
  have hl_lo : 2 * k - 1 ≤ l := by have := (reductionBound_bounds k).1; omega
  have hq := coeff_mul_of_le_three_mul_sub_three hk hl_lo hl3
    (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 α)
    (JenningsQuot.ofCoeffs k (commutatorBound k) hk2 β)
  dsimp only at hq
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) hlc, quotCoeff_ofCoeffs hk2 β (by omega) hlc]
  congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hik, him⟩
  have hc := (commutatorBound_bounds k).1
  rw [quotCoeff_ofCoeffs hk2 α hik (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega)]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `k` at degree `3 * k - 2`
(item `(d)`). -/
theorem gammaMul_modTwoCoeff_three_mul_sub_two (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k - 2 := reductionBound_le_three_mul_sub_two_of_odd hk hk_odd
    let hlc : 3 * k - 2 < commutatorBound k := lt_commutatorBound_of_le_three_mul (by omega)
    let hodd : (3 * k - 2) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k - 2) hld hlc hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k - 2) + β (3 * k - 2) +
          (∑ i ∈ Finset.Icc k (2 * k - 1), (i : R) * α i * β (3 * k - 1 - i)) +
          (k.choose 2 : R) * α k * β k ^ 2) := by
  intro hk2 hld hlc hodd
  rw [modTwoCoeff_mul_ofCoeffs hk2 α β hld hlc hodd]
  let q := JenningsQuot.ofCoeffs (R := R) k (commutatorBound k) hk2
  have hq : JenningsQuot.coeff _ _ (q α * q β) _ _ = _ := coeff_mul_three_mul_sub_two hk (q α) (q β)
  have hc := (commutatorBound_bounds k).1
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) hlc, quotCoeff_ofCoeffs hk2 β (by omega) hlc,
    quotCoeff_ofCoeffs hk2 α le_rfl (by omega), quotCoeff_ofCoeffs hk2 β le_rfl (by omega),
    quotCoeff_sum_ofCoeffs hk2 α β (by omega) (by omega) (by omega)]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and even `k` at degree `3 * k - 1`
(item `(e)`). -/
theorem gammaMul_modTwoCoeff_three_mul_sub_one (hk : 5 ≤ k) (hk_even : k % 2 = 0) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k - 1 := reductionBound_le_three_mul_sub_one_of_even hk hk_even
    let hlc : 3 * k - 1 < commutatorBound k := lt_commutatorBound_of_le_three_mul (by omega)
    let hodd : (3 * k - 1) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k - 1) hld hlc hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k - 1) + β (3 * k - 1) +
          (∑ i ∈ Finset.Icc k (2 * k), (i : R) * α i * β (3 * k - i)) +
          ((k + 1).choose 2 : R) * α (k + 1) * β k ^ 2) := by
  intro hk2 hld hlc hodd
  rw [modTwoCoeff_mul_ofCoeffs hk2 α β hld hlc hodd]
  let q := JenningsQuot.ofCoeffs (R := R) k (commutatorBound k) hk2
  have hq : JenningsQuot.coeff _ _ (q α * q β) _ _ = _ := coeff_mul_three_mul_sub_one hk (q α) (q β)
  have hc := (commutatorBound_bounds k).1
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) hlc, quotCoeff_ofCoeffs hk2 β (by omega) hlc,
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β le_rfl (by omega),
    quotCoeff_ofCoeffs hk2 α le_rfl (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega),
    quotCoeff_sum_ofCoeffs hk2 α β (by omega) (by omega) (by omega), map_add,
    show (k : R) * ((k : R) - 1) * α k * β k * β (k + 1) =
      ((k : R) * ((k - 1 : ℕ) : R)) * (α k * β k * β (k + 1)) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
    map_mul, mk_nat_mul_pred_cast_eq_zero, zero_mul, add_zero]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and odd `k` at degree `3 * k`
(item `(f)`). -/
theorem gammaMul_modTwoCoeff_three_mul (hk : 5 ≤ k) (hk_odd : k % 2 = 1) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k := reductionBound_le_three_mul_of_odd hk hk_odd
    let hlc : 3 * k < commutatorBound k := lt_commutatorBound_of_le_three_mul le_rfl
    let hodd : (3 * k) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k) hld hlc hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k) + β (3 * k) +
          (∑ i ∈ Finset.Icc k (2 * k + 1), (i : R) * α i * β (3 * k + 1 - i)) +
          (k.choose 2 : R) * α k * β (k + 1) ^ 2 +
          ((k + 2).choose 2 : R) * α (k + 2) * β k ^ 2) := by
  intro hk2 hld hlc hodd
  rw [modTwoCoeff_mul_ofCoeffs hk2 α β hld hlc hodd]
  let q := JenningsQuot.ofCoeffs (R := R) k (commutatorBound k) hk2
  have hq : JenningsQuot.coeff _ _ (q α * q β) _ _ = _ := coeff_mul_three_mul hk (q α) (q β)
  have hc := (commutatorBound_bounds k).1
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) hlc, quotCoeff_ofCoeffs hk2 β (by omega) hlc,
    quotCoeff_ofCoeffs hk2 α le_rfl (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega),
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β le_rfl (by omega),
    quotCoeff_ofCoeffs hk2 β (by omega) (by omega),
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega),
    quotCoeff_sum_ofCoeffs hk2 α β (by omega) (by omega) (by omega), map_add, map_add,
    show (k : R) * ((k : R) - 1) * α k * β k * β (k + 2) =
      ((k : R) * ((k - 1 : ℕ) : R)) * (α k * β k * β (k + 2)) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
    show ((k : R) + 1) * (k : R) * α (k + 1) * β k * β (k + 1) =
      (((k + 1 : ℕ) : R) * ((k + 1 - 1 : ℕ) : R)) * (α (k + 1) * β k * β (k + 1)) by
      rw [Nat.cast_add, Nat.cast_one, show k + 1 - 1 = k by omega]; ring,
    map_mul, mk_nat_mul_pred_cast_eq_zero, zero_mul, map_mul, mk_nat_mul_pred_cast_eq_zero,
    zero_mul, add_zero, add_zero]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and even `k` at degree `3 * k + 1`
(item `(g)`). -/
theorem gammaMul_modTwoCoeff_three_mul_add_one (hk : 5 ≤ k) (hk_even : k % 2 = 0) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k + 1 := reductionBound_le_three_mul_add_one_of_even hk hk_even
    let hlc : 3 * k + 1 < commutatorBound k := three_mul_add_one_lt_commutatorBound hk_even
    let hodd : (3 * k + 1) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 1) hld hlc hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k + 1) + β (3 * k + 1) +
          (∑ i ∈ Finset.Icc k (2 * k + 2), (i : R) * α i * β (3 * k + 2 - i)) +
          ((k + 1).choose 2 : R) * α (k + 1) * β (k + 1) ^ 2 +
          ((k + 3).choose 2 : R) * α (k + 3) * β k ^ 2) := by
  intro hk2 hld hlc hodd
  rw [modTwoCoeff_mul_ofCoeffs hk2 α β hld hlc hodd]
  let q := JenningsQuot.ofCoeffs (R := R) k (commutatorBound k) hk2
  have hq : JenningsQuot.coeff _ _ (q α * q β) _ _ = _ :=
    coeff_mul_three_mul_add_one hk hk_even (q α) (q β)
  have hc := (commutatorBound_bounds k).1
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) hlc, quotCoeff_ofCoeffs hk2 β (by omega) hlc,
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega),
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β le_rfl (by omega),
    quotCoeff_sum_ofCoeffs hk2 α β (by omega) (by omega) (by omega),
    quotCoeff_typeCSum_ofCoeffs hk2 α β, map_add, mk_typeC_sum_eq_zero hk, add_zero]

/-- Product formula in `GammaGroup R k hk2` for `5 ≤ k` and `k % 4 = 0` at degree `3 * k + 3`
(item `(h)`). -/
theorem gammaMul_modTwoCoeff_three_mul_add_three (hk : 5 ≤ k) (hk_mod : k % 4 = 0) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    let hld : reductionBound k ≤ 3 * k + 3 :=
      reductionBound_le_three_mul_add_three_of_mod_four hk hk_mod
    let hlc : 3 * k + 3 < commutatorBound k := three_mul_add_three_lt_commutatorBound hk_mod
    let hodd : (3 * k + 3) % 2 = 1 := by omega
    GammaGroup.modTwoCoeff hk2 (3 * k + 3) hld hlc hodd
        (GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β) =
      Ideal.Quotient.mk (Ideal.span {(2 : R)})
        (α (3 * k + 3) + β (3 * k + 3) +
          (∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * β (3 * k + 4 - i)) +
          α (k + 3) * β (k + 1) ^ 2) := by
  intro hk2 hld hlc hodd
  rw [modTwoCoeff_mul_ofCoeffs hk2 α β hld hlc hodd]
  let q := JenningsQuot.ofCoeffs (R := R) k (commutatorBound k) hk2
  have hq : JenningsQuot.coeff _ _ (q α * q β) _ _ = _ :=
    coeff_mul_three_mul_add_three hk hk_mod (q α) (q β)
  have hc := (commutatorBound_bounds k).1
  rw [hq, quotCoeff_ofCoeffs hk2 α (by omega) hlc, quotCoeff_ofCoeffs hk2 β (by omega) hlc,
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega),
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β (by omega) (by omega),
    quotCoeff_ofCoeffs hk2 α (by omega) (by omega), quotCoeff_ofCoeffs hk2 β le_rfl (by omega),
    quotCoeff_sum_ofCoeffs hk2 α β (by omega) (by omega) (by omega),
    quotCoeff_typeCSum_ofCoeffs hk2 α β, map_add, mk_typeC_sum_eq_zero hk, add_zero, map_add,
    map_add, map_add]
  have hc1 : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 1).choose 2 : ℕ) : R) = 0 :=
    mk_choose_two_mod_four_zero_add_one hk_mod
  have hc3 : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 3).choose 2 : ℕ) : R) = 1 :=
    mk_choose_two_mod_four_zero_add_three hk_mod
  have hc5 : Ideal.Quotient.mk (Ideal.span {(2 : R)}) (((k + 5).choose 2 : ℕ) : R) = 0 :=
    mk_choose_two_mod_four_zero_add_five hk_mod
  simp only [map_mul, hc1, hc3, hc5, zero_mul, one_mul, add_zero]
  rw [← map_mul, ← map_add]

/-- Canonical product representative formula in `GammaGroup R k hk2` for `5 ≤ k`: combines all
cases `(a)`–`(h)` with `0` in even degrees `l ≥ reductionBound k`. -/
noncomputable def gammaMulCoeff (k : ℕ) (α β : ℕ → R) (l : ℕ) : R :=
  if l < k then 0
  else if l ≤ 2 * k - 2 then α l + β l
  else if l < reductionBound k then
    α l + β l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)
  else if l % 2 = 0 then 0
  else if l ≤ 3 * k - 3 then
    α l + β l + ∑ i ∈ Finset.Icc k (l - k + 1), (i : R) * α i * β (l - i + 1)
  else if l = 3 * k - 2 then
    α l + β l + (∑ i ∈ Finset.Icc k (2 * k - 1), (i : R) * α i * β (3 * k - 1 - i)) +
      (k.choose 2 : R) * α k * β k ^ 2
  else if l = 3 * k - 1 then
    α l + β l + (∑ i ∈ Finset.Icc k (2 * k), (i : R) * α i * β (3 * k - i)) +
      ((k + 1).choose 2 : R) * α (k + 1) * β k ^ 2
  else if l = 3 * k then
    α l + β l + (∑ i ∈ Finset.Icc k (2 * k + 1), (i : R) * α i * β (3 * k + 1 - i)) +
      (k.choose 2 : R) * α k * β (k + 1) ^ 2 + ((k + 2).choose 2 : R) * α (k + 2) * β k ^ 2
  else if l = 3 * k + 1 then
    α l + β l + (∑ i ∈ Finset.Icc k (2 * k + 2), (i : R) * α i * β (3 * k + 2 - i)) +
      ((k + 1).choose 2 : R) * α (k + 1) * β (k + 1) ^ 2 +
      ((k + 3).choose 2 : R) * α (k + 3) * β k ^ 2
  else if l = 3 * k + 3 then
    α l + β l + (∑ i ∈ Finset.Icc k (2 * k + 4), (i : R) * α i * β (3 * k + 4 - i)) +
      α (k + 3) * β (k + 1) ^ 2
  else 0

/-- Canonical product identity `ofCoeffs α * ofCoeffs β = ofCoeffs (gammaMulCoeff k α β)` in
`GammaGroup R k hk2` for `5 ≤ k`. -/
theorem gammaMul_ofCoeffs_eq (hk : 5 ≤ k) (α β : ℕ → R) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.ofCoeffs R k hk2 α * GammaGroup.ofCoeffs R k hk2 β =
      GammaGroup.ofCoeffs R k hk2 (gammaMulCoeff k α β) := by
  intro hk2
  rw [GammaGroup.ext_coords hk2]
  refine ⟨fun l hkl hl_d ↦ ?_, fun l hld hlc hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ hkl hl_d]
    have hlt_k : ¬l < k := not_lt.mpr hkl
    by_cases h2k : l ≤ 2 * k - 2
    · rw [gammaMul_exactCoeff_of_le_two_mul_sub_two hk α β hkl h2k, gammaMulCoeff,
        ite_eq_right hlt_k, ite_eq_left h2k]
    · have h2k_ge : 2 * k - 1 ≤ l := by omega
      rw [gammaMul_exactCoeff_of_le_reductionBound_sub_one hk α β h2k_ge hl_d, gammaMulCoeff,
        ite_eq_right hlt_k, ite_eq_right h2k, ite_eq_left hl_d]
  · rw [GammaGroup.modTwoCoeff_ofCoeffs hk2 _ hld hlc hodd]
    have h1 : ¬l < k := by have := (reductionBound_bounds k).1; omega
    have h2 : ¬l ≤ 2 * k - 2 := by have := (reductionBound_bounds k).1; omega
    have h3 : ¬l < reductionBound k := not_lt.mpr hld
    have h4 : ¬l % 2 = 0 := by omega
    by_cases hl3 : l ≤ 3 * k - 3
    · rw [gammaMul_modTwoCoeff_of_le_three_mul_sub_three hk α β hld hl3 hodd, gammaMulCoeff,
        ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hl3]
    · have h5 : ¬l ≤ 3 * k - 3 := hl3
      have hcb := commutatorBound_def k
      rcases eq_or_ne l (3 * k - 2) with rfl | h3m2
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaMul_modTwoCoeff_three_mul_sub_two hk hk_odd α β, gammaMulCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_left rfl]
      rcases eq_or_ne l (3 * k - 1) with rfl | h3m1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaMul_modTwoCoeff_three_mul_sub_one hk hk_even α β, gammaMulCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_left rfl]
      rcases eq_or_ne l (3 * k) with rfl | h3m
      · have hk_odd : k % 2 = 1 := by omega
        rw [gammaMul_modTwoCoeff_three_mul hk hk_odd α β, gammaMulCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_right h3m1, ite_eq_left rfl]
      rcases eq_or_ne l (3 * k + 1) with rfl | h3p1
      · have hk_even : k % 2 = 0 := by omega
        rw [gammaMul_modTwoCoeff_three_mul_add_one hk hk_even α β, gammaMulCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_right h3m1, ite_eq_right h3m, ite_eq_left rfl]
      · have hk_mod : k % 4 = 0 ∧ l = 3 * k + 3 := by split_ifs at hcb <;> omega
        rcases hk_mod with ⟨hk4, rfl⟩
        rw [gammaMul_modTwoCoeff_three_mul_add_three hk hk4 α β, gammaMulCoeff,
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
          ite_eq_right h3m2, ite_eq_right h3m1, ite_eq_right h3m, ite_eq_right h3p1,
          ite_eq_left rfl]

end ProductFormulas

end Papers.arxiv_2407_14019
