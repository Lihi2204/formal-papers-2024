module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.ConstacyclicEquiv
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.Four
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Classification of Equivalent Constacyclic Codes over Small Finite Fields

Formalization of Section 3 of Dastbasteh, Padashnick, Crespo, Grassl, and
Sharafi (`arXiv:2403.04600v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **$\mathbb{F}_3$ (`ZMod 3`)**: equivalence graph `Figure F1` (`equivGraph_F3_edge`) and
   non-equivalence counterexample at `n = 10` (`16` cyclic vs `8` $2$-constacyclic codes,
   `not_equiv_zmod3_10`).
2. **$\mathbb{F}_4$ (`GaloisField 2 2`)**: existence of a primitive cube root `ω` satisfying
   `ω ^ 2 + ω + 1 = 0` and equivalence graph `Figure F2` (`equivGraph_F4_omega_sq`,
   `equivGraph_F4_one_omega`, `equivGraph_F4_one_omega_sq`).
3. **$\mathbb{F}_5$ (`ZMod 5`)**: equivalence graph `Figure F3`, `proposition_F5_2_4`, sharp
   non-equivalence counterexample at `n = 12` (`8` $2$-constacyclic vs `64` $4$-constacyclic
   codes, `not_equiv_zmod5_12`), and the `gcd(n, 4) ∈ {1, 2}` edge
   (`equivGraph_F5_four_one_of_gcd`).
4. **$\mathbb{F}_7$ (`ZMod 7`)**: equivalence graph `Figure F4` and `proposition_F7` (`(i)` and
   `(ii)`).

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 3 (`\label{S3}`, lines 468–681), Figure `F1` (lines 495–505), `n = 10` example
  (lines 511–526), Figure `F2` (lines 540–552), Proposition `\label{Thm F_5 (2,4)}`
  (lines 566–572), `n = 12` example (lines 578–582), Figure `F3` (lines 592–605),
  Proposition `\label{propF_7}` (lines 628–658), Figure `F4` (lines 665–681).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Polynomial TauCeti

open scoped Papers.arxiv_2403_04600

/-! ### Private polynomial helpers for small-field factorizations -/

section PolynomialHelpers

private lemma irreducible_linear {F : Type*} [Field F] (c : F) : Irreducible (X + C c) :=
  Polynomial.irreducible_of_degree_eq_one (by compute_degree!)

private lemma monic_quad {F : Type*} [Field F] (c₁ c₀ : F) :
    (X ^ 2 + C c₁ * X + C c₀).Monic := by
  have hdeg : (C c₁ * X + C c₀).degree < (X ^ 2 : F[X]).degree := by compute_degree!
  simpa [add_assoc] using (monic_X_pow 2).add_of_left hdeg

private lemma natDegree_quad {F : Type*} [Field F] (c₁ c₀ : F) :
    (X ^ 2 + C c₁ * X + C c₀).natDegree = 2 := by compute_degree!

private lemma irreducible_quad {F : Type*} [Field F] (c₁ c₀ : F)
    (hroot : ∀ x : F, x ^ 2 + c₁ * x + c₀ ≠ 0) :
    Irreducible (X ^ 2 + C c₁ * X + C c₀) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · rw [natDegree_quad]; exact Finset.mem_Icc.mpr ⟨by decide, by decide⟩
  · simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
    exact hroot x hx

private lemma monic_quartic {F : Type*} [Field F] (c₃ c₂ c₁ c₀ : F) :
    (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).Monic := by
  have hdeg : (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).degree < (X ^ 4 : F[X]).degree := by
    compute_degree!
  simpa [add_assoc] using (monic_X_pow 4).add_of_left hdeg

private lemma natDegree_quartic {F : Type*} [Field F] (c₃ c₂ c₁ c₀ : F) :
    (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree = 4 := by compute_degree!

private lemma coeff_quartic {F : Type*} [CommRing F] (c₃ c₂ c₁ c₀ : F) :
    (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).coeff 3 = c₃ ∧
      (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).coeff 2 = c₂ ∧
      (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).coeff 1 = c₁ ∧
      (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).coeff 0 = c₀ := by
  simp [coeff_X_pow, coeff_C_mul]

private lemma eq_quad_of_monic_of_natDegree_two {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · change f.coeff 2 = (X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0)).coeff 2
    rw [← hdeg, hf.coeff_natDegree, hdeg]; simp [coeff_X_pow]
  · have hlt : f.natDegree < k + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, coeff_X_pow]

private lemma irreducible_quartic {F : Type*} [Field F] (c₃ c₂ c₁ c₀ : F)
    (hroot : ∀ x : F, x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ ≠ 0)
    (hquad : ∀ a b : F,
      let c := c₃ - a
      let d := c₂ - b - a * c
      a * d + b * c ≠ c₁ ∨ b * d ≠ c₀) :
    Irreducible (X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) := by
  set p : F[X] := X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  have hp_mon : p.Monic := monic_quartic c₃ c₂ c₁ c₀
  have hp_deg : p.natDegree = 4 := natDegree_quartic c₃ c₂ c₁ c₀
  have hp1 : p ≠ 1 := fun h1 ↦ by simp [h1] at hp_deg
  rw [hp_mon.irreducible_iff_lt_natDegree_lt hp1]
  intro q hq_mon hq_deg hdvd
  rw [hp_deg, show (4 : ℕ) / 2 = 2 from rfl, Finset.mem_Ioc] at hq_deg
  have hq12 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hq12 with hq1 | hq2
  · rw [hq_mon.eq_X_add_C hq1, ← sub_neg_eq_add, ← C_neg, Polynomial.dvd_iff_isRoot] at hdvd
    simp only [IsRoot.def, p, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hdvd
    exact hroot _ hdvd
  · obtain ⟨r, hr⟩ := hdvd
    have hr_ne : r ≠ 0 := fun hr0 ↦ hp_mon.ne_zero (by rw [hr, hr0, mul_zero])
    have hr_mon : r.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hp_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hq_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hr_deg : r.natDegree = 2 := by
      have hnd := Polynomial.natDegree_mul hq_mon.ne_zero hr_ne
      rw [← hr, hp_deg, hq2] at hnd; omega
    set a := q.coeff 1; set b := q.coeff 0; set c := r.coeff 1; set d := r.coeff 0
    have hq_eq : q = X ^ 2 + C a * X + C b := eq_quad_of_monic_of_natDegree_two hq_mon hq2
    have hr_eq : r = X ^ 2 + C c * X + C d := eq_quad_of_monic_of_natDegree_two hr_mon hr_deg
    have hmul :
        X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ =
          X ^ 4 + C (a + c) * X ^ 3 + C (b + a * c + d) * X ^ 2 +
            C (a * d + b * c) * X + C (b * d) := by
      change p = _; rw [hr, hq_eq, hr_eq]; simp only [map_add, map_mul]; ring
    have hp_c := coeff_quartic c₃ c₂ c₁ c₀
    have hqr_c := coeff_quartic (a + c) (b + a * c + d) (a * d + b * c) (b * d)
    have hc3 : c₃ = a + c := hp_c.1.symm.trans (by rw [hmul]; exact hqr_c.1)
    have hc2 : c₂ = b + a * c + d := hp_c.2.1.symm.trans (by rw [hmul]; exact hqr_c.2.1)
    have hc1 : c₁ = a * d + b * c := hp_c.2.2.1.symm.trans (by rw [hmul]; exact hqr_c.2.2.1)
    have hc0 : c₀ = b * d := hp_c.2.2.2.symm.trans (by rw [hmul]; exact hqr_c.2.2.2)
    have hc_eq : c = c₃ - a := by rw [hc3]; ring
    have hd_eq : d = c₂ - b - a * c := by rw [hc2]; ring
    rcases hquad a b with h1 | h0
    · exact h1 (by rw [← hc_eq, ← hd_eq, hc1])
    · exact h0 (by rw [← hc_eq, ← hd_eq, hc0])

end PolynomialHelpers

/-! ### 1. Equivalence graph and `n = 10` counterexample over `F_3` -/

section FieldThree

/-- Primality instance for `3`, scoped to `Papers.arxiv_2403_04600`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Unit `2` in `(ZMod 3)ˣ`. -/
def zmod3Two : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

/-- Definitional unfolding of `zmod3Two`. -/
theorem zmod3Two_def : zmod3Two = ⟨2, 2, by decide, by decide⟩ := by rfl

/-- The multiplicative order of `2` in `(ZMod 3)ˣ` is `2`. -/
theorem orderOf_zmod3Two : orderOf zmod3Two = 2 := by
  rw [zmod3Two_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m; decide⟩

/-- Figure `F1`: over `ZMod 3`, whenever `0 < n`, `Nat.Coprime n 3`, and
`Nat.Coprime n 2`, cyclic (`1`-constacyclic) and `2`-constacyclic codes of length `n` are
monomially equivalent. -/
theorem equivGraph_F3_edge {n : ℕ} (hn : 0 < n) (hcop3 : Nat.Coprime n 3)
    (hcop2 : Nat.Coprime n 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 3) n 1 zmod3Two := by
  have hcopa : Nat.Coprime n (orderOf zmod3Two) := by rwa [orderOf_zmod3Two]
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [ZMod.card] using hcop3) hcopa).symm

/-- Irreducible decomposition of `X ^ 10 - 1` over `ZMod 3`. -/
theorem factorization_X_pow_ten_sub_one_zmod3 :
    (X ^ 10 - 1 : (ZMod 3)[X]) =
      (X + 1) * (X + 2) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
        (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 3 →+* (ZMod 3)[X]) 3, show (3 : ZMod 3) = 0 from by decide, C_0]
  have hdiff :
      (X + 1 : (ZMod 3)[X]) * (X + 2) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
          (X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1) =
        (X ^ 10 - 1) +
          3 * (2 * X ^ 9 + 5 * X ^ 8 + 8 * X ^ 7 + 11 * X ^ 6 + 13 * X ^ 5 +
            12 * X ^ 4 + 9 * X ^ 3 + 6 * X ^ 2 + 3 * X + 1) := by
    ring
  rw [hdiff, h3, zero_mul, add_zero]

/-- Irreducible decomposition of `X ^ 10 - 2` over `ZMod 3`. -/
theorem factorization_X_pow_ten_sub_two_zmod3 :
    (X ^ 10 - 2 : (ZMod 3)[X]) =
      (X ^ 2 + 1) * (X ^ 4 + X ^ 3 + 2 * X + 1) * (X ^ 4 + 2 * X ^ 3 + X + 1) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 3 →+* (ZMod 3)[X]) 3, show (3 : ZMod 3) = 0 from by decide, C_0]
  have hdiff :
      (X ^ 2 + 1 : (ZMod 3)[X]) * (X ^ 4 + X ^ 3 + 2 * X + 1) *
          (X ^ 4 + 2 * X ^ 3 + X + 1) =
        (X ^ 10 - 2) +
          3 * (X ^ 9 + X ^ 8 + 2 * X ^ 7 + 3 * X ^ 6 + 2 * X ^ 5 +
            3 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1) := by
    ring
  rw [hdiff, h3, zero_mul, add_zero]

/-- Example (lines 511–526): the number of cyclic (`1`-constacyclic) codes of length `10` over
`ZMod 3` is `16`. -/
theorem card_cyclicCodes_zmod3_10 :
    Nat.card {C : LinearCode (ZMod 3) (Fin 10) // IsConstacyclicCode (1 : (ZMod 3)ˣ) C} = 16 := by
  let fs : List (ZMod 3)[X] :=
    [X + C 1, X + C 2,
      X ^ 4 + C 1 * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 1,
      X ^ 4 + C 2 * X ^ 3 + C 1 * X ^ 2 + C 2 * X + C 1]
  have hprod : fs.prod = X ^ 10 - C ((1 : (ZMod 3)ˣ) : ZMod 3) := by
    simp only [fs, List.prod_cons, List.prod_nil, mul_one, Units.val_one, C_1,
      map_ofNat, one_mul]
    rw [factorization_X_pow_ten_sub_one_zmod3]; ring
  have hm : ∀ f ∈ fs, f.Monic := by
    intro f hf
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact monic_X_add_C _
    · exact monic_X_add_C _
    · exact monic_quartic _ _ _ _
    · exact monic_quartic _ _ _ _
  have hirr : ∀ f ∈ fs, Irreducible f := by
    intro f hf
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact irreducible_linear _
    · exact irreducible_linear _
    · exact irreducible_quartic 1 1 1 1 (by decide) (by decide)
    · exact irreducible_quartic 2 1 2 1 (by decide) (by decide)
  have hnodup : fs.Nodup := by
    refine List.Nodup.of_map (fun f : (ZMod 3)[X] ↦ (f.coeff 0, f.coeff 3, f.coeff 4)) ?_
    simp only [fs, List.map_cons, List.map_nil, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X,
      coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    decide
  rw [card_constacyclicCodes_eq_two_pow_of_nodup_irreducible hprod hm hirr hnodup]; decide

/-- Example (lines 511–526): the number of `2`-constacyclic codes of length `10` over `ZMod 3` is
`8`. -/
theorem card_twoConstacyclicCodes_zmod3_10 :
    Nat.card {C : LinearCode (ZMod 3) (Fin 10) // IsConstacyclicCode zmod3Two C} = 8 := by
  let fs : List (ZMod 3)[X] :=
    [X ^ 2 + C 0 * X + C 1,
      X ^ 4 + C 1 * X ^ 3 + C 0 * X ^ 2 + C 2 * X + C 1,
      X ^ 4 + C 2 * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 1]
  have hprod : fs.prod = X ^ 10 - C (zmod3Two : ZMod 3) := by
    have h2 : C (zmod3Two : ZMod 3) = (2 : (ZMod 3)[X]) := by
      rw [zmod3Two_def]; exact map_ofNat C 2
    rw [h2]
    simp only [fs, List.prod_cons, List.prod_nil, mul_one, C_0, zero_mul, add_zero, C_1, one_mul,
      map_ofNat]
    rw [factorization_X_pow_ten_sub_two_zmod3]; ring
  have hm : ∀ f ∈ fs, f.Monic := by
    intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact monic_quad _ _
    · exact monic_quartic _ _ _ _
    · exact monic_quartic _ _ _ _
  have hirr : ∀ f ∈ fs, Irreducible f := by
    intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact irreducible_quad 0 1 (by decide)
    · exact irreducible_quartic 1 0 2 1 (by decide) (by decide)
    · exact irreducible_quartic 2 0 1 1 (by decide) (by decide)
  have hnodup : fs.Nodup := by
    refine List.Nodup.of_map (fun f : (ZMod 3)[X] ↦ (f.coeff 3, f.coeff 4)) ?_
    simp only [fs, List.map_cons, List.map_nil, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X,
      coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    decide
  rw [card_constacyclicCodes_eq_two_pow_of_nodup_irreducible hprod hm hirr hnodup]; decide

/-- Example (lines 511–526): cyclic and `2`-constacyclic codes of length `10` over `ZMod 3` are
not monomially equivalent (`16 ≠ 8`). -/
theorem not_equiv_zmod3_10 :
    ¬ AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 3) 10 1 zmod3Two := by
  intro h; have hcard := h.card_codes_eq
  rw [card_cyclicCodes_zmod3_10, card_twoConstacyclicCodes_zmod3_10] at hcard
  exact absurd hcard (by decide)

end FieldThree

/-! ### 2. Equivalence graph over `F_4` (`GaloisField 2 2`) -/

section FieldFour

private local instance instFactPrimeTwoSmallFields : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma card_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 :=
  GaloisField.card 2 2 (by decide)

/-- Existence of a unit `ω : (GaloisField 2 2)ˣ` satisfying `ω ^ 2 + ω + 1 = 0`. -/
theorem exists_unit_sq_add_self_add_one_galoisField_two_two :
    ∃ ω : (GaloisField 2 2)ˣ, (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0 := by
  obtain ⟨α, hα⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four card_galoisField_two_two
  have hne := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four card_galoisField_two_two).mp hα
  exact ⟨Units.mk0 α hne.1, hα⟩

/-- Any unit `ω : (GaloisField 2 2)ˣ` with `ω ^ 2 + ω + 1 = 0` has multiplicative order `3`. -/
theorem orderOf_eq_three_of_sq_add_self_add_one_eq_zero {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) : orderOf ω = 3 := by
  have hne1 : (ω : GaloisField 2 2) ≠ 1 :=
    ((sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four card_galoisField_two_two).mp hω).2
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ hne1 (by simpa using congrArg Units.val h1)
  have hpow3 : ω ^ 3 = 1 := Units.ext (by
    simpa using pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω)
  rw [orderOf_eq_iff (by decide)]
  refine ⟨hpow3, fun m hm hm0 ↦ ?_⟩
  interval_cases m
  · simpa using hω_ne1
  · intro h2
    have h2' : (ω : GaloisField 2 2) ^ 2 = 1 := by simpa using congrArg Units.val h2
    have h3' : (ω : GaloisField 2 2) ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    have h1' : (ω : GaloisField 2 2) = 1 := by
      calc
        (ω : GaloisField 2 2) = (ω : GaloisField 2 2) * 1 := (mul_one _).symm
        _ = (ω : GaloisField 2 2) * (ω : GaloisField 2 2) ^ 2 := by rw [h2']
        _ = (ω : GaloisField 2 2) ^ 3 := by ring
        _ = 1 := h3'
    exact hne1 h1'

/-- Figure `F2`: over `GaloisField 2 2`, `ω`-constacyclic and `ω ^ 2`-constacyclic
codes of length `n` are monomially equivalent (`0 < n`, `Nat.Coprime n 4`). -/
theorem equivGraph_F4_omega_sq {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime n 4) :
    AreConstacyclicFamiliesMonomiallyEquivalent n ω (ω ^ 2) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, card_galoisField_two_two]
  have hω2 : ((ω ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) ^ 2 +
      ((ω ^ 2 : (GaloisField 2 2)ˣ) : GaloisField 2 2) + 1 = 0 := by
    simpa using sq_sq_add_sq_add_one_eq_zero hω
  have hord : orderOf ω = orderOf (ω ^ 2) := by
    rw [orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω,
      orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω2]
  exact monomiallyEquivalent_of_orderOf_eq hn (by simpa [hcard] using hcop) hord

/-- Figure `F2`: over `GaloisField 2 2`, whenever `0 < n`, `Nat.Coprime n 4`, and
`Nat.Coprime n 3`, cyclic and `ω`-constacyclic codes of length `n` are monomially equivalent. -/
theorem equivGraph_F4_one_omega {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n : ℕ} (hn : 0 < n)
    (hcop4 : Nat.Coprime n 4) (hcop3 : Nat.Coprime n 3) :
    AreConstacyclicFamiliesMonomiallyEquivalent n 1 ω := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, card_galoisField_two_two]
  have hcopa : Nat.Coprime n (orderOf ω) := by
    rwa [orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω]
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [hcard] using hcop4) hcopa).symm

/-- Figure `F2`: over `GaloisField 2 2`, whenever `0 < n`, `Nat.Coprime n 4`, and
`Nat.Coprime n 3`, cyclic and `ω ^ 2`-constacyclic codes of length `n` are monomially
equivalent. -/
theorem equivGraph_F4_one_omega_sq {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {n : ℕ} (hn : 0 < n)
    (hcop4 : Nat.Coprime n 4) (hcop3 : Nat.Coprime n 3) :
    AreConstacyclicFamiliesMonomiallyEquivalent n 1 (ω ^ 2) :=
  (equivGraph_F4_one_omega hω hn hcop4 hcop3).trans (equivGraph_F4_omega_sq hω hn hcop4)

end FieldFour

/-! ### 3. Equivalence graph, `proposition_F5_2_4`, and `n = 12` counterexample over `F_5` -/

section FieldFive

/-- Unit `3` in `(ZMod 5)ˣ`. -/
def zmod5Three : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩

/-- Definitional unfolding of `zmod5Three`. -/
theorem zmod5Three_def : zmod5Three = ⟨3, 2, by decide, by decide⟩ := by rfl

/-- The multiplicative order of `2` in `(ZMod 5)ˣ` is `4`. -/
theorem orderOf_zmod5Two : orderOf zmod5Two = 4 := by
  rw [zmod5Two_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩

/-- The multiplicative order of `3` in `(ZMod 5)ˣ` is `4`. -/
theorem orderOf_zmod5Three : orderOf zmod5Three = 4 := by
  rw [zmod5Three_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩

/-- The multiplicative order of `4` in `(ZMod 5)ˣ` is `2`. -/
theorem orderOf_zmod5Four : orderOf zmod5Four = 2 := by
  rw [zmod5Four_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m; decide⟩

/-- Figure `F3`: `2`-constacyclic and `3`-constacyclic codes of length `n` over
`ZMod 5` are monomially equivalent (`0 < n`, `Nat.Coprime n 5`). -/
theorem equivGraph_F5_two_three {n : ℕ} (hn : 0 < n) (hcop5 : Nat.Coprime n 5) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) n zmod5Two zmod5Three :=
  monomiallyEquivalent_of_orderOf_eq hn (by simpa [ZMod.card] using hcop5)
    (orderOf_zmod5Two.trans orderOf_zmod5Three.symm)

/-- Figure `F3`: cyclic and `2`-constacyclic codes of length `n` over `ZMod 5` are
monomially equivalent when `0 < n`, `Nat.Coprime n 5`, and `Nat.Coprime n 2`. -/
theorem equivGraph_F5_one_two {n : ℕ} (hn : 0 < n) (hcop5 : Nat.Coprime n 5)
    (hcop2 : Nat.Coprime n 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) n 1 zmod5Two := by
  have hcop4 : Nat.Coprime n (orderOf zmod5Two) := by
    rw [orderOf_zmod5Two, show (4 : ℕ) = 2 ^ 2 by rfl]
    exact hcop2.pow_right 2
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [ZMod.card] using hcop5) hcop4).symm

/-- Figure `F3`: cyclic and `4`-constacyclic codes of length `n` over `ZMod 5` are
monomially equivalent when `0 < n`, `Nat.Coprime n 5`, and `Nat.Coprime n 2`. -/
theorem equivGraph_F5_one_four {n : ℕ} (hn : 0 < n) (hcop5 : Nat.Coprime n 5)
    (hcop2 : Nat.Coprime n 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) n 1 zmod5Four := by
  have hcop_ord : Nat.Coprime n (orderOf zmod5Four) := by rwa [orderOf_zmod5Four]
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [ZMod.card] using hcop5) hcop_ord).symm

/-- Proposition: when `0 < n`, `Nat.Coprime n 5`, and
`Nat.Coprime n 2`, `2`-constacyclic and `4`-constacyclic codes of length `n` over `ZMod 5` are
monomially equivalent. -/
theorem proposition_F5_2_4 {n : ℕ} (hn : 0 < n) (hcop5 : Nat.Coprime n 5)
    (hcop2 : Nat.Coprime n 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) n zmod5Two zmod5Four := by
  have hdvd : orderOf zmod5Four ∣ orderOf zmod5Two := by
    rw [orderOf_zmod5Four, orderOf_zmod5Two]
    decide
  have hcop4 : Nat.Coprime n (Fintype.card (ZMod 5) - 1) := by
    rw [ZMod.card, show (5 - 1 : ℕ) = 2 ^ 2 by rfl]
    exact hcop2.pow_right 2
  exact (monomiallyEquivalent_of_orderOf_dvd hdvd hn
    (by simpa [ZMod.card] using hcop5) hcop4).symm

/-- Figure `F3`: when `0 < n`, `Nat.Coprime n 5`, and `Nat.gcd n 4 ∈ {1, 2}`,
`4`-constacyclic and cyclic codes of length `n` over `ZMod 5` are monomially equivalent. -/
theorem equivGraph_F5_four_one_of_gcd {n : ℕ} (hn : 0 < n) (hcop5 : Nat.Coprime n 5)
    (hgcd : Nat.gcd n 4 = 1 ∨ Nat.gcd n 4 = 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) n zmod5Four 1 := by
  rcases hgcd with h1 | h2
  · have hcop2 : Nat.Coprime n 2 :=
      (Nat.coprime_iff_gcd_eq_one.mpr h1).coprime_dvd_right (by decide)
    exact (equivGraph_F5_one_four hn hcop5 hcop2).symm
  · have hdvd2 : 2 ∣ n := h2 ▸ Nat.gcd_dvd_left n 4
    have hndvd4 : ¬ 4 ∣ n := fun h4 ↦ by
      have hd := Nat.dvd_gcd h4 dvd_rfl
      rw [h2] at hd
      exact absurd hd (by decide)
    have hmod4 : n % 4 = 2 := by
      have hmod2 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd2
      have hmod4_ne0 : n % 4 ≠ 0 := fun h0 ↦ hndvd4 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hk : 4 * (n / 4) + 2 = n := by
      have := Nat.div_add_mod n 4
      omega
    have hex := (example_F5_Bierbrauer (k := n / 4) (by rwa [hk])).2
    rwa [hk] at hex

/-- Irreducible decomposition of `X ^ 12 - 2` over `ZMod 5`. -/
theorem factorization_X_pow_twelve_sub_two_zmod5 :
    (X ^ 12 - 2 : (ZMod 5)[X]) =
      (X ^ 4 + 2) * (X ^ 4 + X ^ 2 + 2) * (X ^ 4 + 4 * X ^ 2 + 2) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 5 →+* (ZMod 5)[X]) 5, show (5 : ZMod 5) = 0 from by decide, C_0]
  have hdiff :
      (X ^ 4 + 2 : (ZMod 5)[X]) * (X ^ 4 + X ^ 2 + 2) * (X ^ 4 + 4 * X ^ 2 + 2) =
        (X ^ 12 - 2) + 5 * (X ^ 10 + 2 * X ^ 8 + 4 * X ^ 6 + 4 * X ^ 4 + 4 * X ^ 2 + 2) := by
    ring
  rw [hdiff, h5, zero_mul, add_zero]

/-- Irreducible decomposition of `X ^ 12 - 4` over `ZMod 5`. -/
theorem factorization_X_pow_twelve_sub_four_zmod5 :
    (X ^ 12 - 4 : (ZMod 5)[X]) =
      (X ^ 2 + 2) * (X ^ 2 + X + 2) * (X ^ 2 + 4 * X + 2) *
        (X ^ 2 + 3) * (X ^ 2 + 2 * X + 3) * (X ^ 2 + 3 * X + 3) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [← map_ofNat (C : ZMod 5 →+* (ZMod 5)[X]) 5, show (5 : ZMod 5) = 0 from by decide, C_0]
  have hdiff :
      (X ^ 2 + 2 : (ZMod 5)[X]) * (X ^ 2 + X + 2) * (X ^ 2 + 4 * X + 2) *
          (X ^ 2 + 3) * (X ^ 2 + 2 * X + 3) * (X ^ 2 + 3 * X + 3) =
        (X ^ 12 - 4) +
          5 * (2 * X ^ 11 + 10 * X ^ 10 + 35 * X ^ 9 + 93 * X ^ 8 + 198 * X ^ 7 +
            342 * X ^ 6 + 485 * X ^ 5 + 558 * X ^ 4 + 516 * X ^ 3 + 360 * X ^ 2 +
            180 * X + 44) := by
    ring
  rw [hdiff, h5, zero_mul, add_zero]

/-- Example (lines 578–582): the number of `2`-constacyclic codes of length `12` over `ZMod 5` is
`8`. -/
theorem card_twoConstacyclicCodes_zmod5_12 :
    Nat.card {C : LinearCode (ZMod 5) (Fin 12) // IsConstacyclicCode zmod5Two C} = 8 := by
  let fs : List (ZMod 5)[X] :=
    [X ^ 4 + C 0 * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 2,
      X ^ 4 + C 0 * X ^ 3 + C 1 * X ^ 2 + C 0 * X + C 2,
      X ^ 4 + C 0 * X ^ 3 + C 4 * X ^ 2 + C 0 * X + C 2]
  have hprod : fs.prod = X ^ 12 - C (zmod5Two : ZMod 5) := by
    have h2 : C (zmod5Two : ZMod 5) = (2 : (ZMod 5)[X]) := by
      rw [zmod5Two_def]; exact map_ofNat C 2
    rw [h2]
    simp only [fs, List.prod_cons, List.prod_nil, mul_one, C_0, zero_mul, add_zero, C_1, one_mul,
      map_ofNat]
    rw [factorization_X_pow_twelve_sub_two_zmod5]; ring
  have hm : ∀ f ∈ fs, f.Monic := by
    intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact monic_quartic _ _ _ _
  have hirr : ∀ f ∈ fs, Irreducible f := by
    intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact irreducible_quartic 0 0 0 2 (by decide) (by decide)
    · exact irreducible_quartic 0 1 0 2 (by decide) (by decide)
    · exact irreducible_quartic 0 4 0 2 (by decide) (by decide)
  have hnodup : fs.Nodup := by
    refine List.Nodup.of_map (fun f : (ZMod 5)[X] ↦ f.coeff 2) ?_
    simp only [fs, List.map_cons, List.map_nil, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X,
      coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    decide
  rw [card_constacyclicCodes_eq_two_pow_of_nodup_irreducible hprod hm hirr hnodup]; decide

/-- Example (lines 578–582): the number of `4`-constacyclic codes of length `12` over `ZMod 5` is
`64`. -/
theorem card_fourConstacyclicCodes_zmod5_12 :
    Nat.card {C : LinearCode (ZMod 5) (Fin 12) // IsConstacyclicCode zmod5Four C} = 64 := by
  let fs : List (ZMod 5)[X] :=
    [X ^ 2 + C 0 * X + C 2, X ^ 2 + C 1 * X + C 2, X ^ 2 + C 4 * X + C 2,
      X ^ 2 + C 0 * X + C 3, X ^ 2 + C 2 * X + C 3, X ^ 2 + C 3 * X + C 3]
  have hprod : fs.prod = X ^ 12 - C (zmod5Four : ZMod 5) := by
    have h4 : C (zmod5Four : ZMod 5) = (4 : (ZMod 5)[X]) := by
      rw [zmod5Four_def]; exact map_ofNat C 4
    rw [h4]
    simp only [fs, List.prod_cons, List.prod_nil, mul_one, C_0, zero_mul, add_zero, C_1, one_mul,
      map_ofNat]
    rw [factorization_X_pow_twelve_sub_four_zmod5]; ring
  have hm : ∀ f ∈ fs, f.Monic := by
    intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact monic_quad _ _
  have hirr : ∀ f ∈ fs, Irreducible f := by
    intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact irreducible_quad 0 2 (by decide)
    · exact irreducible_quad 1 2 (by decide)
    · exact irreducible_quad 4 2 (by decide)
    · exact irreducible_quad 0 3 (by decide)
    · exact irreducible_quad 2 3 (by decide)
    · exact irreducible_quad 3 3 (by decide)
  have hnodup : fs.Nodup := by
    refine List.Nodup.of_map (fun f : (ZMod 5)[X] ↦ (f.coeff 0, f.coeff 1)) ?_
    simp only [fs, List.map_cons, List.map_nil, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X,
      coeff_C, Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    decide
  rw [card_constacyclicCodes_eq_two_pow_of_nodup_irreducible hprod hm hirr hnodup]; decide

/-- Example (lines 578–582): `2`-constacyclic and `4`-constacyclic codes of length `12` over
`ZMod 5` are not monomially equivalent (`8 ≠ 64`). -/
theorem not_equiv_zmod5_12 :
    ¬ AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 5) 12 zmod5Two zmod5Four := by
  intro h; have hcard := h.card_codes_eq
  rw [card_twoConstacyclicCodes_zmod5_12, card_fourConstacyclicCodes_zmod5_12] at hcard
  exact absurd hcard (by decide)

end FieldFive

/-! ### 4. Equivalence graph and `proposition_F7` over `F_7` -/

section FieldSeven

/-- Unit `2` in `(ZMod 7)ˣ`. -/
def zmod7Two : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- Definitional unfolding of `zmod7Two`. -/
theorem zmod7Two_def : zmod7Two = ⟨2, 4, by decide, by decide⟩ := by rfl

/-- Unit `3` in `(ZMod 7)ˣ`. -/
def zmod7Three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- Definitional unfolding of `zmod7Three`. -/
theorem zmod7Three_def : zmod7Three = ⟨3, 5, by decide, by decide⟩ := by rfl

/-- Unit `4` in `(ZMod 7)ˣ`. -/
def zmod7Four : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩

/-- Definitional unfolding of `zmod7Four`. -/
theorem zmod7Four_def : zmod7Four = ⟨4, 2, by decide, by decide⟩ := by rfl

/-- The multiplicative order of `2` in `(ZMod 7)ˣ` is `3`. -/
theorem orderOf_zmod7Two : orderOf zmod7Two = 3 := by
  rw [zmod7Two_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩

/-- The multiplicative order of `3` in `(ZMod 7)ˣ` is `6`. -/
theorem orderOf_zmod7Three : orderOf zmod7Three = 6 := by
  rw [zmod7Three_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩

/-- The multiplicative order of `4` in `(ZMod 7)ˣ` is `3`. -/
theorem orderOf_zmod7Four : orderOf zmod7Four = 3 := by
  rw [zmod7Four_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩

/-- The multiplicative order of `5` in `(ZMod 7)ˣ` is `6`. -/
theorem orderOf_zmod7Five : orderOf zmod7Five = 6 := by
  rw [zmod7Five_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩

/-- The multiplicative order of `6` in `(ZMod 7)ˣ` is `2`. -/
theorem orderOf_zmod7Six : orderOf zmod7Six = 2 := by
  rw [zmod7Six_def, orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m; decide⟩

/-- Figure `F4`: `2`-constacyclic and `4`-constacyclic codes of length `n` over
`ZMod 7` are monomially equivalent (`0 < n`, `Nat.Coprime n 7`). -/
theorem equivGraph_F7_two_four {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Two zmod7Four :=
  monomiallyEquivalent_of_orderOf_eq hn (by simpa [ZMod.card] using hcop7)
    (orderOf_zmod7Two.trans orderOf_zmod7Four.symm)

/-- Figure `F4`: `3`-constacyclic and `5`-constacyclic codes of length `n` over
`ZMod 7` are monomially equivalent (`0 < n`, `Nat.Coprime n 7`). -/
theorem equivGraph_F7_three_five {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Three zmod7Five :=
  monomiallyEquivalent_of_orderOf_eq hn (by simpa [ZMod.card] using hcop7)
    (orderOf_zmod7Three.trans orderOf_zmod7Five.symm)

/-- Figure `F4`: cyclic and `2`-constacyclic codes of length `n` over `ZMod 7` are
monomially equivalent when `0 < n`, `Nat.Coprime n 7`, and `Nat.Coprime n 3`. -/
theorem equivGraph_F7_one_two {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7)
    (hcop3 : Nat.Coprime n 3) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n 1 zmod7Two := by
  have hcopa : Nat.Coprime n (orderOf zmod7Two) := by rwa [orderOf_zmod7Two]
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [ZMod.card] using hcop7) hcopa).symm

/-- Figure `F4`: cyclic and `3`-constacyclic codes of length `n` over `ZMod 7` are
monomially equivalent when `0 < n`, `Nat.Coprime n 7`, and `Nat.Coprime n 6`. -/
theorem equivGraph_F7_one_three {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7)
    (hcop6 : Nat.Coprime n 6) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n 1 zmod7Three := by
  have hcopa : Nat.Coprime n (orderOf zmod7Three) := by rwa [orderOf_zmod7Three]
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [ZMod.card] using hcop7) hcopa).symm

/-- Figure `F4`: cyclic and `6`-constacyclic codes of length `n` over `ZMod 7` are
monomially equivalent when `0 < n`, `Nat.Coprime n 7`, and `Nat.Coprime n 2`. -/
theorem equivGraph_F7_one_six {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7)
    (hcop2 : Nat.Coprime n 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n 1 zmod7Six := by
  have hcopa : Nat.Coprime n (orderOf zmod7Six) := by rwa [orderOf_zmod7Six]
  exact (monomiallyEquivalent_one_of_coprime_orderOf hn
    (by simpa [ZMod.card] using hcop7) hcopa).symm

private lemma zmod7Three_zpowers_eq_top : Subgroup.zpowers zmod7Three = ⊤ := by
  rw [zmod7Three_def, eq_top_iff]
  intro x _
  fin_cases x <;> [exact ⟨0, by decide⟩; exact ⟨2, by decide⟩; exact ⟨1, by decide⟩;
    exact ⟨4, by decide⟩; exact ⟨5, by decide⟩; exact ⟨3, by decide⟩]

/-- Proposition (`\label{propF_7}`, part `(i)`): over `ZMod 7`, if `0 < n`, `Nat.Coprime n 7`,
and `Nat.Coprime n 2`, then `2`-constacyclic and `3`-constacyclic codes of length `n` are
monomially equivalent. -/
theorem proposition_F7_i {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7)
    (hcop2 : Nat.Coprime n 2) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Two zmod7Three := by
  have hm_dvd : Nat.gcd n 6 ∣ 6 := Nat.gcd_dvd_right n 6
  have hm_ndvd2 : ¬ 2 ∣ Nat.gcd n 6 := fun h2 ↦
    (by decide : ¬ 2 ∣ 1)
      (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (h2.trans (Nat.gcd_dvd_left n 6)) dvd_rfl)
  have hm_le : Nat.gcd n 6 ≤ 6 := Nat.le_of_dvd (by decide) hm_dvd
  have hm_pos : 0 < Nat.gcd n 6 := Nat.gcd_pos_of_pos_left 6 hn
  have hm_cases : Nat.gcd n 6 = 1 ∨ Nat.gcd n 6 = 3 := by
    interval_cases h : Nat.gcd n 6 <;> simp_all
  rcases hm_cases with hm1 | hm3
  · have hdvd : orderOf zmod7Two ∣ orderOf zmod7Three := by
      rw [orderOf_zmod7Two, orderOf_zmod7Three]; decide
    exact monomiallyEquivalent_of_orderOf_dvd hdvd hn (by simpa [ZMod.card] using hcop7)
      (by simpa [ZMod.card] using Nat.coprime_iff_gcd_eq_one.mpr hm1)
  · have h4 : zmod7Four = zmod7Three ^ 4 := by rw [zmod7Four_def, zmod7Three_def]; decide
    have h43 :
        AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Four zmod7Three := by
      rw [h4, ← pow_one zmod7Three]
      exact monomiallyEquivalent_pow_of_dvd_gcd zmod7Three_zpowers_eq_top (i₁ := 4) (i₂ := 1)
        (s := 4) (m := 3) (by decide) (by decide) rfl hn (by simpa [ZMod.card] using hcop7)
        (by simpa [ZMod.card] using hm3) (by decide)
    exact (equivGraph_F7_two_four hn hcop7).trans h43

/-- Proposition (`\label{propF_7}`, part `(ii)`): over `ZMod 7`, if `0 < n`, `Nat.Coprime n 7`,
and `Nat.Coprime n 3`, then `3`-constacyclic and `6`-constacyclic codes of length `n` are
monomially equivalent. -/
theorem proposition_F7_ii {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7)
    (hcop3 : Nat.Coprime n 3) :
    AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Three zmod7Six := by
  have hm_dvd : Nat.gcd n 6 ∣ 6 := Nat.gcd_dvd_right n 6
  have hm_ndvd3 : ¬ 3 ∣ Nat.gcd n 6 := fun h3 ↦
    (by decide : ¬ 3 ∣ 1)
      (hcop3.gcd_eq_one ▸ Nat.dvd_gcd (h3.trans (Nat.gcd_dvd_left n 6)) dvd_rfl)
  have hm_le : Nat.gcd n 6 ≤ 6 := Nat.le_of_dvd (by decide) hm_dvd
  have hm_pos : 0 < Nat.gcd n 6 := Nat.gcd_pos_of_pos_left 6 hn
  have hm_cases : Nat.gcd n 6 = 1 ∨ Nat.gcd n 6 = 2 := by
    interval_cases h : Nat.gcd n 6 <;> simp_all
  rcases hm_cases with hm1 | hm2
  · have hdvd : orderOf zmod7Six ∣ orderOf zmod7Three := by
      rw [orderOf_zmod7Six, orderOf_zmod7Three]; decide
    exact (monomiallyEquivalent_of_orderOf_dvd hdvd hn (by simpa [ZMod.card] using hcop7)
      (by simpa [ZMod.card] using Nat.coprime_iff_gcd_eq_one.mpr hm1)).symm
  · have h6 : zmod7Six = zmod7Three ^ 3 := by rw [zmod7Six_def, zmod7Three_def]; decide
    have h63 :
        AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Six zmod7Three := by
      rw [h6, ← pow_one zmod7Three]
      exact monomiallyEquivalent_pow_of_dvd_gcd zmod7Three_zpowers_eq_top (i₁ := 3) (i₂ := 1)
        (s := 3) (m := 2) (by decide) (by decide) rfl hn (by simpa [ZMod.card] using hcop7)
        (by simpa [ZMod.card] using hm2) (by decide)
    exact h63.symm

/-- Proposition: over `ZMod 7`, for `0 < n` with `Nat.Coprime n 7`, `(i)`
`2`-constacyclic and `3`-constacyclic codes are monomially equivalent when `Nat.Coprime n 2`, and
`(ii)` `3`-constacyclic and `6`-constacyclic codes are monomially equivalent when
`Nat.Coprime n 3`. -/
theorem proposition_F7 {n : ℕ} (hn : 0 < n) (hcop7 : Nat.Coprime n 7) :
    (Nat.Coprime n 2 →
        AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Two zmod7Three) ∧
      (Nat.Coprime n 3 →
        AreConstacyclicFamiliesMonomiallyEquivalent (F := ZMod 7) n zmod7Three zmod7Six) :=
  ⟨proposition_F7_i hn hcop7, proposition_F7_ii hn hcop7⟩

end FieldSeven

end Papers.arxiv_2403_04600
