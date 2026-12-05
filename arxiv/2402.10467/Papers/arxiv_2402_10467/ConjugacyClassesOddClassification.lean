module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10467.ConjugacyClasses
public import Papers.arxiv_2402_10467.ConjugacyClassesClassification
import Mathlib.Tactic

/-!
# Classification of Conjugacy Classes of $\mathrm{PSL}_2(q)$ for Odd $q$

This module completes the conjugacy-class classification of $\mathrm{PSL}_2(F)$ in odd
characteristic, proved under standard Lean axioms.

## Main declarations

* `PSL2ThreeModFourParam`, `pslConjClassOfThreeModFourParam`, `sum_ncard_three_mod_four`, and
  `pslConjClassEquivThreeModFour` for $q \equiv 3 \pmod{4}$ (total $(q + 5)/2$ classes).
* `PSL2OneModFourParam`, `pslConjClassOfOneModFourParam`, `sum_ncard_one_mod_four`, and
  `pslConjClassEquivOneModFour` for $q \equiv 1 \pmod{4}$ (total $(q + 5)/2$ classes).
* Universal exhaustion theorems `exists_isConj_rep_of_even`,
  `exists_isConj_rep_of_three_mod_four`, and `exists_isConj_rep_of_one_mod_four`.

## Source correspondence

* `arXiv:2402.10467`, `prelim.tex` (`\label{table-psl(q)34}`, Table 2-2, lines 54–76;
  `\label{table-psl(q)14}`, Table 2-3, lines 77–96): conjugacy-class lists and class sizes.

## Formalization notes

None (the repaired elliptic representative `pslRepT` is handled in `ConjugacyClasses.lean`).
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_10467

section OddClassification

private theorem pslSplitGen_pow_ne_inv_of_odd {F : Type} [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslSplitGen F E) ^ (a : ℤ) ≠ (pslSplitGen F E) ^ (-(a : ℤ)) := by
  intro h
  have h1 : (pslSplitGen F E) ^ (2 * a) = 1 := by
    have : (pslSplitGen F E) ^ ((2 * a : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add]
      conv_lhs => rhs; rw [h, zpow_neg]
      exact mul_inv_cancel ((pslSplitGen F E) ^ (a : ℤ))
    exact_mod_cast this
  have hdvd := orderOf_dvd_of_pow_eq_one h1
  rw [orderOf_pslSplitGen F E] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  have := Fintype.one_lt_card (α := F)
  omega

private theorem pslSplitGen_pow_half_eq_neg_one {F : Type} [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2) :
    (pslSplitGen F E) ^ ((Fintype.card F - 1) / 2) = -1 := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hkpos : 0 < k := by have := Fintype.one_lt_card (α := F); omega
  rw [show (Fintype.card F - 1) / 2 = k by omega]
  set σ : Fˣ := pslSplitGen F E
  have hsq : ((σ ^ k : Fˣ) : F) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show k * 2 = Fintype.card F - 1 by omega,
      ← orderOf_pslSplitGen F E, pow_orderOf_eq_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exfalso
    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1)
    rw [orderOf_pslSplitGen F E] at hdvd
    have := Nat.le_of_dvd hkpos hdvd
    omega
  · exact Units.ext h1

private theorem pslSplitGen_pow_eq_neg_inv_iff {F : Type} [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F ≠ 2)
    (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ (Fintype.card F - 1) / 4) :
    (pslSplitGen F E) ^ (a : ℤ) = -((pslSplitGen F E) ^ (-(a : ℤ))) ↔
      Fintype.card F % 4 = 1 ∧ a = (Fintype.card F - 1) / 4 := by
  obtain ⟨k, hk⟩ := ringChar_ne_two_iff_odd_card.mp hchar
  have hkpos : 0 < k := by have := Fintype.one_lt_card (α := F); omega
  have hneg1 : (-1 : Fˣ) = (pslSplitGen F E) ^ (k : ℤ) := by
    simpa [zpow_natCast, show (Fintype.card F - 1) / 2 = k by omega] using
      (pslSplitGen_pow_half_eq_neg_one E hchar).symm
  have hord : orderOf (pslSplitGen F E) = 2 * k := by rw [orderOf_pslSplitGen F E, hk]; omega
  constructor
  · intro h
    have hpow : (pslSplitGen F E) ^ ((2 * a : ℤ) - k) = 1 := by
      have h2a : (pslSplitGen F E) ^ (2 * (a : ℤ)) = (pslSplitGen F E) ^ (k : ℤ) := by
        rw [two_mul, zpow_add]
        conv_lhs => rhs; rw [h, ← neg_one_mul, hneg1, zpow_neg]
        rw [mul_left_comm, mul_inv_cancel, mul_one]
      rw [zpow_sub, show (2 * a : ℤ) = 2 * (a : ℤ) by ring, h2a, mul_inv_cancel]
    rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hpow
    rcases hpow with ⟨t, ht⟩
    have ha_le : 2 * a ≤ k := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have heq : 2 * a = k := by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hle : t ≤ -1 := by omega
        have hmul : (2 * (k : ℤ)) * t ≤ -(2 * (k : ℤ)) := by nlinarith
        have hmul' : ((2 * k : ℕ) : ℤ) * t ≤ -(2 * (k : ℤ)) := by simpa using hmul
        omega
      · omega
      · have hge : 1 ≤ t := by omega
        have hmul : 2 * (k : ℤ) ≤ (2 * (k : ℤ)) * t := by nlinarith
        have hmul' : 2 * (k : ℤ) ≤ ((2 * k : ℕ) : ℤ) * t := by simpa using hmul
        omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨hq1, rfl⟩
    have hk_eq : k = 2 * ((Fintype.card F - 1) / 4) := by omega
    have heq : (((Fintype.card F - 1) / 4 : ℕ) : ℤ) + (((Fintype.card F - 1) / 4 : ℕ) : ℤ) =
        (k : ℤ) := by omega
    rw [← neg_one_mul, hneg1, ← heq, zpow_add, mul_assoc, zpow_neg, mul_inv_cancel, mul_one]

private theorem pslEllipticGen_zpow_notMem_of_le_quarter {F : Type} [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    (((pslEllipticGen F E) ^ (b : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) := by
  refine pslEllipticGen_zpow_notMem_range_algebraMap F E fun hdvd => ?_
  have := Int.le_of_dvd (by omega) hdvd
  omega

private theorem pslEllipticGen_trace_eq_zero_iff_quarter {F : Type} [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hchar : ringChar F ≠ 2) (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b ≤ (Fintype.card F + 1) / 4) :
    pslEllipticTrace F E b = 0 ↔ Fintype.card F % 4 = 3 ∧ b = (Fintype.card F + 1) / 4 := by
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hodd : Odd (Fintype.card F) := ringChar_ne_two_iff_odd_card.mp hchar
  obtain ⟨k, hk⟩ := hodd
  have hord : orderOf (pslEllipticGen F E) = 2 * (k + 1) := by
    rw [orderOf_pslEllipticGen F E, hk]; omega
  have hsq_half : ((pslEllipticGen F E ^ (k + 1) : Eˣ) : E) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, show (k + 1) * 2 = Fintype.card F + 1 by omega,
      ← orderOf_pslEllipticGen F E, pow_orderOf_eq_one, Units.val_one]
  have hneg1 : (pslEllipticGen F E) ^ (k + 1) = -1 := by
    rcases sq_eq_one_iff.mp hsq_half with h1 | h1
    · exfalso
      have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1)
      rw [orderOf_pslEllipticGen F E] at hdvd
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    · exact Units.ext h1
  have htr_iff : pslEllipticTrace F E b = 0 ↔
      (pslEllipticGen F E) ^ (2 * b) = -1 := by
    have htr : algebraMap F E (pslEllipticTrace F E b) =
        ((pslEllipticGen F E ^ b : Eˣ) : E) + ((pslEllipticGen F E ^ (-b : ℤ) : Eˣ) : E) := by
      simpa [zpow_natCast] using algebraMap_pslEllipticTrace_eq_add_neg F E (b : ℤ)
    constructor
    · intro h0
      rw [h0, map_zero] at htr
      have hmul := congrArg (· * ((pslEllipticGen F E ^ b : Eˣ) : E)) htr.symm
      simp only [zero_mul, add_mul, zpow_neg, zpow_natCast] at hmul
      have hinv : (((pslEllipticGen F E ^ b : Eˣ)⁻¹ : Eˣ) : E) *
          ((pslEllipticGen F E ^ b : Eˣ) : E) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hinv] at hmul
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, two_mul, pow_add,
        ← Units.val_pow_eq_pow_val]
      linear_combination hmul
    · intro hpow
      apply (algebraMap F E).injective
      rw [map_zero, htr, zpow_neg, zpow_natCast]
      have hne : ((pslEllipticGen F E ^ b : Eˣ) : E) ≠ 0 := Units.ne_zero _
      have hsq : ((pslEllipticGen F E ^ b : Eˣ) : E) *
          ((pslEllipticGen F E ^ b : Eˣ) : E) = -1 := by
        simpa [two_mul, pow_add, ← Units.val_pow_eq_pow_val] using congrArg Units.val hpow
      have hinv : (((pslEllipticGen F E ^ b : Eˣ)⁻¹ : Eˣ) : E) *
          ((pslEllipticGen F E ^ b : Eˣ) : E) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      apply mul_right_cancel₀ hne
      rw [zero_mul, add_mul, hinv, hsq, neg_add_cancel]
  rw [htr_iff]
  constructor
  · intro hpow
    have hpow2 : (pslEllipticGen F E) ^ ((2 * b : ℕ) : ℤ) =
        (pslEllipticGen F E) ^ ((k + 1 : ℕ) : ℤ) := by
      rw [zpow_natCast, zpow_natCast]
      exact hpow.trans hneg1.symm
    have hsub : (pslEllipticGen F E) ^ ((2 * b : ℤ) - (k + 1 : ℕ)) = 1 := by
      rw [zpow_sub, show (2 * (b : ℤ)) = ((2 * b : ℕ) : ℤ) by push_cast; ring, hpow2,
        mul_inv_cancel]
    rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hsub
    rcases hsub with ⟨t, ht⟩
    have hle : 2 * b ≤ k + 1 := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have heq : 2 * b = k + 1 := by
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hle' : t ≤ -1 := by omega
        have hmul : (2 * ((k : ℤ) + 1)) * t ≤ -(2 * ((k : ℤ) + 1)) := by nlinarith
        have hmul' : ((2 * (k + 1) : ℕ) : ℤ) * t ≤ -(2 * ((k : ℤ) + 1)) := by
          push_cast; linarith
        omega
      · omega
      · have hge : 1 ≤ t := by omega
        have hmul : 2 * ((k : ℤ) + 1) ≤ (2 * ((k : ℤ) + 1)) * t := by nlinarith
        have hmul' : 2 * ((k : ℤ) + 1) ≤ ((2 * (k + 1) : ℕ) : ℤ) * t := by
          push_cast; linarith
        omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨hq3, hb⟩
    rw [show 2 * b = k + 1 by omega]
    exact hneg1

/-- Parameter space for conjugacy classes of `PSL(2, F)` when `q ≡ 3 (mod 4)`. -/
abbrev PSL2ThreeModFourParam (q : ℕ) :=
  Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 ((q - 3) / 4)) ⊕ ↥(Finset.Icc 1 ((q + 1) / 4))

/-- Representative map from `PSL2ThreeModFourParam (Fintype.card F)` into
`ConjClasses PSL(2, F)`. -/
noncomputable def pslConjClassOfThreeModFourParam (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    PSL2ThreeModFourParam (Fintype.card F) → ConjClasses PSL(2, F)
  | .inl _ => ConjClasses.mk pslRepI
  | .inr (.inl _) => ConjClasses.mk pslRepN
  | .inr (.inr (.inl _)) => ConjClasses.mk (pslRepNPrime F E)
  | .inr (.inr (.inr (.inl a))) => ConjClasses.mk (pslRepS F E a.1)
  | .inr (.inr (.inr (.inr b))) => ConjClasses.mk (pslRepT F E b.1)

/-- Injectivity of `pslConjClassOfThreeModFourParam` when `q ≡ 3 (mod 4)`. -/
theorem pslConjClassOfThreeModFourParam_injective (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq3 : Fintype.card F % 4 = 3) :
    Function.Injective (pslConjClassOfThreeModFourParam F E) := by
  have hchar : ringChar F ≠ 2 := by
    intro h2
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2
    omega
  have hell : ∀ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
      (((pslEllipticGen F E) ^ (b.1 : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) :=
    fun b => pslEllipticGen_zpow_notMem_of_le_quarter E b.1
      (Finset.mem_Icc.mp b.2).1 (Finset.mem_Icc.mp b.2).2
  have hsne : ∀ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (pslSplitGen F E) ^ (a.1 : ℤ) ≠ (pslSplitGen F E) ^ (-(a.1 : ℤ)) :=
    fun a => pslSplitGen_pow_ne_inv_of_odd E a.1 (Finset.mem_Icc.mp a.2).1 (by
      have := (Finset.mem_Icc.mp a.2).2; omega)
  rintro (u₁ | u₁ | u₁ | a₁ | b₁) (u₂ | u₂ | u₂ | a₂ | b₂) h
  · rfl
  · exfalso; exact not_isConj_pslRepI_pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepNPrime F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepS F E (hsne a₂) (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepT F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · rfl
  · exfalso; exact not_isConj_pslRepN_pslRepNPrime F E hchar
      (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepN_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepN_pslRepT F E (hell b₂) (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepNPrime F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepN_pslRepNPrime F E hchar
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · rfl
  · exfalso; exact not_isConj_pslRepNPrime_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepNPrime_pslRepT F E (hell b₂)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepS F E (hsne a₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepN_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepNPrime_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · congr 4
    exact Subtype.ext ((isConj_pslRepS_iff_of_odd E hchar (Finset.mem_Icc.mp a₁.2).1
      (by have := (Finset.mem_Icc.mp a₁.2).2; omega)
      (Finset.mem_Icc.mp a₂.2).1 (by have := (Finset.mem_Icc.mp a₂.2).2; omega)).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exfalso; exact not_isConj_pslRepS_pslRepT F E (hell b₂) (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepT F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepN_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepNPrime_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepS_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · congr 4
    exact Subtype.ext ((isConj_pslRepT_iff_of_odd E hchar (Finset.mem_Icc.mp b₁.2).1
      (Finset.mem_Icc.mp b₁.2).2 (Finset.mem_Icc.mp b₂.2).1 (Finset.mem_Icc.mp b₂.2).2).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))

/-- Sum of class sizes over `PSL2ThreeModFourParam (Fintype.card F)` equals `|PSL(2, F)|`. -/
theorem sum_ncard_three_mod_four (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3) :
    ∑ p ∈ (Finset.univ : Finset (PSL2ThreeModFourParam (Fintype.card F))),
        (pslConjClassOfThreeModFourParam F E p).carrier.ncard =
      Nat.card PSL(2, F) := by
  classical
  have hchar : ringChar F ≠ 2 := by
    intro h2
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2
    omega
  set m : ℕ := (Fintype.card F - 3) / 4
  have hq : Fintype.card F = 4 * m + 3 := by omega
  have ha_card : Fintype.card (Finset.Icc 1 ((Fintype.card F - 3) / 4)) = m := by
    rw [Fintype.card_coe, Nat.card_Icc]; omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  change (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard +
      ((ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard +
        ((ConjClasses.mk (pslRepNPrime F E)).carrier.ncard +
          ((∑ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
              (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) +
            (∑ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
              (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard)))) =
    Nat.card PSL(2, F)
  have hI : (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard = 1 := by
    rw [pslRepI_def, show (ConjClasses.mk (1 : PSL(2, F))).carrier = {1} by
      ext x
      rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_one_iff_eq_one, eq_comm],
      Set.ncard_singleton]
  rw [hI, ncard_carrier_pslRepN_of_char_ne_two hchar,
    ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar]
  have hs_sum : (∑ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
      (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) =
      m * (Fintype.card F * (Fintype.card F + 1)) := by
    have hconst : ∀ a : Finset.Icc 1 ((Fintype.card F - 3) / 4),
        (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F + 1) := by
      intro a
      have ha := Finset.mem_Icc.mp a.2
      have hle4 : a.1 ≤ (Fintype.card F - 1) / 4 := by omega
      rw [pslRepS_def]
      refine ncard_carrier_slDiag_of_char_ne_two_ne hchar ?_ ?_
      · have hne := pslSplitGen_pow_ne_inv_of_odd E a.1 ha.1 hle4
        rwa [ne_eq, zpow_neg] at hne
      · intro h
        have := (pslSplitGen_pow_eq_neg_inv_iff E hchar a.1 ha.1 hle4).mp
          (by simpa [zpow_neg] using h)
        omega
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ha_card, smul_eq_mul]
  let b_mid : Finset.Icc 1 ((Fintype.card F + 1) / 4) :=
    ⟨(Fintype.card F + 1) / 4, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have ht_sum : (∑ b : Finset.Icc 1 ((Fintype.card F + 1) / 4),
      (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard) =
      Fintype.card F * (Fintype.card F - 1) / 2 +
        m * (Fintype.card F * (Fintype.card F - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b_mid)]
    have hmid : (ConjClasses.mk (pslRepT F E b_mid.1)).carrier.ncard =
        Fintype.card F * (Fintype.card F - 1) / 2 := by
      have hb := Finset.mem_Icc.mp b_mid.2
      refine ncard_carrier_pslRepT_of_trace_eq_zero F E hchar
        (pslEllipticGen_zpow_notMem_of_le_quarter E b_mid.1 hb.1 hb.2) ?_
      exact (pslEllipticGen_trace_eq_zero_iff_quarter E hchar b_mid.1 hb.1 hb.2).mpr ⟨hq3, rfl⟩
    have hrest : ∀ b ∈ Finset.univ.erase b_mid,
        (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F - 1) := by
      intro b hb
      have hbm := Finset.mem_Icc.mp b.2
      have hne : b.1 ≠ (Fintype.card F + 1) / 4 := fun h =>
        (Finset.mem_erase.mp hb).1 (Subtype.ext h)
      refine ncard_carrier_pslRepT_of_trace_ne_zero F E hchar
        (pslEllipticGen_zpow_notMem_of_le_quarter E b.1 hbm.1 hbm.2) ?_
      intro h0
      exact hne ((pslEllipticGen_trace_eq_zero_iff_quarter E hchar b.1 hbm.1 hbm.2).mp h0).2
    rw [hmid, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ b_mid), Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show (Fintype.card F + 1) / 4 + 1 - 1 - 1 = m by omega, smul_eq_mul]
  have hdvd_psl : 2 ∣ Fintype.card F ^ 3 - Fintype.card F := by
    rw [hq]; refine ⟨(4 * m + 3) * (2 * m + 1) * (4 * m + 4), ?_⟩
    have hle : 4 * m + 3 ≤ (4 * m + 3) ^ 3 := by
      have : 1 ≤ (4 * m + 3) ^ 2 := by nlinarith
      nlinarith
    zify [hle]; ring
  have hdvd_n : 2 ∣ Fintype.card F ^ 2 - 1 := by
    rw [hq]; refine ⟨(2 * m + 1) * (4 * m + 4), ?_⟩
    have : 1 ≤ (4 * m + 3) ^ 2 := by nlinarith
    zify [this]; ring
  have hdvd_t : 2 ∣ Fintype.card F * (Fintype.card F - 1) := by
    rw [hq]; refine ⟨(4 * m + 3) * (2 * m + 1), ?_⟩
    have : 1 ≤ 4 * m + 3 := by omega
    zify [this]; ring
  rw [hs_sum, ht_sum, natCard_psl_of_char_ne_two F hchar]
  have h1 : (Fintype.card F ^ 3 - Fintype.card F) / 2 =
      1 + ((Fintype.card F ^ 2 - 1) / 2 + ((Fintype.card F ^ 2 - 1) / 2 +
        (m * (Fintype.card F * (Fintype.card F + 1)) +
          (Fintype.card F * (Fintype.card F - 1) / 2 +
            m * (Fintype.card F * (Fintype.card F - 1)))))) := by
    have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hqpos
    have hq3le : Fintype.card F ≤ Fintype.card F ^ 3 := by nlinarith
    have e1 : 2 * ((Fintype.card F ^ 3 - Fintype.card F) / 2) =
        Fintype.card F ^ 3 - Fintype.card F := Nat.mul_div_cancel' hdvd_psl
    have e2 : 2 * ((Fintype.card F ^ 2 - 1) / 2) = Fintype.card F ^ 2 - 1 :=
      Nat.mul_div_cancel' hdvd_n
    have e3 : 2 * ((Fintype.card F * (Fintype.card F - 1)) / 2) =
        Fintype.card F * (Fintype.card F - 1) := Nat.mul_div_cancel' hdvd_t
    apply Nat.eq_of_mul_eq_mul_left two_pos
    rw [mul_add, mul_add, mul_add, mul_add,
      show 2 * (Fintype.card F * (Fintype.card F - 1) / 2 +
        m * (Fintype.card F * (Fintype.card F - 1))) =
        2 * (Fintype.card F * (Fintype.card F - 1) / 2) +
          2 * (m * (Fintype.card F * (Fintype.card F - 1))) by ring,
      show 2 * 1 = 2 by rfl, e1, e2, e3]
    zify [hqpos, hq2, hq3le]
    have hqZ : (Fintype.card F : ℤ) = 4 * m + 3 := by exact_mod_cast hq
    rw [hqZ]; ring
  exact h1.symm

/-- Bijective classification of `ConjClasses PSL(2, F)` when `q ≡ 3 (mod 4)`.
Total number of conjugacy classes: `1 + 1 + 1 + (q - 3) / 4 + (q + 1) / 4 = (q + 5) / 2`. -/
noncomputable def pslConjClassEquivThreeModFour (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq3 : Fintype.card F % 4 = 3) :
    PSL2ThreeModFourParam (Fintype.card F) ≃ ConjClasses PSL(2, F) :=
  Equiv.ofBijective (pslConjClassOfThreeModFourParam F E)
    (equiv_of_inj_sum_eq_aux (pslConjClassOfThreeModFourParam F E)
      (pslConjClassOfThreeModFourParam_injective F E hq3)
      (sum_ncard_three_mod_four F E hq3))

/-- Parameter space for conjugacy classes of `PSL(2, F)` when `q ≡ 1 (mod 4)`. -/
abbrev PSL2OneModFourParam (q : ℕ) :=
  Unit ⊕ Unit ⊕ Unit ⊕ ↥(Finset.Icc 1 ((q - 1) / 4)) ⊕ ↥(Finset.Icc 1 ((q - 1) / 4))

/-- Representative map from `PSL2OneModFourParam (Fintype.card F)` into `ConjClasses PSL(2, F)`. -/
noncomputable def pslConjClassOfOneModFourParam (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    PSL2OneModFourParam (Fintype.card F) → ConjClasses PSL(2, F)
  | .inl _ => ConjClasses.mk pslRepI
  | .inr (.inl _) => ConjClasses.mk pslRepN
  | .inr (.inr (.inl _)) => ConjClasses.mk (pslRepNPrime F E)
  | .inr (.inr (.inr (.inl a))) => ConjClasses.mk (pslRepS F E a.1)
  | .inr (.inr (.inr (.inr b))) => ConjClasses.mk (pslRepT F E b.1)

/-- Injectivity of `pslConjClassOfOneModFourParam` when `q ≡ 1 (mod 4)`. -/
theorem pslConjClassOfOneModFourParam_injective (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq1 : Fintype.card F % 4 = 1) :
    Function.Injective (pslConjClassOfOneModFourParam F E) := by
  have hchar : ringChar F ≠ 2 := by
    intro h2
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2
    omega
  have hell : ∀ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (((pslEllipticGen F E) ^ (b.1 : ℤ) : Eˣ) : E) ∉ Set.range (algebraMap F E) :=
    fun b => pslEllipticGen_zpow_notMem_of_le_quarter E b.1 (Finset.mem_Icc.mp b.2).1 (by
      have := (Finset.mem_Icc.mp b.2).2; omega)
  have hsne : ∀ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (pslSplitGen F E) ^ (a.1 : ℤ) ≠ (pslSplitGen F E) ^ (-(a.1 : ℤ)) :=
    fun a => pslSplitGen_pow_ne_inv_of_odd E a.1 (Finset.mem_Icc.mp a.2).1
      (Finset.mem_Icc.mp a.2).2
  rintro (u₁ | u₁ | u₁ | a₁ | b₁) (u₂ | u₂ | u₂ | a₂ | b₂) h
  · rfl
  · exfalso; exact not_isConj_pslRepI_pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepNPrime F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepS F E (hsne a₂) (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepT F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepN (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · rfl
  · exfalso; exact not_isConj_pslRepN_pslRepNPrime F E hchar
      (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepN_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepN_pslRepT F E (hell b₂) (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepNPrime F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepN_pslRepNPrime F E hchar
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · rfl
  · exfalso; exact not_isConj_pslRepNPrime_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepNPrime_pslRepT F E (hell b₂)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepS F E (hsne a₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepN_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepNPrime_pslRepS F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · congr 4
    exact Subtype.ext ((isConj_pslRepS_iff_of_odd E hchar (Finset.mem_Icc.mp a₁.2).1
      (Finset.mem_Icc.mp a₁.2).2 (Finset.mem_Icc.mp a₂.2).1 (Finset.mem_Icc.mp a₂.2).2).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  · exfalso; exact not_isConj_pslRepS_pslRepT F E (hell b₂) (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · exfalso; exact not_isConj_pslRepI_pslRepT F E (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepN_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepNPrime_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · exfalso; exact not_isConj_pslRepS_pslRepT F E (hell b₁)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  · congr 4
    exact Subtype.ext ((isConj_pslRepT_iff_of_odd E hchar (Finset.mem_Icc.mp b₁.2).1
      (by have := (Finset.mem_Icc.mp b₁.2).2; omega)
      (Finset.mem_Icc.mp b₂.2).1 (by have := (Finset.mem_Icc.mp b₂.2).2; omega)).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp h))

/-- Sum of class sizes over `PSL2OneModFourParam (Fintype.card F)` equals `|PSL(2, F)|`. -/
theorem sum_ncard_one_mod_four (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1) :
    ∑ p ∈ (Finset.univ : Finset (PSL2OneModFourParam (Fintype.card F))),
        (pslConjClassOfOneModFourParam F E p).carrier.ncard =
      Nat.card PSL(2, F) := by
  classical
  have hchar : ringChar F ≠ 2 := by
    intro h2
    obtain ⟨m, hm⟩ := ringChar_eq_two_iff_even_card.mp h2
    omega
  set m : ℕ := (Fintype.card F - 1) / 4
  have hmpos : 1 ≤ m := by
    have := Fintype.one_lt_card (α := F)
    omega
  have hq : Fintype.card F = 4 * m + 1 := by omega
  have hb_card : Fintype.card (Finset.Icc 1 ((Fintype.card F - 1) / 4)) = m := by
    rw [Fintype.card_coe, Nat.card_Icc, hq]
    have h4 : (4 * m + 1 - 1) / 4 = m := by omega
    rw [h4]; omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  change (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard +
      ((ConjClasses.mk (pslRepN : PSL(2, F))).carrier.ncard +
        ((ConjClasses.mk (pslRepNPrime F E)).carrier.ncard +
          ((∑ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
              (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) +
            (∑ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
              (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard)))) =
    Nat.card PSL(2, F)
  have hI : (ConjClasses.mk (pslRepI : PSL(2, F))).carrier.ncard = 1 := by
    rw [pslRepI_def, show (ConjClasses.mk (1 : PSL(2, F))).carrier = {1} by
      ext x
      rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_one_iff_eq_one, eq_comm],
      Set.ncard_singleton]
  rw [hI, ncard_carrier_pslRepN_of_char_ne_two hchar,
    ncard_carrier_pslRepNPrime_of_char_ne_two F E hchar]
  let a_mid : Finset.Icc 1 ((Fintype.card F - 1) / 4) :=
    ⟨(Fintype.card F - 1) / 4, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hs_sum : (∑ a : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard) =
      Fintype.card F * (Fintype.card F + 1) / 2 +
        (m - 1) * (Fintype.card F * (Fintype.card F + 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a_mid)]
    have ha_mid := Finset.mem_Icc.mp a_mid.2
    have hmid : (ConjClasses.mk (pslRepS F E a_mid.1)).carrier.ncard =
        Fintype.card F * (Fintype.card F + 1) / 2 := by
      rw [pslRepS_def]
      refine ncard_carrier_slDiag_of_char_ne_two_eq hchar ?_ ?_
      · have hne := pslSplitGen_pow_ne_inv_of_odd E a_mid.1 ha_mid.1 ha_mid.2
        rwa [ne_eq, zpow_neg] at hne
      · have hneg := (pslSplitGen_pow_eq_neg_inv_iff E hchar a_mid.1 ha_mid.1 ha_mid.2).mpr
          ⟨hq1, rfl⟩
        simpa [zpow_neg] using hneg
    have hrest : ∀ a ∈ Finset.univ.erase a_mid,
        (ConjClasses.mk (pslRepS F E a.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F + 1) := by
      intro a ha
      have ham := Finset.mem_Icc.mp a.2
      have hne : a.1 ≠ (Fintype.card F - 1) / 4 := fun h =>
        (Finset.mem_erase.mp ha).1 (Subtype.ext h)
      rw [pslRepS_def]
      refine ncard_carrier_slDiag_of_char_ne_two_ne hchar ?_ ?_
      · have hne' := pslSplitGen_pow_ne_inv_of_odd E a.1 ham.1 ham.2
        rwa [ne_eq, zpow_neg] at hne'
      · intro hneg
        exact hne ((pslSplitGen_pow_eq_neg_inv_iff E hchar a.1 ham.1 ham.2).mp
          (by simpa [zpow_neg] using hneg)).2
    rw [hmid, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ a_mid), Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
      show (Fintype.card F - 1) / 4 + 1 - 1 - 1 = m - 1 by omega, smul_eq_mul]
  have ht_sum : (∑ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
      (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard) =
      m * (Fintype.card F * (Fintype.card F - 1)) := by
    have hconst : ∀ b : Finset.Icc 1 ((Fintype.card F - 1) / 4),
        (ConjClasses.mk (pslRepT F E b.1)).carrier.ncard =
          Fintype.card F * (Fintype.card F - 1) := by
      intro b
      have hbm := Finset.mem_Icc.mp b.2
      refine ncard_carrier_pslRepT_of_trace_ne_zero F E hchar
        (pslEllipticGen_zpow_notMem_of_le_quarter E b.1 hbm.1 (by omega)) ?_
      intro h0
      have := (pslEllipticGen_trace_eq_zero_iff_quarter E hchar b.1 hbm.1 (by omega)).mp h0
      omega
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, hb_card, smul_eq_mul]
  have hdvd_psl : 2 ∣ Fintype.card F ^ 3 - Fintype.card F := by
    rw [hq]; refine ⟨(4 * m + 1) * (2 * m) * (4 * m + 2), ?_⟩
    have hle : 4 * m + 1 ≤ (4 * m + 1) ^ 3 := by
      have : 1 ≤ (4 * m + 1) ^ 2 := by nlinarith
      nlinarith
    zify [hle]; ring
  have hdvd_n : 2 ∣ Fintype.card F ^ 2 - 1 := by
    rw [hq]; refine ⟨(2 * m) * (4 * m + 2), ?_⟩
    have : 1 ≤ (4 * m + 1) ^ 2 := by nlinarith
    zify [this]; ring
  have hdvd_s : 2 ∣ Fintype.card F * (Fintype.card F + 1) := by
    rw [hq]; exact ⟨(4 * m + 1) * (2 * m + 1), by ring⟩
  rw [hs_sum, ht_sum, natCard_psl_of_char_ne_two F hchar]
  have h1 : (Fintype.card F ^ 3 - Fintype.card F) / 2 =
      1 + ((Fintype.card F ^ 2 - 1) / 2 + ((Fintype.card F ^ 2 - 1) / 2 +
        (Fintype.card F * (Fintype.card F + 1) / 2 +
          (m - 1) * (Fintype.card F * (Fintype.card F + 1)) +
          m * (Fintype.card F * (Fintype.card F - 1))))) := by
    have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hqpos
    have hq3le : Fintype.card F ≤ Fintype.card F ^ 3 := by nlinarith
    have e1 : 2 * ((Fintype.card F ^ 3 - Fintype.card F) / 2) =
        Fintype.card F ^ 3 - Fintype.card F := Nat.mul_div_cancel' hdvd_psl
    have e2 : 2 * ((Fintype.card F ^ 2 - 1) / 2) = Fintype.card F ^ 2 - 1 :=
      Nat.mul_div_cancel' hdvd_n
    have e3 : 2 * ((Fintype.card F * (Fintype.card F + 1)) / 2) =
        Fintype.card F * (Fintype.card F + 1) := Nat.mul_div_cancel' hdvd_s
    apply Nat.eq_of_mul_eq_mul_left two_pos
    rw [mul_add, mul_add, mul_add, mul_add, mul_add,
      show 2 * 1 = 2 by rfl, e1, e2,
      show 2 * ((Fintype.card F * (Fintype.card F + 1)) / 2) =
        Fintype.card F * (Fintype.card F + 1) from e3]
    zify [hmpos, hqpos, hq2, hq3le]
    have hqZ : (Fintype.card F : ℤ) = 4 * m + 1 := by exact_mod_cast hq
    rw [hqZ]; ring
  exact h1.symm

/-- Bijective classification of `ConjClasses PSL(2, F)` when `q ≡ 1 (mod 4)`.
Total number of conjugacy classes: `1 + 1 + 1 + (q - 1) / 4 + (q - 1) / 4 = (q + 5) / 2`. -/
noncomputable def pslConjClassEquivOneModFour (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hq1 : Fintype.card F % 4 = 1) :
    PSL2OneModFourParam (Fintype.card F) ≃ ConjClasses PSL(2, F) :=
  Equiv.ofBijective (pslConjClassOfOneModFourParam F E)
    (equiv_of_inj_sum_eq_aux (pslConjClassOfOneModFourParam F E)
      (pslConjClassOfOneModFourParam_injective F E hq1)
      (sum_ncard_one_mod_four F E hq1))

/-- Applying `pslConjClassEquivThreeModFour` agrees with `pslConjClassOfThreeModFourParam`. -/
@[simp, grind =]
theorem pslConjClassEquivThreeModFour_apply (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    (p : PSL2ThreeModFourParam (Fintype.card F)) :
    pslConjClassEquivThreeModFour F E hq3 p = pslConjClassOfThreeModFourParam F E p := by
  rw [pslConjClassEquivThreeModFour]; rfl

/-- `pslConjClassOfThreeModFourParam` maps `.inl _` to the class of `pslRepI`. -/
@[simp, grind =]
theorem pslConjClassOfThreeModFourParam_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfThreeModFourParam F E (.inl u) = ConjClasses.mk pslRepI := by
  rw [pslConjClassOfThreeModFourParam]

/-- `pslConjClassOfThreeModFourParam` maps `.inr (.inl _)` to the class of `pslRepN`. -/
@[simp, grind =]
theorem pslConjClassOfThreeModFourParam_inr_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfThreeModFourParam F E (.inr (.inl u)) = ConjClasses.mk pslRepN := by
  rw [pslConjClassOfThreeModFourParam]

/-- `pslConjClassOfThreeModFourParam` maps `.inr (.inr (.inl _))` to `pslRepNPrime F E`. -/
@[simp, grind =]
theorem pslConjClassOfThreeModFourParam_inr_inr_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfThreeModFourParam F E (.inr (.inr (.inl u))) =
      ConjClasses.mk (pslRepNPrime F E) := by
  rw [pslConjClassOfThreeModFourParam]

/-- `pslConjClassOfThreeModFourParam` maps `.inr (.inr (.inr (.inl a)))` to `pslRepS F E a`. -/
@[simp, grind =]
theorem pslConjClassOfThreeModFourParam_inr_inr_inr_inl (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (a : Finset.Icc 1 ((Fintype.card F - 3) / 4)) :
    pslConjClassOfThreeModFourParam F E (.inr (.inr (.inr (.inl a)))) =
      ConjClasses.mk (pslRepS F E a.1) := by
  rw [pslConjClassOfThreeModFourParam]

/-- `pslConjClassOfThreeModFourParam` maps `.inr (.inr (.inr (.inr b)))` to `pslRepT F E b`. -/
@[simp, grind =]
theorem pslConjClassOfThreeModFourParam_inr_inr_inr_inr (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (b : Finset.Icc 1 ((Fintype.card F + 1) / 4)) :
    pslConjClassOfThreeModFourParam F E (.inr (.inr (.inr (.inr b)))) =
      ConjClasses.mk (pslRepT F E b.1) := by
  rw [pslConjClassOfThreeModFourParam]

/-- Applying `pslConjClassEquivOneModFour` agrees with `pslConjClassOfOneModFourParam`. -/
@[simp, grind =]
theorem pslConjClassEquivOneModFour_apply (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    (p : PSL2OneModFourParam (Fintype.card F)) :
    pslConjClassEquivOneModFour F E hq1 p = pslConjClassOfOneModFourParam F E p := by
  rw [pslConjClassEquivOneModFour]; rfl

/-- `pslConjClassOfOneModFourParam` maps `.inl _` to the class of `pslRepI`. -/
@[simp, grind =]
theorem pslConjClassOfOneModFourParam_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfOneModFourParam F E (.inl u) = ConjClasses.mk pslRepI := by
  rw [pslConjClassOfOneModFourParam]

/-- `pslConjClassOfOneModFourParam` maps `.inr (.inl _)` to the class of `pslRepN`. -/
@[simp, grind =]
theorem pslConjClassOfOneModFourParam_inr_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfOneModFourParam F E (.inr (.inl u)) = ConjClasses.mk pslRepN := by
  rw [pslConjClassOfOneModFourParam]

/-- `pslConjClassOfOneModFourParam` maps `.inr (.inr (.inl _))` to `pslRepNPrime F E`. -/
@[simp, grind =]
theorem pslConjClassOfOneModFourParam_inr_inr_inl (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (u : Unit) :
    pslConjClassOfOneModFourParam F E (.inr (.inr (.inl u))) =
      ConjClasses.mk (pslRepNPrime F E) := by
  rw [pslConjClassOfOneModFourParam]

/-- `pslConjClassOfOneModFourParam` maps `.inr (.inr (.inr (.inl a)))` to `pslRepS F E a`. -/
@[simp, grind =]
theorem pslConjClassOfOneModFourParam_inr_inr_inr_inl (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (a : Finset.Icc 1 ((Fintype.card F - 1) / 4)) :
    pslConjClassOfOneModFourParam F E (.inr (.inr (.inr (.inl a)))) =
      ConjClasses.mk (pslRepS F E a.1) := by
  rw [pslConjClassOfOneModFourParam]

/-- `pslConjClassOfOneModFourParam` maps `.inr (.inr (.inr (.inr b)))` to `pslRepT F E b`. -/
@[simp, grind =]
theorem pslConjClassOfOneModFourParam_inr_inr_inr_inr (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (b : Finset.Icc 1 ((Fintype.card F - 1) / 4)) :
    pslConjClassOfOneModFourParam F E (.inr (.inr (.inr (.inr b)))) =
      ConjClasses.mk (pslRepT F E b.1) := by
  rw [pslConjClassOfOneModFourParam]

/-- Every element of `PSL(2, F)` in even characteristic is conjugate to one of `I`, `N`,
`S(a)` (`1 ≤ a ≤ (q - 2) / 2`), or `T(b)` (`1 ≤ b ≤ q / 2`). -/
theorem exists_isConj_rep_of_even (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hchar : ringChar F = 2) (g : PSL(2, F)) :
    IsConj g pslRepI ∨ IsConj g pslRepN ∨
      (∃ a : ℕ, 1 ≤ a ∧ a ≤ (Fintype.card F - 2) / 2 ∧ IsConj g (pslRepS F E a)) ∨
      (∃ b : ℕ, 1 ≤ b ∧ b ≤ Fintype.card F / 2 ∧ IsConj g (pslRepT F E b)) := by
  obtain ⟨p, hp⟩ := (pslConjClassEquivEven F E hchar).surjective (ConjClasses.mk g)
  rw [pslConjClassEquivEven_apply] at hp
  rcases p with _ | _ | a | b
  · rw [pslConjClassOfEvenParam_inl] at hp
    exact Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm
  · rw [pslConjClassOfEvenParam_inr_inl] at hp
    exact Or.inr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm)
  · rw [pslConjClassOfEvenParam_inr_inr_inl] at hp
    have ha := Finset.mem_Icc.mp a.2
    exact Or.inr (Or.inr (Or.inl ⟨a.1, ha.1, ha.2, (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm⟩))
  · rw [pslConjClassOfEvenParam_inr_inr_inr] at hp
    have hb := Finset.mem_Icc.mp b.2
    exact Or.inr (Or.inr (Or.inr ⟨b.1, hb.1, hb.2, (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm⟩))

/-- Every element of `PSL(2, F)` when `q ≡ 3 (mod 4)` is conjugate to one of `I`, `N`, `N'`,
`S(a)` (`1 ≤ a ≤ (q - 3) / 4`), or `T(b)` (`1 ≤ b ≤ (q + 1) / 4`). -/
theorem exists_isConj_rep_of_three_mod_four (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq3 : Fintype.card F % 4 = 3)
    (g : PSL(2, F)) :
    IsConj g pslRepI ∨ IsConj g pslRepN ∨ IsConj g (pslRepNPrime F E) ∨
      (∃ a : ℕ, 1 ≤ a ∧ a ≤ (Fintype.card F - 3) / 4 ∧ IsConj g (pslRepS F E a)) ∨
      (∃ b : ℕ, 1 ≤ b ∧ b ≤ (Fintype.card F + 1) / 4 ∧ IsConj g (pslRepT F E b)) := by
  obtain ⟨p, hp⟩ := (pslConjClassEquivThreeModFour F E hq3).surjective (ConjClasses.mk g)
  rw [pslConjClassEquivThreeModFour_apply] at hp
  rcases p with _ | _ | _ | a | b
  · rw [pslConjClassOfThreeModFourParam_inl] at hp
    exact Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm
  · rw [pslConjClassOfThreeModFourParam_inr_inl] at hp
    exact Or.inr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm)
  · rw [pslConjClassOfThreeModFourParam_inr_inr_inl] at hp
    exact Or.inr (Or.inr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm))
  · rw [pslConjClassOfThreeModFourParam_inr_inr_inr_inl] at hp
    have ha := Finset.mem_Icc.mp a.2
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a.1, ha.1, ha.2, (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm⟩)))
  · rw [pslConjClassOfThreeModFourParam_inr_inr_inr_inr] at hp
    have hb := Finset.mem_Icc.mp b.2
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨b.1, hb.1, hb.2, (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm⟩)))

/-- Every element of `PSL(2, F)` when `q ≡ 1 (mod 4)` is conjugate to one of `I`, `N`, `N'`,
`S(a)` (`1 ≤ a ≤ (q - 1) / 4`), or `T(b)` (`1 ≤ b ≤ (q - 1) / 4`). -/
theorem exists_isConj_rep_of_one_mod_four (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (hq1 : Fintype.card F % 4 = 1)
    (g : PSL(2, F)) :
    IsConj g pslRepI ∨ IsConj g pslRepN ∨ IsConj g (pslRepNPrime F E) ∨
      (∃ a : ℕ, 1 ≤ a ∧ a ≤ (Fintype.card F - 1) / 4 ∧ IsConj g (pslRepS F E a)) ∨
      (∃ b : ℕ, 1 ≤ b ∧ b ≤ (Fintype.card F - 1) / 4 ∧ IsConj g (pslRepT F E b)) := by
  obtain ⟨p, hp⟩ := (pslConjClassEquivOneModFour F E hq1).surjective (ConjClasses.mk g)
  rw [pslConjClassEquivOneModFour_apply] at hp
  rcases p with _ | _ | _ | a | b
  · rw [pslConjClassOfOneModFourParam_inl] at hp
    exact Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm
  · rw [pslConjClassOfOneModFourParam_inr_inl] at hp
    exact Or.inr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm)
  · rw [pslConjClassOfOneModFourParam_inr_inr_inl] at hp
    exact Or.inr (Or.inr (Or.inl (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm))
  · rw [pslConjClassOfOneModFourParam_inr_inr_inr_inl] at hp
    have ha := Finset.mem_Icc.mp a.2
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a.1, ha.1, ha.2, (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm⟩)))
  · rw [pslConjClassOfOneModFourParam_inr_inr_inr_inr] at hp
    have hb := Finset.mem_Icc.mp b.2
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨b.1, hb.1, hb.2, (ConjClasses.mk_eq_mk_iff_isConj.mp hp).symm⟩)))

end OddClassification

end Papers.arxiv_2402_10467
