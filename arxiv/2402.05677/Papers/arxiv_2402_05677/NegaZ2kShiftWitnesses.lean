module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.NegaZ2kShiftEquiv

import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Nega-`ℤ_{2^k}` Shift Witnesses and Erratum 2 Counterexamples

This module formalizes concrete non-vacuity witnesses on `GaloisField 2 3` and `GaloisField 2 4`
together with three counterexamples documenting the typos in Section 3.2 of Anbar, Kudin, Meidl,
Pasalic, and Polujan (`arXiv:2402.05677v1`).

## Main declarations

* `exists_isNegaGbent_not_literal_g_shift`: counterexample on `GaloisField 2 2` disproving the
  literal `2^{k-2} b_{k-1}` typo in Theorem `\label{g-shift}` (line 884).
* `exists_isNegaGbent_not_carryless_g_shift`: counterexample on `GaloisField 2 2` showing that
  omitting the carry `a_{k-2} Tr` falsifies Theorem `\label{g-shift}` (line 885).
* `exists_isNegaZ2kBent_galoisField_two_four`: non-vacuity of Theorem `\label{k-shift}` on
  `GaloisField 2 4`.
* `exists_not_isNegaZ2kBent_of_carryless_k_shift`: counterexample on `GaloisField 2 4` showing
  that omitting the carry falsifies Theorem `\label{k-shift}` (lines 981–982) and Lemma
  `\label{123}` (lines 909–912).
* `exists_isNegaZ2kBent_one_galoisField_two_three`: concrete odd-dimension witness at `k = 1` on
  `GaloisField 2 3`.

## Source correspondence

* Section 3.2, Theorem `\label{g-shift}` (lines 884–885): Errata 2a–2b.
* Section 3.2, Lemma `\label{123}` and Theorem `\label{k-shift}` (lines 909–912, 981–982):
  `exists_isNegaZ2kBent_galoisField_two_four` and Erratum 2c.
* Section 3.2, Remark (lines 1012–1013): `exists_isNegaZ2kBent_one_galoisField_two_three`.

## Formalization Notes

* Section 3.2, Theorem `\label{g-shift}` (line 884): the statement prints
  `g(x) = a_0(x) + 2 a_1(x) + \cdots + 2^{k-2} b_{k-1}(x) + 2^{k-1} b_{k-1}(x)` repeating `b_{k-1}`
  in both slots (contrasting with lines 885 and 894); `exists_isNegaGbent_not_literal_g_shift`
  disproves this on `GaloisField 2 2`.
* Section 3.2, Theorem `\label{g-shift}` (line 885), Lemma `\label{123}` (lines 909–912), and
  Theorem `\label{k-shift}` (lines 981–982): adding `2^{k-2} Tr^n_1(x) + 2^{k-1} σ(1, x)` to
  `f(x) = ∑_{j=0}^{k-1} 2^j a_j(x)` in `ℤ_{2^k}` (`2 ≤ k`) produces a base-`2` carry
  `a_{k-2}(x) Tr^n_1(x)` into bit `k - 1`. Omitting this carry falsifies Theorem `\label{g-shift}`
  (`exists_isNegaGbent_not_carryless_g_shift`), Lemma `\label{123}`, and Theorem `\label{k-shift}`
  (`exists_not_isNegaZ2kBent_of_carryless_k_shift`).
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### Private Helpers -/

private lemma zmod2_cases_wit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma ite_eq_left_wit {α : Type*} (p : Prop) [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_eq_right_wit {α : Type*} (p : Prop) [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma neg_one_pow_zmod2_add_wit (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_wit a with rfl | rfl <;> rcases zmod2_cases_wit b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma val_one_zmod_two_pow_wit {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 ^ k)).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

private lemma sum_neg_one_pow_trace_mul_eq_zero {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {v : F} (hv : v ≠ 0) :
    (∑ x : F, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F (v * x)).val) = 0 := by
  obtain ⟨a, ha⟩ := exists_trace_eq_one F
  have hx₀ : Algebra.trace (ZMod 2) F (v * (v⁻¹ * a)) = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul, ha]
  set S : ℂ := ∑ x : F, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F (v * x)).val
  have hshift : S = -S := by
    calc S = ∑ x : F, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F (v * (x + v⁻¹ * a))).val :=
          (Equiv.sum_comp (Equiv.addRight _) _).symm
      _ = ∑ x : F, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) F (v * x)).val * (-1 : ℂ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [mul_add, map_add, neg_one_pow_zmod2_add_wit, hx₀, ZMod.val_one, pow_one]
      _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
  exact (mul_eq_zero.mp (by linear_combination hshift : (2 : ℂ) * S = 0)).resolve_left two_ne_zero

/-! ### 1. Erratum 2 Counterexamples on `GaloisField 2 2` -/

section Erratum2GF4

private lemma gf4_four_elements {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 4) :
    ∃ ω : F,
      (0 : F) ≠ 1 ∧ (0 : F) ≠ ω ∧ (0 : F) ≠ ω + 1 ∧
      (1 : F) ≠ ω ∧ (1 : F) ≠ ω + 1 ∧ ω ≠ ω + 1 ∧
      Algebra.trace (ZMod 2) F 1 = 0 ∧
      Algebra.trace (ZMod 2) F ω = 1 ∧
      Algebra.trace (ZMod 2) F (ω + 1) = 1 ∧
      (∀ g : F → ℂ, ∑ x : F, g x = g 0 + g 1 + g ω + g (ω + 1)) ∧
      (∀ x : F, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1) := by
  classical
  have hfin : Module.finrank (ZMod 2) F = 2 := Nat.pow_right_injective (by omega : 1 < 2)
    (by dsimp only; rw [← card_eq_two_pow_finrank, hcard])
  have hchar : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have htr1 : Algebra.trace (ZMod 2) F 1 = 0 := by
    have h := Algebra.trace_algebraMap (S := F) (1 : ZMod 2); rw [map_one, hfin] at h; exact h
  obtain ⟨ω, hω⟩ := exists_trace_eq_one F
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0ω : (0 : F) ≠ ω := fun h ↦ by rw [← h, map_zero] at hω; exact zero_ne_one hω
  have h1ω : (1 : F) ≠ ω := fun h ↦ by rw [← h, htr1] at hω; exact zero_ne_one hω
  have h0ω1 : (0 : F) ≠ ω + 1 := fun h ↦ h1ω (CharTwo.add_eq_zero.mp h.symm).symm
  have h1ω1 : (1 : F) ≠ ω + 1 := fun h ↦ h0ω (by
    have h' := congrArg (· + 1) h
    rwa [CharTwo.add_self_eq_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h')
  have hω_ω1 : ω ≠ ω + 1 := fun h ↦ h01 (by
    have h' := congrArg (ω + ·) h
    rwa [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h')
  have htrω1 : Algebra.trace (ZMod 2) F (ω + 1) = 1 := by rw [map_add, hω, htr1, add_zero]
  have hcard4 : ({0, 1, ω, ω + 1} : Finset F).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h0ω, h0ω1]),
      Finset.card_insert_of_notMem (by simp [h1ω, h1ω1]),
      Finset.card_insert_of_notMem (by simp [hω_ω1]), Finset.card_singleton]
  have huniv : (Finset.univ : Finset F) = {0, 1, ω, ω + 1} :=
    (Finset.eq_univ_of_card _ (by rw [hcard4, hcard])).symm
  refine ⟨ω, h01, h0ω, h0ω1, h1ω, h1ω1, hω_ω1, htr1, hω, htrω1, fun g ↦ ?_, fun x ↦ ?_⟩
  · rw [huniv, Finset.sum_insert (by simp [h01, h0ω, h0ω1]),
      Finset.sum_insert (by simp [h1ω, h1ω1]),
      Finset.sum_insert (by simp [hω_ω1]), Finset.sum_singleton]; ring
  · simpa [Finset.mem_insert, Finset.mem_singleton] using
      (huniv ▸ Finset.mem_univ x : x ∈ ({0, 1, ω, ω + 1} : Finset F))

private lemma isUnivariateGbent_two_bits {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hn : Even (Module.finrank (ZMod 2) E)) {b₀ b₁ : E → ZMod 2}
    (hb₁ : IsUnivariateBent b₁) (hb₀₁ : IsUnivariateBent (fun x ↦ b₁ x + b₀ x)) :
    IsUnivariateGbent (genBoolBitsEquiv ![b₀, b₁]) := by
  rw [isUnivariateGbent_iff_dual_add hn (by omega : 1 ≤ 2)]
  have huniv : (Finset.univ : Finset (Fin (2 - 1))) = {0} := by decide
  have hmem_cases : ∀ g ∈ bitAffineSpace (![b₀, b₁] : Fin 2 → E → ZMod 2),
      g = b₁ ∨ g = fun x ↦ b₁ x + b₀ x := fun g hg ↦ by
    rcases (mem_bitAffineSpace_iff (by omega : 1 ≤ 2)).mp hg with ⟨c, rfl⟩
    simp only [huniv, Finset.sum_singleton]
    rcases zmod2_cases_wit (c 0) with hc | hc
    · left; ext x; rw [hc, zero_mul, add_zero]; rfl
    · right; ext x; rw [hc, one_mul]; rfl
  refine ⟨fun g hg ↦ (hmem_cases g hg).elim (fun h ↦ h ▸ hb₁) (fun h ↦ h ▸ hb₀₁),
    fun g₀ hg₀ g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  have hadd : ∀ h : E → ZMod 2, h + h = 0 := fun h ↦ funext fun x ↦ CharTwo.add_self_eq_zero (h x)
  have htri : g₀ = g₁ ∨ g₀ = g₂ ∨ g₁ = g₂ := by
    rcases hmem_cases g₀ hg₀ with h₀ | h₀ <;> rcases hmem_cases g₁ hg₁ with h₁ | h₁ <;>
      rcases hmem_cases g₂ hg₂ with h₂ | h₂ <;> simp [h₀, h₁, h₂]
  rcases htri with h | h | h
  · rw [← h, hadd, zero_add, hadd, zero_add]
  · rw [← h, add_right_comm g₀ g₁ g₀, hadd, zero_add,
      add_right_comm (univariateBentDual g₀), hadd, zero_add]
  · rw [← h, add_assoc g₀ g₁ g₁, hadd, add_zero, add_assoc (univariateBentDual g₀), hadd, add_zero]

private lemma isUnivariateBent_delta_of_card_four {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] (hcard : Fintype.card E = 4) (y : E) :
    IsUnivariateBent (fun x : E ↦ if x = y then (1 : ZMod 2) else 0) := by
  have hfin : Module.finrank (ZMod 2) E = 2 := Nat.pow_right_injective (by omega : 1 < 2)
    (by dsimp only; rw [← card_eq_two_pow_finrank, hcard])
  rw [isUnivariateBent_iff]; intro u; rw [univariateWalsh_eq_sum]
  have hterm : ∀ x : E,
      (-1 : ℂ) ^ ((if x = y then (1 : ZMod 2) else 0) + Algebra.trace (ZMod 2) E (u * x)).val =
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val -
          (if x = y then 2 * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * y)).val else 0) := fun x ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [neg_one_pow_zmod2_add_wit, ZMod.val_one]; ring
    · simp [hxy]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hu : u = 0
  · subst hu; simp [hcard, hfin]; norm_num
  · rw [sum_neg_one_pow_trace_mul_eq_zero hu, zero_sub, norm_neg, norm_mul, Complex.norm_ofNat,
      norm_pow, norm_neg, norm_one, one_pow, mul_one, hfin]; norm_num

private lemma isUnivariateBent_one_add_delta_of_card_four {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] (hcard : Fintype.card E = 4) (y : E) :
    IsUnivariateBent (fun x : E ↦ (1 : ZMod 2) + if x = y then 1 else 0) := by
  have hb := isUnivariateBent_delta_of_card_four hcard y
  rw [isUnivariateBent_iff] at hb ⊢; intro u
  have hsum : univariateWalsh (fun x : E ↦ (1 : ZMod 2) + if x = y then 1 else 0) u =
      -univariateWalsh (fun x : E ↦ if x = y then (1 : ZMod 2) else 0) u := by
    rw [univariateWalsh_eq_sum, univariateWalsh_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [add_assoc, neg_one_pow_zmod2_add_wit, ZMod.val_one, pow_one]; ring
  rw [hsum, norm_neg]; exact hb u

private lemma gf4_delta_zero_add_trace {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] (hcard : Fintype.card E = 4) :
    (fun x : E ↦ (if x = 0 then (1 : ZMod 2) else 0) + Algebra.trace (ZMod 2) E x) =
      fun x : E ↦ (1 : ZMod 2) + if x = 1 then 1 else 0 := by
  obtain ⟨ω, h01, h0ω, h0ω1, h1ω, h1ω1, _, htr1, hω, htrω1, _, hmem4⟩ :=
    gf4_four_elements (F := E) hcard
  ext x
  rcases hmem4 x with rfl | rfl | rfl | rfl
  · simp [h01]
  · simp [h01.symm, htr1, CharTwo.add_self_eq_zero]
  · simp [h0ω.symm, h1ω.symm, hω]
  · simp [h0ω1.symm, h1ω1.symm, htrω1]

private lemma not_isUnivariateGbent_at_zero_of_finrank_two {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] (hfin : Module.finrank (ZMod 2) E = 2) {k : ℕ}
    (g : E → ZMod (2 ^ k)) (hne : ‖univariateGenHadamard g 1 0‖ ^ 2 ≠ 4) :
    ¬ IsUnivariateGbent g := by
  intro hgb; rw [isUnivariateGbent_iff] at hgb
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) (hgb 0)
  rw [hfin] at hsq; norm_num at hsq; exact hne hsq

/-- **Erratum 2a (literal `b_{k-1}` typo in Theorem `\label{g-shift}`, line 884)**: on
`E = GaloisField 2 2` and `k = 2`, there exists `a : Fin 2 → E → ZMod 2` such that
`genBoolBitsEquiv a` is nega-`gbent`, whereas the literal line 884 expression
`x ↦ (b₁ x).val + 2 * (b₁ x).val` with `b₁(x) = a₁(x) + σ(1, x)` in both slots is not
univariate `gbent` (at `u = 0`, its transform equals `3 - i` of norm `√10 ≠ 2`). -/
theorem exists_isNegaGbent_not_literal_g_shift :
    ∃ a : Fin 2 → GaloisField 2 2 → ZMod 2,
      IsNegaGbent (genBoolBitsEquiv a) ∧
        ¬ IsUnivariateGbent
          (fun x : GaloisField 2 2 ↦
            ((a 1 x + sigmaBool 1 x).val : ZMod (2 ^ 2)) +
              2 * ((a 1 x + sigmaBool 1 x).val : ZMod (2 ^ 2))) := by
  classical
  let E := GaloisField 2 2
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank (ZMod 2) E = 2 := GaloisField.finrank 2 two_ne_zero
  have hcard : Fintype.card E = 4 := by rw [card_eq_two_pow_finrank, hfin]; norm_num
  obtain ⟨ω, h01, h0ω, h0ω1, _, _, _, _, _, _, hsum_univ, _⟩ := gf4_four_elements (F := E) hcard
  let δ₀ : E → ZMod 2 := fun x ↦ if x = 0 then 1 else 0
  let a : Fin 2 → E → ZMod 2 := ![0, fun x ↦ δ₀ x + sigmaBool 1 x]
  refine ⟨a, ?_, ?_⟩
  · rw [isNegaGbent_iff_isUnivariateGbent_shift (by omega : 2 ≤ 2), negaShiftBits_two]
    have hbits :
        (![fun x ↦ a 0 x + Algebra.trace (ZMod 2) E x,
          fun x ↦ a 1 x + sigmaBool 1 x + a 0 x * Algebra.trace (ZMod 2) E x] :
          Fin 2 → E → ZMod 2) = ![fun x ↦ Algebra.trace (ZMod 2) E x, δ₀] := by
      ext j x; fin_cases j <;> simp [a, add_assoc, CharTwo.add_self_eq_zero]
    rw [hbits]
    refine isUnivariateGbent_two_bits (by rw [hfin]; exact even_two)
      (isUnivariateBent_delta_of_card_four hcard 0) ?_
    rw [gf4_delta_zero_add_trace hcard]; exact isUnivariateBent_one_add_delta_of_card_four hcard 1
  · refine not_isUnivariateGbent_at_zero_of_finrank_two hfin _ ?_
    rw [univariateGenHadamard_eq_sum]
    have hterm : ∀ x : E,
        zetaTwoPow 2 ^ ((1 : ZMod (2 ^ 2)).val *
            (((a 1 x + sigmaBool 1 x).val : ZMod (2 ^ 2)) +
              2 * ((a 1 x + sigmaBool 1 x).val : ZMod (2 ^ 2))).val) *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((0 : E) * x)).val =
        if x = 0 then -Complex.I else 1 := fun x ↦ by
      have ha1 : a 1 x + sigmaBool 1 x = δ₀ x := by simp [a, add_assoc, CharTwo.add_self_eq_zero]
      rw [ha1, zero_mul, map_zero, ZMod.val_zero, pow_zero, mul_one,
        zetaTwoPow_pow_val_mul_val_eq_stdAddChar, one_mul]
      by_cases hx : x = 0
      · subst hx
        rw [ite_eq_left_wit _ rfl,
          show (((δ₀ 0).val : ZMod (2 ^ 2)) + 2 * ((δ₀ 0).val : ZMod (2 ^ 2))) =
            ((3 : ℕ) : ZMod (2 ^ 2)) by simp only [δ₀, ite_true]; decide,
          ← zetaTwoPow_pow_eq_stdAddChar_natCast, zetaTwoPow_two,
          show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Complex.I_sq]; ring
      · rw [ite_eq_right_wit _ hx,
          show (((δ₀ x).val : ZMod (2 ^ 2)) + 2 * ((δ₀ x).val : ZMod (2 ^ 2))) = 0 by simp [δ₀, hx],
          ZMod.stdAddChar.map_zero_eq_one]
    simp_rw [hterm]
    rw [hsum_univ (fun x ↦ if x = 0 then -Complex.I else 1), ite_eq_left_wit _ rfl,
      ite_eq_right_wit _ h01.symm, ite_eq_right_wit _ h0ω.symm, ite_eq_right_wit _ h0ω1.symm,
      show -Complex.I + 1 + 1 + 1 = (3 : ℝ) + (-1 : ℝ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    norm_num

/-- **Erratum 2b (missing base-`2` carry in Theorem `\label{g-shift}`, line 885)**: on
`E = GaloisField 2 2` and `k = 2`, there exists `a : Fin 2 → E → ZMod 2` such that
`genBoolBitsEquiv a` is nega-`gbent`, whereas the carryless shifted function
`genBoolBitsEquiv ![a 0 + Tr, a 1 + σ(1, ·)]` (omitting `a 0 * Tr` in bit `1`) is not univariate
`gbent` (at `u = 0`, its transform equals `2 + 2 i` of norm `√8 ≠ 2`). -/
theorem exists_isNegaGbent_not_carryless_g_shift :
    ∃ a : Fin 2 → GaloisField 2 2 → ZMod 2,
      IsNegaGbent (genBoolBitsEquiv a) ∧
        ¬ IsUnivariateGbent
          (genBoolBitsEquiv
            ![fun x ↦ a 0 x + Algebra.trace (ZMod 2) (GaloisField 2 2) x,
              fun x ↦ a 1 x + sigmaBool 1 x]) := by
  classical
  let E := GaloisField 2 2
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank (ZMod 2) E = 2 := GaloisField.finrank 2 two_ne_zero
  have hcard : Fintype.card E = 4 := by rw [card_eq_two_pow_finrank, hfin]; norm_num
  obtain ⟨ω, h01, h0ω, h0ω1, h1ω, h1ω1, hω_ω1, htr1, hω, htrω1, hsum_univ, hmem4⟩ :=
    gf4_four_elements (F := E) hcard
  let δ₀ : E → ZMod 2 := fun x ↦ if x = 0 then 1 else 0
  let δ₁ : E → ZMod 2 := fun x ↦ if x = 1 then 1 else 0
  let δω : E → ZMod 2 := fun x ↦ if x = ω then 1 else 0
  let a : Fin 2 → E → ZMod 2 := ![fun x ↦ δ₀ x + δω x, sigmaBool 1]
  have hδ₀_tr := congrFun (gf4_delta_zero_add_trace hcard)
  refine ⟨a, ?_, ?_⟩
  · rw [isNegaGbent_iff_isUnivariateGbent_shift (by omega : 2 ≤ 2), negaShiftBits_two]
    have hbits :
        (![fun x ↦ a 0 x + Algebra.trace (ZMod 2) E x,
          fun x ↦ a 1 x + sigmaBool 1 x + a 0 x * Algebra.trace (ZMod 2) E x] :
          Fin 2 → E → ZMod 2) = ![fun x ↦ (1 : ZMod 2) + δ₁ x + δω x, δω] := by
      ext j x; fin_cases j
      · change (δ₀ x + δω x) + Algebra.trace (ZMod 2) E x = (1 : ZMod 2) + δ₁ x + δω x
        rw [add_right_comm, hδ₀_tr x]
      · change sigmaBool 1 x + sigmaBool 1 x + (δ₀ x + δω x) * Algebra.trace (ZMod 2) E x = δω x
        rw [CharTwo.add_self_eq_zero, zero_add]
        rcases hmem4 x with rfl | rfl | rfl | rfl
        · simp [δ₀, δω, h0ω]
        · simp [δ₀, δω, h1ω, htr1]
        · simp [δ₀, δω, h0ω.symm, hω]
        · simp [δ₀, δω, h0ω1.symm, htrω1]
    rw [hbits]
    have hsum_eq : (fun x : E ↦ δω x + ((1 : ZMod 2) + δ₁ x + δω x)) =
        fun x : E ↦ (1 : ZMod 2) + δ₁ x :=
      funext fun x ↦ by rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    refine isUnivariateGbent_two_bits (by rw [hfin]; exact even_two)
      (isUnivariateBent_delta_of_card_four hcard ω) ?_
    rw [hsum_eq]; exact isUnivariateBent_one_add_delta_of_card_four hcard 1
  · refine not_isUnivariateGbent_at_zero_of_finrank_two hfin _ ?_
    have hb_eq :
        (![fun x ↦ a 0 x + Algebra.trace (ZMod 2) E x,
          fun x ↦ a 1 x + sigmaBool 1 x] : Fin 2 → E → ZMod 2) =
          ![fun x ↦ (1 : ZMod 2) + δ₁ x + δω x, 0] := by
      ext j x; fin_cases j
      · change (δ₀ x + δω x) + Algebra.trace (ZMod 2) E x = _
        rw [add_right_comm, hδ₀_tr x]; simp [δ₁]
      · simp [a, CharTwo.add_self_eq_zero]
    rw [hb_eq, univariateGenHadamard_eq_sum]
    have hterm_eq : ∀ x : E,
        zetaTwoPow 2 ^ ((1 : ZMod (2 ^ 2)).val *
            (genBoolBitsEquiv ![fun x ↦ (1 : ZMod 2) + δ₁ x + δω x, 0] x).val) *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((0 : E) * x)).val =
        Complex.I ^ ((1 : ZMod 2) + δ₁ x + δω x).val := fun x ↦ by
      have hval : (genBoolBitsEquiv ![fun x ↦ (1 : ZMod 2) + δ₁ x + δω x, 0] x).val =
          ((1 : ZMod 2) + δ₁ x + δω x).val := by
        rw [genBoolBitsEquiv_apply, val_zmodTwoPowFromBits, Fin.sum_univ_two]; simp
      rw [zero_mul, map_zero, ZMod.val_zero, pow_zero, mul_one,
        val_one_zmod_two_pow_wit (by omega), one_mul, hval, zetaTwoPow_two]
    simp_rw [hterm_eq]
    rw [hsum_univ (fun x ↦ Complex.I ^ ((1 : ZMod 2) + δ₁ x + δω x).val)]
    simp only [δ₁, δω, ite_eq_right_wit _ h01, ite_eq_right_wit _ h0ω, ite_eq_left_wit _ rfl,
      ite_eq_right_wit _ h1ω, ite_eq_right_wit _ h1ω.symm, ite_eq_right_wit _ h1ω1.symm,
      ite_eq_right_wit _ hω_ω1.symm, add_zero, CharTwo.add_self_eq_zero,
      ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rw [show Complex.I + 1 + 1 + Complex.I = (2 : ℝ) + (2 : ℝ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    norm_num

end Erratum2GF4

/-! ### 2. `GaloisField 2 4` Witnesses and Erratum 2c -/

section GF16Witnesses

private noncomputable def gf4Subfield : IntermediateField (ZMod 2) (GaloisField 2 4) :=
  IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 4) 2

private lemma finrank_gf4Subfield : Module.finrank (ZMod 2) gf4Subfield = 2 :=
  IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 4)
    (by rw [GaloisField.finrank 2 (by decide : 4 ≠ 0)]; decide)

private lemma card_gf4Subfield : Nat.card gf4Subfield = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_gf4Subfield, Nat.card_zmod]; norm_num

private lemma finrank_gf16_over_gf4 : Module.finrank gf4Subfield (GaloisField 2 4) = 2 := by
  have hmul := Module.finrank_mul_finrank (ZMod 2) gf4Subfield (GaloisField 2 4)
  rw [finrank_gf4Subfield, GaloisField.finrank 2 (by decide : 4 ≠ 0)] at hmul; omega

private lemma exists_gf16_bivariate_equiv :
    ∃ (e : (gf4Subfield × gf4Subfield) ≃ GaloisField 2 4),
      (∀ p : gf4Subfield × gf4Subfield,
        Algebra.trace (ZMod 2) (GaloisField 2 4) (e p) =
          Algebra.trace (ZMod 2) gf4Subfield p.2) ∧
      (∀ g : gf4Subfield × gf4Subfield → ZMod 2,
        IsUnivariateBent (g ∘ e.symm) ↔ IsBivariateBent g) := by
  classical
  let K := gf4Subfield; let E := GaloisField 2 4
  let _ : Fintype K := Fintype.ofFinite K; let _ : Fintype E := Fintype.ofFinite E
  let _ : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  let _ : Module.Finite K E := Module.Finite.of_finite
  have hcharK : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have htrace_alg : ∀ c : K, Algebra.trace K E (algebraMap K E c) = 0 := fun c ↦ by
    rw [Algebra.trace_algebraMap, finrank_gf16_over_gf4, nsmul_eq_mul,
      CharP.cast_eq_zero K 2, zero_mul]
  obtain ⟨γ, hγ⟩ := FiniteField.trace_surjective (K := K) (L := E) 1
  have htrace_smul : ∀ (c : K) (z : E),
      Algebra.trace K E (algebraMap K E c * z) = c * Algebra.trace K E z := fun c z ↦ by
    rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  let toE : K × K → E := fun p ↦ algebraMap K E p.1 + algebraMap K E p.2 * γ
  have htoE_inj : Function.Injective toE := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    have hdiff : algebraMap K E (x₁ - x₂) + algebraMap K E (y₁ - y₂) * γ = 0 := by
      simp only [toE] at heq; rw [map_sub, map_sub, sub_mul]; linear_combination heq
    have hy : y₁ = y₂ := sub_eq_zero.mp (by
      have h := congrArg (Algebra.trace K E) hdiff
      rwa [map_add, htrace_alg, htrace_smul, hγ, mul_one, zero_add, map_zero] at h)
    subst hy; rw [sub_self, map_zero, zero_mul, add_zero] at hdiff
    exact Prod.ext (sub_eq_zero.mp ((algebraMap K E).injective hdiff)) rfl
  have hcard : Fintype.card (K × K) = Fintype.card E := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, card_gf4Subfield,
      card_eq_two_pow_finrank, GaloisField.finrank 2 (by decide : 4 ≠ 0)]; norm_num
  let e : K × K ≃ E :=
    Equiv.ofBijective toE ((Fintype.bijective_iff_injective_and_card toE).mpr ⟨htoE_inj, hcard⟩)
  let τ : K := Algebra.trace K E (γ ^ 2)
  have htr_prod : ∀ u x : K × K,
      Algebra.trace (ZMod 2) E (e u * e x) =
        Algebra.trace (ZMod 2) K (u.2 * x.1 + (u.1 + u.2 * τ) * x.2) := by
    rintro ⟨u₁, u₂⟩ ⟨x₁, x₂⟩
    rw [← Algebra.trace_trace (R := ZMod 2) (S := K) (T := E)]; congr 1
    have hexp : toE (u₁, u₂) * toE (x₁, x₂) =
        algebraMap K E (u₁ * x₁) + algebraMap K E (u₁ * x₂ + u₂ * x₁) * γ +
          algebraMap K E (u₂ * x₂) * γ ^ 2 := by simp only [toE, map_mul, map_add]; ring
    change Algebra.trace K E (toE (u₁, u₂) * toE (x₁, x₂)) = _
    rw [hexp, map_add, map_add, htrace_alg, htrace_smul, htrace_smul, hγ]; dsimp only [τ]; ring
  have htr_single : ∀ p : K × K,
      Algebra.trace (ZMod 2) E (e p) = Algebra.trace (ZMod 2) K p.2 := fun p ↦ by
    have h := htr_prod (1, 0) p; rw [show e (1, 0) = 1 by simp [e, toE], one_mul] at h
    simpa using h
  let eDual : K × K ≃ K × K :=
    { toFun := fun u ↦ (u.2, u.1 + u.2 * τ)
      invFun := fun v ↦ (v.2 + v.1 * τ, v.1)
      left_inv := fun ⟨u₁, u₂⟩ ↦ Prod.ext (by simp [add_assoc, CharTwo.add_self_eq_zero]) rfl
      right_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext rfl (by simp [add_assoc, CharTwo.add_self_eq_zero]) }
  have hfin_eq : (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) =
      (2 : ℝ) ^ Module.finrank (ZMod 2) K := by
    rw [GaloisField.finrank 2 (by decide : 4 ≠ 0), finrank_gf4Subfield]; norm_num
  refine ⟨e, htr_single, fun g ↦ ?_⟩
  rw [isUnivariateBent_iff, isBivariateBent_iff, hfin_eq]
  have hwalsh : ∀ u : K × K,
      univariateWalsh (g ∘ e.symm) (e u) = bivariateWalsh g (eDual u) := fun u ↦ by
    rw [univariateWalsh_eq_sum, bivariateWalsh_eq_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [Function.comp_apply, e.symm_apply_apply, htr_prod u p]; rfl
  refine ⟨fun h v ↦ ?_, fun h b ↦ ?_⟩
  · have hb := h (e (eDual.symm v)); rwa [hwalsh, eDual.apply_symm_apply] at hb
  · have hu := h (eDual (e.symm b)); rwa [← hwalsh, e.apply_symm_apply] at hu

private lemma isUnivariateZ2kBent_two_bits {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hn : Even (Module.finrank (ZMod 2) E)) {b₀ b₁ : E → ZMod 2}
    (hb₀ : IsUnivariateBent b₀) (hb₁ : IsUnivariateBent b₁)
    (hb₀₁ : IsUnivariateBent (fun x ↦ b₁ x + b₀ x)) :
    IsUnivariateZ2kBent (genBoolBitsEquiv ![b₀, b₁]) := by
  rw [isUnivariateZ2kBent_iff_gbent_and_sub (by omega : 1 ≤ 2)]
  refine ⟨isUnivariateGbent_two_bits hn hb₁ hb₀₁, ?_⟩
  have hsub : (fun x ↦ ((genBoolBitsEquiv ![b₀, b₁] x).val : ZMod (2 ^ (2 - 1)))) = b₀ :=
    funext fun x ↦ by
      rw [genBoolBitsEquiv_apply, val_zmodTwoPowFromBits, Fin.sum_univ_two]
      simp [show (2 : ZMod (2 ^ (2 - 1))) = 0 by decide]
  rw [hsub, isUnivariateZ2kBent_iff]; rw [isUnivariateBent_iff] at hb₀
  intro c hc u
  have hc1 : c = 1 := (zmod2_cases_wit c).resolve_left hc; subst hc1
  let _ := Fintype.ofFinite E
  have hsum : univariateGenHadamard (k := 1) b₀ 1 u = univariateWalsh b₀ u := by
    rw [univariateGenHadamard_eq_sum, univariateWalsh_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [val_one_zmod_two_pow_wit (by omega), one_mul, zetaTwoPow_one,
        ← neg_one_pow_zmod2_add_wit]
  rw [hsum]; exact hb₀ u

private lemma exists_gf16_mm_bits {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcardK : Fintype.card K = 4) (e : K × K ≃ GaloisField 2 4)
    (hbent_iff : ∀ g : K × K → ZMod 2, IsUnivariateBent (g ∘ e.symm) ↔ IsBivariateBent g) :
    ∃ (ω : K) (b₀ b₁ : GaloisField 2 4 → ZMod 2),
      (0 : K) ≠ ω ∧ (1 : K) ≠ ω ∧
      Algebra.trace (ZMod 2) K ω = 1 ∧ Algebra.trace (ZMod 2) K 1 = 0 ∧
      (∀ g : K → ℂ, ∑ y : K, g y = g 0 + g 1 + g ω + g (ω + 1)) ∧
      (∀ p, b₀ (e p) = Algebra.trace (ZMod 2) K (p.1 * p.2)) ∧
      (∀ p, b₁ (e p) = Algebra.trace (ZMod 2) K (p.1 * (ω * p.2))) ∧
      IsUnivariateZ2kBent (genBoolBitsEquiv ![b₀, b₁]) := by
  classical
  have hcharK : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  obtain ⟨ω, _, h0ω, h0ω1, h1ω, _, _, htr1, hω, _, hsum_univ, _⟩ :=
    gf4_four_elements (F := K) hcardK
  let π₁ : Equiv.Perm K := Equiv.mulLeft₀ ω h0ω.symm
  let π₂ : Equiv.Perm K := Equiv.mulLeft₀ (ω + 1) h0ω1.symm
  let b₀ : GaloisField 2 4 → ZMod 2 :=
    (fun p : K × K ↦ Algebra.trace (ZMod 2) K (p.1 * p.2)) ∘ e.symm
  let b₁ : GaloisField 2 4 → ZMod 2 :=
    (fun p : K × K ↦ Algebra.trace (ZMod 2) K (p.1 * π₁ p.2)) ∘ e.symm
  have hb₀ : IsUnivariateBent b₀ :=
    (hbent_iff _).mpr (by simpa using isBivariateBent_maioranaMcFarland (Equiv.refl K) 0)
  have hb₁ : IsUnivariateBent b₁ :=
    (hbent_iff _).mpr (by simpa using isBivariateBent_maioranaMcFarland π₁ 0)
  have hb₀₁ : IsUnivariateBent (fun x ↦ b₁ x + b₀ x) := by
    have heq : (fun x ↦ b₁ x + b₀ x) =
        (fun p : K × K ↦ Algebra.trace (ZMod 2) K (p.1 * π₂ p.2)) ∘ e.symm := funext fun x ↦ by
      simp only [b₀, b₁, π₁, π₂, Function.comp_apply, Equiv.mulLeft₀_apply, ← map_add]
      congr 1; ring
    rw [heq, hbent_iff]; simpa using isBivariateBent_maioranaMcFarland π₂ 0
  have hfinE : Even (Module.finrank (ZMod 2) (GaloisField 2 4)) := by
    rw [GaloisField.finrank 2 (by decide : 4 ≠ 0)]; exact ⟨2, rfl⟩
  exact ⟨ω, b₀, b₁, h0ω, h1ω, hω, htr1, hsum_univ,
    fun p ↦ by simp only [b₀, Function.comp_apply, e.symm_apply_apply],
    fun p ↦ by simp only [b₁, π₁, Function.comp_apply, e.symm_apply_apply, Equiv.mulLeft₀_apply],
    isUnivariateZ2kBent_two_bits hfinE hb₀ hb₁ hb₀₁⟩

/-- **Non-vacuity of Theorem `\label{k-shift}`**: for `k = 2` on `E = GaloisField 2 4`, there
exists a nega-`ℤ_4`-bent function `f : GaloisField 2 4 → ZMod (2 ^ 2)`. -/
theorem exists_isNegaZ2kBent_galoisField_two_four :
    ∃ f : GaloisField 2 4 → ZMod (2 ^ 2), IsNegaZ2kBent f := by
  let _ : Fintype gf4Subfield := Fintype.ofFinite gf4Subfield
  obtain ⟨e, _, hbent_iff⟩ := exists_gf16_bivariate_equiv
  obtain ⟨_, b₀, b₁, _, _, _, _, _, _, _, hg⟩ := exists_gf16_mm_bits
    (by rw [← Nat.card_eq_fintype_card]; exact card_gf4Subfield) e hbent_iff
  let f : GaloisField 2 4 → ZMod (2 ^ 2) := fun x ↦
    genBoolBitsEquiv ![b₀, b₁] x -
      ((2 ^ (2 - 2) : ZMod (2 ^ 2)) *
          ((Algebra.trace (ZMod 2) (GaloisField 2 4) x).val : ZMod (2 ^ 2)) +
        (2 ^ (2 - 1) : ZMod (2 ^ 2)) * ((sigmaBool 1 x).val : ZMod (2 ^ 2)))
  refine ⟨f, ?_⟩
  rw [isNegaZ2kBent_iff_isUnivariateZ2kBent_negaShift (by omega : 2 ≤ 2),
    show negaShift f = genBoolBitsEquiv ![b₀, b₁] from
      funext fun x ↦ by simp only [negaShift_apply, f]; ring]
  exact hg

/-- **Erratum 2c (missing base-`2` carry in Theorem `\label{k-shift}` and Lemma `\label{123}`)**:
on `E = GaloisField 2 4` and `k = 2`, there exists `a : Fin 2 → E → ZMod 2` such that the
carryless shifted function `genBoolBitsEquiv ![a 0 + Tr, a 1 + σ(1, ·)]` is univariate
`ℤ_4`-bent, whereas `genBoolBitsEquiv a` is not nega-`ℤ_4`-bent (nor even nega-`gbent`). -/
theorem exists_not_isNegaZ2kBent_of_carryless_k_shift :
    ∃ a : Fin 2 → GaloisField 2 4 → ZMod 2,
      IsUnivariateZ2kBent
          (genBoolBitsEquiv
            ![fun x ↦ a 0 x + Algebra.trace (ZMod 2) (GaloisField 2 4) x,
              fun x ↦ a 1 x + sigmaBool 1 x]) ∧
        ¬ IsNegaZ2kBent (genBoolBitsEquiv a) := by
  classical
  let K := gf4Subfield; let E := GaloisField 2 4
  let _ : Fintype K := Fintype.ofFinite K
  have hcharK : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  obtain ⟨e, htr_single, hbent_iff⟩ := exists_gf16_bivariate_equiv
  obtain ⟨ω, b₀, b₁, h0ω, h1ω, hω, htr1, hsum_univ, hb₀_e, hb₁_e, _⟩ :=
    exists_gf16_mm_bits (by rw [← Nat.card_eq_fintype_card]; exact card_gf4Subfield) e hbent_iff
  let a : Fin 2 → E → ZMod 2 :=
    ![fun x ↦ b₀ x + Algebra.trace (ZMod 2) E x, fun x ↦ b₁ x + sigmaBool 1 x]
  refine ⟨a, ?_, ?_⟩
  · have hcarryless :
        (![fun x ↦ a 0 x + Algebra.trace (ZMod 2) E x,
          fun x ↦ a 1 x + sigmaBool 1 x] : Fin 2 → E → ZMod 2) = ![b₀, b₁] := by
      ext j x; fin_cases j <;> simp [a, add_assoc, CharTwo.add_self_eq_zero]
    rwa [hcarryless]
  · intro hbent
    have hgb : IsUnivariateGbent (genBoolBitsEquiv (negaShiftBits a)) :=
      (isNegaGbent_iff_isUnivariateGbent_shift (by omega : 2 ≤ 2) a).mp
        (hbent.isNegaGbent (by omega))
    have hbits : negaShiftBits a =
        ![b₀, fun x ↦ b₁ x + b₀ x * Algebra.trace (ZMod 2) E x + Algebra.trace (ZMod 2) E x] := by
      rw [negaShiftBits_two]; ext j x; fin_cases j
      · simp [a, add_assoc, CharTwo.add_self_eq_zero]
      · change (b₁ x + sigmaBool 1 x) + sigmaBool 1 x +
            (b₀ x + Algebra.trace (ZMod 2) E x) * Algebra.trace (ZMod 2) E x = _
        rcases zmod2_cases_wit (Algebra.trace (ZMod 2) E x) with ht | ht <;>
          simp [ht, add_assoc, CharTwo.add_self_eq_zero]
    rw [hbits] at hgb
    let g₀ : Fin 2 → E → ZMod 2 := ![b₀, fun y ↦ b₁ y + b₀ y * Algebra.trace (ZMod 2) E y]
    have htop_eq :
        (fun j x ↦ if j.val = 2 - 1 then g₀ j x + Algebra.trace (ZMod 2) E x else g₀ j x) =
          ![b₀, fun x ↦ b₁ x + b₀ x * Algebra.trace (ZMod 2) E x + Algebra.trace (ZMod 2) E x] := by
      ext j x; fin_cases j <;> simp [g₀]
    rw [← htop_eq, isUnivariateGbent_genBoolBitsEquiv_add_top_trace_iff (by omega)] at hgb
    have hfinE : Even (Module.finrank (ZMod 2) E) := by
      rw [GaloisField.finrank 2 (by decide : 4 ≠ 0)]; exact ⟨2, rfl⟩
    have htop_bent : IsUnivariateBent (fun x ↦ b₁ x + b₀ x * Algebra.trace (ZMod 2) E x) :=
      (isUnivariateGbent_iff_dual_add hfinE (by omega : 1 ≤ 2) g₀).mp hgb |>.1 _
        ((mem_bitAffineSpace_iff (by omega : 1 ≤ 2)).mpr ⟨0, by ext x; simp [g₀]⟩)
    let φ : K → K := fun y ↦ ω * y + Algebra.trace (ZMod 2) K y • y
    have hcomp_eq : (fun x ↦ b₁ x + b₀ x * Algebra.trace (ZMod 2) E x) =
        (fun p : K × K ↦ Algebra.trace (ZMod 2) K (p.1 * φ p.2)) ∘ e.symm := by
      ext x; conv_lhs => rw [← e.apply_symm_apply x]
      simp only [Function.comp_apply, hb₀_e, hb₁_e, φ, mul_add]
      rw [htr_single (e.symm x), map_add]; congr 1
      rw [mul_comm (Algebra.trace (ZMod 2) K ((e.symm x).1 * (e.symm x).2)) _,
        ← smul_eq_mul, ← LinearMap.map_smul, ← mul_smul_comm]
    rw [hcomp_eq, hbent_iff, isBivariateBent_iff] at htop_bent
    have hω_sq : ω + ω ^ 2 = 1 := by
      have hsum := algebraMap_trace_eq_sum_pow_two ω
      rw [hω, map_one, finrank_gf4Subfield, Fin.sum_univ_two] at hsum; simpa using hsum.symm
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = ω := by dsimp only [φ]; rw [mul_one, htr1, zero_smul, add_zero]
    have hφω : φ ω = 1 := by dsimp only [φ]; rw [hω, one_smul]; linear_combination hω_sq
    have hφω1 : φ (ω + 1) = ω := by
      dsimp only [φ]; rw [map_add, hω, htr1, add_zero, one_smul]
      linear_combination hω_sq + CharP.cast_eq_zero K 2
    have h4 : (Fintype.card K : ℂ) = 4 := by
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast card_gf4Subfield
    set inner : K → ℂ := fun y ↦ ∑ x : K,
      (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K (x * φ y) +
        Algebra.trace (ZMod 2) K (ω * x + 0 * y)).val
    have hinner : ∀ y : K, inner y = if φ y + ω = 0 then (4 : ℂ) else 0 := fun y ↦ by
      have hsum : inner y =
          ∑ x : K, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K ((φ y + ω) * x)).val :=
        Finset.sum_congr rfl fun x _ ↦ by
          congr 2; rw [zero_mul, add_zero, ← map_add, add_mul, mul_comm x (φ y)]
      rw [hsum]
      by_cases hy : φ y + ω = 0
      · rw [hy, ite_eq_left_wit _ rfl]; simp [h4]
      · rw [ite_eq_right_wit _ hy]; exact sum_neg_one_pow_trace_mul_eq_zero hy
    have h1ω_ne : (1 : K) + ω ≠ 0 := fun h ↦ h1ω (CharTwo.add_eq_zero.mp h)
    have hw := htop_bent (ω, 0)
    rw [bivariateWalsh_eq_sum, Fintype.sum_prod_type_right] at hw
    change ‖∑ y : K, inner y‖ = _ at hw
    rw [hsum_univ inner, hinner 0, hinner 1, hinner ω, hinner (ω + 1),
      hφ0, zero_add, hφ1, CharTwo.add_self_eq_zero, hφω, hφω1, CharTwo.add_self_eq_zero,
      ite_eq_right_wit _ h0ω.symm, ite_eq_left_wit _ rfl, ite_eq_right_wit _ h1ω_ne,
      finrank_gf4Subfield] at hw
    norm_num at hw

end GF16Witnesses

/-- Concrete odd-dimension contrast for `k = 1`: on `GaloisField 2 3` (`[E : 𝔽₂] = 3` is odd),
there exists a nega-`ℤ_{2^1}`-bent function `GaloisField 2 3 → ZMod (2 ^ 1)`. -/
theorem exists_isNegaZ2kBent_one_galoisField_two_three :
    Odd (Module.finrank (ZMod 2) (GaloisField 2 3)) ∧
      ∃ f : GaloisField 2 3 → ZMod (2 ^ 1), IsNegaZ2kBent f := by
  refine ⟨?_, 0, isNegaZ2kBent_one_zero⟩
  rw [GaloisField.finrank 2 (by decide : 3 ≠ 0)]; decide

end Papers.arxiv_2402_05677
