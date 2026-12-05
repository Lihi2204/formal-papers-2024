module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias C. Relyea, "The Quadratic and Cubic
   Characters of 2", arXiv:2410.21646, https://arxiv.org/abs/2410.21646, DOI:
   https://doi.org/10.1080/0025570X.2025.2574223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.EisensteinInteger
public import Papers.arxiv_2410_21646.QuadraticCharacter
public import Papers.arxiv_2410_21646.GaussJacobiSums

import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic

/-!
# Counterexample Witnesses for Statement Discrepancies

This module records genuine-carrier counterexample witnesses and explicit evaluations for seven
statement and proof-step discrepancies in Matias C. Relyea, *The Quadratic and Cubic Characters of
2*, `arXiv:2410.21646` (published in *Mathematics Magazine*, DOI
`10.1080/0025570X.2025.2574223`), verified under standard Lean axioms.

All witnesses are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`legendreSym`, `MulChar`, `ZMod`, `𝓞 (CyclotomicField 3 ℚ)`, `Ideal.powerResidueSymbolIdeal`,
`TauCeti.IsPrimaryEisenstein`, `eisensteinIntEquiv`, `conj`, `Associated`, `Int.ModEq`, and
`Nat.Prime`).

## Main declarations

* `quadratic_reciprocity_counterexample_equal_odd_prime`,
  `quadratic_reciprocity_counterexample_equal_primes`,
  `not_forall_odd_primes_quadratic_reciprocity_without_ne`: omitting `p ≠ q` in Quadratic
  Reciprocity gives `0` on the left-hand side and `±1` on the right-hand side whenever `q = p`.
* `mulChar_zmod_five_pow_three_eq_one_of_commRing`, `mulChar_zmod_five_pow_three_eq_one`,
  `powerResidueSymbolIdeal_mod_five_jacobi_eval`: every multiplicative character `χ` on `ZMod 5`
  with `χ ^ 3 = 1` equals `1`, and for the inert primary prime `5` in `𝓞 (CyclotomicField 3 ℚ)`
  the cubic residue symbol `Ideal.powerResidueSymbolIdeal (Ideal.span {5}) 3` equals `1` on
  `{1, 2, 3, 4}` with Jacobi-type sum `-1 ≠ 2ω`.
* `eight_add_six_omega_not_prime`, `seven_add_three_omega_not_isPrimaryEisenstein`:
  `8 + 6ω = 2(4 + 3ω)` satisfies `TauCeti.IsPrimaryEisenstein (8 + 6 * ω)` (`8 + 6ω ≡ -1 (mod 3)`)
  yet is composite (`¬Prime (8 + 6 * ω)`), while `7 + 3ω` has `7 ≡ 1 (mod 3)`
  (`¬TauCeti.IsPrimaryEisenstein (7 + 3 * ω)`) and is a prime satisfying the symmetric
  `±1 (mod 3)` primary condition.
* `lemma_nineteen_counterexample_nonprimary_unsolvable`,
  `lemma_nineteen_counterexample_nonprimary_solvable`,
  `lemma_nineteen_counterexample_primary_two`: witnesses showing both symmetric primaryness
  (`TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)`) and `Algebra.norm ℤ π ≠ 4`
  are required in `x ^ 3 ≡ 2 (mod π) ↔ π ≡ 1 (mod 2)`.
* `split_prime_not_associated_prime_and_no_associated_mul_eq`,
  `split_prime_seven_not_associated_witness`: for any split Eisenstein prime `π` of rational prime
  norm `p ≠ 3`, `π` is not associate to `p` and no associate `π'` of `π` satisfies `π * π' = p`
  (the factor `π'` with `π * π' = p` is the Galois conjugate `conj K π`).
* `example_twenty_nine_solvable_despite_no_representation`: for the prime `29 ≡ 2 (mod 3)`, no
  integers `A, B` satisfy `29 = A ^ 2 + 27 * B ^ 2`, yet `26 ^ 3 ≡ 2 (mod 29)`.
* `not_exists_cube_congr_two_mod_seven_and_thirty_seven`,
  `example_two_hundred_fifty_nine_unsolvable_composite`: for composite `259 = 7 * 37`, although
  `259 ≡ 1 (mod 3)` and `259 = 4 ^ 2 + 27 * 3 ^ 2`, `x ^ 3 ≡ 2 (mod 259)` is unsolvable.

## Source correspondence

* `main.tex`, lines 550–555 (`\label{the law of quadratic reciprocity}`):
  `quadratic_reciprocity_counterexample_equal_odd_prime`,
  `quadratic_reciprocity_counterexample_equal_primes`,
  `not_forall_odd_primes_quadratic_reciprocity_without_ne`.
* `main.tex`, lines 977–984 (Example 5, `\label{Example: computation of jacobi sum}`):
  `mulChar_zmod_five_pow_three_eq_one_of_commRing`, `mulChar_zmod_five_pow_three_eq_one`,
  `powerResidueSymbolIdeal_mod_five_jacobi_eval`.
* `main.tex`, lines 997–999 (Example 6):
  `eight_add_six_omega_not_prime`, `seven_add_three_omega_not_isPrimaryEisenstein`.
* `main.tex`, lines 1076–1085 (Lemma 19,
  `\label{Lemma: pi=1 mod 2 for x^3=2 mod pi to be solvable}`):
  `lemma_nineteen_counterexample_nonprimary_unsolvable`,
  `lemma_nineteen_counterexample_nonprimary_solvable`,
  `lemma_nineteen_counterexample_primary_two`.
* `main.tex`, lines 1091 and 1105 (proof of `\label{Theorem: MAIN THEOREM}`):
  `split_prime_not_associated_prime_and_no_associated_mul_eq`,
  `split_prime_seven_not_associated_witness`.
* `main.tex`, lines 1109–1111 (Example 9, modulus `29`):
  `example_twenty_nine_solvable_despite_no_representation`.
* `main.tex`, lines 1112–1114 (Example 10, modulus `259`):
  `not_exists_cube_congr_two_mod_seven_and_thirty_seven`,
  `example_two_hundred_fifty_nine_unsolvable_composite`.
-/

public section

namespace Papers.arxiv_2410_21646

open scoped NumberField
open IsCyclotomicExtension.Rat.Three

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Equal-prime boundary in Quadratic Reciprocity -/

/-- For every odd prime `p`, evaluating the Quadratic Reciprocity formula at equal primes `q = p`
yields `legendreSym p p * legendreSym p p = 0`, whereas the sign power
`(-1) ^ (((p - 1) / 2) * ((p - 1) / 2))` equals `1` if `p % 4 = 1` and `-1` if `p % 4 = 3`, so the
two sides are never equal. -/
theorem quadratic_reciprocity_counterexample_equal_odd_prime {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    2 ∣ p - 1 ∧ legendreSym p p * legendreSym p p = 0 ∧
      (-1 : ℤ) ^ ((p - 1) / 2 * ((p - 1) / 2)) = (if p % 4 = 1 then 1 else -1) ∧
      legendreSym p p * legendreSym p p ≠ (-1 : ℤ) ^ ((p - 1) / 2 * ((p - 1) / 2)) := by
  have hdvd : 2 ∣ p - 1 := two_dvd_sub_one_of_prime_ne_two hp2
  have hlhs : legendreSym p p * legendreSym p p = 0 := by
    rw [(legendreSym_eq_zero_iff_dvd (p := p) p).mpr dvd_rfl, zero_mul]
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hrhs : (-1 : ℤ) ^ ((p - 1) / 2 * ((p - 1) / 2)) = if p % 4 = 1 then 1 else -1 := by
    set m := p / 4
    have hm : p = 4 * m + p % 4 := (Nat.div_add_mod p 4).symm
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · rw [show (p - 1) / 2 = 2 * m by omega, show 2 * m * (2 * m) = 2 * (2 * m * m) by ring,
        pow_mul]; simp [h1]
    · rw [show (p - 1) / 2 = 2 * m + 1 by omega,
        show (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 by ring, pow_add, pow_mul]
      simp [h3]
  refine ⟨hdvd, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; split_ifs <;> decide

/-- Counterexample witness at `p = q = 3` showing that Quadratic Reciprocity requires the
distinctness hypothesis `p ≠ q`: `(3 / 3) * (3 / 3) = 0 ≠ -1 = (-1) ^ (((3 - 1) / 2) ^ 2)`. -/
theorem quadratic_reciprocity_counterexample_equal_primes :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧
      legendreSym 3 3 * legendreSym 3 3 ≠ (-1 : ℤ) ^ ((3 - 1) / 2 * ((3 - 1) / 2)) :=
  ⟨by decide, by decide,
    (quadratic_reciprocity_counterexample_equal_odd_prime (p := 3) (by decide)).2.2.2⟩

/-- Without the distinctness hypothesis `p ≠ q`, the universal Quadratic Reciprocity identity over
all pairs of odd primes `p, q` does not hold. -/
theorem not_forall_odd_primes_quadratic_reciprocity_without_ne :
    ¬∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ 2 → q ≠ 2 →
      legendreSym q p * legendreSym p q = (-1 : ℤ) ^ ((p - 1) / 2 * ((q - 1) / 2)) := fun hall ↦
  quadratic_reciprocity_counterexample_equal_primes.2.2 (hall 3 3 (by decide) (by decide))

/-! ### Cubic multiplicative characters and cubic residue Jacobi sum over `𝔽_5` -/

/-- Over `ZMod 5`, every multiplicative character `χ : MulChar (ZMod 5) R` into a commutative
ring `R` satisfying `χ ^ 3 = 1` equals the trivial character `1`, because `(ZMod 5)ˣ` has order
`4` coprime to `3`. -/
theorem mulChar_zmod_five_pow_three_eq_one_of_commRing {R : Type*} [CommRing R]
    {χ : MulChar (ZMod 5) R} (hχ : χ ^ 3 = 1) : χ = 1 := by
  ext x
  have hx4 : (x : ZMod 5) ^ 4 = 1 := zmod_pow_sub_one_eq_one x.ne_zero
  have hχ3 : χ x ^ 3 = 1 := by
    have h1 : (χ ^ 3) (x : ZMod 5) = (1 : MulChar (ZMod 5) R) x := by rw [hχ]
    rwa [MulChar.pow_apply_coe, MulChar.one_apply x.isUnit] at h1
  calc
    χ x = 1 * χ x := (one_mul _).symm
    _ = χ x ^ 3 * χ x := by rw [hχ3]
    _ = χ x ^ 4 := (pow_succ (χ x) 3).symm
    _ = χ ((x : ZMod 5) ^ 4) := (map_pow χ (x : ZMod 5) 4).symm
    _ = χ 1 := by rw [hx4]
    _ = 1 := map_one χ
    _ = (1 : MulChar (ZMod 5) R) x := (MulChar.one_apply x.isUnit).symm

/-- Counterexample witness for order-`3` multiplicative characters on `ZMod 5`: every character
`χ` into `ℂ` or `𝓞 (CyclotomicField 3 ℚ)` with `χ ^ 3 = 1` equals `1`, and in particular no such
character maps the primitive root `2 ∈ (ZMod 5)ˣ` to `ω = hζ₀.toInteger`. -/
theorem mulChar_zmod_five_pow_three_eq_one :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    (∀ χ : MulChar (ZMod 5) ℂ, χ ^ 3 = 1 → χ = 1) ∧
      (∀ χ : MulChar (ZMod 5) (𝓞 (CyclotomicField 3 ℚ)), χ ^ 3 = 1 → χ = 1) ∧
      ¬∃ χ : MulChar (ZMod 5) (𝓞 (CyclotomicField 3 ℚ)), χ ^ 3 = 1 ∧ χ 2 = hζ₀.toInteger := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  refine ⟨fun _ ↦ mulChar_zmod_five_pow_three_eq_one_of_commRing,
    fun _ ↦ mulChar_zmod_five_pow_three_eq_one_of_commRing, fun ⟨χ, hχ3, hχ2⟩ ↦ ?_⟩
  have hu2 : IsUnit (2 : ZMod 5) := isUnit_iff_ne_zero.mpr (by decide)
  rw [mulChar_zmod_five_pow_three_eq_one_of_commRing hχ3, MulChar.one_apply hu2] at hχ2
  have hb := congrArg (fun z ↦ ((eisensteinIntEquiv hζ₀).symm z).im) hχ2
  simp [QuadraticAlgebra.im_one] at hb

private lemma int_sq_emod_three_ne_two (m : ℤ) : m ^ 2 % 3 ≠ 2 := by
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;>
    · rw [sq, Int.mul_emod, h]; decide

private lemma toInteger_sq {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    hζ.toInteger ^ 2 = -1 - hζ.toInteger := by
  have h := eta_sq hζ
  rw [coe_eta] at h
  linear_combination h

/-- For the inert primary prime `5` in `𝓞 (CyclotomicField 3 ℚ)`, the cubic residue symbol
`Ideal.powerResidueSymbolIdeal (Ideal.span {5}) 3 (Ideal.Quotient.mk _ a)` equals `1` for every
`a ∈ {1, 2, 3, 4}`, and the Jacobi-type sum `∑_{a=0}^4 (a / 5) * ((1 - a) / 5)_3` evaluates to
`-1` (distinct from `2ω`). -/
theorem powerResidueSymbolIdeal_mod_five_jacobi_eval :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let S : 𝓞 (CyclotomicField 3 ℚ) :=
      ∑ a ∈ Finset.range 5,
        (legendreSym 5 a : 𝓞 (CyclotomicField 3 ℚ)) *
          Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
            (Ideal.Quotient.mk _ (1 - (a : 𝓞 (CyclotomicField 3 ℚ))))
    Prime (5 : 𝓞 (CyclotomicField 3 ℚ)) ∧
      TauCeti.IsPrimaryEisenstein (5 : 𝓞 (CyclotomicField 3 ℚ)) ∧
      (∀ a ∈ ({1, 2, 3, 4} : Finset ℕ),
        Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ (a : 𝓞 (CyclotomicField 3 ℚ))) = 1) ∧
      S = -1 ∧ S ≠ 2 * hζ₀.toInteger := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hprime5 : Prime (5 : 𝓞 (CyclotomicField 3 ℚ)) :=
    prime_natCast_of_mod_three_eq_two (by decide : Nat.Prime 5) (by decide)
  have hprim5 : TauCeti.IsPrimaryEisenstein (5 : 𝓞 (CyclotomicField 3 ℚ)) :=
    TauCeti.isPrimaryEisenstein_ofNat_iff.mpr (by decide)
  have hcop :
      (Ideal.absNorm (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))})).Coprime 3 :=
    hprim5.absNorm_span_singleton_coprime_three
  have hndvd (a : ℕ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
      ¬((5 : 𝓞 (CyclotomicField 3 ℚ)) ∣ (a : 𝓞 (CyclotomicField 3 ℚ))) := fun hdvd ↦ by
    have h := ((intCast_dvd_iff_eisensteinIntEquiv hζ₀ 5
      (a : 𝓞 (CyclotomicField 3 ℚ))).mp (by simpa using hdvd)).1
    simp at h
    omega
  have hc1 : Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
      (Ideal.Quotient.mk _ (1 : 𝓞 (CyclotomicField 3 ℚ))) = 1 :=
    (Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hprime5 hcop
      (by simpa using hndvd 1 (by decide) (by decide))).mpr ⟨1, 0, by norm_num⟩
  have hc2 : Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
      (Ideal.Quotient.mk _ (2 : 𝓞 (CyclotomicField 3 ℚ))) = 1 :=
    (Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hprime5 hcop
      (by simpa using hndvd 2 (by decide) (by decide))).mpr ⟨3, 5, by norm_num⟩
  have hc3 : Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
      (Ideal.Quotient.mk _ (3 : 𝓞 (CyclotomicField 3 ℚ))) = 1 :=
    (Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hprime5 hcop
      (by simpa using hndvd 3 (by decide) (by decide))).mpr ⟨2, 1, by norm_num⟩
  have hc4 : Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
      (Ideal.Quotient.mk _ (4 : 𝓞 (CyclotomicField 3 ℚ))) = 1 :=
    (Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hprime5 hcop
      (by simpa using hndvd 4 (by decide) (by decide))).mpr ⟨4, 12, by norm_num⟩
  have hc0 : Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
      (Ideal.Quotient.mk _ (0 : 𝓞 (CyclotomicField 3 ℚ))) = 0 := by
    rw [Ideal.powerResidueSymbolIdeal_mk_eq_zero_iff, Ideal.span_singleton_zero,
      Ideal.isCoprime_iff_sup_eq, bot_sup_eq]
    intro htop
    exact hprime5.not_isUnit (Ideal.span_singleton_eq_top.mp htop)
  have hneg (x : 𝓞 (CyclotomicField 3 ℚ)) :
      Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ (-x)) =
        Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ x) := by
    rw [map_neg, Ideal.powerResidueSymbolIdeal_neg (by decide : Odd 3)]
  have hall : ∀ a ∈ ({1, 2, 3, 4} : Finset ℕ),
      Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
        (Ideal.Quotient.mk _ (a : 𝓞 (CyclotomicField 3 ℚ))) = 1 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [hc2, hc3, hc4]
  have hsum : (∑ a ∈ Finset.range 5,
      (legendreSym 5 a : 𝓞 (CyclotomicField 3 ℚ)) *
        Ideal.powerResidueSymbolIdeal (Ideal.span {(5 : 𝓞 (CyclotomicField 3 ℚ))}) 3
          (Ideal.Quotient.mk _ (1 - (a : 𝓞 (CyclotomicField 3 ℚ))))) = -1 := by
    rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      not_false_eq_true, or_self, Finset.sum_singleton]
    push_cast
    rw [show legendreSym 5 0 = 0 by decide, show legendreSym 5 1 = 1 by decide,
      show legendreSym 5 2 = -1 by decide, show legendreSym 5 3 = -1 by decide,
      show legendreSym 5 4 = 1 by decide,
      show (1 - 0 : 𝓞 (CyclotomicField 3 ℚ)) = 1 by ring,
      show (1 - 1 : 𝓞 (CyclotomicField 3 ℚ)) = 0 by ring,
      show (1 - 2 : 𝓞 (CyclotomicField 3 ℚ)) = -1 by ring,
      show (1 - 3 : 𝓞 (CyclotomicField 3 ℚ)) = -2 by ring,
      show (1 - 4 : 𝓞 (CyclotomicField 3 ℚ)) = -3 by ring,
      hc1, hc0, hneg 1, hc1, hneg 2, hc2, hneg 3, hc3]
    norm_num
  refine ⟨hprime5, hprim5, hall, hsum, fun heq ↦ ?_⟩
  rw [hsum] at heq
  have hb := congrArg (fun z ↦ ((eisensteinIntEquiv hζ₀).symm z).im) heq
  rw [show (-1 : 𝓞 (CyclotomicField 3 ℚ)) = (-1 : ℤ) + (0 : ℤ) * hζ₀.toInteger by simp,
    show (2 : 𝓞 (CyclotomicField 3 ℚ)) * hζ₀.toInteger =
      (0 : ℤ) + (2 : ℤ) * hζ₀.toInteger by simp,
    eisensteinIntEquiv_symm_add_mul, eisensteinIntEquiv_symm_add_mul] at hb
  norm_num at hb

/-! ### Primary congruence and primality witnesses for `8 + 6ω` and `7 + 3ω` -/

private lemma norm_two : Algebra.norm ℤ (2 : 𝓞 (CyclotomicField 3 ℚ)) = 4 := by
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [show (2 : 𝓞 (CyclotomicField 3 ℚ)) = (2 : ℤ) + (0 : ℤ) * hζ₀.toInteger by simp,
    hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
  norm_num

/-- In `𝓞 (CyclotomicField 3 ℚ)`, `8 + 6ω` factors nontrivially as `2 * (4 + 3ω)`: although it
satisfies the primary congruence `TauCeti.IsPrimaryEisenstein (8 + 6 * ω)` (`8 + 6ω ≡ -1 (mod 3)`),
it is not prime. -/
theorem eight_add_six_omega_not_prime :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    8 + 6 * ω = 2 * (4 + 3 * ω) ∧ TauCeti.IsPrimaryEisenstein (8 + 6 * ω) ∧
      ¬Prime (8 + 6 * ω) := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  have hfac : 8 + 6 * ω = 2 * (4 + 3 * ω) := by ring
  have hnu2 : ¬IsUnit (2 : 𝓞 (CyclotomicField 3 ℚ)) := by
    rw [isUnit_iff_norm_eq_one, norm_two]; decide
  have hnu43 : ¬IsUnit (4 + 3 * ω) := by
    rw [isUnit_iff_norm_eq_one,
      show (4 + 3 * ω : 𝓞 (CyclotomicField 3 ℚ)) = (4 : ℤ) + (3 : ℤ) * hζ₀.toInteger by simp [ω],
      hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    decide
  have hprim : TauCeti.IsPrimaryEisenstein (8 + 6 * ω) := by
    rw [show (8 + 6 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
        (8 : ℤ) + (6 : ℤ) * hζ₀.toInteger by simp [ω],
      hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  have hnprime : ¬Prime (8 + 6 * ω) := fun hp ↦
    (hp.irreducible.isUnit_or_isUnit hfac).elim hnu2 hnu43
  exact ⟨hfac, hprim, hnprime⟩

/-- For `7 + 3ω` in `𝓞 (CyclotomicField 3 ℚ)`, the rational coordinate `7` satisfies
`7 ≡ 1 (mod 3)` rather than `7 ≡ 2 (mod 3)`, so `¬TauCeti.IsPrimaryEisenstein (7 + 3 * ω)`, while
`7 + 3ω` is prime (`norm = 37`) and satisfies the symmetric `±1 (mod 3)` primary condition. -/
theorem seven_add_three_omega_not_isPrimaryEisenstein :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    ¬((7 : ℤ) ≡ 2 [ZMOD 3]) ∧ (7 : ℤ) ≡ 1 [ZMOD 3] ∧
      ¬TauCeti.IsPrimaryEisenstein (7 + 3 * ω) ∧ Prime (7 + 3 * ω) ∧
      (TauCeti.IsPrimaryEisenstein (7 + 3 * ω) ∨
        TauCeti.IsPrimaryEisenstein (-(7 + 3 * ω))) := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  have hcoords : (7 + 3 * ω : 𝓞 (CyclotomicField 3 ℚ)) = (7 : ℤ) + (3 : ℤ) * hζ₀.toInteger := by
    simp [ω]
  have hnsp : ¬TauCeti.IsPrimaryEisenstein (7 + 3 * ω) := by
    rw [hcoords, hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  have hnorm37 : Algebra.norm ℤ (7 + 3 * ω) = 37 := by
    rw [hcoords, hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hprime : Prime (7 + 3 * ω) := prime_of_norm_natAbs_prime (by rw [hnorm37]; decide)
  have hsymm : TauCeti.IsPrimaryEisenstein (7 + 3 * ω) ∨
      TauCeti.IsPrimaryEisenstein (-(7 + 3 * ω)) := by
    refine Or.inr ?_
    rw [show -(7 + 3 * ω : 𝓞 (CyclotomicField 3 ℚ)) =
        (-7 : ℤ) + (-3 : ℤ) * hζ₀.toInteger by simp [ω]; ring,
      hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  exact ⟨by decide, by decide, hnsp, hprime, hsymm⟩

/-! ### Counterexample witnesses for omitted hypotheses in `x³ ≡ 2 (mod π) ↔ π ≡ 1 (mod 2)` -/

/-- Counterexample to the reverse implication without primaryness: the non-primary prime
`π = 1 - 2ω` of norm `7` in `𝓞 (CyclotomicField 3 ℚ)` satisfies `π ≡ 1 (mod 2)` (`re = 1`,
`im = -2`), yet `x ^ 3 ≡ 2 (mod π)` has no solution in `𝓞 (CyclotomicField 3 ℚ)`. -/
theorem lemma_nineteen_counterexample_nonprimary_unsolvable :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    let π : 𝓞 (CyclotomicField 3 ℚ) := 1 - 2 * ω
    Algebra.norm ℤ π = 7 ∧ Prime π ∧
      ¬(TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)) ∧
      (2 : 𝓞 (CyclotomicField 3 ℚ)) ∣ π - 1 ∧
      ((eisensteinIntEquiv hζ₀).symm π).re ≡ 1 [ZMOD 2] ∧
      ((eisensteinIntEquiv hζ₀).symm π).im ≡ 0 [ZMOD 2] ∧
      ¬∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2 := by
  dsimp only
  have := IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  set π : 𝓞 (CyclotomicField 3 ℚ) := 1 - 2 * ω
  have hπ_eq : π = (1 : ℤ) + (-2 : ℤ) * hζ₀.toInteger := by simp [π, ω]; ring
  have hnorm : Algebra.norm ℤ π = 7 := by
    rw [hπ_eq, hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hprime : Prime π := prime_of_norm_natAbs_prime (by rw [hnorm]; decide)
  have hnprim : ¬(TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)) := by
    rintro (h | h)
    · rw [hπ_eq, hζ₀.isPrimaryEisenstein_add_mul_iff] at h
      exact absurd h (by decide)
    · rw [show -π = (-1 : ℤ) + (2 : ℤ) * hζ₀.toInteger by simp [π, ω]; ring,
        hζ₀.isPrimaryEisenstein_add_mul_iff] at h
      exact absurd h (by decide)
  have hdvd2 : (2 : 𝓞 (CyclotomicField 3 ℚ)) ∣ π - 1 := ⟨-ω, by simp [π]⟩
  have ha : ((eisensteinIntEquiv hζ₀).symm π).re ≡ 1 [ZMOD 2] := by
    rw [hπ_eq, eisensteinIntEquiv_symm_add_mul]
  have hb : ((eisensteinIntEquiv hζ₀).symm π).im ≡ 0 [ZMOD 2] := by
    rw [hπ_eq, eisensteinIntEquiv_symm_add_mul]; decide
  have _ : (Ideal.span {π}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hprime.irreducible
  have hPnorm : Ideal.absNorm (Ideal.span {π}) = 7 := by
    rw [Ideal.absNorm_span_singleton, hnorm]; decide
  have hcop : (Ideal.absNorm (Ideal.span {π})).Coprime 3 := by rw [hPnorm]; decide
  have hndvd2 : ¬(π ∣ (2 : 𝓞 (CyclotomicField 3 ℚ))) := fun ⟨q, hq⟩ ↦ by
    have hmul : (4 : ℤ) = 7 * Algebra.norm ℤ q := by rw [← norm_two, hq, map_mul, hnorm]
    omega
  have hsym : Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ 2) = ω := by
    rw [Ideal.powerResidueSymbolIdeal_of_isMaximal,
      Ideal.powerResidueSymbol_eq_iff hcop hζ₀.toInteger_cube_eq_one, hPnorm]
    norm_num only
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨2 + ω, by simp only [π, ω]; linear_combination 2 * toInteger_sq hζ₀⟩
  have hnsolv : ¬∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2 := by
    rw [← Ideal.powerResidueSymbolIdeal_span_eq_one_iff_exists_pow_sub_mem hprime hcop hndvd2,
      hsym]
    intro h1
    have hc := congrArg (fun z ↦ ((eisensteinIntEquiv hζ₀).symm z).im) h1
    simp [ω, QuadraticAlgebra.im_one] at hc
  exact ⟨hnorm, hprime, hnprim, hdvd2, ha, hb, hnsolv⟩

/-- Counterexample to the forward implication without primaryness: the non-primary prime
`π = -6 - ω = ω(5 + 6ω)` of norm `31` in `𝓞 (CyclotomicField 3 ℚ)` admits the solution `x = 4`
to `x ^ 3 ≡ 2 (mod π)` (`4 ^ 3 - 2 = 62 = (-6 - ω)(-10 + 2ω)`), yet `2` does not divide `π - 1`. -/
theorem lemma_nineteen_counterexample_nonprimary_solvable :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    let π : 𝓞 (CyclotomicField 3 ℚ) := -6 - ω
    π = ω * (5 + 6 * ω) ∧ Algebra.norm ℤ π = 31 ∧ Prime π ∧
      ¬(TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)) ∧
      (∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2) ∧
      ¬((2 : 𝓞 (CyclotomicField 3 ℚ)) ∣ π - 1) := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  set π : 𝓞 (CyclotomicField 3 ℚ) := -6 - ω
  have hassoc : π = ω * (5 + 6 * ω) := by
    simp only [π, ω]; linear_combination -6 * toInteger_sq hζ₀
  have hπ_eq : π = (-6 : ℤ) + (-1 : ℤ) * hζ₀.toInteger := by simp [π, ω]; ring
  have hnorm : Algebra.norm ℤ π = 31 := by
    rw [hπ_eq, hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hprime : Prime π := prime_of_norm_natAbs_prime (by rw [hnorm]; decide)
  have hnprim : ¬(TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)) := by
    rintro (h | h)
    · rw [hπ_eq, hζ₀.isPrimaryEisenstein_add_mul_iff] at h
      exact absurd h (by decide)
    · rw [show -π = (6 : ℤ) + (1 : ℤ) * hζ₀.toInteger by simp [π, ω]; ring,
        hζ₀.isPrimaryEisenstein_add_mul_iff] at h
      exact absurd h (by decide)
  have hsolv : ∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2 :=
    ⟨4, -10 + 2 * ω, by simp only [π, ω]; linear_combination 2 * toInteger_sq hζ₀⟩
  have hndvd2 : ¬((2 : 𝓞 (CyclotomicField 3 ℚ)) ∣ π - 1) := fun hdvd ↦ by
    have hb2 := ((intCast_dvd_iff_eisensteinIntEquiv hζ₀ 2 (π - 1)).mp (by simpa using hdvd)).2
    rw [map_sub, map_one, hπ_eq, eisensteinIntEquiv_symm_add_mul] at hb2
    simp [QuadraticAlgebra.im_one] at hb2
  exact ⟨hassoc, hnorm, hprime, hnprim, hsolv, hndvd2⟩

/-- Counterexample to the forward implication at the primary prime `π = 2` (`N(2) = 4`): `Prime 2`
and `TauCeti.IsPrimaryEisenstein 2` hold in `𝓞 (CyclotomicField 3 ℚ)` and `x = 0` solves
`x ^ 3 ≡ 2 (mod 2)`, yet `2` does not divide `2 - 1 = 1` (reflecting the unequal-norm hypothesis
`N(π) ≠ N(2) = 4` in Cubic Reciprocity). -/
theorem lemma_nineteen_counterexample_primary_two :
    let π : 𝓞 (CyclotomicField 3 ℚ) := 2
    Algebra.norm ℤ π = 4 ∧ Prime π ∧ TauCeti.IsPrimaryEisenstein π ∧
      (∃ x : 𝓞 (CyclotomicField 3 ℚ), π ∣ x ^ 3 - 2) ∧
      ¬((2 : 𝓞 (CyclotomicField 3 ℚ)) ∣ π - 1) := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hprime2 : Prime (2 : 𝓞 (CyclotomicField 3 ℚ)) :=
    prime_natCast_of_mod_three_eq_two (by decide : Nat.Prime 2) (by decide)
  have hprim2 : TauCeti.IsPrimaryEisenstein (2 : 𝓞 (CyclotomicField 3 ℚ)) :=
    TauCeti.isPrimaryEisenstein_ofNat_iff.mpr (by decide)
  have hndvd : ¬((2 : 𝓞 (CyclotomicField 3 ℚ)) ∣ (2 : 𝓞 (CyclotomicField 3 ℚ)) - 1) := by
    rw [show (2 : 𝓞 (CyclotomicField 3 ℚ)) - 1 = 1 by ring]
    intro hdvd
    have ha2 := ((intCast_dvd_iff_eisensteinIntEquiv hζ₀ 2 1).mp (by simpa using hdvd)).1
    simp [QuadraticAlgebra.re_one] at ha2
  exact ⟨norm_two, hprime2, hprim2, ⟨0, -1, by ring⟩, hndvd⟩

/-! ### Inert prime modulus `29 ≡ 2 (mod 3)` -/

/-- Counterexample witness at the rational prime `29`: since `29 % 3 = 2`, no integers `A, B`
satisfy `29 = A ^ 2 + 27 * B ^ 2`, yet `26 ^ 3 ≡ 2 [ZMOD 29]`, so the cubic congruence
`x ^ 3 ≡ 2 [ZMOD 29]` is solvable (confirming that the `p = C ^ 2 + 27 * D ^ 2` criterion requires
`p ≡ 1 (mod 3)`). -/
theorem example_twenty_nine_solvable_despite_no_representation :
    Nat.Prime 29 ∧ 29 % 3 = 2 ∧ (¬∃ A B : ℤ, (29 : ℤ) = A ^ 2 + 27 * B ^ 2) ∧
      (26 : ℤ) ^ 3 ≡ 2 [ZMOD 29] ∧ ∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD 29] := by
  have h26 : (26 : ℤ) ^ 3 ≡ 2 [ZMOD 29] := Int.modEq_iff_dvd.mpr ⟨-606, by norm_num⟩
  refine ⟨by decide, by decide, ?_, h26, ⟨26, h26⟩⟩
  rintro ⟨A, B, hrep⟩
  have hsq := int_sq_emod_three_ne_two A
  omega

/-! ### Composite modulus `259 = 7 * 37` -/

/-- Neither prime factor `7` nor `37` of `259 = 7 * 37` admits an integer solution to
`x ^ 3 ≡ 2`. -/
theorem not_exists_cube_congr_two_mod_seven_and_thirty_seven :
    (¬∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD 7]) ∧ (¬∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD 37]) := by
  have h0_37 : (0 : ZMod 37) ^ 3 ≠ 2 := by decide
  have h12_37 : (2 : ZMod 37) ^ 12 ≠ 1 := by decide
  constructor
  · rintro ⟨x, hx⟩
    have hy : ((x : ZMod 7)) ^ 3 = 2 := by
      simpa using (ZMod.intCast_eq_intCast_iff (x ^ 3) 2 7).mpr hx
    generalize (x : ZMod 7) = y at hy
    revert y; decide
  · rintro ⟨x, hx⟩
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    set y : ZMod 37 := (x : ZMod 37)
    have hy : y ^ 3 = 2 := by simpa [y] using (ZMod.intCast_eq_intCast_iff (x ^ 3) 2 37).mpr hx
    have hy0 : y ≠ 0 := fun h0 ↦ h0_37 (h0 ▸ hy)
    refine h12_37 ?_
    calc
      (2 : ZMod 37) ^ 12 = (y ^ 3) ^ 12 := by rw [hy]
      _ = y ^ (37 - 1) := by ring
      _ = 1 := ZMod.pow_card_sub_one_eq_one hy0

/-- Counterexample witness at the composite modulus `259 = 7 * 37`: although `259 % 3 = 1` and
`259 = 4 ^ 2 + 27 * 3 ^ 2`, `259` is not prime and `x ^ 3 ≡ 2 [ZMOD 259]` has no integer
solution. -/
theorem example_two_hundred_fifty_nine_unsolvable_composite :
    259 = 7 * 37 ∧ ¬Nat.Prime 259 ∧ 259 % 3 = 1 ∧ (259 : ℤ) = 4 ^ 2 + 27 * 3 ^ 2 ∧
      ¬∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD 259] := by
  have hnprime : ¬Nat.Prime 259 := fun hp ↦ by
    rcases (Nat.dvd_prime hp).mp (⟨37, rfl⟩ : 7 ∣ 259) with h | h <;> omega
  refine ⟨rfl, hnprime, by decide, by norm_num, fun ⟨x, hx⟩ ↦ ?_⟩
  exact not_exists_cube_congr_two_mod_seven_and_thirty_seven.1
    ⟨x, hx.of_dvd (by decide : (7 : ℤ) ∣ 259)⟩

/-! ### Split Eisenstein prime vs. rational prime: conjugate rather than associate -/

/-- For any split Eisenstein prime `π ∈ 𝓞 K` whose norm is a rational prime `p ≠ 3` (in
particular for every prime `p ≡ 1 (mod 3)`), `π` is not unit-associate to `p`
(`N(π) = p < p ^ 2 = N(p)`), and no unit-associate `π'` of `π` satisfies `π * π' = p`; rather,
`π` divides `p` via its Galois conjugate `π * conj K π = p`, which is not associated to `π`. -/
theorem split_prime_not_associated_prime_and_no_associated_mul_eq {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {π : 𝓞 K} {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hnorm : Algebra.norm ℤ π = p) :
    ¬Associated π (p : 𝓞 K) ∧
      (∀ π' : 𝓞 K, Associated π π' → π * π' ≠ (p : 𝓞 K)) ∧
      ¬Associated π (conj K π) ∧
      π * conj K π = (p : 𝓞 K) := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hnorm_p : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ 2 := by
    rw [show (p : 𝓞 K) = (p : ℤ) + (0 : ℤ) * hζ.toInteger by simp,
      hζ.norm_intCast_add_intCast_mul_toInteger_of_three]
    ring
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hnassoc_p : ¬Associated π (p : 𝓞 K) := fun ⟨u, hu⟩ ↦ by
    have hmul : Algebra.norm ℤ π * Algebra.norm ℤ (u : 𝓞 K) = (p : ℤ) ^ 2 := by
      rw [← map_mul, hu, hnorm_p]
    rw [hnorm, (isUnit_iff_norm_eq_one (u : 𝓞 K)).mp u.isUnit, mul_one] at hmul
    nlinarith
  have hprod_conj : π * conj K π = (p : 𝓞 K) := by
    simpa [hnorm] using mul_conj_eq_norm π
  have hnassoc_conj : ¬Associated π (conj K π) := fun hassoc ↦ by
    have hπ_prime : Prime π :=
      prime_of_norm_natAbs_prime (by rw [hnorm, Int.natAbs_natCast]; exact hp)
    have hne3 : Algebra.norm ℤ π ≠ 3 := by rw [hnorm]; exact_mod_cast hp3
    obtain ⟨π₀, ⟨hassoc_π, hπ₀⟩, -⟩ :=
      hπ_prime.existsUnique_associated_isPrimaryEisenstein hne3
    have hconj_prim : TauCeti.IsPrimaryEisenstein (conj K π₀) :=
      (isPrimaryEisenstein_conj_iff π₀).mpr hπ₀
    have hassoc₀ : Associated π₀ (conj K π₀) := by
      obtain ⟨u, hu⟩ := hassoc_π
      have h1 : Associated π₀ π := ⟨u⁻¹, by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      have h2 : Associated (conj K π) (conj K π₀) := by
        refine ⟨Units.map (conj K).toMonoidHom u, ?_⟩
        simp [← hu]
      exact (h1.trans hassoc).trans h2
    have heq := eq_of_associated_of_isPrimaryEisenstein hassoc₀ hπ₀ hconj_prim
    set z : EisensteinInt := (eisensteinIntEquiv hζ).symm π₀
    have hstar : z = star z := by
      simpa [z] using congrArg (eisensteinIntEquiv hζ).symm heq
    have him_eq : z.im = -z.im := by
      have h := congrArg QuadraticAlgebra.im hstar
      conv_rhs at h => rw [← QuadraticAlgebra.mk_eta z, EisensteinInt.star_mk_eisenstein]
      exact h
    have him_zero : z.im = 0 := by omega
    have hnorm₀ : Algebra.norm ℤ π₀ = (p : ℤ) := by
      obtain ⟨u, rfl⟩ := hassoc_π
      rw [map_mul, (isUnit_iff_norm_eq_one (u : 𝓞 K)).mp u.isUnit, mul_one, hnorm]
    have hznorm : z.eisensteinNorm = (p : ℤ) := by
      rw [← hnorm₀]
      exact eisensteinNorm_eisensteinIntEquiv_symm hζ π₀
    rw [EisensteinInt.eisensteinNorm_def, him_zero] at hznorm
    have hp_sq : p = z.re.natAbs * z.re.natAbs := by
      have hz : (p : ℤ) = (z.re.natAbs : ℤ) * (z.re.natAbs : ℤ) := by
        rw [Int.natAbs_mul_self', ← sq]; linarith
      exact_mod_cast hz
    rcases (Nat.dvd_prime hp).mp ⟨z.re.natAbs, hp_sq⟩ with h1 | hp_eq
    · rw [h1] at hp_sq; omega
    · rw [hp_eq] at hp_sq; nlinarith
  have hno_mul : ∀ π' : 𝓞 K, Associated π π' → π * π' ≠ (p : 𝓞 K) := fun π' hassoc hmul ↦ by
    have hπ0 : π ≠ 0 := (norm_eq_zero_iff π).not.mp (by rw [hnorm]; omega)
    have hπ'_eq : π' = conj K π := mul_left_cancel₀ hπ0 (hmul.trans hprod_conj.symm)
    exact hnassoc_conj (hπ'_eq ▸ hassoc)
  exact ⟨hnassoc_p, hno_mul, hnassoc_conj, hprod_conj⟩

/-- Concrete witness at `p = 7` and `π = -1 - 3ω` in `𝓞 (CyclotomicField 3 ℚ)`: `π` is a
primary prime (`Prime π ∧ TauCeti.IsPrimaryEisenstein π`) of norm `7`, `π` is neither associate
to `7` nor associate to `conj (CyclotomicField 3 ℚ) π`, and no associate `π'` of `π` satisfies
`π * π' = 7`, whereas `π * conj (CyclotomicField 3 ℚ) π = 7`. -/
theorem split_prime_seven_not_associated_witness :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    let ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
    let π : 𝓞 (CyclotomicField 3 ℚ) := -1 - 3 * ω
    Prime π ∧ TauCeti.IsPrimaryEisenstein π ∧ Algebra.norm ℤ π = 7 ∧
      ¬Associated π (7 : 𝓞 (CyclotomicField 3 ℚ)) ∧
      (∀ π' : 𝓞 (CyclotomicField 3 ℚ), Associated π π' → π * π' ≠ 7) ∧
      π * conj (CyclotomicField 3 ℚ) π = 7 := by
  dsimp only
  have hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set ω : 𝓞 (CyclotomicField 3 ℚ) := hζ₀.toInteger
  set π : 𝓞 (CyclotomicField 3 ℚ) := -1 - 3 * ω
  have hπ_eq : π = (-1 : ℤ) + (-3 : ℤ) * hζ₀.toInteger := by simp [π, ω]; ring
  have hnorm : Algebra.norm ℤ π = 7 := by
    rw [hπ_eq, hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three]
    norm_num
  have hprime : Prime π := prime_of_norm_natAbs_prime (by rw [hnorm]; decide)
  have hprim : TauCeti.IsPrimaryEisenstein π := by
    rw [hπ_eq, hζ₀.isPrimaryEisenstein_add_mul_iff]
    decide
  obtain ⟨h1, h2, -, h4⟩ := split_prime_not_associated_prime_and_no_associated_mul_eq
    (by decide : Nat.Prime 7) (by decide) hnorm
  exact ⟨hprime, hprim, hnorm, h1, fun π' hπ' ↦ by simpa using h2 π' hπ', by simpa using h4⟩

end Papers.arxiv_2410_21646
