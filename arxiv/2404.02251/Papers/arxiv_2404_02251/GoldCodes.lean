module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco-Javier Soto, Ana I. Gómez,
   Domingo Gómez-Pérez, "Generating gaussian pseudorandom noise with binary sequences",
   arXiv:2404.02251 (v1), https://arxiv.org/abs/2404.02251. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
public import PaperLib.NumberTheory.ExponentialSum.MixedPolySum
public import Papers.arxiv_2404_02251.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Gold Code Non-Degeneracy and Combined Correlation Bounds ($1 \le k \le 4$)

This module formalizes Theorem 3, Part 1 of
Soto--Gómez--Gómez-Pérez, *Generating gaussian pseudorandom noise with binary sequences*
(`arXiv:2404.02251v1`), Section 2.1:

- `gold_coeffs_ne_zero_of_le_four`: linear/Gold-exponent non-degeneracy showing that for
  $1 \le k \le 4$, $\gcd(r, n) = 1$, $n \ge 2$, and pairwise distinct nonzero
  $a_0, \dots, a_{k-1} \in \mathbb{F}_{2^n}^\times$, the sums $\sum_j a_j$ and
  $\sum_j a_j^{2^r + 1}$ cannot vanish simultaneously.
- `goldCode_combinedCorrelation_le_of_le_four` (**Theorem 3, Part 1**): for any finite field
  $F / \mathbb{F}_2$ of degree $n$ with Mersenne prime $q - 1 = 2^n - 1$, $\gcd(r, n) = 1$,
  primitive $\alpha \in F$, and $1 \le k \le 4$,
  $$
    \theta_k(s, 2^n - 1) \le 9\,n\,2^{2r + 1 + n/2},
  $$
  proved under standard Lean axioms by combining `gold_coeffs_ne_zero_of_le_four`, the incomplete
  progression Fourier $L^1$ bound (`ZMod.sum_norm_indicatorFourierSum_le`), and the mixed
  multiplicative-additive polynomial Weil bound
  (`ExponentialSum.norm_sum_mulChar_mul_addChar_poly_le`).

Order-5 full peaks and counterexamples at $n = 2, 3$ appear in
`Papers.arxiv_2404_02251.GoldCodesPeak`, and Section 3 LFSR/Tausworthe results appear in
`Papers.arxiv_2404_02251.LfsrTausworthe`.

## Main declarations

- `Papers.arxiv_2404_02251.gold_coeffs_ne_zero_of_le_four`
- `Papers.arxiv_2404_02251.goldCode_combinedCorrelation_le_of_le_four`

## Source correspondence

`arXiv:2404.02251v1`, Section 2.1:
- Theorem 3, Part 1: `goldCode_combinedCorrelation_le_of_le_four`.
-/

public section

namespace Papers.arxiv_2404_02251

open Finset Polynomial
open scoped BigOperators

/-! ### 1. Finite-Field Characteristic-2 Frobenius Arithmetic and GCD Helpers -/

section FieldHelpers

private lemma gcd_two_pow_sub_one (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | ind m ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    rcases le_total a b with hab | hba
    · have hdecomp : 2 ^ b - 1 = (2 ^ (b - a) - 1) + 2 ^ (b - a) * (2 ^ a - 1) := by
        zify [Nat.one_le_pow b 2 (by decide), Nat.one_le_pow (b - a) 2 (by decide),
          Nat.one_le_pow a 2 (by decide)]
        rw [mul_sub, mul_one, ← pow_add, show (b - a) + a = b by omega]
        ring
      have hgcd_n : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ a - 1) (2 ^ (b - a) - 1) := by
        nth_rw 1 [hdecomp]
        exact Nat.gcd_add_mul_right_right (2 ^ a - 1) (2 ^ (b - a) - 1) (2 ^ (b - a))
      have hgcd_exp : Nat.gcd a b = Nat.gcd a (b - a) := by
        nth_rw 1 [show b = (b - a) + 1 * a by omega]
        exact Nat.gcd_add_mul_right_right a (b - a) 1
      rw [hgcd_n, hgcd_exp]
      exact ih (a + (b - a)) (by omega) a (b - a) rfl
    · have hdecomp : 2 ^ a - 1 = (2 ^ (a - b) - 1) + 2 ^ (a - b) * (2 ^ b - 1) := by
        zify [Nat.one_le_pow a 2 (by decide), Nat.one_le_pow (a - b) 2 (by decide),
          Nat.one_le_pow b 2 (by decide)]
        rw [mul_sub, mul_one, ← pow_add, show (a - b) + b = a by omega]
        ring
      have hgcd_n : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (a - b) - 1) (2 ^ b - 1) := by
        nth_rw 1 [hdecomp]
        rw [Nat.gcd_comm (2 ^ (a - b) - 1 + 2 ^ (a - b) * (2 ^ b - 1)) (2 ^ b - 1),
          Nat.gcd_comm (2 ^ (a - b) - 1) (2 ^ b - 1)]
        exact Nat.gcd_add_mul_right_right (2 ^ b - 1) (2 ^ (a - b) - 1) (2 ^ (a - b))
      have hgcd_exp : Nat.gcd a b = Nat.gcd (a - b) b := by
        nth_rw 1 [show a = (a - b) + 1 * b by omega]
        rw [Nat.gcd_comm (a - b + 1 * b) b, Nat.gcd_comm (a - b) b]
        exact Nat.gcd_add_mul_right_right b (a - b) 1
      rw [hgcd_n, hgcd_exp]
      exact ih ((a - b) + b) (by omega) (a - b) b rfl

/-- Casting `2` vanishes in any field of `ZMod 2`-algebra structure. -/
theorem charP_two_eq_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    (2 : F) = 0 := by
  have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  exact CharP.cast_eq_zero F 2

/-- Iterated Frobenius additivity `(x + y) ^ (2 ^ r) = x ^ (2 ^ r) + y ^ (2 ^ r)` over
`ZMod 2`. -/
theorem charP_two_add_pow_two_pow {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (r : ℕ) (x y : F) :
    (x + y) ^ (2 ^ r) = x ^ (2 ^ r) + y ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    have h2 : (2 : F) = 0 := charP_two_eq_zero
    calc (x ^ 2 ^ r + y ^ 2 ^ r) ^ 2
        = (x ^ 2 ^ r) ^ 2 + (2 : F) * (x ^ 2 ^ r * y ^ 2 ^ r) + (y ^ 2 ^ r) ^ 2 := by ring
      _ = (x ^ 2 ^ r) ^ 2 + (y ^ 2 ^ r) ^ 2 := by rw [h2, zero_mul, add_zero]

/-- Negation is the identity in characteristic `2`. -/
theorem charP_two_neg {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    -x = x := by
  have h2 : (2 : F) = 0 := charP_two_eq_zero
  calc -x = x - 2 * x := by ring
    _ = x - 0 * x := by rw [h2]
    _ = x := by ring

/-- Frobenius fixed-point identity `x ^ (2 ^ n) = x` when `finrank (ZMod 2) F = n`. -/
theorem pow_two_pow_finrank_eq_self {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n : ℕ} (hfin : Module.finrank (ZMod 2) F = n) (x : F) :
    x ^ (2 ^ n) = x := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Reduction of the iterated Frobenius exponent modulo `n = finrank (ZMod 2) F`. -/
theorem pow_two_pow_mod_finrank {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n : ℕ} (hfin : Module.finrank (ZMod 2) F = n) (r : ℕ) (x : F) :
    x ^ (2 ^ r) = x ^ (2 ^ (r % n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hq : ∀ q : ℕ, x ^ (2 ^ (n * q + r % n)) = x ^ (2 ^ (r % n)) := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_assoc, add_comm n (r % n), ← add_assoc, pow_add, pow_mul,
          pow_two_pow_finrank_eq_self hfin, ih]
    rw [← hq (r / n), Nat.div_add_mod r n]

/-- If `Nat.Coprime r' n` and `u ≠ 0` satisfies `u ^ (2 ^ r' - 1) = 1` in `F / 𝔽₂` of degree
`n`, then `u = 1`. -/
theorem eq_one_of_pow_two_pow_sub_one_eq_one {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n r' : ℕ} (hfin : Module.finrank (ZMod 2) F = n)
    (hcop : Nat.Coprime r' n) {u : F} (hu : u ≠ 0) (hpow : u ^ (2 ^ r' - 1) = 1) :
    u = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F - 1 = 2 ^ n - 1 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, hfin]
  have huN : u ^ (2 ^ n - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one u hu
  have hdvd1 : orderOf u ∣ 2 ^ r' - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hdvd2 : orderOf u ∣ 2 ^ n - 1 := orderOf_dvd_of_pow_eq_one huN
  have hgcd : orderOf u ∣ 1 := by
    have h := Nat.dvd_gcd hdvd1 hdvd2
    rwa [gcd_two_pow_sub_one, hcop.gcd_eq_one, pow_one] at h
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd)

/-- Fixed points of `x ↦ x ^ (2 ^ r')` in `F / 𝔽₂` of degree `n` with `Nat.Coprime r' n` lie
in `{0, 1}`. -/
theorem eq_zero_or_one_of_pow_two_pow_eq_self {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n r' : ℕ} (hfin : Module.finrank (ZMod 2) F = n)
    (hcop : Nat.Coprime r' n) {u : F} (hpow : u ^ (2 ^ r') = u) :
    u = 0 ∨ u = 1 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    have hmul : u * u ^ (2 ^ r' - 1) = u * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow r' 2 (by decide)), mul_one, hpow]
    exact eq_one_of_pow_two_pow_sub_one_eq_one hfin hcop hu (mul_left_cancel₀ hu hmul)

end FieldHelpers

/-! ### 2. Gold Polynomial Non-Degeneracy ($1 \le k \le 4$) -/

section GoldNonDegeneracy

/-- For $1 \le k \le 4$, $\gcd(r, n) = 1$, $n \ge 2$, and pairwise distinct nonzero elements
$a_0, \dots, a_{k-1} \in \mathbb{F}_{2^n}^\times$, the coefficients
$A = \sum_j a_j$ and $B = \sum_j a_j^{2^r + 1}$ cannot both vanish. -/
theorem gold_coeffs_ne_zero_of_le_four {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {n r k : ℕ} (hfin : Module.finrank (ZMod 2) F = n)
    (hn : 2 ≤ n) (hcop : Nat.Coprime r n) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {a : Fin k → F} (hinj : Function.Injective a) (hne0 : ∀ j : Fin k, a j ≠ 0) :
    (∑ j : Fin k, a j) ≠ 0 ∨ (∑ j : Fin k, a j ^ (2 ^ r + 1)) ≠ 0 := by
  set r' := r % n
  have hcop' : Nat.Coprime r' n :=
    Nat.eq_one_of_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
      (by
        rw [← Nat.div_add_mod r n]
        exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right r' n) _)
          (Nat.gcd_dvd_left r' n))
      (Nat.gcd_dvd_right r' n)
  have hr'_ne : r' ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop'
    omega
  have hr' : 1 ≤ r' := Nat.pos_of_ne_zero hr'_ne
  have hpow_eq : ∀ x : F, x ^ (2 ^ r + 1) = x ^ (2 ^ r' + 1) := fun x ↦ by
    rw [pow_add, pow_add, pow_two_pow_mod_finrank hfin r x]
  simp_rw [hpow_eq]
  interval_cases k
  · left
    simpa using hne0 ⟨0, by decide⟩
  · left
    rw [Fin.sum_univ_two]
    intro h0
    have heq : a 0 = a 1 := by
      have hneg := charP_two_neg (a 1)
      calc a 0 = (a 0 + a 1) - a 1 := by ring
        _ = 0 - a 1 := by rw [h0]
        _ = -a 1 := by ring
        _ = a 1 := hneg
    exact absurd (hinj heq) (by decide)
  · by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    rcases hboth with ⟨hA, hB⟩
    rw [Fin.sum_univ_three] at hA hB
    have ha2 : a 2 = a 0 + a 1 := by
      have hneg := charP_two_neg (a 2)
      calc a 2 = -a 2 := hneg.symm
        _ = (a 0 + a 1) - (a 0 + a 1 + a 2) := by ring
        _ = a 0 + a 1 := by rw [hA, sub_zero]
    have ha2_pow : a 2 ^ (2 ^ r' + 1) =
        a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1) +
          a 0 ^ (2 ^ r') * a 1 + a 1 ^ (2 ^ r') * a 0 := by
      rw [ha2, pow_add, pow_one, charP_two_add_pow_two_pow]
      have h0 : a 0 ^ 2 ^ r' * a 0 = a 0 ^ (2 ^ r' + 1) := by rw [pow_add, pow_one]
      have h1 : a 1 ^ 2 ^ r' * a 1 = a 1 ^ (2 ^ r' + 1) := by rw [pow_add, pow_one]
      calc (a 0 ^ 2 ^ r' + a 1 ^ 2 ^ r') * (a 0 + a 1)
          = a 0 ^ 2 ^ r' * a 0 + a 1 ^ 2 ^ r' * a 1 +
              a 0 ^ 2 ^ r' * a 1 + a 1 ^ 2 ^ r' * a 0 := by ring
        _ = _ := by rw [h0, h1]
    have h2 : (2 : F) = 0 := charP_two_eq_zero
    have hcross : a 0 ^ (2 ^ r') * a 1 + a 1 ^ (2 ^ r') * a 0 = 0 := by
      rw [ha2_pow] at hB
      calc a 0 ^ (2 ^ r') * a 1 + a 1 ^ (2 ^ r') * a 0
          = (a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1) +
              (a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1) +
                a 0 ^ (2 ^ r') * a 1 + a 1 ^ (2 ^ r') * a 0)) -
              (2 : F) * (a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1)) := by ring
        _ = 0 := by rw [hB, h2, zero_mul, sub_zero]
    have hne0_0 : a 0 ≠ 0 := hne0 0
    have hne0_1 : a 1 ≠ 0 := hne0 1
    have hratio : (a 0 / a 1) ^ (2 ^ r' - 1) = 1 := by
      have hmul : a 0 * a 1 * ((a 0 / a 1) ^ (2 ^ r' - 1) - 1) = 0 := by
        have hpow_div : (a 0 / a 1) ^ (2 ^ r' - 1) = a 0 ^ (2 ^ r' - 1) / a 1 ^ (2 ^ r' - 1) :=
          div_pow _ _ _
        have hsub : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by decide)
        have h0p : a 0 * a 0 ^ (2 ^ r' - 1) = a 0 ^ (2 ^ r') := by
          rw [← pow_succ', Nat.sub_add_cancel hsub]
        have h1p : a 1 * a 1 ^ (2 ^ r' - 1) = a 1 ^ (2 ^ r') := by
          rw [← pow_succ', Nat.sub_add_cancel hsub]
        calc a 0 * a 1 * ((a 0 / a 1) ^ (2 ^ r' - 1) - 1)
            = a 0 * a 1 * (a 0 ^ (2 ^ r' - 1) / a 1 ^ (2 ^ r' - 1)) - a 0 * a 1 := by
              rw [hpow_div]; ring
          _ = a 0 ^ (2 ^ r') * (a 1 / a 1 ^ (2 ^ r' - 1)) - a 0 * a 1 := by
              rw [← h0p]; ring
          _ = a 0 ^ (2 ^ r') * (a 1 ^ 2 / a 1 ^ (2 ^ r')) - a 0 * a 1 := by
              have h1ne : a 1 ^ (2 ^ r' - 1) ≠ 0 := pow_ne_zero _ hne0_1
              rw [← h1p]; field_simp [hne0_1, h1ne]
          _ = (a 0 ^ (2 ^ r') * a 1 - a 1 ^ (2 ^ r') * a 0) * (a 1 / a 1 ^ (2 ^ r')) := by
              have h1r : a 1 ^ (2 ^ r') ≠ 0 := pow_ne_zero _ hne0_1
              field_simp [hne0_1, h1r]
          _ = (a 0 ^ (2 ^ r') * a 1 + a 1 ^ (2 ^ r') * a 0) * (a 1 / a 1 ^ (2 ^ r')) := by
              rw [sub_eq_add_neg, charP_two_neg (a 1 ^ (2 ^ r') * a 0)]
          _ = 0 := by rw [hcross, zero_mul]
      have hnz : a 0 * a 1 ≠ 0 := mul_ne_zero hne0_0 hne0_1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)
    have hdiv1 : a 0 / a 1 = 1 :=
      eq_one_of_pow_two_pow_sub_one_eq_one hfin hcop' (div_ne_zero hne0_0 hne0_1) hratio
    exact absurd (hinj (div_eq_one_iff_eq hne0_1 |>.mp hdiv1)) (by decide)
  · by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    rcases hboth with ⟨hA, hB⟩
    rw [Fin.sum_univ_four] at hA hB
    let b : Fin 3 → F := fun j ↦ a ⟨j.1, by omega⟩ + a 3
    have hb_inj : Function.Injective b := fun j₁ j₂ hj ↦ by
      have ha_eq : a ⟨j₁.1, by omega⟩ = a ⟨j₂.1, by omega⟩ := add_right_cancel hj
      have hv := congrArg Fin.val (hinj ha_eq)
      exact Fin.ext hv
    have hb_ne0 : ∀ j : Fin 3, b j ≠ 0 := fun j hj ↦ by
      change a ⟨j.1, by omega⟩ + a 3 = 0 at hj
      have heq : a ⟨j.1, by omega⟩ = a 3 := by
        calc a ⟨j.1, by omega⟩ = (a ⟨j.1, by omega⟩ + a 3) - a 3 := by ring
          _ = 0 - a 3 := by rw [hj]
          _ = -a 3 := by ring
          _ = a 3 := charP_two_neg _
      have hv : j.1 = 3 := by simpa using congrArg Fin.val (hinj heq)
      have hj3 := j.isLt
      omega
    have h2 : (2 : F) = 0 := charP_two_eq_zero
    have hbA : (∑ j : Fin 3, b j) = 0 := by
      rw [Fin.sum_univ_three]
      calc (a 0 + a 3) + (a 1 + a 3) + (a 2 + a 3)
          = (a 0 + a 1 + a 2 + a 3) + (2 : F) * a 3 := by ring
        _ = 0 := by rw [hA, h2, zero_mul, add_zero]
    have hbB : (∑ j : Fin 3, b j ^ (2 ^ r' + 1)) = 0 := by
      rw [Fin.sum_univ_three]
      have hexp : ∀ x : F, (x + a 3) ^ (2 ^ r' + 1) =
          x ^ (2 ^ r' + 1) + a 3 ^ (2 ^ r' + 1) +
            a 3 * x ^ (2 ^ r') + a 3 ^ (2 ^ r') * x := fun x ↦ by
        rw [pow_add, pow_one, charP_two_add_pow_two_pow]
        have hx : x ^ 2 ^ r' * x = x ^ (2 ^ r' + 1) := by rw [pow_add, pow_one]
        have ha3 : a 3 ^ 2 ^ r' * a 3 = a 3 ^ (2 ^ r' + 1) := by rw [pow_add, pow_one]
        calc (x ^ 2 ^ r' + a 3 ^ 2 ^ r') * (x + a 3)
            = x ^ 2 ^ r' * x + a 3 ^ 2 ^ r' * a 3 +
                a 3 * x ^ 2 ^ r' + a 3 ^ 2 ^ r' * x := by ring
          _ = _ := by rw [hx, ha3]
      simp only [b, Fin.val_zero, Fin.val_one, Fin.val_two, hexp]
      have hpowA : (a 0 + a 1 + a 2 + a 3) ^ (2 ^ r') = 0 := by
        rw [hA, zero_pow (pow_ne_zero r' (by decide))]
      have hsum_2r : a 0 ^ (2 ^ r') + a 1 ^ (2 ^ r') + a 2 ^ (2 ^ r') = a 3 ^ (2 ^ r') := by
        calc a 0 ^ (2 ^ r') + a 1 ^ (2 ^ r') + a 2 ^ (2 ^ r')
            = (a 0 ^ (2 ^ r') + a 1 ^ (2 ^ r') + a 2 ^ (2 ^ r') + a 3 ^ (2 ^ r')) -
                a 3 ^ (2 ^ r') := by ring
          _ = (a 0 + a 1 + a 2 + a 3) ^ (2 ^ r') - a 3 ^ (2 ^ r') := by
              simp only [charP_two_add_pow_two_pow]
          _ = -a 3 ^ (2 ^ r') := by rw [hpowA, zero_sub]
          _ = a 3 ^ (2 ^ r') := charP_two_neg _
      have hsum_1 : a 0 + a 1 + a 2 = a 3 := by
        calc a 0 + a 1 + a 2 = (a 0 + a 1 + a 2 + a 3) - a 3 := by ring
          _ = -a 3 := by rw [hA, zero_sub]
          _ = a 3 := charP_two_neg _
      have ha3p : a 3 * a 3 ^ (2 ^ r') = a 3 ^ (2 ^ r' + 1) := by rw [← pow_succ']
      calc (a 0 ^ (2 ^ r' + 1) + a 3 ^ (2 ^ r' + 1) + a 3 * a 0 ^ (2 ^ r') +
              a 3 ^ (2 ^ r') * a 0) +
            (a 1 ^ (2 ^ r' + 1) + a 3 ^ (2 ^ r' + 1) + a 3 * a 1 ^ (2 ^ r') +
              a 3 ^ (2 ^ r') * a 1) +
            (a 2 ^ (2 ^ r' + 1) + a 3 ^ (2 ^ r' + 1) + a 3 * a 2 ^ (2 ^ r') +
              a 3 ^ (2 ^ r') * a 2)
          = (a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1) + a 2 ^ (2 ^ r' + 1)) +
              3 * a 3 ^ (2 ^ r' + 1) +
              a 3 * (a 0 ^ (2 ^ r') + a 1 ^ (2 ^ r') + a 2 ^ (2 ^ r')) +
              a 3 ^ (2 ^ r') * (a 0 + a 1 + a 2) := by ring
        _ = (a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1) + a 2 ^ (2 ^ r' + 1)) +
              3 * a 3 ^ (2 ^ r' + 1) + 2 * (a 3 * a 3 ^ (2 ^ r')) := by
              rw [hsum_2r, hsum_1]; ring
        _ = (a 0 ^ (2 ^ r' + 1) + a 1 ^ (2 ^ r' + 1) + a 2 ^ (2 ^ r' + 1) +
              a 3 ^ (2 ^ r' + 1)) +
              (2 : F) * a 3 ^ (2 ^ r' + 1) + (2 : F) * (a 3 * a 3 ^ (2 ^ r')) := by ring
        _ = 0 := by rw [hB, h2, zero_mul, zero_mul, add_zero, add_zero]
    have hstep : (∑ j : Fin 3, b j) ≠ 0 ∨ (∑ j : Fin 3, b j ^ (2 ^ r' + 1)) ≠ 0 := by
      by_contra h3b
      rw [not_or, not_not, not_not] at h3b
      rcases h3b with ⟨hbA3, hbB3⟩
      rw [Fin.sum_univ_three] at hbA3 hbB3
      have hb2 : b 2 = b 0 + b 1 := by
        calc b 2 = -b 2 := (charP_two_neg _).symm
          _ = (b 0 + b 1) - (b 0 + b 1 + b 2) := by ring
          _ = b 0 + b 1 := by rw [hbA3, sub_zero]
      have hb2_pow : b 2 ^ (2 ^ r' + 1) =
          b 0 ^ (2 ^ r' + 1) + b 1 ^ (2 ^ r' + 1) +
            b 0 ^ (2 ^ r') * b 1 + b 1 ^ (2 ^ r') * b 0 := by
        rw [hb2, pow_add, pow_one, charP_two_add_pow_two_pow]
        have h0 : b 0 ^ 2 ^ r' * b 0 = b 0 ^ (2 ^ r' + 1) := by rw [pow_add, pow_one]
        have h1 : b 1 ^ 2 ^ r' * b 1 = b 1 ^ (2 ^ r' + 1) := by rw [pow_add, pow_one]
        calc (b 0 ^ 2 ^ r' + b 1 ^ 2 ^ r') * (b 0 + b 1)
            = b 0 ^ 2 ^ r' * b 0 + b 1 ^ 2 ^ r' * b 1 +
                b 0 ^ 2 ^ r' * b 1 + b 1 ^ 2 ^ r' * b 0 := by ring
          _ = _ := by rw [h0, h1]
      have hcross3 : b 0 ^ (2 ^ r') * b 1 + b 1 ^ (2 ^ r') * b 0 = 0 := by
        rw [hb2_pow] at hbB3
        calc b 0 ^ (2 ^ r') * b 1 + b 1 ^ (2 ^ r') * b 0
            = (b 0 ^ (2 ^ r' + 1) + b 1 ^ (2 ^ r' + 1) +
                (b 0 ^ (2 ^ r' + 1) + b 1 ^ (2 ^ r' + 1) +
                  b 0 ^ (2 ^ r') * b 1 + b 1 ^ (2 ^ r') * b 0)) -
                (2 : F) * (b 0 ^ (2 ^ r' + 1) + b 1 ^ (2 ^ r' + 1)) := by ring
          _ = 0 := by rw [hbB3, h2, zero_mul, sub_zero]
      have hb0ne : b 0 ≠ 0 := hb_ne0 0
      have hb1ne : b 1 ≠ 0 := hb_ne0 1
      have hratio3 : (b 0 / b 1) ^ (2 ^ r' - 1) = 1 := by
        have hmul : b 0 * b 1 * ((b 0 / b 1) ^ (2 ^ r' - 1) - 1) = 0 := by
          have hpow_div : (b 0 / b 1) ^ (2 ^ r' - 1) =
              b 0 ^ (2 ^ r' - 1) / b 1 ^ (2 ^ r' - 1) := div_pow _ _ _
          have hsub : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by decide)
          have h0p : b 0 * b 0 ^ (2 ^ r' - 1) = b 0 ^ (2 ^ r') := by
            rw [← pow_succ', Nat.sub_add_cancel hsub]
          have h1p : b 1 * b 1 ^ (2 ^ r' - 1) = b 1 ^ (2 ^ r') := by
            rw [← pow_succ', Nat.sub_add_cancel hsub]
          calc b 0 * b 1 * ((b 0 / b 1) ^ (2 ^ r' - 1) - 1)
              = b 0 * b 1 * (b 0 ^ (2 ^ r' - 1) / b 1 ^ (2 ^ r' - 1)) - b 0 * b 1 := by
                rw [hpow_div]; ring
            _ = b 0 ^ (2 ^ r') * (b 1 / b 1 ^ (2 ^ r' - 1)) - b 0 * b 1 := by
                rw [← h0p]; ring
            _ = b 0 ^ (2 ^ r') * (b 1 ^ 2 / b 1 ^ (2 ^ r')) - b 0 * b 1 := by
                have h1ne : b 1 ^ (2 ^ r' - 1) ≠ 0 := pow_ne_zero _ hb1ne
                rw [← h1p]; field_simp [hb1ne, h1ne]
            _ = (b 0 ^ (2 ^ r') * b 1 - b 1 ^ (2 ^ r') * b 0) * (b 1 / b 1 ^ (2 ^ r')) := by
                have h1r : b 1 ^ (2 ^ r') ≠ 0 := pow_ne_zero _ hb1ne
                field_simp [hb1ne, h1r]
            _ = (b 0 ^ (2 ^ r') * b 1 + b 1 ^ (2 ^ r') * b 0) * (b 1 / b 1 ^ (2 ^ r')) := by
                rw [sub_eq_add_neg, charP_two_neg (b 1 ^ (2 ^ r') * b 0)]
            _ = 0 := by rw [hcross3, zero_mul]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hb0ne hb1ne))
      have hdiv1 := eq_one_of_pow_two_pow_sub_one_eq_one hfin hcop'
        (div_ne_zero hb0ne hb1ne) hratio3
      exact absurd (hb_inj (div_eq_one_iff_eq hb1ne |>.mp hdiv1)) (by decide)
    rcases hstep with h | h
    · exact h hbA
    · exact h hbB

end GoldNonDegeneracy

/-! ### 3. Theorem 3, Part 1: Mersenne-Prime Gold Code Bound ($1 \le k \le 4$) -/

section Theorem3Part1

/-- **Gold code combined correlation bound for orders $1 \le k \le 4$**: when $2^n - 1$ is
prime, $\gcd(r, n) = 1$, and $\alpha \in F$ is a primitive $(2^n - 1)$-th root of unity over
$\mathbb{F}_2$, the combined correlation measure of `goldCode α r` satisfies
$$
  \theta_k(s, 2^n - 1) \le 9\,n\,2^{2r + 1 + n / 2}
$$
for every $1 \le k \le 4$. -/
theorem goldCode_combinedCorrelation_le_of_le_four
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {n r k : ℕ} (hfin : Module.finrank (ZMod 2) F = n)
    (hp : Nat.Prime (2 ^ n - 1)) (hcop : Nat.Coprime r n)
    {α : F} (hα : IsPrimitiveRoot α (2 ^ n - 1))
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    combinedCorrelation (goldCode α r) (2 ^ n - 1) k ≤
      9 * (n : ℝ) * (2 : ℝ) ^ ((2 * (r : ℝ) + 1) + (n : ℝ) / 2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set p := 2 ^ n - 1
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hn2 : 2 ≤ n := by
    by_contra hn
    have hn1 : n ≤ 1 := by omega
    have hpow : 2 ^ n - 1 ≤ 1 := by interval_cases n <;> norm_num
    omega
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr', Nat.coprime_zero_left] at hcop
    omega
  have hRHS_nn : 0 ≤ 9 * (n : ℝ) * (2 : ℝ) ^ ((2 * (r : ℝ) + 1) + (n : ℝ) / 2) := by positivity
  refine combinedCorrelation_le hRHS_nn fun L T d hL hTp hd_mono hd_lt hrange ↦ ?_
  by_cases hT2 : T ≤ 1
  · have hbound1 : |∑ i ∈ Icc 1 T, ∏ j : Fin k, goldCode α r (L * i + d j)| ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT2 with rfl | rfl
      · simp
      · simp only [Icc_self, sum_singleton]
        rw [abs_prod]
        refine (prod_eq_one fun j _ ↦ ?_).le
        rcases goldCode_eq_one_or_neg_one α r (L * 1 + d j) with h | h <;>
          simp only [mul_one] at h ⊢ <;> simp [h]
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * (r : ℝ) + 1) + (n : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hn1 : (1 : ℝ) ≤ 9 * (n : ℝ) := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
      linarith
    exact hbound1.trans (by nlinarith)
  · have hT_ge2 : 2 ≤ T := by omega
    have hL_lt : L < p := by
      have hj0 : Fin k := ⟨0, hk1⟩
      have h1 : L * T + d hj0 ≤ p := (hrange T (mem_Icc.mpr ⟨by omega, le_rfl⟩) hj0).2
      nlinarith
    have hLp_cop : Nat.Coprime L p :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hL hL_lt)).symm
    set β : F := α ^ L
    have hβ : IsPrimitiveRoot β p := hα.pow_of_coprime L hLp_cop
    set r' := r % n
    have hcop' : Nat.Coprime r' n :=
      Nat.eq_one_of_dvd_one <| hcop.gcd_eq_one ▸ Nat.dvd_gcd
        (by
          rw [← Nat.div_add_mod r n]
          exact Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right r' n) _)
            (Nat.gcd_dvd_left r' n))
        (Nat.gcd_dvd_right r' n)
    have hr'_ne : r' ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hcop'
      omega
    have hr'_ge1 : 1 ≤ r' := Nat.pos_of_ne_zero hr'_ne
    have hr'_le : r' ≤ r := Nat.mod_le r n
    have hα_ne : α ≠ 0 := hα.ne_zero hp.ne_zero
    have hβ_ne : β ≠ 0 := hβ.ne_zero hp.ne_zero
    let a : Fin k → F := fun j ↦ α ^ d j
    have ha_inj : Function.Injective a := fun j₁ j₂ heq ↦ by
      rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
      · exfalso
        have hlt1 : d j₁ < p := hd_lt j₁
        have hlt2 : d j₂ < p := hd_lt j₂
        have hd_eq : d j₁ = d j₂ := hα.pow_inj hlt1 hlt2 heq
        exact (hd_mono hj).ne hd_eq
      · rfl
      · exfalso
        have hlt1 : d j₁ < p := hd_lt j₁
        have hlt2 : d j₂ < p := hd_lt j₂
        have hd_eq : d j₂ = d j₁ := hα.pow_inj hlt2 hlt1 heq.symm
        exact (hd_mono hj).ne hd_eq
    have ha_ne0 : ∀ j : Fin k, a j ≠ 0 := fun j ↦ pow_ne_zero _ hα_ne
    set A : F := ∑ j : Fin k, a j
    set B : F := ∑ j : Fin k, a j ^ (2 ^ r' + 1)
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      have h := gold_coeffs_ne_zero_of_le_four hfin hn2 hcop' hk1 hk4 ha_inj ha_ne0
      simpa only [A, B] using h
    let g : F[X] := C A * X + C B * X ^ (2 ^ r' + 1)
    have _ : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
    have hrc : ringChar F = 2 := ringChar.eq F 2
    have hg_deg_le : g.natDegree ≤ 2 ^ r' + 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; exact Nat.le_add_left 1 _)
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    have hg_deg1 : 1 ≤ g.natDegree := by
      by_cases hB : B = 0
      · have hA : A ≠ 0 := hAB.resolve_right (not_not.mpr hB)
        have hg_eq : g = C A * X := by simp [g, hB]
        rw [hg_eq, natDegree_C_mul hA, natDegree_X]
      · have hlt : (C A * X).natDegree < (C B * X ^ (2 ^ r' + 1)).natDegree := by
          have h1 : (C A * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
          have h2 : (C B * X ^ (2 ^ r' + 1)).natDegree = 2 ^ r' + 1 := by
            rw [natDegree_C_mul hB, natDegree_X_pow]
          have hpow : 2 ≤ 2 ^ r' := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr'_ge1)
          omega
        change 1 ≤ (C A * X + C B * X ^ (2 ^ r' + 1)).natDegree
        rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul hB, natDegree_X_pow]
        exact Nat.le_add_left 1 _
    have hg_nchar : ¬ ringChar F ∣ g.natDegree := by
      rw [hrc]
      by_cases hB : B = 0
      · have hA : A ≠ 0 := hAB.resolve_right (not_not.mpr hB)
        have hg_eq : g = C A * X := by simp [g, hB]
        rw [hg_eq, natDegree_C_mul hA, natDegree_X]
        decide
      · have hlt : (C A * X).natDegree < (C B * X ^ (2 ^ r' + 1)).natDegree := by
          have h1 : (C A * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
          have h2 : (C B * X ^ (2 ^ r' + 1)).natDegree = 2 ^ r' + 1 := by
            rw [natDegree_C_mul hB, natDegree_X_pow]
          have hpow : 2 ≤ 2 ^ r' := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr'_ge1)
          omega
        change ¬ 2 ∣ (C A * X + C B * X ^ (2 ^ r' + 1)).natDegree
        rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_C_mul hB, natDegree_X_pow]
        have hev : Even (2 ^ r') :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : r' ≠ 0))
        intro hdvd
        have hev1 : Even (2 ^ r' + 1) := even_iff_two_dvd.mpr hdvd
        rcases hev with ⟨m, hm⟩
        rcases hev1 with ⟨m', hm'⟩
        omega
    let ψ : AddChar F ℂ := FiniteField.traceAddChar 2 F
    have hψ : ψ ≠ 1 := FiniteField.traceAddChar_ne_one 2 F
    have hprod_addChar : ∀ (s : Finset (Fin k)) (u : Fin k → F),
        (∏ j ∈ s, (ψ (u j) : ℂ)) = (ψ (∑ j ∈ s, u j) : ℂ) := fun s u ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert x t hx ih => rw [prod_insert hx, sum_insert hx, ih, AddChar.map_add_eq_mul]
    have hprod_coe : ∀ i : ℕ,
        ((∏ j : Fin k, goldCode α r (L * i + d j) : ℝ) : ℂ) = (ψ (g.eval (β ^ i)) : ℂ) := by
      intro i
      push_cast
      have hterm : ∀ j : Fin k,
          ((goldCode α r (L * i + d j) : ℝ) : ℂ) =
            (ψ (a j * β ^ i + a j ^ (2 ^ r' + 1) * (β ^ i) ^ (2 ^ r' + 1)) : ℂ) := by
        intro j
        rw [goldCode_coe_eq_traceAddChar]
        congr 1
        have h1 : α ^ (L * i + d j) = a j * β ^ i := by
          dsimp [a, β]
          rw [pow_add, pow_mul, mul_comm]
        have h2 : (α ^ (L * i + d j)) ^ (2 ^ r + 1) =
            a j ^ (2 ^ r' + 1) * (β ^ i) ^ (2 ^ r' + 1) := by
          rw [h1, pow_add, pow_one, pow_add, pow_one,
            pow_two_pow_mod_finrank hfin r (a j * β ^ i), mul_pow]
          dsimp only [r']
          ring
        rw [h2, h1]
      rw [prod_congr rfl fun j _ ↦ hterm j, hprod_addChar, sum_add_distrib]
      congr 1
      simp only [g, eval_add, eval_mul, eval_C, eval_X, eval_pow, A, B, sum_mul]
    have hsum_coe :
        ‖∑ i ∈ Icc 1 T, ∏ j : Fin k, goldCode α r (L * i + d j)‖ =
          ‖∑ i ∈ Icc 1 T, (ψ (g.eval (β ^ i)) : ℂ)‖ := by
      have hprod_coe' := hprod_coe
      push_cast at hprod_coe'
      rw [← Complex.norm_real]
      push_cast
      exact congrArg norm (sum_congr rfl fun i _ ↦ hprod_coe' i)
    have hnorm_abs : |∑ i ∈ Icc 1 T, ∏ j : Fin k, goldCode α r (L * i + d j)| =
        ‖∑ i ∈ Icc 1 T, ∏ j : Fin k, goldCode α r (L * i + d j)‖ :=
      (Real.norm_eq_abs _).symm
    rw [hnorm_abs, hsum_coe]
    let powUnits : ZMod p → Fˣ := fun t ↦ Units.mk0 (β ^ t.val) (pow_ne_zero _ hβ_ne)
    have hpowUnits_inj : Function.Injective powUnits := fun t₁ t₂ h ↦ by
      have heq : β ^ t₁.val = β ^ t₂.val := congrArg Units.val h
      exact ZMod.val_injective p (hβ.pow_inj t₁.val_lt t₂.val_lt heq)
    have hcard_F : Fintype.card F = 2 ^ n := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
        Nat.card_zmod, hfin]
    have hcard_Fu : Fintype.card Fˣ = p := by rw [Fintype.card_units, hcard_F]
    have hpowUnits_bij : Function.Bijective powUnits :=
      (Fintype.bijective_iff_injective_and_card powUnits).mpr
        ⟨hpowUnits_inj, by rw [ZMod.card, hcard_Fu]⟩
    let dlogEquiv : ZMod p ≃ Fˣ := Equiv.ofBijective powUnits hpowUnits_bij
    have hpowUnits_add : ∀ s t : ZMod p, powUnits (s + t) = powUnits s * powUnits t := by
      intro s t
      ext
      simp only [powUnits, Units.val_mk0, Units.val_mul, ← pow_add]
      have hsum_mod : s.val + t.val = (s + t).val + p * ((s.val + t.val) / p) := by
        rcases lt_or_ge (s.val + t.val) p with hlt | hge
        · rw [ZMod.val_add, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, mul_zero, add_zero]
        · have hlt2 : s.val + t.val < 2 * p := by have := s.val_lt; have := t.val_lt; omega
          have hdiv : (s.val + t.val) / p = 1 :=
            Nat.div_eq_of_lt_le (by simpa using hge) (by omega)
          have hmod : (s + t).val = s.val + t.val - p := by
            rw [ZMod.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hdiv, hmod]
          omega
      rw [hsum_mod, pow_add, pow_mul, hβ.pow_eq_one, one_pow, mul_one]
    have hdlog_mul : ∀ u v : Fˣ, dlogEquiv.symm (u * v) = dlogEquiv.symm u + dlogEquiv.symm v :=
      fun u v ↦ by
        apply dlogEquiv.injective
        rw [dlogEquiv.apply_symm_apply, eq_comm]
        change powUnits (dlogEquiv.symm u + dlogEquiv.symm v) = u * v
        rw [hpowUnits_add, show powUnits (dlogEquiv.symm u) = dlogEquiv (dlogEquiv.symm u) from rfl,
          show powUnits (dlogEquiv.symm v) = dlogEquiv (dlogEquiv.symm v) from rfl,
          dlogEquiv.apply_symm_apply, dlogEquiv.apply_symm_apply]
    have hdlog_one : dlogEquiv.symm 1 = 0 := by
      apply dlogEquiv.injective
      rw [dlogEquiv.apply_symm_apply]
      ext
      simp [dlogEquiv, powUnits]
    let dlog : F → ZMod p := fun x ↦ if hx : x = 0 then 0 else dlogEquiv.symm (Units.mk0 x hx)
    have hdlog_pow : ∀ i : ℕ, dlog (β ^ i) = (i : ZMod p) := fun i ↦ by
      have hnz : β ^ i ≠ 0 := pow_ne_zero i hβ_ne
      simp only [dlog, hnz, ↓reduceDIte]
      apply dlogEquiv.injective
      rw [dlogEquiv.apply_symm_apply]
      ext
      change β ^ i = (powUnits (i : ZMod p) : F)
      simp only [powUnits, Units.val_mk0, @ZMod.val_natCast p i]
      conv_lhs => rw [← Nat.div_add_mod i p]
      rw [pow_add, pow_mul, hβ.pow_eq_one, one_pow, one_mul]
    let χOf : ZMod p → MulChar F ℂ := fun ξ ↦
      { toFun := fun x ↦ if hx : x = 0 then 0
          else (ZMod.stdAddChar (-ξ * dlogEquiv.symm (Units.mk0 x hx)) : ℂ)
        map_one' := by simp [hdlog_one]
        map_mul' := fun x y ↦ by
          by_cases hx : x = 0
          · subst hx; simp
          · by_cases hy : y = 0
            · subst hy; simp
            · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
              simp only [hx, hy, hxy, ↓reduceDIte]
              have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
              rw [hu, hdlog_mul, mul_add, AddChar.map_add_eq_mul]
        map_nonunit' := fun x hx ↦ by
          rw [isUnit_iff_ne_zero, not_not] at hx
          subst hx
          simp }
    have hχOf_apply : ∀ (ξ : ZMod p) {x : F}, x ≠ 0 →
        χOf ξ x = (ZMod.stdAddChar (-ξ * dlog x) : ℂ) := fun ξ x hx ↦ by
      simp [χOf, dlog, hx]
    let I : Finset (ZMod p) := (range T).image fun k : ℕ ↦ (1 : ZMod p) + (k : ZMod p)
    have hI_prog : I.IsArithProgression := by
      rw [isArithProgression_iff_exists_image_range]
      refine ⟨1, 1, T, ?_⟩
      simp only [nsmul_eq_mul, mul_one, I]
    have hI_mem_iff : ∀ t : ZMod p, t ∈ I ↔ ∃ i ∈ Icc 1 T, (i : ZMod p) = t := fun t ↦ by
      simp only [I, mem_image, mem_range, mem_Icc]
      constructor
      · rintro ⟨k, hk, hkt⟩
        refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
        push_cast; rw [add_comm]; exact hkt
      · rintro ⟨i, ⟨hi1, hiT⟩, hit⟩
        refine ⟨i - 1, by omega, ?_⟩
        rw [← hit]
        have : i = 1 + (i - 1) := by omega
        nth_rw 2 [this]
        push_cast; rfl
    have hinj_Icc : ∀ i₁ ∈ Icc 1 T, ∀ i₂ ∈ Icc 1 T,
        (i₁ : ZMod p) = (i₂ : ZMod p) → i₁ = i₂ := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      simp only [mem_Icc] at hi₁ hi₂
      have hdvd : (p : ℤ) ∣ (i₂ : ℤ) - (i₁ : ℤ) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (i₁ : ℤ) (i₂ : ℤ) p).mp (by simpa using heq)
      have hbd1 : ((i₂ : ℤ) - i₁) < p := by omega
      have hbd2 : -(p : ℤ) < (i₂ : ℤ) - i₁ := by omega
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      rw [mul_zero] at hq
      omega
    have hfourier_ind : ∀ x ∈ univ.erase (0 : F),
        (if dlog x ∈ I then (1 : ℂ) else 0) =
          (p : ℂ)⁻¹ * ∑ ξ : ZMod p, ZMod.indicatorFourierSum I ξ * χOf ξ x := fun x hx ↦ by
      have hx0 : x ≠ 0 := (mem_erase.mp hx).1
      rw [sum_congr rfl fun ξ _ ↦ by
        rw [hχOf_apply ξ hx0, ZMod.indicatorFourierSum_def, sum_mul]]
      rw [sum_comm]
      have hinner : ∀ u ∈ I,
          (∑ ξ : ZMod p, ZMod.stdAddChar (ξ * u) * ZMod.stdAddChar (-ξ * dlog x)) =
            if u = dlog x then (p : ℂ) else 0 := fun u _ ↦ by
        have hch : ∀ ξ : ZMod p,
            ZMod.stdAddChar (ξ * u) * ZMod.stdAddChar (-ξ * dlog x) =
              ZMod.stdAddChar (ξ * (u - dlog x)) := fun ξ ↦ by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        simp_rw [hch, ZMod.sum_stdAddChar_mul_right, sub_eq_zero]
      rw [sum_congr rfl hinner, sum_ite_eq']
      split_ifs <;> simp [hp.ne_zero]
    have hsum_lift : (∑ i ∈ Icc 1 T, (ψ (g.eval (β ^ i)) : ℂ)) =
        ∑ x ∈ univ.erase (0 : F),
          (if dlog x ∈ I then (1 : ℂ) else 0) * (ψ (g.eval x) : ℂ) := by
      have hbij_set : (∑ i ∈ Icc 1 T, (ψ (g.eval (β ^ i)) : ℂ)) =
          ∑ x ∈ (univ.erase (0 : F)).filter (fun x ↦ dlog x ∈ I), (ψ (g.eval x) : ℂ) := by
        refine sum_bij (fun i _ ↦ β ^ i)
          (fun i hi ↦ mem_filter.mpr ⟨mem_erase.mpr ⟨pow_ne_zero i hβ_ne, mem_univ _⟩, by
            rw [hdlog_pow]; exact (hI_mem_iff _).mpr ⟨i, hi, rfl⟩⟩)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by
            have hd := congrArg dlog heq
            rw [hdlog_pow, hdlog_pow] at hd
            exact hinj_Icc i₁ hi₁ i₂ hi₂ hd)
          (fun x hx ↦ by
            obtain ⟨hx_er, hxI⟩ := mem_filter.mp hx
            have hx0 := (mem_erase.mp hx_er).1
            obtain ⟨i, hi, hit⟩ := (hI_mem_iff (dlog x)).mp hxI
            refine ⟨i, hi, ?_⟩
            have hi_pow : dlog (β ^ i) = dlog x := by rw [hdlog_pow, hit]
            simp only [dlog, pow_ne_zero i hβ_ne, hx0, ↓reduceDIte] at hi_pow
            have hu := congrArg Units.val (dlogEquiv.symm.injective hi_pow)
            exact hu)
          (fun _ _ ↦ rfl)
      rw [hbij_set, ← sum_filter_add_sum_filter_not (univ.erase (0 : F)) (fun x ↦ dlog x ∈ I)]
      simp_rw [ite_mul, one_mul, zero_mul]
      have hz1 : ∑ x ∈ (univ.erase (0 : F)).filter (fun x ↦ dlog x ∈ I),
          (if dlog x ∈ I then (ψ (g.eval x) : ℂ) else 0) =
          ∑ x ∈ (univ.erase (0 : F)).filter (fun x ↦ dlog x ∈ I), (ψ (g.eval x) : ℂ) :=
        sum_congr rfl fun x hx ↦ by simp [(mem_filter.mp hx).2]
      have hz2 : ∑ x ∈ (univ.erase (0 : F)).filter (fun x ↦ ¬ dlog x ∈ I),
          (if dlog x ∈ I then (ψ (g.eval x) : ℂ) else 0) = 0 :=
        sum_eq_zero fun x hx ↦ by simp [(mem_filter.mp hx).2]
      rw [hz1, hz2, add_zero]
    have hfourier_sum : (∑ i ∈ Icc 1 T, (ψ (g.eval (β ^ i)) : ℂ)) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p, ZMod.indicatorFourierSum I ξ *
          ∑ x ∈ univ.erase (0 : F), χOf ξ x * (ψ (g.eval x) : ℂ) := by
      rw [hsum_lift]
      calc (∑ x ∈ univ.erase (0 : F),
              (if dlog x ∈ I then (1 : ℂ) else 0) * (ψ (g.eval x) : ℂ))
          = ∑ x ∈ univ.erase (0 : F),
              ((p : ℂ)⁻¹ * ∑ ξ : ZMod p, ZMod.indicatorFourierSum I ξ * χOf ξ x) *
                (ψ (g.eval x) : ℂ) := sum_congr rfl fun x hx ↦ by rw [hfourier_ind x hx]
        _ = (p : ℂ)⁻¹ * ∑ x ∈ univ.erase (0 : F), ∑ ξ : ZMod p,
              ZMod.indicatorFourierSum I ξ * (χOf ξ x * (ψ (g.eval x) : ℂ)) := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [mul_assoc]
            congr 1
            rw [sum_mul]
            exact sum_congr rfl fun ξ _ ↦ by ring
        _ = (p : ℂ)⁻¹ * ∑ ξ : ZMod p, ZMod.indicatorFourierSum I ξ *
              ∑ x ∈ univ.erase (0 : F), χOf ξ x * (ψ (g.eval x) : ℂ) := by
            rw [sum_comm]; congr 1; exact sum_congr rfl fun ξ _ ↦ (mul_sum _ _ _).symm
    have hweil : ∀ ξ : ZMod p,
        ‖∑ x ∈ univ.erase (0 : F), χOf ξ x * (ψ (g.eval x) : ℂ)‖ ≤
          (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := fun ξ ↦
      ExponentialSum.norm_sum_mulChar_mul_addChar_poly_le (χOf ξ) hψ hg_deg1 hg_nchar
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hnorm_bound : ‖∑ i ∈ Icc 1 T, (ψ (g.eval (β ^ i)) : ℂ)‖ ≤
        3 * Real.log p * (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
      rw [hfourier_sum, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_norm : ‖∑ ξ : ZMod p, ZMod.indicatorFourierSum I ξ *
            ∑ x ∈ univ.erase (0 : F), χOf ξ x * (ψ (g.eval x) : ℂ)‖ ≤
          (3 * (p : ℝ) * Real.log p) * ((g.natDegree : ℝ) * Real.sqrt (Fintype.card F)) := by
        calc ‖∑ ξ : ZMod p, _‖
            ≤ ∑ ξ : ZMod p, ‖ZMod.indicatorFourierSum I ξ‖ *
                ‖∑ x ∈ univ.erase (0 : F), χOf ξ x * (ψ (g.eval x) : ℂ)‖ :=
              (norm_sum_le _ _).trans (sum_le_sum fun ξ _ ↦ (norm_mul _ _).le)
          _ ≤ ∑ ξ : ZMod p, ‖ZMod.indicatorFourierSum I ξ‖ *
                ((g.natDegree : ℝ) * Real.sqrt (Fintype.card F)) :=
              sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left (hweil ξ) (norm_nonneg _)
          _ = (∑ ξ : ZMod p, ‖ZMod.indicatorFourierSum I ξ‖) *
                ((g.natDegree : ℝ) * Real.sqrt (Fintype.card F)) := (sum_mul _ _ _).symm
          _ ≤ (3 * (p : ℝ) * Real.log p) * ((g.natDegree : ℝ) * Real.sqrt (Fintype.card F)) :=
              mul_le_mul_of_nonneg_right (ZMod.sum_norm_indicatorFourierSum_le hI_prog)
                (by positivity)
      calc (p : ℝ)⁻¹ * ‖∑ ξ : ZMod p, _‖
          ≤ (p : ℝ)⁻¹ * ((3 * (p : ℝ) * Real.log p) *
              ((g.natDegree : ℝ) * Real.sqrt (Fintype.card F))) :=
            mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hp_pos.le)
        _ = 3 * Real.log p * (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
            field_simp [hp_pos.ne']
    have hlog_le : Real.log p ≤ n := by
      have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        exact_mod_cast (by omega : p ≤ 2 ^ n)
      have hlog2_le1 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
      calc Real.log p ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hp_pos hp_le
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg n)
        _ = n := mul_one _
    have hdeg_le : (g.natDegree : ℝ) ≤ (2 : ℝ) ^ (2 * (r : ℝ) + 1) := by
      have h1 : g.natDegree ≤ 2 ^ (2 * r + 1) := by
        have hpow_r : 2 ^ r' ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr'_le
        have hpow_1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        have hpow_add : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ', two_mul]
        have hpow_le2 : 2 ^ (r + 1) ≤ 2 ^ (2 * r + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2 : ((2 ^ (2 * r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (r : ℝ) + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      exact (Nat.cast_le.mpr h1).trans_eq h2
    have hsqrt_eq : Real.sqrt (Fintype.card F) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [hcard_F, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have h2r_nn : 0 ≤ (2 : ℝ) ^ (2 * (r : ℝ) + 1) := by positivity
    have h2n_nn : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    calc ‖∑ i ∈ Icc 1 T, (ψ (g.eval (β ^ i)) : ℂ)‖
        ≤ 3 * Real.log p * (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := hnorm_bound
      _ ≤ 3 * (n : ℝ) * (2 : ℝ) ^ (2 * (r : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [hsqrt_eq]
          gcongr
      _ ≤ 9 * (n : ℝ) * ((2 : ℝ) ^ (2 * (r : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
          nlinarith [mul_nonneg h2r_nn h2n_nn]
      _ = 9 * (n : ℝ) * (2 : ℝ) ^ ((2 * (r : ℝ) + 1) + (n : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num)]

end Theorem3Part1

end Papers.arxiv_2404_02251
