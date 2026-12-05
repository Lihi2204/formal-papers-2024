module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunwen Chi, Kangquan Li, Longjiang Qu,
   "Constructing rotatable permutations of $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions",
   arXiv:2401.17094, https://arxiv.org/abs/2401.17094. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_17094/README.md.
-/

public import Papers.arxiv_2401_17094.UnivarRepresentation

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Univariate Elimination and Term-Count Lower Bounds for the Five Permutation Classes

This module formalizes the bivariate elimination certificates and term-count lower bounds for the
associated univariate permutation polynomials of the five infinite classes of $3$-homogeneous
rotatable permutations from Section 3 of Chi, Li, and Qu (`arXiv:2401.17094v1`), proved under
standard Lean axioms:

1. **Binary coefficient vectors and degree bound**: defines `class1Coeffs` through `class5Coeffs`
   in $\mathbb{F}_2^8$ and proves the reduced degree bound `natDegree_associatedReducedPoly_lt`.
2. **Odd-degree characteristic-$2$ root obstructions**: establishes non-vanishing of cyclotomic and
   low-degree polynomials ($1 + x + x^2$, $1 + x^3 + x^6$, $1 + x^3 + x^4$,
   $1 + x + x^2 + x^3 + x^4$, $1 + x^2 + x^3 + x^4 + x^5$) and Frobenius orbit constraints on
   roots of $1 + \omega + \omega^3$ and $1 + \omega^2 + \omega^3$ in odd-degree finite extensions
   of $\mathbb{F}_2$.
3. **Bivariate elimination and support lower bounds**: proves that for every base field $K$ of
   characteristic $2$ with $q = |K| \ge 4$ and $[K : \mathbb{F}_2]$ odd, every cubic extension
   $L / K$, and every $K$-power basis $\{1, \omega, \omega^2\}$ of $L$, the reduced univariate
   polynomial `associatedReducedPoly` of each of the five classes has at least $4$ nonzero terms
   (`four_le_card_support_class1`–`four_le_card_support_class5`).

## Main declarations

- `class1Coeffs`, `class2Coeffs`, `class3Coeffs`, `class4Coeffs`, `class5Coeffs`
- `natDegree_associatedReducedPoly_lt`
- `four_le_card_support_class1`, `four_le_card_support_class2`, `four_le_card_support_class3`,
  `four_le_card_support_class4`, `four_le_card_support_class5`

## Source correspondence

- `main.tex`, Section 3, lines 967–1000.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_17094

open Polynomial

/-! ### 1. Binary Coefficient Vectors and Degree Bound for the Five Classes -/

section ClassTemplates

/-- Binary coefficient vector of Class 1 ($f_1(x, y, z) = x^3 + y^3 + x y^2 + x^2 z + y z^2$). -/
@[expose] def class1Coeffs : Fin 8 → ZMod 2 := ![1, 0, 0, 1, 1, 0, 1, 0]

/-- Definitional unfolding of `class1Coeffs`. -/
theorem class1Coeffs_def : class1Coeffs = ![1, 0, 0, 1, 1, 0, 1, 0] := rfl

/-- Binary coefficient vector of Class 2 ($f_2(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + y z^2$). -/
@[expose] def class2Coeffs : Fin 8 → ZMod 2 := ![0, 0, 1, 1, 1, 0, 1, 0]

/-- Definitional unfolding of `class2Coeffs`. -/
theorem class2Coeffs_def : class2Coeffs = ![0, 0, 1, 1, 1, 0, 1, 0] := rfl

/-- Binary coefficient vector of Class 3 ($f_3(x, y, z) = x^3 + y z^2 + y^2 z$). -/
@[expose] def class3Coeffs : Fin 8 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1]

/-- Definitional unfolding of `class3Coeffs`. -/
theorem class3Coeffs_def : class3Coeffs = ![0, 0, 0, 0, 0, 0, 1, 1] := rfl

/-- Binary coefficient vector of Class 4 ($f_4(x, y, z) = x^3 + y^3 + x^2 y + x^2 z + y z^2$). -/
@[expose] def class4Coeffs : Fin 8 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 1, 0]

/-- Definitional unfolding of `class4Coeffs`. -/
theorem class4Coeffs_def : class4Coeffs = ![1, 0, 1, 0, 1, 0, 1, 0] := rfl

/-- Binary coefficient vector of Class 5 ($f_5(x, y, z) = x^3 + x^2 y + x y^2 + x^2 z + x z^2$). -/
@[expose] def class5Coeffs : Fin 8 → ZMod 2 := ![0, 0, 1, 1, 1, 1, 0, 0]

/-- Definitional unfolding of `class5Coeffs`. -/
theorem class5Coeffs_def : class5Coeffs = ![0, 0, 1, 1, 1, 1, 0, 0] := rfl

/-- For $1 < N$, the degree of `associatedReducedPoly q N ω a` is strictly less than $N$. -/
theorem natDegree_associatedReducedPoly_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q N : ℕ) (hN : 1 < N) (ω : L) (a : Fin 8 → ZMod 2) :
    (associatedReducedPoly (K := K) q N ω a).natDegree < N := by
  have hmon : (X ^ N - X : L[X]).Monic :=
    Monic.sub_of_left (monic_X_pow N) (by rw [degree_X, degree_X_pow]; exact_mod_cast hN)
  rw [associatedReducedPoly_def]
  have hdeg := Polynomial.degree_modByMonic_lt (associatedUnivarPoly (K := K) q ω a) hmon
  rw [degree_X_pow_sub_X hN] at hdeg
  by_cases hz : associatedUnivarPoly (K := K) q ω a %ₘ (X ^ N - X) = 0
  · simp [hz]; omega
  · rw [Polynomial.degree_eq_natDegree hz] at hdeg; exact WithBot.coe_lt_coe.mp hdeg

end ClassTemplates

/-! ### 2. Odd-Degree Characteristic-$2$ Root Obstructions -/

section OddCharTwoObstructions

private lemma pow_two_pow_finrank_eq_self {L : Type*} [Field L] [Finite L] [Algebra (ZMod 2) L]
    (x : L) : x ^ (2 ^ Module.finrank (ZMod 2) L) = x := by
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = 2 ^ Module.finrank (ZMod 2) L := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L),
      Nat.card_zmod]
  rw [← hcard, FiniteField.pow_card]

private lemma odd_finrank_extension_of_odd {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) :
    Odd (Module.finrank (ZMod 2) L) := by
  have hcard : Nat.card L = 2 ^ (3 * Module.finrank (ZMod 2) K) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hfin,
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod, ← pow_mul, mul_comm]
  have hcardL : Nat.card L = 2 ^ Module.finrank (ZMod 2) L := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L), Nat.card_zmod]
  rw [Nat.pow_right_injective (by decide) (hcardL.symm.trans hcard)]
  exact (by decide : Odd 3).mul hm

private lemma pow_three_eq_one_iff_of_odd {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod 2) L] (hodd : Odd (Module.finrank (ZMod 2) L)) {x : L} :
    x ^ 3 = 1 ↔ x = 1 :=
  ⟨fun hx ↦ (FiniteField.isPermutation_X_cube_of_odd_finrank hodd).1 (by simp [hx]),
    by rintro rfl; ring⟩

private lemma charP_two_of_algebra {R : Type*} [Field R] [Algebra (ZMod 2) R] : CharP R 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) R).injective 2

private lemma one_add_sq_ne_zero_of_odd {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod 2) L] (hodd : Odd (Module.finrank (ZMod 2) L)) {x : L} (hx1 : x ≠ 1) :
    1 + x + x ^ 2 ≠ 0 := by
  have _ : CharP L 2 := charP_two_of_algebra
  exact fun h ↦ hx1 <| (pow_three_eq_one_iff_of_odd hodd).mp <| by
    calc x ^ 3 = (1 + x) * (1 + x + x ^ 2) + 1 := by grind [CharTwo.two_eq_zero]
      _ = 1 := by rw [h, mul_zero, zero_add]

private lemma one_add_pow_three_add_pow_six_ne_zero_of_odd {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod 2) L] (hodd : Odd (Module.finrank (ZMod 2) L)) {x : L}
    (hx1 : x ≠ 1) : 1 + x ^ 3 + x ^ 6 ≠ 0 := by
  have h3 : x ^ 3 ≠ 1 := mt (pow_three_eq_one_iff_of_odd hodd).mp hx1
  rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]; exact one_add_sq_ne_zero_of_odd hodd h3

private lemma eq_zero_or_one_of_pow_sixteen_eq_self {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod 2) L] (hodd : Odd (Module.finrank (ZMod 2) L)) {x : L} (hx : x ^ 16 = x) :
    x = 0 ∨ x = 1 := by
  have _ : CharP L 2 := charP_two_of_algebra
  set d := Module.finrank (ZMod 2) L
  have hpow_step (k : ℕ) : x ^ (2 ^ (4 * k)) = x := by
    induction k with | zero => simp | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, pow_mul, ih,
        show (2 : ℕ) ^ 4 = 16 by decide, hx]
  have hself : x ^ (2 ^ d) = x := pow_two_pow_finrank_eq_self x
  have hsq : x ^ 2 = x := by
    rcases (by rcases hodd with ⟨r, hr⟩; omega : d % 4 = 1 ∨ d % 4 = 3) with h1 | h3
    · have hd : d = 4 * (d / 4) + 1 := by omega
      rw [hd, pow_add, pow_one, pow_mul, hpow_step] at hself; exact hself
    · have hd : d = 4 * (d / 4) + 3 := by omega
      rw [hd, pow_add, show (2 : ℕ) ^ 3 = 8 by decide, pow_mul, hpow_step] at hself
      calc x ^ 2 = (x ^ 8) ^ 2 := by rw [hself]
        _ = x := by simpa [← pow_mul] using hx
  have hfac : x * (x + 1) = 0 := by rw [mul_add, mul_one, ← pow_two, hsq, CharTwo.add_self_eq_zero]
  rcases mul_eq_zero.mp hfac with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (CharTwo.add_eq_zero.mp h1)

private lemma one_add_pow_three_add_pow_four_ne_zero {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod 2) L] (hodd : Odd (Module.finrank (ZMod 2) L)) {x : L} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) : 1 + x ^ 3 + x ^ 4 ≠ 0 := by
  have _ : CharP L 2 := charP_two_of_algebra
  intro h
  have hx16 : x ^ 16 = x := by
    rw [← CharTwo.add_eq_zero]
    calc x ^ 16 + x = (1 + x ^ 3 + x ^ 4) *
            (x + x ^ 4 + x ^ 5 + x ^ 7 + x ^ 9 + x ^ 10 + x ^ 11 + x ^ 12) := by
          grind [CharTwo.two_eq_zero]
      _ = 0 := by rw [h, zero_mul]
  rcases eq_zero_or_one_of_pow_sixteen_eq_self hodd hx16 with rfl | rfl <;> contradiction

private lemma one_add_to_pow_four_ne_zero {L : Type*} [Field L] [Finite L]
    [Algebra (ZMod 2) L] (hodd : Odd (Module.finrank (ZMod 2) L)) {x : L} (hx1 : x ≠ 1) :
    1 + x + x ^ 2 + x ^ 3 + x ^ 4 ≠ 0 := by
  have _ : CharP L 2 := charP_two_of_algebra
  intro h
  have hx5 : x ^ 5 = 1 := by
    calc x ^ 5 = (x + 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) + 1 := by grind [CharTwo.two_eq_zero]
      _ = 1 := by rw [h, mul_zero, zero_add]
  have hx16 : x ^ 16 = x := by rw [show x ^ 16 = (x ^ 5) ^ 3 * x by ring, hx5, one_pow, one_mul]
  rcases eq_zero_or_one_of_pow_sixteen_eq_self hodd hx16 with rfl | rfl
  · simp at h
  · exact hx1 rfl

private lemma ne_zero_of_pow_thirtytwo_eq_self {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) {x : L} (hx32 : x ^ 32 = x) (hxq : x ^ Nat.card K ≠ x) :
    False := by
  set dK := Module.finrank (ZMod 2) K
  have hcardK : Nat.card K = 2 ^ dK := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod]
  have hcardL : Nat.card L = 2 ^ (3 * dK) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hfin, hcardK, ← pow_mul, mul_comm]
  have hstep5 (k : ℕ) : x ^ (2 ^ (5 * k)) = x := by
    induction k with | zero => simp | succ k ih =>
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, pow_add, pow_mul, ih,
        show (2 : ℕ) ^ 5 = 32 by decide, hx32]
  have hLself : x ^ (2 ^ (3 * dK)) = x := by
    let _ : Fintype L := Fintype.ofFinite L
    rw [← hcardL, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hpowL (k : ℕ) : x ^ (2 ^ (3 * dK * k)) = x := by
    induction k with | zero => simp | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hLself]
  by_cases h5 : 5 ∣ dK
  · rcases h5 with ⟨k, hk⟩; exact hxq (by rw [hcardK, hk, hstep5])
  · have hmod : ∃ a b : ℕ, 5 * a + 1 = 3 * dK * b := by
      set q5 := dK / 5; have hdiv : dK = 5 * q5 + dK % 5 := (Nat.div_add_mod dK 5).symm
      have hnz : dK % 5 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h5
      rcases (by omega : dK % 5 = 1 ∨ dK % 5 = 2 ∨ dK % 5 = 3 ∨ dK % 5 = 4) with h | h | h | h
      · exact ⟨6 * q5 + 1, 2, by rw [hdiv, h]; ring⟩
      · exact ⟨3 * q5 + 1, 1, by rw [hdiv, h]; ring⟩
      · exact ⟨12 * q5 + 7, 4, by rw [hdiv, h]; ring⟩
      · exact ⟨9 * q5 + 7, 3, by rw [hdiv, h]; ring⟩
    rcases hmod with ⟨a, b, hab⟩
    have hsq : x ^ 2 = x := by
      have h1 := hpowL b; rw [← hab, pow_add, pow_one, pow_mul, hstep5] at h1; exact h1
    have hxpow (n : ℕ) : x ^ (2 ^ n) = x := by
      induction n with | zero => simp | succ n ih => rw [pow_succ, pow_mul, ih, hsq]
    exact hxq (by rw [hcardK, hxpow])

private lemma one_add_pow_two_to_five_ne_zero {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) {x : L} (hxq : x ^ Nat.card K ≠ x) :
    1 + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 ≠ 0 := by
  intro h
  have h31 : x ^ 31 = 1 := by
    calc x ^ 31 = (1 + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5) *
            (1 + x ^ 2 + x ^ 3 + x ^ 5 + x ^ 7 + x ^ 11 + x ^ 12 + x ^ 13 + x ^ 15 +
             x ^ 16 + x ^ 17 + x ^ 18 + x ^ 19 + x ^ 22 + x ^ 25 + x ^ 26) + 1 := by
          grind [CharTwo.two_eq_zero]
      _ = 1 := by rw [h, zero_mul, zero_add]
  exact ne_zero_of_pow_thirtytwo_eq_self hfin (by calc x ^ 32 = x ^ 31 * x := by ring
    _ = x := by rw [h31, one_mul]) hxq

private lemma frobenius_of_cube_trinomial_eq_zero {L : Type*} [Field L] [CharP L 2] {ω : L}
    (hω : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0) {q : ℕ} (hq : ∃ k : ℕ, q = 2 ^ k)
    (hωq : ω ^ q ≠ ω) :
    (ω ^ q = ω ^ 2 ∧ ω ^ (q ^ 2) = ω ^ 4) ∨ (ω ^ q = ω ^ 4 ∧ ω ^ (q ^ 2) = ω ^ 2) := by
  have h8 : ω ^ 8 = ω := by
    rw [← CharTwo.add_eq_zero]; rcases hω with h | h
    · rw [← mul_zero (ω + ω ^ 2 + ω ^ 3 + ω ^ 5), ← h]; grind [CharTwo.two_eq_zero]
    · rw [← mul_zero (ω + ω ^ 3 + ω ^ 4 + ω ^ 5), ← h]; grind [CharTwo.two_eq_zero]
  have hpow2 (k : ℕ) : ω ^ (2 ^ k) = ω ∨ ω ^ (2 ^ k) = ω ^ 2 ∨ ω ^ (2 ^ k) = ω ^ 4 := by
    induction k with | zero => exact Or.inl (by simp) | succ k ih =>
      rw [pow_succ, pow_mul]; rcases ih with h | h | h
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]; ring))
      · exact Or.inl (by rw [h, ← pow_mul, show 4 * 2 = 8 by decide, h8])
  rcases hq with ⟨k, rfl⟩; rcases hpow2 k with hq1 | hq2 | hq4
  · exact absurd hq1 hωq
  · exact Or.inl ⟨hq2, by rw [pow_two, pow_mul, hq2, ← pow_mul, mul_comm, pow_mul, hq2]; ring⟩
  · refine Or.inr ⟨hq4, ?_⟩
    rw [pow_two, pow_mul, hq4, ← pow_mul, mul_comm, pow_mul, hq4]
    calc (ω ^ 4) ^ 4 = (ω ^ 8) ^ 2 := by ring
      _ = ω ^ 2 := by rw [h8]

end OddCharTwoObstructions

/-! ### 3. Bitmask Polynomial Algebra and Bézout Elimination Certificates -/

section BitmaskElimination

private def wEval {L : Type*} [CommRing L] (w : L) (m : ℕ) : L :=
  if m = 0 then 0 else (if m % 2 = 1 then 1 else 0) + w * wEval w (m / 2)

private lemma wEval_zero {L : Type*} [CommRing L] (w : L) : wEval w 0 = 0 := by rw [wEval]; simp

private lemma wEval_eq {L : Type*} [CommRing L] (w : L) (m : ℕ) :
    wEval w m = (if m % 2 = 1 then 1 else 0) + w * wEval w (m / 2) := by
  by_cases hm : m = 0
  · subst hm; rw [wEval_zero]; simp
  · rw [wEval, ite_eq_right_iff]; exact fun h ↦ absurd h hm

private lemma wEval_xor {L : Type*} [CommRing L] [CharP L 2] (w : L) (a b : ℕ) :
    wEval w (a ^^^ b) = wEval w a + wEval w b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [wEval_zero]
    · rw [wEval_eq w (a ^^^ b), wEval_eq w a, wEval_eq w b]
      have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := Nat.eq_of_testBit_eq fun i ↦ by
        simp [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.testBit_xor]
      have hmod : (a ^^^ b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
        have h1 : ∀ n : ℕ, n % 2 = if n.testBit 0 then 1 else 0 := fun n ↦ by
          cases hb0 : n.testBit 0 <;> simp [Nat.testBit_zero] at hb0 ⊢ <;> omega
        rw [h1, h1 a, h1 b, Nat.testBit_xor]; cases a.testBit 0 <;> cases b.testBit 0 <;> rfl
      rw [hdiv, ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)), hmod]
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha0 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0 <;>
        simp only [ha0, hb0, ↓reduceIte, zero_ne_one, one_ne_zero] <;> grind [CharTwo.two_eq_zero]

private lemma wEval_shiftLeft {L : Type*} [CommRing L] (w : L) (b e : ℕ) :
    wEval w (b <<< e) = w ^ e * wEval w b := by
  induction e with | zero => simp | succ e ih =>
    rw [Nat.shiftLeft_succ, wEval_eq]
    simp only [Nat.mul_mod_right, zero_ne_one, ↓reduceIte, zero_add,
      Nat.mul_div_right _ (by decide : 0 < 2), ih, pow_succ']; ring

private def wMulAux (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => wMulAux a b k (if a.testBit k then acc ^^^ (b <<< k) else acc)

private def wMulBit (a b : ℕ) : ℕ := wMulAux a b a.log2.succ 0

private def wEvalK {L : Type*} [CommRing L] (w : L) (k m : ℕ) : L :=
  ∑ i ∈ Finset.range k, if m.testBit i then w ^ i else 0

private lemma wEvalK_eq_wEval {L : Type*} [CommRing L] (w : L) (k m : ℕ) (hm : m < 2 ^ k) :
    wEvalK w k m = wEval w m := by
  induction k generalizing m with
  | zero => rw [pow_zero] at hm; simp [show m = 0 by omega, wEvalK, wEval_zero]
  | succ k ih =>
    rw [wEvalK, Finset.sum_range_succ', wEval_eq,
      ← ih (m / 2) (by rw [pow_succ'] at hm; omega)]
    have hbit0 : (if m.testBit 0 then (1 : L) else 0) = if m % 2 = 1 then 1 else 0 := by
      cases hb : m.testBit 0 <;> simp [Nat.testBit_zero] at hb ⊢ <;> omega
    rw [pow_zero, hbit0, add_comm, wEvalK, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.add_comm 1 i]
    split_ifs <;> simp [pow_succ']

private lemma wEval_wMulAux {L : Type*} [CommRing L] [CharP L 2] (w : L) (k a b acc : ℕ) :
    wEval w (wMulAux a b k acc) = wEval w acc + wEvalK w k a * wEval w b := by
  induction k generalizing acc with
  | zero => simp [wMulAux, wEvalK]
  | succ k ih =>
    rw [wMulAux, ih]; conv_rhs => rw [wEvalK, Finset.sum_range_succ]
    simp only [wEvalK]
    cases hk : a.testBit k <;>
      simp only [Bool.false_eq_true, ↓reduceIte, wEval_xor, wEval_shiftLeft] <;> ring

private lemma wEval_wMulBit {L : Type*} [CommRing L] [CharP L 2] (w : L) (a b : ℕ) :
    wEval w (wMulBit a b) = wEval w a * wEval w b := by
  rw [wMulBit, wEval_wMulAux, wEval_zero, zero_add]
  by_cases ha : a = 0
  · subst ha; simp [wEvalK, wEval_zero]
  · rw [Nat.log2_eq_log_two]
    exact congrArg (· * wEval w b)
      (wEvalK_eq_wEval w (Nat.log 2 a).succ a (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a))

private def wnAddBit : List ℕ → List ℕ → List ℕ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x ^^^ y) :: wnAddBit xs ys

private def wnMulBit (a b : List ℕ) : List ℕ :=
  match a with | [] => [] | c :: cs => wnAddBit (b.map (wMulBit c)) (0 :: wnMulBit cs b)

private def wnTrimBit (p : List ℕ) : List ℕ := (p.reverse.dropWhile (· == 0)).reverse

private def wnEval {L : Type*} [CommRing L] (w n : L) : List ℕ → L
  | [] => 0 | c :: cs => wEval w c + n * wnEval w n cs

private lemma wnEval_wnAddBit {L : Type*} [CommRing L] [CharP L 2] (w n : L) (a b : List ℕ) :
    wnEval w n (wnAddBit a b) = wnEval w n a + wnEval w n b := by
  induction a generalizing b with
  | nil => simp [wnAddBit, wnEval]
  | cons x xs ih => cases b with
    | nil => simp [wnAddBit, wnEval]
    | cons y ys => simp only [wnAddBit, wnEval, wEval_xor, ih]; ring

private lemma wnEval_wnMulBit {L : Type*} [CommRing L] [CharP L 2] (w n : L) (a b : List ℕ) :
    wnEval w n (wnMulBit a b) = wnEval w n a * wnEval w n b := by
  have hmap (c : ℕ) (ys : List ℕ) : wnEval w n (ys.map (wMulBit c)) = wEval w c * wnEval w n ys :=
    by induction ys with | nil => simp [wnEval] | cons y ys ih =>
      simp [wnEval, wEval_wMulBit, ih]; ring
  induction a with
  | nil => simp [wnMulBit, wnEval]
  | cons c cs ih =>
    simp only [wnMulBit, wnEval, wnEval_wnAddBit, hmap, wEval_zero, zero_add, ih]; ring

private lemma wnEval_wnTrimBit {L : Type*} [CommRing L] (w n : L) (p : List ℕ) :
    wnEval w n (wnTrimBit p) = wnEval w n p := by
  have hrev (q : List ℕ) : wnEval w n (q.dropWhile (· == 0)).reverse = wnEval w n q.reverse := by
    induction q with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x = 0
      · subst hx; simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, ih,
          List.reverse_cons]
        have happ (u : List ℕ) : wnEval w n (u ++ [0]) = wnEval w n u := by
          induction u with
          | nil => simp [wnEval, wEval_zero]
          | cons a as iha => simp [wnEval, iha]
        exact (happ _).symm
      · simp [beq_iff_eq, hx]
  simpa [wnTrimBit] using hrev p.reverse

private def wProd : List ℕ → ℕ | [] => 1 | x :: xs => wMulBit x (wProd xs)

private lemma wEval_wProd_ne_zero {L : Type*} [Field L] [CharP L 2] {w : L} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, wEval w x ≠ 0) : wEval w (wProd xs) ≠ 0 := by
  induction xs with
  | nil => simp [wProd, ← wEvalK_eq_wEval w 1 1 (by decide), wEvalK]
  | cons x xs ih =>
    rw [wProd, wEval_wMulBit]
    exact mul_ne_zero (hxs x (by simp)) (ih fun y hy ↦ hxs y (by simp [hy]))

private lemma wEval_eq_of_bezout {L : Type*} [CommRing L] [CharP L 2] (w n : L)
    (uvR : List ℕ × List ℕ × ℕ) (A B : List ℕ)
    (hcert : wnTrimBit (wnAddBit (wnMulBit uvR.1 A) (wnMulBit uvR.2.1 B)) = [uvR.2.2])
    (hA : wnEval w n A = 0) (hB : wnEval w n B = 0) : wEval w uvR.2.2 = 0 := by
  have h := congrArg (wnEval w n) hcert
  rw [wnEval_wnTrimBit, wnEval_wnAddBit, wnEval_wnMulBit, wnEval_wnMulBit, hA, hB,
    mul_zero, mul_zero, add_zero] at h
  simpa [wnEval] using h.symm

private lemma wEval_eq_of_factor_bezout {L : Type*} [Field L] [CharP L 2] {w n : L}
    (uvR : List ℕ × List ℕ × ℕ) (A B odd cub : List ℕ)
    (hcert : wnTrimBit (wnAddBit (wnMulBit uvR.1 A) (wnMulBit uvR.2.1 B)) = [uvR.2.2])
    (hfac : wMulBit (wProd odd) (wProd cub) = uvR.2.2)
    (hodd : ∀ x ∈ odd, wEval w x ≠ 0) (hA : wnEval w n A = 0) (hB : wnEval w n B = 0) :
    wEval w (wProd cub) = 0 := by
  have hR := wEval_eq_of_bezout w n uvR A B hcert hA hB
  rw [← hfac, wEval_wMulBit] at hR
  exact (mul_eq_zero.mp hR).resolve_left (wEval_wProd_ne_zero hodd)

private lemma wEval_eq_of_gcd_bezout {L : Type*} [Field L] [CharP L 2] {w n : L}
    (uvR1 uvR2 : List ℕ × List ℕ × ℕ) (A B1 B2 : List ℕ) (s t g : ℕ) (odd cub : List ℕ)
    (hc1 : wnTrimBit (wnAddBit (wnMulBit uvR1.1 A) (wnMulBit uvR1.2.1 B1)) = [uvR1.2.2])
    (hc2 : wnTrimBit (wnAddBit (wnMulBit uvR2.1 A) (wnMulBit uvR2.2.1 B2)) = [uvR2.2.2])
    (hgcd : wMulBit s uvR1.2.2 ^^^ wMulBit t uvR2.2.2 = g)
    (hfac : wMulBit (wProd odd) (wProd cub) = g) (hodd : ∀ x ∈ odd, wEval w x ≠ 0)
    (hA : wnEval w n A = 0) (hB1 : wnEval w n B1 = 0) (hB2 : wnEval w n B2 = 0) :
    wEval w (wProd cub) = 0 := by
  have h1 := wEval_eq_of_bezout w n uvR1 A B1 hc1 hA hB1
  have h2 := wEval_eq_of_bezout w n uvR2 A B2 hc2 hA hB2
  have hg : wEval w g = 0 := by
    rw [← hgcd, wEval_xor, wEval_wMulBit, wEval_wMulBit, h1, h2, mul_zero, mul_zero, add_zero]
  rw [← hfac, wEval_wMulBit] at hg
  exact (mul_eq_zero.mp hg).resolve_left (wEval_wProd_ne_zero hodd)

private lemma wEval_cubic_mod_ne_zero {L : Type*} [Field L] [CharP L 2] {w : L}
    (mod q rem val : ℕ) (hmod : wEval w mod = 0) (hrem : wEval w rem ≠ 0)
    (hid : wMulBit mod q ^^^ rem = val) : wEval w val ≠ 0 := by
  rw [← hid, wEval_xor, wEval_wMulBit, hmod, zero_mul, zero_add]; exact hrem

private lemma wEval_odd_factor_ne_zero {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) {x : ℕ}
    (hx : x ∈ ([0x2, 0x3, 0x7, 0x19, 0x1f, 0x3d] : List ℕ)) : wEval ω x ≠ 0 := by
  have _ : CharP L 2 := charP_two_of_algebra
  have hoddL := odd_finrank_extension_of_odd hfin hm
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω0 : ω ≠ 0 := fun h ↦ hωq (by rw [h, zero_pow (Nat.card_pos.ne')])
  have hω1 : ω ≠ 1 := fun h ↦ hωq (by rw [h, one_pow])
  rcases by simpa using hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [← wEvalK_eq_wEval ω 2 0x2 (by decide), wEvalK, Finset.sum_range_succ, Nat.testBit]
      using hω0
  · rw [← wEvalK_eq_wEval ω 2 0x3 (by decide)]
    simpa [wEvalK, Finset.sum_range_succ, Nat.testBit] using mt CharTwo.add_eq_zero.mp hω1.symm
  · rw [← wEvalK_eq_wEval ω 3 0x7 (by decide)]
    simpa [wEvalK, Finset.sum_range_succ, Nat.testBit, add_assoc] using
      one_add_sq_ne_zero_of_odd hoddL hω1
  · rw [← wEvalK_eq_wEval ω 5 0x19 (by decide)]
    simpa [wEvalK, Finset.sum_range_succ, Nat.testBit, add_assoc] using
      one_add_pow_three_add_pow_four_ne_zero hoddL hω0 hω1
  · rw [← wEvalK_eq_wEval ω 5 0x1f (by decide)]
    simpa [wEvalK, Finset.sum_range_succ, Nat.testBit, add_assoc] using
      one_add_to_pow_four_ne_zero hoddL hω1
  · rw [← wEvalK_eq_wEval ω 6 0x3d (by decide)]
    simpa [wEvalK, Finset.sum_range_succ, Nat.testBit, add_assoc] using
      one_add_pow_two_to_five_ne_zero hfin hωq

private lemma elim_lin1 {L : Type*} [CommRing L] [CharP L 2] {a b c d y : L}
    (h1 : a + y * b = 0) (h2 : c + y * d = 0) : a * d + b * c = 0 := by
  grind [CharTwo.two_eq_zero]

private lemma elim_lin2 {L : Type*} [CommRing L] [CharP L 2] {a b p q y : L}
    (h1 : a + y * b = 0) (h2 : p + y ^ 2 * q = 0) : p * b ^ 2 + q * a ^ 2 = 0 := by
  grind [CharTwo.two_eq_zero]

private lemma elim_lin3 {L : Type*} [CommRing L] [CharP L 2] {a b c0 c1 c2 c3 y : L}
    (h1 : a + y * b = 0) (h2 : c0 + y * c1 + y ^ 2 * c2 + y ^ 3 * c3 = 0) :
    c0 * b ^ 3 + c1 * a * b ^ 2 + c2 * a ^ 2 * b + c3 * a ^ 3 = 0 := by
  grind [CharTwo.two_eq_zero]

private lemma elim_sq3 {L : Type*} [CommRing L] [CharP L 2] {p q c0 c1 c2 c3 y : L}
    (h1 : p + y ^ 2 * q = 0) (h2 : c0 + y * c1 + y ^ 2 * c2 + y ^ 3 * c3 = 0) :
    (c0 * q + c2 * p) ^ 2 * q + (c1 * q + c3 * p) ^ 2 * p = 0 := by
  grind [CharTwo.two_eq_zero]

private def uvR_c3_012 : List ℕ × List ℕ × ℕ :=
  ([0x618, 0x30c, 0xdb6, 0x6db, 0xc56, 0x15dc], [0x61b, 0x700, 0x1b6, 0x900, 0x46c], 0xc30)
private def uvR_c3_021 : List ℕ × List ℕ × ℕ :=
  ([0x3b1, 0x5b3, 0x653, 0xf1a, 0x12c4, 0x8b4, 0x8b8, 0x1370, 0xae0], [0x393, 0x2c0, 0x15c], 0x44)
private def uvR_c3_102 : List ℕ × List ℕ × ℕ :=
  ([0x3ee52, 0x1f729, 0x3f3da, 0x1f9ed, 0xf368, 0x79b4], [0xd99, 0x0, 0x1ab2, 0x0, 0x664], 0x45510)
private def uvR_c4_012 : List ℕ × List ℕ × ℕ :=
  ([0x9b5ffdf20, 0x67fd68b08, 0x20f6596e0, 0x107b2cb70, 0xcf8eb620, 0x8564bade8,
    0x193752b000, 0xc9ba95800, 0x62723b9a0, 0xb221d2a28],
   [0x3f4420d3b, 0x575af77c, 0xe59a6986, 0x1654cb9f0, 0xbe6b6caf], 0xfadfdc66f0)
private def uvR_c4_021 : List ℕ × List ℕ × ℕ :=
  ([0x1280ad0e, 0x382779df, 0x34292fc8, 0x3f3b34f1, 0x338779bc, 0x1ddef20b, 0x2d3a1120,
    0x861fc91, 0x22c079aa], [0x18d2e04, 0x19ade29, 0x1e5a1b2], 0x5da37850)
private def uvR_c4_102 : List ℕ × List ℕ × ℕ :=
  ([0x4ddb20, 0x26ed90, 0xd31648, 0x698b24, 0x2ead88, 0x1756c4],
   [0x1e8d0, 0x0, 0x3569, 0x0, 0x13e1], 0x46b9940)
private def uvR_c1_012A : List ℕ × List ℕ × ℕ :=
  ([0xd0f841f5738f5a207, 0x53fb13853dec0d86eb, 0xece2fef41fdd4800a0, 0x6e4609282c81e2f522,
    0xada7ea7c4cff2beb81],
   [0x101621820bf24117, 0x2f6bbb556f6a18d5, 0x36762f510936d752, 0x2de9a8cc90a891a78,
    0x1663b366675b58ceb], 0x4028aacdf729c6776f6)
private def uvR_c1_012D : List ℕ × List ℕ × ℕ :=
  ([0x5f044a110dbbfa0dc8, 0x2f82250886ddfd06e4, 0x1584e610210b108930, 0xac273081085884498,
    0x4199e900e032c83a00, 0x20ccf4807019641d00, 0x184074d048a6c47c00, 0xc203a682453623e00],
   [0x142eb4de2a5ef8f, 0x0, 0x3173299803591055, 0x0, 0xc48e4f328709be2], 0x137142992be451ae8)
private def uvR_c1_021 : List ℕ × List ℕ × ℕ :=
  ([0x144ef6e44632b64, 0x17232cf9a0617e4, 0x96ec8b23d8f800, 0x1a456324008ff70,
    0x1a383c362c20459, 0x11ba46860276f3, 0xdbac5649e1104, 0x1ec03f43bc5917, 0x1ece1188b91535],
   [0x3bb7c850d1d, 0x52c7e7b671b, 0x47cb2b82381], 0xcaaa9494945e3e0)
private def uvR_c1_102 : List ℕ × List ℕ × ℕ :=
  ([0x152971b294b98, 0x172b7ae99ecb8, 0x73bd55974554, 0x6588d07d005c, 0x118bb2902fe00,
    0x125674cc41600, 0x674872d04100, 0x6e2e283e8b00],
   [0x646923f3c, 0xcdf9655dd, 0xae6d29cf9], 0xa1f8cea3f60)
private def uvR_c2_diag : List ℕ × List ℕ × ℕ :=
  ([0x94f, 0xe8, 0x1cee, 0x94b, 0x2b2, 0x44], [0x6b, 0x22], 0x71c)
private def uvR_c2_antiA : List ℕ × List ℕ × ℕ :=
  ([0xc12fb, 0x560a2, 0x1e7388, 0xb7068, 0x25470, 0x1b160, 0xd008],
   [0x454ab, 0x96a0, 0x1170, 0xd008], 0x662c04c)
private def uvR_c2_antiD : List ℕ × List ℕ × ℕ :=
  ([0x25bc1320, 0xb5355130, 0x4599e550, 0xd4c415b8, 0x3810eb78, 0x19a02ce4, 0x834b9d0,
    0xbc724f8], [0x4d55b339, 0x17849a60, 0x834b9d0, 0xbc724f8], 0x75fc4a4ea0)

private def wEval6 {L : Type*} [CommRing L] (w : L) (m : ℕ) : L :=
  (if m % 2 = 1 then 1 else 0) + w * ((if (m / 2) % 2 = 1 then 1 else 0) +
    w * ((if (m / 4) % 2 = 1 then 1 else 0) + w * ((if (m / 8) % 2 = 1 then 1 else 0) +
      w * ((if (m / 16) % 2 = 1 then 1 else 0) + w * (if (m / 32) % 2 = 1 then 1 else 0)))))

private lemma wEval_eq_wEval6 {L : Type*} [CommRing L] (w : L) {m : ℕ} (hm : m < 64) :
    wEval w m = wEval6 w m := by
  have hm0 : m / 64 = 0 := Nat.div_eq_of_lt hm
  rw [wEval_eq, wEval_eq w (m / 2), wEval_eq w (m / 2 / 2), wEval_eq w (m / 2 / 2 / 2),
    wEval_eq w (m / 2 / 2 / 2 / 2), wEval_eq w (m / 2 / 2 / 2 / 2 / 2)]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, hm0, wEval_zero, mul_zero, add_zero, wEval6]

private lemma wEval_split6 {L : Type*} [CommRing L] (w : L) (m : ℕ) :
    wEval w m = wEval6 w (m % 64) + w ^ 6 * wEval w (m / 64) := by
  rw [wEval_eq w m, wEval_eq w (m / 2), wEval_eq w (m / 2 / 2), wEval_eq w (m / 2 / 2 / 2),
    wEval_eq w (m / 2 / 2 / 2 / 2), wEval_eq w (m / 2 / 2 / 2 / 2 / 2)]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, wEval6]
  have hm1 : m % 2 = (m % 64) % 2 := by omega
  have hm2 : (m / 2) % 2 = ((m % 64) / 2) % 2 := by omega
  have hm3 : (m / 4) % 2 = ((m % 64) / 4) % 2 := by omega
  have hm4 : (m / 8) % 2 = ((m % 64) / 8) % 2 := by omega
  have hm5 : (m / 16) % 2 = ((m % 64) / 16) % 2 := by omega
  have hm6 : (m / 32) % 2 = ((m % 64) / 32) % 2 := by omega
  rw [hm1, hm2, hm3, hm4, hm5, hm6]; ring

private lemma wEval_lt_pow24 {L : Type*} [CommRing L] (w : L) {m : ℕ} (hm : m < 16777216) :
    wEval w m = wEval6 w (m % 64) + w ^ 6 * (wEval6 w ((m / 64) % 64) +
      w ^ 6 * (wEval6 w ((m / 4096) % 64) + w ^ 6 * wEval6 w (m / 262144))) := by
  rw [wEval_split6 w m, wEval_split6 w (m / 64), wEval_split6 w (m / 64 / 64),
    wEval_eq_wEval6 w (by omega : m / 64 / 64 / 64 < 64)]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]

private def elimLin1 (a b c d : List ℕ) : List ℕ :=
  wnAddBit (wnMulBit a d) (wnMulBit b c)

private lemma wnEval_elimLin1 {L : Type*} [CommRing L] [CharP L 2] {w x y : L}
    {a b c d : List ℕ} (h1 : wnEval w x a + y * wnEval w x b = 0)
    (h2 : wnEval w x c + y * wnEval w x d = 0) : wnEval w x (elimLin1 a b c d) = 0 := by
  simp only [elimLin1, wnEval_wnAddBit, wnEval_wnMulBit]; exact elim_lin1 h1 h2

private def elimLin2 (a b p q : List ℕ) : List ℕ :=
  wnAddBit (wnMulBit p (wnMulBit b b)) (wnMulBit q (wnMulBit a a))

private lemma wnEval_elimLin2 {L : Type*} [CommRing L] [CharP L 2] {w x y : L}
    {a b p q : List ℕ} (h1 : wnEval w x a + y * wnEval w x b = 0)
    (h2 : wnEval w x p + y ^ 2 * wnEval w x q = 0) : wnEval w x (elimLin2 a b p q) = 0 := by
  simp only [elimLin2, wnEval_wnAddBit, wnEval_wnMulBit]
  simpa [pow_two] using elim_lin2 h1 h2

private def elimLin3 (a b c0 c1 c2 c3 : List ℕ) : List ℕ :=
  let a2 := wnMulBit a a; let b2 := wnMulBit b b
  wnAddBit (wnAddBit (wnMulBit c0 (wnMulBit b b2)) (wnMulBit c1 (wnMulBit a b2)))
    (wnAddBit (wnMulBit c2 (wnMulBit a2 b)) (wnMulBit c3 (wnMulBit a a2)))

private lemma wnEval_elimLin3 {L : Type*} [CommRing L] [CharP L 2] {w x y : L}
    {a b c0 c1 c2 c3 : List ℕ} (h1 : wnEval w x a + y * wnEval w x b = 0)
    (h2 : wnEval w x c0 + y * wnEval w x c1 + y ^ 2 * wnEval w x c2 + y ^ 3 * wnEval w x c3 = 0) :
    wnEval w x (elimLin3 a b c0 c1 c2 c3) = 0 := by
  simp only [elimLin3, wnEval_wnAddBit, wnEval_wnMulBit]
  have h := elim_lin3 h1 h2
  calc wnEval w x c0 * (wnEval w x b * (wnEval w x b * wnEval w x b)) +
          wnEval w x c1 * (wnEval w x a * (wnEval w x b * wnEval w x b)) +
          (wnEval w x c2 * (wnEval w x a * wnEval w x a * wnEval w x b) +
            wnEval w x c3 * (wnEval w x a * (wnEval w x a * wnEval w x a)))
      = wnEval w x c0 * wnEval w x b ^ 3 + wnEval w x c1 * wnEval w x a * wnEval w x b ^ 2 +
          wnEval w x c2 * wnEval w x a ^ 2 * wnEval w x b +
          wnEval w x c3 * wnEval w x a ^ 3 := by grind [CharTwo.two_eq_zero]
    _ = 0 := h

private def elimSq3 (p q c0 c1 c2 c3 : List ℕ) : List ℕ :=
  let e0 := wnAddBit (wnMulBit c0 q) (wnMulBit c2 p)
  let e1 := wnAddBit (wnMulBit c1 q) (wnMulBit c3 p)
  wnAddBit (wnMulBit (wnMulBit e0 e0) q) (wnMulBit (wnMulBit e1 e1) p)

private lemma wnEval_elimSq3 {L : Type*} [CommRing L] [CharP L 2] {w x y : L}
    {p q c0 c1 c2 c3 : List ℕ} (h1 : wnEval w x p + y ^ 2 * wnEval w x q = 0)
    (h2 : wnEval w x c0 + y * wnEval w x c1 + y ^ 2 * wnEval w x c2 + y ^ 3 * wnEval w x c3 = 0) :
    wnEval w x (elimSq3 p q c0 c1 c2 c3) = 0 := by
  simp only [elimSq3, wnEval_wnAddBit, wnEval_wnMulBit]
  simpa [pow_two] using elim_sq3 h1 h2

private lemma wEval_cub_prod {L : Type*} [Field L] [CharP L 2] {w : L} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x = 0xb ∨ x = 0xd) (h : wEval w (wProd xs) = 0) :
    1 + w + w ^ 3 = 0 ∨ 1 + w ^ 2 + w ^ 3 = 0 := by
  induction xs with
  | nil =>
    rw [wProd, wEval_eq_wEval6 w (by decide)] at h; simp only [wEval6] at h; norm_num at h
  | cons x xs ih =>
    rw [wProd, wEval_wMulBit, mul_eq_zero] at h
    rcases h with hx | hxs'
    · rcases hxs x (by simp) with rfl | rfl
      · rw [wEval_eq_wEval6 w (by decide)] at hx; simp only [wEval6] at hx; norm_num at hx
        exact Or.inl (by linear_combination hx)
      · rw [wEval_eq_wEval6 w (by decide)] at hx; simp only [wEval6] at hx; norm_num at hx
        exact Or.inr (by linear_combination hx)
    · exact ih (fun y hy ↦ hxs y (by simp [hy])) hxs'

private lemma wEval_cub_prod_eq {L : Type*} [Field L] [CharP L 2] {w : L} {c : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x = c) (h : wEval w (wProd xs) = 0) : wEval w c = 0 := by
  induction xs with
  | nil =>
    rw [wProd, wEval_eq_wEval6 w (by decide)] at h; simp only [wEval6] at h; norm_num at h
  | cons x xs ih =>
    rw [wProd, wEval_wMulBit, mul_eq_zero] at h
    rcases h with hx | hxs'
    · rwa [← hxs x (by simp)]
    · exact ih (fun y hy ↦ hxs y (by simp [hy])) hxs'

private def wnEval6 {L : Type*} [CommRing L] (w n : L) : List ℕ → L
  | [] => 0 | c :: cs => wEval6 w c + n * wnEval6 w n cs

private lemma wnEval_eq_wnEval6 {L : Type*} [CommRing L] (w n : L) (xs : List ℕ)
    (hxs : xs.all (· < 64) = true) : wnEval w n xs = wnEval6 w n xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
    simp only [wnEval, wnEval6, wEval_eq_wEval6 w hxs.1, ih hxs.2]

private lemma elimLin2Full_eq_zero {L : Type*} [CommRing L] [CharP L 2] {w x y : L}
    {a b c0 c1 c2 : List ℕ} (h1 : wnEval w x a + y * wnEval w x b = 0)
    (h2 : wnEval w x c0 + y * wnEval w x c1 + y ^ 2 * wnEval w x c2 = 0) :
    wnEval w x (wnAddBit (wnAddBit (wnMulBit c0 (wnMulBit b b))
      (wnMulBit c1 (wnMulBit a b))) (wnMulBit c2 (wnMulBit a a))) = 0 := by
  simp only [wnEval_wnAddBit, wnEval_wnMulBit]
  calc wnEval w x c0 * (wnEval w x b * wnEval w x b) +
          wnEval w x c1 * (wnEval w x a * wnEval w x b) +
          wnEval w x c2 * (wnEval w x a * wnEval w x a)
      = wnEval w x b ^ 2 * (wnEval w x c0 + y * wnEval w x c1 + y ^ 2 * wnEval w x c2) +
          (wnEval w x a + y * wnEval w x b) *
            (wnEval w x c1 * wnEval w x b +
              wnEval w x c2 * (wnEval w x a + y * wnEval w x b)) := by grind [CharTwo.two_eq_zero]
    _ = 0 := by rw [h1, h2]; ring

end BitmaskElimination

/-! ### 4. Support Lower Bounds ($|F.\mathrm{support}| \ge 4$ for $q \ge 4$) -/

section SupportLowerBounds

private lemma cubicBilinear_class1 {L : Type*} [CommRing L] (u v : Fin 3 → L) :
    cubicBilinear class1Coeffs u v =
      u 0 * v 0 ^ 2 + u 1 * v 1 ^ 2 + u 0 * v 1 ^ 2 + u 2 * v 0 ^ 2 + u 1 * v 2 ^ 2 := by
  simp only [cubicBilinear_def, class1Coeffs_def, ZMod.val_one, ZMod.val_zero, Nat.cast_one,
    Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    one_mul, zero_mul, add_zero]

private lemma cubicBilinear_class2 {L : Type*} [CommRing L] (u v : Fin 3 → L) :
    cubicBilinear class2Coeffs u v =
      u 0 * v 0 ^ 2 + u 1 * v 0 ^ 2 + u 0 * v 1 ^ 2 + u 2 * v 0 ^ 2 + u 1 * v 2 ^ 2 := by
  simp only [cubicBilinear_def, class2Coeffs_def, ZMod.val_one, ZMod.val_zero, Nat.cast_one,
    Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    one_mul, zero_mul, add_zero]

private lemma cubicBilinear_class3 {L : Type*} [CommRing L] (u v : Fin 3 → L) :
    cubicBilinear class3Coeffs u v = u 0 * v 0 ^ 2 + u 1 * v 2 ^ 2 + u 2 * v 1 ^ 2 := by
  simp only [cubicBilinear_def, class3Coeffs_def, ZMod.val_one, ZMod.val_zero, Nat.cast_one,
    Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    one_mul, zero_mul, add_zero]

private lemma cubicBilinear_class4 {L : Type*} [CommRing L] (u v : Fin 3 → L) :
    cubicBilinear class4Coeffs u v =
      u 0 * v 0 ^ 2 + u 1 * v 1 ^ 2 + u 1 * v 0 ^ 2 + u 2 * v 0 ^ 2 + u 1 * v 2 ^ 2 := by
  simp only [cubicBilinear_def, class4Coeffs_def, ZMod.val_one, ZMod.val_zero, Nat.cast_one,
    Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    one_mul, zero_mul, add_zero]

private lemma cubicBilinear_class5 {L : Type*} [CommRing L] (u v : Fin 3 → L) :
    cubicBilinear class5Coeffs u v =
      u 0 * v 0 ^ 2 + u 1 * v 0 ^ 2 + u 0 * v 1 ^ 2 + u 2 * v 0 ^ 2 + u 0 * v 2 ^ 2 := by
  simp only [cubicBilinear_def, class5Coeffs_def, ZMod.val_one, ZMod.val_zero, Nat.cast_one,
    Nat.cast_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    one_mul, zero_mul, add_zero]

private lemma scaledUnivarCoeff_swap {L : Type*} [CommRing L] (ω τ ν : L) (a : Fin 8 → ZMod 2)
    (i j : Fin 3) :
    scaledUnivarCoeff ω ν τ a i j =
      scaledUnivarCoeff ω τ ν a (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) := by
  fin_cases i <;> fin_cases j <;>
    simp [scaledUnivarCoeff_def, cubicBilinear_def, vVec_apply, rotVec_apply,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
      show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide] <;> ring

private lemma swap_coeff_zero {L : Type*} [CommRing L] {ω τ ν : L} {a : Fin 8 → ZMod 2}
    {i j i' j' : Fin 3} (hi : Equiv.swap 1 2 i = i') (hj : Equiv.swap 1 2 j = j')
    (h : scaledUnivarCoeff ω τ ν a i' j' = 0) : scaledUnivarCoeff ω ν τ a i j = 0 := by
  rw [scaledUnivarCoeff_swap, hi, hj]; exact h

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

private lemma monomial_cases_of_card_le_three {L : Type*} [Field L] (M : Fin 3 → Fin 3 → L)
    (hrow : ∀ i : Fin 3, ∃ j : Fin 3, M i j ≠ 0) (hcol : ∀ j : Fin 3, ∃ i : Fin 3, M i j ≠ 0)
    (hcard : let _ := Classical.propDecidable
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M p.1 p.2 ≠ 0).card ≤ 3) :
    (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0) ∨
    (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0) ∨
    (M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0) ∨
    (M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0) ∨
    (M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0) ∨
    (M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0) := by
  classical
  let S := Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ M p.1 p.2 ≠ 0
  have hScard : S.card ≤ 3 := by convert hcard
  let R (i : Fin 3) : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 ↦ M i j ≠ 0
  have hSrow : S = Finset.univ.biUnion fun i : Fin 3 ↦ (R i).image (i, ·) := by
    ext ⟨i, j⟩; simp [S, R]
  have hsumR : ∑ i : Fin 3, (R i).card = S.card := by
    rw [hSrow, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ (Finset.card_image_of_injective _ fun _ _ h ↦ ?_).symm
      exact (Prod.ext_iff.mp h).2
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ ?_
      simp only [Finset.mem_image] at ha hb
      obtain ⟨_, _, h1⟩ := ha; obtain ⟨_, _, h2⟩ := hb
      exact hij ((Prod.ext_iff.mp h1).1.trans (Prod.ext_iff.mp h2).1.symm)
  have hRge (i : Fin 3) : 1 ≤ (R i).card := by
    obtain ⟨j, hj⟩ := hrow i; exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨by simp, hj⟩⟩
  have hR1 (i : Fin 3) : (R i).card = 1 := by
    have hsum : (R 0).card + (R 1).card + (R 2).card ≤ 3 := by
      rw [← Fin.sum_univ_three (fun k ↦ (R k).card), hsumR]; exact hScard
    have h0 := hRge 0; have h1 := hRge 1; have h2 := hRge 2
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  let C (j : Fin 3) : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ M i j ≠ 0
  have hScol : S = Finset.univ.biUnion fun j : Fin 3 ↦ (C j).image (·, j) := by
    ext ⟨i, j⟩; simp [S, C]
  have hsumC : ∑ j : Fin 3, (C j).card = S.card := by
    rw [hScol, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ (Finset.card_image_of_injective _ fun _ _ h ↦ ?_).symm
      exact (Prod.ext_iff.mp h).1
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ ?_
      simp only [Finset.mem_image] at ha hb
      obtain ⟨_, _, h1⟩ := ha; obtain ⟨_, _, h2⟩ := hb
      exact hij ((Prod.ext_iff.mp h1).2.trans (Prod.ext_iff.mp h2).2.symm)
  have hCge (j : Fin 3) : 1 ≤ (C j).card := by
    obtain ⟨i, hi⟩ := hcol j; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩
  have hC1 (j : Fin 3) : (C j).card = 1 := by
    have hsum : (C 0).card + (C 1).card + (C 2).card ≤ 3 := by
      rw [← Fin.sum_univ_three (fun k ↦ (C k).card), hsumC]; exact hScard
    have h0 := hCge 0; have h1 := hCge 1; have h2 := hCge 2
    rcases fin3_cases j with rfl | rfl | rfl <;> omega
  obtain ⟨j0, hj0⟩ := hrow 0; obtain ⟨j1, hj1⟩ := hrow 1; obtain ⟨j2, hj2⟩ := hrow 2
  have hneq (i₁ i₂ j : Fin 3) (hne : i₁ ≠ i₂) (h1 : M i₁ j ≠ 0) (h2 : M i₂ j ≠ 0) : False := by
    have hsub : ({i₁, i₂} : Finset (Fin 3)) ⊆ C j := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp, by assumption⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hC1 j] at hle; omega
  have hrow_eq (i j k : Fin 3) (hj : M i j ≠ 0) (hne : k ≠ j) : M i k = 0 := by
    by_contra hk
    have hsub : ({j, k} : Finset (Fin 3)) ⊆ R i := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp, by assumption⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm, hR1 i] at hle; omega
  rcases fin3_cases j0 with rfl | rfl | rfl <;>
    rcases fin3_cases j1 with rfl | rfl | rfl <;>
    rcases fin3_cases j2 with rfl | rfl | rfl
  all_goals
    first
    | exact absurd (hneq 0 1 _ (by decide) hj0 hj1) id
    | exact absurd (hneq 0 2 _ (by decide) hj0 hj2) id
    | exact absurd (hneq 1 2 _ (by decide) hj1 hj2) id
    | exact Or.inl ⟨hrow_eq 0 0 1 hj0 (by decide), hrow_eq 0 0 2 hj0 (by decide),
        hrow_eq 1 1 0 hj1 (by decide), hrow_eq 1 1 2 hj1 (by decide),
        hrow_eq 2 2 0 hj2 (by decide), hrow_eq 2 2 1 hj2 (by decide)⟩
    | exact Or.inr (Or.inl ⟨hrow_eq 0 0 1 hj0 (by decide), hrow_eq 0 0 2 hj0 (by decide),
        hrow_eq 1 2 0 hj1 (by decide), hrow_eq 1 2 1 hj1 (by decide),
        hrow_eq 2 1 0 hj2 (by decide), hrow_eq 2 1 2 hj2 (by decide)⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hrow_eq 0 1 0 hj0 (by decide),
        hrow_eq 0 1 2 hj0 (by decide), hrow_eq 1 0 1 hj1 (by decide),
        hrow_eq 1 0 2 hj1 (by decide), hrow_eq 2 2 0 hj2 (by decide),
        hrow_eq 2 2 1 hj2 (by decide)⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hrow_eq 0 1 0 hj0 (by decide),
        hrow_eq 0 1 2 hj0 (by decide), hrow_eq 1 2 0 hj1 (by decide),
        hrow_eq 1 2 1 hj1 (by decide), hrow_eq 2 0 1 hj2 (by decide),
        hrow_eq 2 0 2 hj2 (by decide)⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hrow_eq 0 2 0 hj0 (by decide),
        hrow_eq 0 2 1 hj0 (by decide), hrow_eq 1 0 1 hj1 (by decide),
        hrow_eq 1 0 2 hj1 (by decide), hrow_eq 2 1 0 hj2 (by decide),
        hrow_eq 2 1 2 hj2 (by decide)⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hrow_eq 0 2 0 hj0 (by decide),
        hrow_eq 0 2 1 hj0 (by decide), hrow_eq 1 1 0 hj1 (by decide),
        hrow_eq 1 1 2 hj1 (by decide), hrow_eq 2 0 1 hj2 (by decide),
        hrow_eq 2 0 2 hj2 (by decide)⟩))))

private lemma wEval_odd_list {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) {xs : List ℕ}
    (hsub : xs.all ([0x2, 0x3, 0x7, 0x19, 0x1f, 0x3d].contains ·) = true) :
    ∀ x ∈ xs, wEval ω x ≠ 0 := by
  intro x hx
  have hmem : x ∈ ([0x2, 0x3, 0x7, 0x19, 0x1f, 0x3d] : List ℕ) := by
    have h1 := List.all_eq_true.mp hsub x hx
    simpa [List.contains_iff_mem] using h1
  exact wEval_odd_factor_ne_zero hfin hm hli hmem

private lemma class3_impossible_tau_nu {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω τ ν : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (hω3 : ω ^ 3 ≠ 1)
    (hcases : (scaledUnivarCoeff ω τ ν class3Coeffs 0 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class3Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class3Coeffs 1 2 = 0) ∨
      (scaledUnivarCoeff ω τ ν class3Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class3Coeffs 1 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class3Coeffs 2 2 = 0) ∨
      (scaledUnivarCoeff ω τ ν class3Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class3Coeffs 1 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class3Coeffs 1 1 = 0)) : False := by
  have _ : CharP L 2 := charP_two_of_algebra
  have h1w3 : 1 + ω ^ 3 ≠ 0 := mt CharTwo.add_eq_zero.mp (fun h ↦ hω3 h.symm)
  have hprim {x : L} (h : (1 + ω ^ 3) * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left h1w3
  have ⟨hM02, hM12, hM01, hM11, hM22⟩ :
      (scaledUnivarCoeff ω τ ν class3Coeffs 0 2 = 0 →
        wnEval ω τ [0x0, 0x1, 0x1, 0x2] + ν * wnEval ω τ [0x1, 0x2, 0x2] = 0) ∧
      (scaledUnivarCoeff ω τ ν class3Coeffs 1 2 = 0 →
        wnEval ω τ [0x2, 0x0, 0x5] + ν * wnEval ω τ [0x5, 0x0, 0x2] = 0) ∧
      (scaledUnivarCoeff ω τ ν class3Coeffs 0 1 = 0 →
        wnEval ω τ [0x0, 0x1] + ν * wnEval ω τ [0x1, 0x2] + ν ^ 2 * wnEval ω τ [0x1, 0x2] +
          ν ^ 3 * wnEval ω τ [0x2] = 0) ∧
      (scaledUnivarCoeff ω τ ν class3Coeffs 1 1 = 0 →
        wnEval ω τ [0x2] + ν * wnEval ω τ [0x5] + ν ^ 2 * wnEval ω τ [0x5] +
          ν ^ 3 * wnEval ω τ [0x2] = 0) ∧
      (scaledUnivarCoeff ω τ ν class3Coeffs 2 2 = 0 →
        wnEval ω τ [0x2, 0x5, 0x5, 0x2] = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hprim
    all_goals
      rw [← h]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
      simp only [scaledUnivarCoeff_def, cubicBilinear_class3, vVec_apply, rotVec_apply]
      norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
  have h1ne : wEval ω (wProd []) ≠ 0 := by
    rw [wProd, wEval_eq_wEval6 ω (by decide)]; norm_num [wEval6]
  rcases hcases with ⟨c01, c02, c12⟩ | ⟨c02, c11, c22⟩ | ⟨c02, c12, c11⟩
  · exact h1ne (wEval_eq_of_factor_bezout uvR_c3_012
      (elimLin1 [0x0, 0x1, 0x1, 0x2] [0x1, 0x2, 0x2] [0x2, 0x0, 0x5] [0x5, 0x0, 0x2])
      (elimLin3 [0x0, 0x1, 0x1, 0x2] [0x1, 0x2, 0x2] [0x0, 0x1] [0x1, 0x2] [0x1, 0x2] [0x2])
      [0x2, 0x2, 0x2, 0x2, 0x3, 0x3, 0x3, 0x7, 0x7] [] rfl rfl (wEval_odd_list hfin hm hli rfl)
      (wnEval_elimLin1 (hM02 c02) (hM12 c12)) (wnEval_elimLin3 (hM02 c02) (hM01 c01)))
  · exact h1ne (wEval_eq_of_factor_bezout uvR_c3_021 [0x2, 0x5, 0x5, 0x2]
      (elimLin3 [0x0, 0x1, 0x1, 0x2] [0x1, 0x2, 0x2] [0x2] [0x5] [0x5] [0x2])
      [0x2, 0x2, 0x3, 0x3, 0x3, 0x3] [] rfl rfl (wEval_odd_list hfin hm hli rfl)
      (hM22 c22) (wnEval_elimLin3 (hM02 c02) (hM11 c11)))
  · exact h1ne (wEval_eq_of_factor_bezout uvR_c3_102
      (elimLin1 [0x0, 0x1, 0x1, 0x2] [0x1, 0x2, 0x2] [0x2, 0x0, 0x5] [0x5, 0x0, 0x2])
      (elimLin3 [0x2, 0x0, 0x5] [0x5, 0x0, 0x2] [0x2] [0x5] [0x5] [0x2])
      [0x2, 0x2, 0x2, 0x2, 0x3, 0x3, 0x7, 0x7, 0x7, 0x7, 0x7, 0x7] [] rfl rfl
      (wEval_odd_list hfin hm hli rfl)
      (wnEval_elimLin1 (hM02 c02) (hM12 c12)) (wnEval_elimLin3 (hM12 c12) (hM11 c11)))

private lemma class4_impossible_tau_nu {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω τ ν : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2])
    (hcub : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
      (τ = ω ^ 2 ∧ ν = ω ^ 4) ∨ (τ = ω ^ 4 ∧ ν = ω ^ 2))
    (hcases : (scaledUnivarCoeff ω τ ν class4Coeffs 0 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class4Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class4Coeffs 1 2 = 0) ∨
      (scaledUnivarCoeff ω τ ν class4Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class4Coeffs 1 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class4Coeffs 2 2 = 0) ∨
      (scaledUnivarCoeff ω τ ν class4Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class4Coeffs 1 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class4Coeffs 1 1 = 0)) : False := by
  have _ : CharP L 2 := charP_two_of_algebra
  have hoddL := odd_finrank_extension_of_odd hfin hm
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω1 : ω ≠ 1 := fun h ↦ hωq (by rw [h, one_pow])
  have h1w7 : 1 + ω + ω ^ 2 ≠ 0 := one_add_sq_ne_zero_of_odd hoddL hω1
  have hprim {x : L} (h : (1 + ω + ω ^ 2) * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left h1w7
  have ⟨hM02, hM12, hM01, hM11, hM22⟩ :
      (scaledUnivarCoeff ω τ ν class4Coeffs 0 2 = 0 →
        wnEval ω τ [0x2, 0x3, 0x2, 0x1] + ν * wnEval ω τ [0x3, 0x4, 0x1, 0x6] = 0) ∧
      (scaledUnivarCoeff ω τ ν class4Coeffs 1 2 = 0 →
        wnEval ω τ [0x4] + ν * wnEval ω τ [0xb, 0x0, 0xd] = 0) ∧
      (scaledUnivarCoeff ω τ ν class4Coeffs 0 1 = 0 →
        wnEval ω τ [0x2, 0x3] + ν * wnEval ω τ [0x3, 0x4] + ν ^ 2 * wnEval ω τ [0x2, 0x1] +
          ν ^ 3 * wnEval ω τ [0x1, 0x6] = 0) ∧
      (scaledUnivarCoeff ω τ ν class4Coeffs 1 1 = 0 →
        wnEval ω τ [0x4] + ν * wnEval ω τ [0xb] + ν ^ 2 * wnEval ω τ [] +
          ν ^ 3 * wnEval ω τ [0xd] = 0) ∧
      (scaledUnivarCoeff ω τ ν class4Coeffs 2 2 = 0 →
        wnEval ω τ [0x4, 0xb, 0x0, 0xd] = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hprim
    all_goals
      rw [← h]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
      simp only [scaledUnivarCoeff_def, cubicBilinear_class4, vVec_apply, rotVec_apply]
      norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
  have hc02 : scaledUnivarCoeff ω τ ν class4Coeffs 0 2 = 0 := by
    rcases hcases with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  have hkill : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 := by
    rcases hcases with ⟨c01, c02, c12⟩ | ⟨c02, c11, c22⟩ | ⟨c02, c12, c11⟩
    · exact wEval_cub_prod (by decide) <| wEval_eq_of_factor_bezout uvR_c4_012
        (elimLin1 [0x2, 0x3, 0x2, 0x1] [0x3, 0x4, 0x1, 0x6] [0x4] [0xb, 0x0, 0xd])
        (elimLin3 [0x2, 0x3, 0x2, 0x1] [0x3, 0x4, 0x1, 0x6]
          [0x2, 0x3] [0x3, 0x4] [0x2, 0x1] [0x1, 0x6])
        [0x2, 0x2, 0x2, 0x2, 0x3, 0x1f, 0x1f, 0x1f, 0x3d, 0x3d] [0xb, 0xb, 0xb, 0xd] rfl rfl
        (wEval_odd_list hfin hm hli rfl)
        (wnEval_elimLin1 (hM02 c02) (hM12 c12)) (wnEval_elimLin3 (hM02 c02) (hM01 c01))
    · exact wEval_cub_prod (by decide) <| wEval_eq_of_factor_bezout uvR_c4_021
        [0x4, 0xb, 0x0, 0xd]
        (elimLin3 [0x2, 0x3, 0x2, 0x1] [0x3, 0x4, 0x1, 0x6] [0x4] [0xb] [] [0xd])
        [0x2, 0x2, 0x2, 0x2, 0x1f, 0x1f, 0x1f, 0x3d] [0xb, 0xb, 0xb] rfl rfl
        (wEval_odd_list hfin hm hli rfl) (hM22 c22) (wnEval_elimLin3 (hM02 c02) (hM11 c11))
    · exact wEval_cub_prod (by decide) <| wEval_eq_of_factor_bezout uvR_c4_102
        (elimLin1 [0x2, 0x3, 0x2, 0x1] [0x3, 0x4, 0x1, 0x6] [0x4] [0xb, 0x0, 0xd])
        (elimLin3 [0x4] [0xb, 0x0, 0xd] [0x4] [0xb] [] [0xd])
        [0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x1f, 0x3d, 0x3d] [0xb, 0xd] rfl rfl
        (wEval_odd_list hfin hm hli rfl)
        (wnEval_elimLin1 (hM02 c02) (hM12 c12)) (wnEval_elimLin3 (hM12 c12) (hM11 c11))
  have hw0x3 : wEval ω 0x3 ≠ 0 := wEval_odd_factor_ne_zero hfin hm hli (by decide)
  have hw0x7 : wEval ω 0x7 ≠ 0 := wEval_odd_factor_ne_zero hfin hm hli (by decide)
  have hw0x5 : wEval ω 0x5 ≠ 0 := by
    rw [wEval_eq_wEval6 ω (by decide)]; norm_num [wEval6]
    intro h; apply hω1; rw [← CharTwo.add_eq_zero]
    exact sq_eq_zero_iff.mp (by calc (ω + 1) ^ 2 = 1 + ω * ω := by grind [CharTwo.two_eq_zero]
      _ = 0 := h)
  rcases hkill with h0b | h0d
  · have hm0b : wEval ω 0xb = 0 := by
      rw [wEval_eq_wEval6 ω (by decide)]; norm_num [wEval6]; linear_combination h0b
    rcases hcub (Or.inl h0b) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply wEval_cubic_mod_ne_zero 0xb 0xadf 0x3 0x499a hm0b hw0x3 rfl
      rw [wEval_lt_pow24 ω (by decide), ← hc02]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class4, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]
    · rcases hcases with ⟨c01, _, _⟩ | ⟨_, c11, _⟩ | ⟨_, _, c11⟩
      · apply wEval_cubic_mod_ne_zero 0xb 0xadf 0x3 0x499a hm0b hw0x3 rfl
        rw [wEval_lt_pow24 ω (by decide), ← c01]
        simp only [scaledUnivarCoeff_def, cubicBilinear_class4, vVec_apply, rotVec_apply]
        norm_num [wEval6]; grind [CharTwo.two_eq_zero]
      all_goals
        apply wEval_cubic_mod_ne_zero 0xb 0x171 0x3 0x818 hm0b hw0x3 rfl
        rw [wEval_lt_pow24 ω (by decide), ← c11]
        simp only [scaledUnivarCoeff_def, cubicBilinear_class4, vVec_apply, rotVec_apply]
        norm_num [wEval6]; grind [CharTwo.two_eq_zero]
  · have hm0d : wEval ω 0xd = 0 := by
      rw [wEval_eq_wEval6 ω (by decide)]; norm_num [wEval6]; linear_combination h0d
    rcases hcub (Or.inr h0d) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply wEval_cubic_mod_ne_zero 0xd 0xf6b 0x5 0x499a hm0d hw0x5 rfl
      rw [wEval_lt_pow24 ω (by decide), ← hc02]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class4, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]
    · apply wEval_cubic_mod_ne_zero 0xd 0xfdf1 0x7 0x4e5ba hm0d hw0x7 rfl
      rw [wEval_lt_pow24 ω (by decide), ← hc02]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class4, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]

private lemma class1_impossible_tau_nu {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω τ ν : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2])
    (hcub : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
      (τ = ω ^ 2 ∧ ν = ω ^ 4) ∨ (τ = ω ^ 4 ∧ ν = ω ^ 2))
    (hcases : (scaledUnivarCoeff ω τ ν class1Coeffs 0 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 1 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 2 0 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 2 1 = 0) ∨
      (scaledUnivarCoeff ω τ ν class1Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 1 0 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 1 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 2 2 = 0) ∨
      (scaledUnivarCoeff ω τ ν class1Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 1 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 2 0 = 0 ∧
        scaledUnivarCoeff ω τ ν class1Coeffs 2 1 = 0)) : False := by
  have _ : CharP L 2 := charP_two_of_algebra
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω1 : ω ≠ 1 := fun h ↦ hωq (by rw [h, one_pow])
  have ⟨hM01, hM21, hM12, hM20, hM10, hM11, hM22⟩ :
      (scaledUnivarCoeff ω τ ν class1Coeffs 0 1 = 0 →
        wnEval ω ν [0x6, 0xb, 0x1c, 0x3] + τ * wnEval ω ν [0xb, 0x1c, 0x3, 0x13] = 0) ∧
      (scaledUnivarCoeff ω τ ν class1Coeffs 2 1 = 0 →
        wnEval ω ν [0x10, 0x0, 0x1a] + τ * wnEval ω ν [0x33, 0x0, 0x25] = 0) ∧
      (scaledUnivarCoeff ω τ ν class1Coeffs 1 2 = 0 →
        wnEval ω ν [0x10, 0x33] + τ ^ 2 * wnEval ω ν [0x1a, 0x25] = 0) ∧
      (scaledUnivarCoeff ω τ ν class1Coeffs 2 0 = 0 →
        wnEval ω ν [0x8, 0x0, 0x6] + τ * wnEval ω ν [0x7, 0x0, 0xd] +
          τ ^ 2 * wnEval ω ν [0x6, 0x0, 0x7] + τ ^ 3 * wnEval ω ν [0xd, 0x0, 0xa] = 0) ∧
      (scaledUnivarCoeff ω τ ν class1Coeffs 1 0 = 0 →
        wnEval ω ν [0x8, 0x7, 0x6, 0xd] + τ ^ 2 * wnEval ω ν [0x6, 0xd, 0x7, 0xa] = 0) ∧
      (scaledUnivarCoeff ω τ ν class1Coeffs 1 1 = 0 →
        wnEval ω ν [0x10, 0x33, 0x1a, 0x25] = 0) ∧
      (scaledUnivarCoeff ω τ ν class1Coeffs 2 2 = 0 →
        wnEval ω ν [0x10] + τ * wnEval ω ν [0x33] + τ ^ 2 * wnEval ω ν [0x1a] +
          τ ^ 3 * wnEval ω ν [0x25] = 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    all_goals
      rw [← h]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
      simp only [scaledUnivarCoeff_def, cubicBilinear_class1, vVec_apply, rotVec_apply]
      norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
  have hc02 : scaledUnivarCoeff ω τ ν class1Coeffs 0 2 = 0 := by
    rcases hcases with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hkill : wEval ω 0xd = 0 := by
    rcases hcases with ⟨c01, _, c12, c20, c21⟩ | ⟨_, c10, c11, c22⟩ | ⟨_, c11, c20, c21⟩
    · exact wEval_cub_prod_eq (by decide) <| wEval_eq_of_gcd_bezout uvR_c1_012A uvR_c1_012D
        (elimLin1 [0x6, 0xb, 0x1c, 0x3] [0xb, 0x1c, 0x3, 0x13] [0x10, 0x0, 0x1a] [0x33, 0x0, 0x25])
        (elimLin2 [0x10, 0x0, 0x1a] [0x33, 0x0, 0x25] [0x10, 0x33] [0x1a, 0x25])
        (elimLin3 [0x10, 0x0, 0x1a] [0x33, 0x0, 0x25]
          [0x8, 0x0, 0x6] [0x7, 0x0, 0xd] [0x6, 0x0, 0x7] [0xd, 0x0, 0xa])
        0xf4f175a613 0x393da8192a2b1 0x354d12 [0x2, 0x3, 0x7, 0x7, 0x19, 0x19, 0x1f] [0xd]
        rfl rfl rfl rfl (wEval_odd_list hfin hm hli rfl)
        (wnEval_elimLin1 (hM01 c01) (hM21 c21))
        (wnEval_elimLin2 (hM21 c21) (hM12 c12))
        (wnEval_elimLin3 (hM21 c21) (hM20 c20))
    · exact wEval_cub_prod_eq (by decide) <| wEval_eq_of_factor_bezout uvR_c1_021
        [0x10, 0x33, 0x1a, 0x25]
        (elimSq3 [0x8, 0x7, 0x6, 0xd] [0x6, 0xd, 0x7, 0xa] [0x10] [0x33] [0x1a] [0x25])
        [0x2, 0x2, 0x2, 0x2, 0x2, 0x7, 0x7, 0x1f, 0x1f, 0x1f, 0x1f, 0x1f, 0x1f, 0x1f, 0x1f,
          0x1f, 0x1f, 0x1f] [0xd, 0xd] rfl rfl (wEval_odd_list hfin hm hli rfl)
        (hM11 c11) (wnEval_elimSq3 (hM10 c10) (hM22 c22))
    · exact wEval_cub_prod_eq (by decide) <| wEval_eq_of_factor_bezout uvR_c1_102
        [0x10, 0x33, 0x1a, 0x25]
        (elimLin3 [0x10, 0x0, 0x1a] [0x33, 0x0, 0x25]
          [0x8, 0x0, 0x6] [0x7, 0x0, 0xd] [0x6, 0x0, 0x7] [0xd, 0x0, 0xa])
        [0x2, 0x2, 0x2, 0x2, 0x2, 0x7, 0x7, 0x7, 0x7, 0x19, 0x19, 0x19, 0x1f, 0x1f, 0x1f] [0xd, 0xd]
        rfl rfl (wEval_odd_list hfin hm hli rfl)
        (hM11 c11) (wnEval_elimLin3 (hM21 c21) (hM20 c20))
  have h0d : 1 + ω ^ 2 + ω ^ 3 = 0 := by
    rw [wEval_eq_wEval6 ω (by decide)] at hkill; norm_num [wEval6] at hkill
    linear_combination hkill
  have hw0x2 : wEval ω 0x2 ≠ 0 := wEval_odd_factor_ne_zero hfin hm hli (by decide)
  have hw0x5 : wEval ω 0x5 ≠ 0 := by
    rw [wEval_eq_wEval6 ω (by decide)]; norm_num [wEval6]
    intro h; apply hω1; rw [← CharTwo.add_eq_zero]
    exact sq_eq_zero_iff.mp (by calc (ω + 1) ^ 2 = 1 + ω * ω := by grind [CharTwo.two_eq_zero]
      _ = 0 := h)
  rcases hcub (Or.inr h0d) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply wEval_cubic_mod_ne_zero 0xd 0xf6b 0x5 0x499a hkill hw0x5 rfl
    rw [wEval_lt_pow24 ω (by decide), ← hc02]
    simp only [scaledUnivarCoeff_def, cubicBilinear_class1, vVec_apply, rotVec_apply]
    norm_num [wEval6]; grind [CharTwo.two_eq_zero]
  · rcases hcases with ⟨_, _, c12, _, _⟩ | ⟨_, _, c11, _⟩ | ⟨_, c11, _, _⟩
    · apply wEval_cubic_mod_ne_zero 0xd 0x1c65 0x5 0x8edc hkill hw0x5 rfl
      rw [wEval_lt_pow24 ω (by decide), ← c12]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class1, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]
    all_goals
      apply wEval_cubic_mod_ne_zero 0xd 0x1d6 0x2 0x83c hkill hw0x2 rfl
      rw [wEval_lt_pow24 ω (by decide), ← c11]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class1, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]

private lemma class2_impossible_tau_nu {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω τ ν : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) (hω3 : ω ^ 3 ≠ 1)
    (hcub : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
      (τ = ω ^ 2 ∧ ν = ω ^ 4) ∨ (τ = ω ^ 4 ∧ ν = ω ^ 2))
    (hcases : (scaledUnivarCoeff ω τ ν class2Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class2Coeffs 1 1 = 0 ∧
        scaledUnivarCoeff ω τ ν class2Coeffs 2 2 = 0) ∨
      (scaledUnivarCoeff ω τ ν class2Coeffs 0 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class2Coeffs 1 2 = 0 ∧
        scaledUnivarCoeff ω τ ν class2Coeffs 2 0 = 0 ∧
        scaledUnivarCoeff ω τ ν class2Coeffs 2 1 = 0)) : False := by
  have _ : CharP L 2 := charP_two_of_algebra
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω1 : ω ≠ 1 := fun h ↦ hωq (by rw [h, one_pow])
  have h1w : 1 + ω ≠ 0 := mt CharTwo.add_eq_zero.mp hω1.symm
  have h1w3 : 1 + ω ^ 3 ≠ 0 := mt CharTwo.add_eq_zero.mp (fun h ↦ hω3 h.symm)
  have hp1 {x : L} (h : (1 + ω) * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left h1w
  have hp3 {x : L} (h : (1 + ω ^ 3) * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left h1w3
  rcases hcases with ⟨c02, c11, c22⟩ | ⟨c02, c12, c20, c21⟩
  · have ⟨hm02, hm11, hm22⟩ :
        (wnEval ω τ [0x4, 0x5, 0xa, 0x2] + ν * wnEval ω τ [0x5, 0x8, 0x2, 0x1] = 0) ∧
        (wnEval ω τ [0x2] + ν * wnEval ω τ [0x7] + ν ^ 2 * wnEval ω τ [0x2] = 0) ∧
        (wnEval ω τ [0x2, 0x7, 0x2] = 0) := by
      refine ⟨hp1 ?_, hp3 ?_, hp3 ?_⟩
      · rw [← c02]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
      · rw [← c11]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
      · rw [← c22]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
    have h1ne : wEval ω (wProd []) ≠ 0 := by
      rw [wProd, wEval_eq_wEval6 ω (by decide)]; norm_num [wEval6]
    exact h1ne (wEval_eq_of_factor_bezout uvR_c2_diag [0x2, 0x7, 0x2]
      (wnAddBit (wnAddBit (wnMulBit [0x2] (wnMulBit [0x5, 0x8, 0x2, 0x1] [0x5, 0x8, 0x2, 0x1]))
        (wnMulBit [0x7] (wnMulBit [0x4, 0x5, 0xa, 0x2] [0x5, 0x8, 0x2, 0x1])))
        (wnMulBit [0x2] (wnMulBit [0x4, 0x5, 0xa, 0x2] [0x4, 0x5, 0xa, 0x2])))
      [0x2, 0x2, 0x3, 0x3, 0x7, 0x7, 0x7] [] rfl rfl (wEval_odd_list hfin hm hli rfl)
      hm22 (elimLin2Full_eq_zero hm02 hm11))
  · have ⟨hm21, hm12, hm02, hm20⟩ :
        (wnEval ω ν [0x2, 0x0, 0x2] + τ * wnEval ω ν [0x7] = 0) ∧
        (wnEval ω ν [0x2, 0x7] + τ ^ 2 * wnEval ω ν [0x2] = 0) ∧
        (wnEval ω ν [0x4, 0x5] + τ * wnEval ω ν [0x5, 0x8] +
          τ ^ 2 * wnEval ω ν [0xa, 0x2] + τ ^ 3 * wnEval ω ν [0x2, 0x1] = 0) ∧
        (wnEval ω ν [0x6, 0x0, 0x2] + τ * wnEval ω ν [0x5, 0x0, 0x4] +
          τ ^ 2 * wnEval ω ν [0x2, 0x0, 0x3] + τ ^ 3 * wnEval ω ν [0x4, 0x0, 0x1] = 0) := by
      refine ⟨hp3 ?_, hp3 ?_, hp1 ?_, hp1 ?_⟩
      · rw [← c21]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
      · rw [← c12]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
      · rw [← c02]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
      · rw [← c20]; (repeat rw [wnEval_eq_wnEval6 _ _ _ rfl])
        simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
        norm_num [wnEval6, wEval6]; grind [CharTwo.two_eq_zero]
    have hm0b : wEval ω 0xb = 0 := wEval_cub_prod_eq (by decide) <|
      wEval_eq_of_gcd_bezout uvR_c2_antiA uvR_c2_antiD
        (elimLin2 [0x2, 0x0, 0x2] [0x7] [0x2, 0x7] [0x2])
        (elimLin3 [0x2, 0x0, 0x2] [0x7] [0x4, 0x5] [0x5, 0x8] [0xa, 0x2] [0x2, 0x1])
        (elimLin3 [0x2, 0x0, 0x2] [0x7]
          [0x6, 0x0, 0x2] [0x5, 0x0, 0x4] [0x2, 0x0, 0x3] [0x4, 0x0, 0x1])
        0x4e1c4b 0x544 0x7334 [0x2, 0x2, 0x3, 0x7, 0x7, 0x7, 0x7] [0xb] rfl rfl rfl rfl
        (wEval_odd_list hfin hm hli rfl)
        (wnEval_elimLin2 hm21 hm12) (wnEval_elimLin3 hm21 hm02) (wnEval_elimLin3 hm21 hm20)
    have h0b : 1 + ω + ω ^ 3 = 0 := by
      rw [wEval_eq_wEval6 ω (by decide)] at hm0b; norm_num [wEval6] at hm0b
      linear_combination hm0b
    have hw0x3 : wEval ω 0x3 ≠ 0 := wEval_odd_factor_ne_zero hfin hm hli (by decide)
    rcases hcub (Or.inl h0b) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply wEval_cubic_mod_ne_zero 0xb 0x1d9 0x3 0xca0 hm0b hw0x3 rfl
      rw [wEval_lt_pow24 ω (by decide), ← c02]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]
    · apply wEval_cubic_mod_ne_zero 0xb 0x12f9 0x3 0xa0c0 hm0b hw0x3 rfl
      rw [wEval_lt_pow24 ω (by decide), ← c02]
      simp only [scaledUnivarCoeff_def, cubicBilinear_class2, vVec_apply, rotVec_apply]
      norm_num [wEval6]; grind [CharTwo.two_eq_zero]

private lemma four_le_card_support_of_det {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2])
    (a : Fin 8 → ZMod 2) (hdet : (coeffPairMatrix ω a).det ≠ 0)
    (habs : let τ := ω ^ Nat.card K; let ν := ω ^ (Nat.card K ^ 2)
      let M := scaledUnivarCoeff ω τ ν a
      (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0) → False)
    (habs2 : let τ := ω ^ Nat.card K; let ν := ω ^ (Nat.card K ^ 2)
      let M := scaledUnivarCoeff ω τ ν a
      (M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0) → False)
    (habs3 : let τ := ω ^ Nat.card K; let ν := ω ^ (Nat.card K ^ 2)
      let M := scaledUnivarCoeff ω τ ν a
      (M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0) → False)
    (habs4 : let τ := ω ^ Nat.card K; let ν := ω ^ (Nat.card K ^ 2)
      let M := scaledUnivarCoeff ω τ ν a
      (M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0) → False)
    (habs5 : let τ := ω ^ Nat.card K; let ν := ω ^ (Nat.card K ^ 2)
      let M := scaledUnivarCoeff ω τ ν a
      (M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 2 = 0) → False)
    (habs6 : let τ := ω ^ Nat.card K; let ν := ω ^ (Nat.card K ^ 2)
      let M := scaledUnivarCoeff ω τ ν a
      (M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0) → False) :
    4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω a).support.card := by
  classical
  have hcardL := card_extension_eq_cube hfin
  rw [associatedReducedPoly_eq_associatedUnivarPoly (Nat.card K) (Nat.card L) hq hcardL,
    card_support_associatedUnivarPoly hfin hq hli]
  by_contra hlt; have hle : _ ≤ 3 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  obtain ⟨h1, h2, h3⟩ := omega_conjugates_distinct hfin hli
  obtain ⟨hrow, hcol⟩ := scaledUnivarCoeff_row_col_ne_zero h1 h2 h3 a hdet
  rcases monomial_cases_of_card_le_three _ hrow hcol hle with h | h | h | h | h | h
  · exact habs h
  · exact habs2 h
  · exact habs3 h
  · exact habs4 h
  · exact habs5 h
  · exact habs6 h

private lemma odd_ext_helpers {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K] [Algebra (ZMod 2) L]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K)) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    Odd (Module.finrank (ZMod 2) L) ∧ ω ≠ 0 ∧ ω ≠ 1 ∧
      (1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
        (ω ^ Nat.card K = ω ^ 2 ∧ ω ^ (Nat.card K ^ 2) = ω ^ 4) ∨
          (ω ^ Nat.card K = ω ^ 4 ∧ ω ^ (Nat.card K ^ 2) = ω ^ 2)) ∧
      (1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
        (ω ^ (Nat.card K ^ 2) = ω ^ 2 ∧ ω ^ Nat.card K = ω ^ 4) ∨
          (ω ^ (Nat.card K ^ 2) = ω ^ 4 ∧ ω ^ Nat.card K = ω ^ 2)) := by
  have _ : CharP L 2 := charP_two_of_algebra
  obtain ⟨h1, _, _⟩ := omega_conjugates_distinct hfin hli
  have hoddL := odd_finrank_extension_of_odd hfin hm
  have hω0 : ω ≠ 0 := fun h ↦ h1 (by rw [h, zero_pow (Nat.card_pos.ne')])
  have hω1 : ω ≠ 1 := fun h ↦ h1 (by rw [h, one_pow])
  have hcardK : ∃ k : ℕ, Nat.card K = 2 ^ k := ⟨Module.finrank (ZMod 2) K, by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod]⟩
  have hcub : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
      (ω ^ Nat.card K = ω ^ 2 ∧ ω ^ (Nat.card K ^ 2) = ω ^ 4) ∨
        (ω ^ Nat.card K = ω ^ 4 ∧ ω ^ (Nat.card K ^ 2) = ω ^ 2) :=
    fun h ↦ frobenius_of_cube_trinomial_eq_zero h hcardK h1
  have hcub' : 1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 →
      (ω ^ (Nat.card K ^ 2) = ω ^ 2 ∧ ω ^ Nat.card K = ω ^ 4) ∨
        (ω ^ (Nat.card K ^ 2) = ω ^ 4 ∧ ω ^ Nat.card K = ω ^ 2) :=
    fun h ↦ (hcub h).symm.imp (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
  exact ⟨hoddL, hω0, hω1, hcub, hcub'⟩

/-- For $q \ge 4$, `associatedReducedPoly` of Class 1 over $L / K$ ($[L : K] = 3$,
$[K : \mathbb{F}_2]$ odd) has at least $4$ nonzero terms for any basis $\{1, \omega, \omega^2\}$. -/
theorem four_le_card_support_class1 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs).support.card := by
  let _ : Algebra (ZMod 2) L := ((algebraMap K L).comp (algebraMap (ZMod 2) K)).toAlgebra
  have _ : CharP L 2 := (RingHom.charP_iff_charP (algebraMap (ZMod 2) L) 2).mp inferInstance
  obtain ⟨hoddL, _, hω1, hcub, hcub'⟩ := odd_ext_helpers hfin hm hli
  have hdet : (coeffPairMatrix ω class1Coeffs).det ≠ 0 := by
    have hd : (coeffPairMatrix ω class1Coeffs).det = 1 + ω ^ 3 + ω ^ 6 := by
      rw [Matrix.det_fin_three]; simp only [coeffPairMatrix_def, Matrix.of_apply,
        cubicBilinear_class1, rotVec_apply, Pi.single_apply, Fin.isValue]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hd]; exact one_add_pow_three_add_pow_six_ne_zero_of_odd hoddL hω1
  refine four_le_card_support_of_det hfin hq hli class1Coeffs hdet
    (fun ⟨c01, c02, _, c12, c20, c21⟩ ↦
      class1_impossible_tau_nu hfin hm hli hcub (Or.inl ⟨c01, c02, c12, c20, c21⟩))
    (fun ⟨_, c02, c10, c11, _, c22⟩ ↦
      class1_impossible_tau_nu hfin hm hli hcub (Or.inr (Or.inl ⟨c02, c10, c11, c22⟩)))
    (fun ⟨_, c02, c11, _, c20, c21⟩ ↦
      class1_impossible_tau_nu hfin hm hli hcub (Or.inr (Or.inr ⟨c02, c11, c20, c21⟩)))
    (fun ⟨_, c02, c10, c11, _, c22⟩ ↦
      class1_impossible_tau_nu hfin hm hli hcub (Or.inr (Or.inl ⟨c02, c10, c11, c22⟩)))
    (fun ⟨_, c01, c11, _, c20, c22⟩ ↦ class1_impossible_tau_nu hfin hm hli hcub' (Or.inr (Or.inl ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c20,
      swap_coeff_zero rfl rfl c22, swap_coeff_zero rfl rfl c11⟩)))
    (fun ⟨_, c01, c10, c12, _, c22⟩ ↦ class1_impossible_tau_nu hfin hm hli hcub' (Or.inr (Or.inr ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c22,
      swap_coeff_zero rfl rfl c10, swap_coeff_zero rfl rfl c12⟩)))

/-- For $q \ge 4$, `associatedReducedPoly` of Class 2 over $L / K$ ($[L : K] = 3$,
$[K : \mathbb{F}_2]$ odd) has at least $4$ nonzero terms for any basis $\{1, \omega, \omega^2\}$. -/
theorem four_le_card_support_class2 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class2Coeffs).support.card := by
  let _ : Algebra (ZMod 2) L := ((algebraMap K L).comp (algebraMap (ZMod 2) K)).toAlgebra
  have _ : CharP L 2 := (RingHom.charP_iff_charP (algebraMap (ZMod 2) L) 2).mp inferInstance
  obtain ⟨hoddL, _, hω1, hcub, hcub'⟩ := odd_ext_helpers hfin hm hli
  have hω3 : ω ^ 3 ≠ 1 := mt (pow_three_eq_one_iff_of_odd hoddL).mp hω1
  have h1w3 : 1 + ω ^ 3 ≠ 0 := mt CharTwo.add_eq_zero.mp (fun h ↦ hω3 h.symm)
  have hdet : (coeffPairMatrix ω class2Coeffs).det ≠ 0 := by
    have hd : (coeffPairMatrix ω class2Coeffs).det = (1 + ω ^ 3) ^ 2 := by
      rw [Matrix.det_fin_three]; simp only [coeffPairMatrix_def, Matrix.of_apply,
        cubicBilinear_class2, rotVec_apply, Pi.single_apply, Fin.isValue]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hd]; exact pow_ne_zero 2 h1w3
  refine four_le_card_support_of_det hfin hq hli class2Coeffs hdet
    (fun ⟨_, c02, _, c12, c20, c21⟩ ↦
      class2_impossible_tau_nu hfin hm hli hω3 hcub (Or.inr ⟨c02, c12, c20, c21⟩))
    (fun ⟨_, c02, _, c11, _, c22⟩ ↦
      class2_impossible_tau_nu hfin hm hli hω3 hcub (Or.inl ⟨c02, c11, c22⟩))
    (fun ⟨_, c02, _, c12, c20, c21⟩ ↦
      class2_impossible_tau_nu hfin hm hli hω3 hcub (Or.inr ⟨c02, c12, c20, c21⟩))
    (fun ⟨_, c02, _, c11, _, c22⟩ ↦
      class2_impossible_tau_nu hfin hm hli hω3 hcub (Or.inl ⟨c02, c11, c22⟩))
    (fun ⟨_, c01, c11, _, _, c22⟩ ↦ class2_impossible_tau_nu hfin hm hli hω3 hcub' (Or.inl ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c22, swap_coeff_zero rfl rfl c11⟩))
    (fun ⟨_, c01, c10, c12, c21, _⟩ ↦ class2_impossible_tau_nu hfin hm hli hω3 hcub' (Or.inr ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c21,
      swap_coeff_zero rfl rfl c10, swap_coeff_zero rfl rfl c12⟩))

/-- For $q \ge 4$, `associatedReducedPoly` of Class 3 over $L / K$ ($[L : K] = 3$,
$[K : \mathbb{F}_2]$ odd) has at least $4$ nonzero terms for any basis $\{1, \omega, \omega^2\}$. -/
theorem four_le_card_support_class3 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs).support.card := by
  let _ : Algebra (ZMod 2) L := ((algebraMap K L).comp (algebraMap (ZMod 2) K)).toAlgebra
  have _ : CharP L 2 := (RingHom.charP_iff_charP (algebraMap (ZMod 2) L) 2).mp inferInstance
  obtain ⟨hoddL, _, hω1, _, _⟩ := odd_ext_helpers hfin hm hli
  have hω3 : ω ^ 3 ≠ 1 := mt (pow_three_eq_one_iff_of_odd hoddL).mp hω1
  have h1w3 : 1 + ω ^ 3 ≠ 0 := mt CharTwo.add_eq_zero.mp (fun h ↦ hω3 h.symm)
  have hdet : (coeffPairMatrix ω class3Coeffs).det ≠ 0 := by
    have hd : (coeffPairMatrix ω class3Coeffs).det = (1 + ω ^ 3) ^ 2 := by
      rw [Matrix.det_fin_three]; simp only [coeffPairMatrix_def, Matrix.of_apply,
        cubicBilinear_class3, rotVec_apply, Pi.single_apply, Fin.isValue]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hd]; exact pow_ne_zero 2 h1w3
  refine four_le_card_support_of_det hfin hq hli class3Coeffs hdet
    (fun ⟨c01, c02, _, c12, _, _⟩ ↦
      class3_impossible_tau_nu hfin hm hli hω3 (Or.inl ⟨c01, c02, c12⟩))
    (fun ⟨_, c02, _, c11, _, c22⟩ ↦
      class3_impossible_tau_nu hfin hm hli hω3 (Or.inr (Or.inl ⟨c02, c11, c22⟩)))
    (fun ⟨_, c02, c11, c12, _, _⟩ ↦
      class3_impossible_tau_nu hfin hm hli hω3 (Or.inr (Or.inr ⟨c02, c12, c11⟩)))
    (fun ⟨_, c02, _, c11, _, c22⟩ ↦
      class3_impossible_tau_nu hfin hm hli hω3 (Or.inr (Or.inl ⟨c02, c11, c22⟩)))
    (fun ⟨_, c01, c11, _, _, c22⟩ ↦ class3_impossible_tau_nu hfin hm hli hω3 (Or.inr (Or.inl ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c22, swap_coeff_zero rfl rfl c11⟩)))
    (fun ⟨_, c01, _, _, c21, c22⟩ ↦ class3_impossible_tau_nu hfin hm hli hω3 (Or.inr (Or.inr ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c21, swap_coeff_zero rfl rfl c22⟩)))

/-- For $q \ge 4$, `associatedReducedPoly` of Class 4 over $L / K$ ($[L : K] = 3$,
$[K : \mathbb{F}_2]$ odd) has at least $4$ nonzero terms for any basis $\{1, \omega, \omega^2\}$. -/
theorem four_le_card_support_class4 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs).support.card := by
  let _ : Algebra (ZMod 2) L := ((algebraMap K L).comp (algebraMap (ZMod 2) K)).toAlgebra
  have _ : CharP L 2 := (RingHom.charP_iff_charP (algebraMap (ZMod 2) L) 2).mp inferInstance
  obtain ⟨hoddL, hω0, hω1, hcub, hcub'⟩ := odd_ext_helpers hfin hm hli
  have hdet : (coeffPairMatrix ω class4Coeffs).det ≠ 0 := by
    have hd : (coeffPairMatrix ω class4Coeffs).det = ω * (1 + ω + ω ^ 2) ^ 2 := by
      rw [Matrix.det_fin_three]; simp only [coeffPairMatrix_def, Matrix.of_apply,
        cubicBilinear_class4, rotVec_apply, Pi.single_apply, Fin.isValue]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hd]; exact mul_ne_zero hω0 (pow_ne_zero 2 (one_add_sq_ne_zero_of_odd hoddL hω1))
  refine four_le_card_support_of_det hfin hq hli class4Coeffs hdet
    (fun ⟨c01, c02, _, c12, _, _⟩ ↦
      class4_impossible_tau_nu hfin hm hli hcub (Or.inl ⟨c01, c02, c12⟩))
    (fun ⟨_, c02, _, c11, _, c22⟩ ↦
      class4_impossible_tau_nu hfin hm hli hcub (Or.inr (Or.inl ⟨c02, c11, c22⟩)))
    (fun ⟨_, c02, c11, c12, _, _⟩ ↦
      class4_impossible_tau_nu hfin hm hli hcub (Or.inr (Or.inr ⟨c02, c12, c11⟩)))
    (fun ⟨_, c02, _, c11, _, c22⟩ ↦
      class4_impossible_tau_nu hfin hm hli hcub (Or.inr (Or.inl ⟨c02, c11, c22⟩)))
    (fun ⟨_, c01, c11, _, _, c22⟩ ↦ class4_impossible_tau_nu hfin hm hli hcub' (Or.inr (Or.inl ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c22, swap_coeff_zero rfl rfl c11⟩)))
    (fun ⟨_, c01, _, _, c21, c22⟩ ↦ class4_impossible_tau_nu hfin hm hli hcub' (Or.inr (Or.inr ⟨
      swap_coeff_zero rfl rfl c01, swap_coeff_zero rfl rfl c21, swap_coeff_zero rfl rfl c22⟩)))

/-- For $q \ge 4$, `associatedReducedPoly` of Class 5 over $L / K$ ($[L : K] = 3$,
$[K : \mathbb{F}_2]$ odd) has at least $4$ nonzero terms for any basis $\{1, \omega, \omega^2\}$. -/
theorem four_le_card_support_class5 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class5Coeffs).support.card := by
  let _ : Algebra (ZMod 2) L := ((algebraMap K L).comp (algebraMap (ZMod 2) K)).toAlgebra
  have _ : CharP L 2 := (RingHom.charP_iff_charP (algebraMap (ZMod 2) L) 2).mp inferInstance
  obtain ⟨h1, h2, _⟩ := omega_conjugates_distinct hfin hli
  obtain ⟨hoddL, hω0, hω1, _, _⟩ := odd_ext_helpers hfin hm hli
  have hτ0 : ω ^ Nat.card K ≠ 0 := pow_ne_zero _ hω0
  have hν0 : ω ^ (Nat.card K ^ 2) ≠ 0 := pow_ne_zero _ hω0
  have h1w2 : 1 + ω + ω ^ 2 ≠ 0 := one_add_sq_ne_zero_of_odd hoddL hω1
  have hdet : (coeffPairMatrix ω class5Coeffs).det ≠ 0 := by
    have hd : (coeffPairMatrix ω class5Coeffs).det = ω * (1 + ω + ω ^ 2) ^ 2 := by
      rw [Matrix.det_fin_three]; simp only [coeffPairMatrix_def, Matrix.of_apply,
        cubicBilinear_class5, rotVec_apply, Pi.single_apply, Fin.isValue]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hd]; exact mul_ne_zero hω0 (pow_ne_zero 2 h1w2)
  have h11 : scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) class5Coeffs 1 1 ≠ 0 := by
    have hf : scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) class5Coeffs 1 1 =
        ω * ω ^ (Nat.card K ^ 2) * (1 + ω + ω ^ 2) * (ω + ω ^ (Nat.card K ^ 2)) := by
      simp only [scaledUnivarCoeff_def, cubicBilinear_class5, vVec_apply, rotVec_apply]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hf]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hω0 hν0) h1w2)
      (mt CharTwo.add_eq_zero.mp h2.symm)
  have h22 : scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) class5Coeffs 2 2 ≠ 0 := by
    have hf : scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) class5Coeffs 2 2 =
        ω * ω ^ Nat.card K * (1 + ω + ω ^ 2) * (ω + ω ^ Nat.card K) := by
      simp only [scaledUnivarCoeff_def, cubicBilinear_class5, vVec_apply, rotVec_apply]
      norm_num; grind [CharTwo.two_eq_zero]
    rw [hf]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hω0 hτ0) h1w2)
      (mt CharTwo.add_eq_zero.mp h1.symm)
  have hnot12 : ¬ (scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) class5Coeffs 1 2 = 0
      ∧ scaledUnivarCoeff ω (ω ^ Nat.card K) (ω ^ (Nat.card K ^ 2)) class5Coeffs 2 1 = 0) := by
    rintro ⟨hc12, hc21⟩
    have hf1 : ω * (1 + ω + ω ^ 2) * ((ω ^ Nat.card K) ^ 2 + ω * ω ^ (Nat.card K ^ 2)) = 0 := by
      rw [← hc12]; simp only [scaledUnivarCoeff_def, cubicBilinear_class5, vVec_apply, rotVec_apply]
      norm_num; grind [CharTwo.two_eq_zero]
    have hf2 : ω * (1 + ω + ω ^ 2) * ((ω ^ (Nat.card K ^ 2)) ^ 2 + ω * ω ^ Nat.card K) = 0 := by
      rw [← hc21]; simp only [scaledUnivarCoeff_def, cubicBilinear_class5, vVec_apply, rotVec_apply]
      norm_num; grind [CharTwo.two_eq_zero]
    have hτ2 : (ω ^ Nat.card K) ^ 2 = ω * ω ^ (Nat.card K ^ 2) := CharTwo.add_eq_zero.mp <|
      (mul_eq_zero.mp hf1).resolve_left (mul_ne_zero hω0 h1w2)
    have hν2 : (ω ^ (Nat.card K ^ 2)) ^ 2 = ω * ω ^ Nat.card K := CharTwo.add_eq_zero.mp <|
      (mul_eq_zero.mp hf2).resolve_left (mul_ne_zero hω0 h1w2)
    have hpow4 : (ω ^ Nat.card K) ^ 4 = ω ^ 3 * ω ^ Nat.card K := by
      calc (ω ^ Nat.card K) ^ 4 = ((ω ^ Nat.card K) ^ 2) ^ 2 := by ring
        _ = ω ^ 2 * (ω ^ (Nat.card K ^ 2)) ^ 2 := by rw [hτ2]; ring
        _ = ω ^ 3 * ω ^ Nat.card K := by rw [hν2]; ring
    have hcub3 : (ω ^ Nat.card K * ω⁻¹) ^ 3 = 1 := by
      have hc : ω ^ Nat.card K * ((ω ^ Nat.card K) ^ 3 - ω ^ 3) = 0 := by
        calc ω ^ Nat.card K * ((ω ^ Nat.card K) ^ 3 - ω ^ 3) =
            (ω ^ Nat.card K) ^ 4 - ω ^ 3 * ω ^ Nat.card K := by ring
          _ = 0 := by rw [hpow4, sub_self]
      have h3 : (ω ^ Nat.card K) ^ 3 = ω ^ 3 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hτ0)
      rw [mul_pow, h3, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hω0)]
    have h1eq := (pow_three_eq_one_iff_of_odd hoddL).mp hcub3
    exact h1 (by rw [show ω ^ Nat.card K = (ω ^ Nat.card K * ω⁻¹) * ω by
      rw [mul_assoc, inv_mul_cancel₀ hω0, mul_one], h1eq, one_mul])
  refine four_le_card_support_of_det hfin hq hli class5Coeffs hdet
    (fun ⟨_, _, _, c12, _, c21⟩ ↦ hnot12 ⟨c12, c21⟩) (fun ⟨_, _, _, c11, _, _⟩ ↦ h11 c11)
    (fun ⟨_, _, c11, _, _, _⟩ ↦ h11 c11) (fun ⟨_, _, _, c11, _, _⟩ ↦ h11 c11)
    (fun ⟨_, _, c11, _, _, _⟩ ↦ h11 c11) (fun ⟨_, _, _, _, _, c22⟩ ↦ h22 c22)

end SupportLowerBounds
end Papers.arxiv_2401_17094
