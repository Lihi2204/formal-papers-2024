module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.AmConstructions

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-!
# Proposition `\label{prop: nontrivial hi correct}`, Construction `\label{con: hi non-trivial}`,
and Erratum 3c

This module formalizes Proposition `\label{prop: nontrivial hi correct}`, Construction
`\label{con: hi non-trivial}`, and the `𝔽₂⁸` (`d = 101`) digit-order counterexample (Erratum 3c)
from Section 4.1 (lines 1125–1168) of Anbar, Kudin, Meidl, Pasalic, and Polujan
(`arXiv:2402.05677v1`).

## Main declarations

* `prop_nontrivial_hi_correct`: Proposition `\label{prop: nontrivial hi correct}`
  (lines 1125–1152).
* `construction_hi_nontrivial`: Construction `\label{con: hi non-trivial}` (lines 1156–1168).
* `exists_not_isBivariateGbent_literal_digit_order_gf256`: Erratum 3c showing that the literal
  digit order `a₂ + 2a₀ + 4a₁` fails gbentness over `𝔽₂⁸` at `d = 101` (line 1165).

## Source correspondence

* Section 4.1, Proposition `\label{prop: nontrivial hi correct}` & Construction
  `\label{con: hi non-trivial}` (lines 1125–1168): `prop_nontrivial_hi_correct`,
  `construction_hi_nontrivial`, `exists_not_isBivariateGbent_literal_digit_order_gf256`.

## Formalization Notes

* **Erratum 3c** (Construction `\label{con: hi non-trivial}`, line 1165): the literal digit
  order `a₂ + 2a₀ + 4a₁` puts `a₁ = f₃ + f₁` in the `2²` bit rather than `a₂ = f₁`, which
  fails gbentness over `𝔽₂⁸` at `d = 101` (`exists_not_isBivariateGbent_literal_digit_order_gf256`).
-/

public section

namespace Papers.arxiv_2402_05677

private lemma charP_two_nt {E : Type*} [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

/-! ### 1. Proposition `\label{prop: nontrivial hi correct}` and Construction 4.6 -/

/-- **Proposition `\label{prop: nontrivial hi correct}` (lines 1125–1152)**: for `m ≥ 3`,
`d^2 ≡ 1 [MOD 2^m - 1]`, and `α₁, α₂, α₃ : E` with `αᵢ^(d+1) = 1` and `(α₁+α₂+α₃)^(d+1) = 1`,
the Maiorana–McFarland bent functions `fᵢ(x, y) = Tr(x * αᵢ y^d) + Tr(αᵢ y^d)` satisfy
`(i)` `f₁ + f₂ + f₃ + f₄ = 0` and `(ii)` `∑_{i=1}^4 hᵢ(πᵢ⁻¹(y)) = 0`. -/
theorem prop_nontrivial_hi_correct {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1) :
    let π₁ := monomialInvolutionPerm hm hd hα₁
    let π₂ := monomialInvolutionPerm hm hd hα₂
    let π₃ := monomialInvolutionPerm hm hd hα₃
    let π₄ := monomialInvolutionPerm hm hd hα₄
    let h₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₁ * y ^ d)
    let h₂ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₂ * y ^ d)
    let h₃ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₃ * y ^ d)
    let h₄ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * y ^ d)
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    let f₄ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₄ q.2) + h₄ q.2
    IsBivariateBent f₁ ∧ IsBivariateBent f₂ ∧ IsBivariateBent f₃ ∧ IsBivariateBent f₄ ∧
      (∀ x y : E, f₁ (x, y) + f₂ (x, y) + f₃ (x, y) + f₄ (x, y) = 0) ∧
      (∀ y : E, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 0) := by
  dsimp only
  refine ⟨isBivariateBent_maioranaMcFarland (monomialInvolutionPerm hm hd hα₁)
      (fun y ↦ Algebra.trace (ZMod 2) E (α₁ * y ^ d)),
    isBivariateBent_maioranaMcFarland (monomialInvolutionPerm hm hd hα₂)
      (fun y ↦ Algebra.trace (ZMod 2) E (α₂ * y ^ d)),
    isBivariateBent_maioranaMcFarland (monomialInvolutionPerm hm hd hα₃)
      (fun y ↦ Algebra.trace (ZMod 2) E (α₃ * y ^ d)),
    isBivariateBent_maioranaMcFarland (monomialInvolutionPerm hm hd hα₄)
      (fun y ↦ Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * y ^ d)),
    fun x y ↦ maioranaMcFarland_monomialInvolutionPerm_sum_eq_zero hm hd hα₁ hα₂ hα₃ hα₄ d x y,
    fun y ↦ trace_monomialInvolutionPerm_symm_sum_eq_zero hm hd hα₁ hα₂ hα₃ hα₄ y⟩

/-- **Construction `\label{con: hi non-trivial}` (lines 1156–1168)**: with pairwise distinct
`α₁, α₂, α₃` satisfying Proposition `\label{prop: nontrivial hi correct}`, the generalized Boolean
function `(f₂ + f₁) + 2(f₃ + f₁) + 4f₁` is both bivariate gbent and bivariate `ℤ₈`-bent. -/
theorem construction_hi_nontrivial {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1) :
    let π₁ := monomialInvolutionPerm hm hd hα₁
    let π₂ := monomialInvolutionPerm hm hd hα₂
    let π₃ := monomialInvolutionPerm hm hd hα₃
    let h₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₁ * y ^ d)
    let h₂ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₂ * y ^ d)
    let h₃ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₃ * y ^ d)
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  have : CharP E 2 := charP_two_nt
  let h₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₁ * y ^ d)
  let h₂ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₂ * y ^ d)
  let h₃ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₃ * y ^ d)
  let h₄ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * y ^ d)
  have hh_sum : ∀ y, h₁ y + h₂ y + h₃ y + h₄ y = 0 := fun y ↦ by
    simp only [h₁, h₂, h₃, h₄, ← map_add, ← add_mul]
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    have hz : α₁ + α₂ + α₃ + (α₁ + α₂ + α₃) = 0 := CharTwo.add_self_eq_zero _
    rw [hz, zero_mul, map_zero]
  have hh_inv : ∀ y,
      h₁ ((monomialInvolutionPerm hm hd hα₁).symm y) +
        h₂ ((monomialInvolutionPerm hm hd hα₂).symm y) +
        h₃ ((monomialInvolutionPerm hm hd hα₃).symm y) +
        h₄ ((monomialInvolutionPerm hm hd hα₄).symm y) = 0 :=
    trace_monomialInvolutionPerm_symm_sum_eq_zero hm hd hα₁ hα₂ hα₃ hα₄
  exact isBivariateGbent_and_z2k_of_monomial_hi
    hm hd h12 h13 h23 hα₁ hα₂ hα₃ hα₄ h₁ h₂ h₃ h₄ hh_sum hh_inv

/-! ### 2. Fast Structural `𝔽₂[X]` mod `X⁸ + X⁴ + X³ + X² + 1` Machinery and Erratum 3c -/

private noncomputable def polyOfNat : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 =>
    Polynomial.C (((n + 1) % 2 : ℕ) : ZMod 2) + Polynomial.X * polyOfNat ((n + 1) / 2)

private lemma polyOfNat_zero : polyOfNat 0 = 0 := by rw [polyOfNat]

private lemma polyOfNat_one : polyOfNat 1 = 1 := by simp [polyOfNat]

private lemma polyOfNat_two_mul (n : ℕ) :
    polyOfNat (2 * n) = Polynomial.X * polyOfNat n := by
  rcases n with _ | n
  · simp [polyOfNat_zero]
  · have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2n, polyOfNat]
    have hm : (2 * n + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [hm, hd, Nat.cast_zero, map_zero, zero_add]

private lemma polyOfNat_coeff (n k : ℕ) :
    (polyOfNat n).coeff k = if n.testBit k then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases n with _ | n
    · simp [polyOfNat_zero]
    · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      rw [polyOfNat]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one (n + 1) with hm | hm
        · simp [hm]
        · simp [hm]
      | succ k =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul, ih _ hlt k]
        rw [Nat.testBit_div_two]

private lemma polyOfNat_xor (a b : ℕ) :
    polyOfNat (a ^^^ b) = polyOfNat a + polyOfNat b := by
  ext k
  simp only [Polynomial.coeff_add, polyOfNat_coeff, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

private lemma polyOfNat_shiftLeft (b k : ℕ) :
    polyOfNat (b <<< k) = Polynomial.X ^ k * polyOfNat b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ, polyOfNat_two_mul, ih, pow_succ', mul_assoc]

private def gf2MulLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b =>
    (if a % 2 = 1 then b else 0) ^^^ (2 * gf2MulLoop k (a / 2) b)

private lemma polyOfNat_gf2MulLoop (k a b : ℕ) (ha : a < 2 ^ k) :
    polyOfNat (gf2MulLoop k a b) = polyOfNat a * polyOfNat b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [gf2MulLoop, polyOfNat_zero]
  | succ k ih =>
    have hlt : a / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ha)
    rw [gf2MulLoop, polyOfNat_xor, polyOfNat_two_mul, ih _ hlt]
    rcases a with _ | a'
    · simp [polyOfNat_zero]
    · rw [polyOfNat]
      rcases Nat.mod_two_eq_zero_or_one (a' + 1) with hm | hm
      · simp [hm, polyOfNat_zero, mul_assoc]
      · simp [hm, add_mul, mul_assoc]

private lemma gf2MulLoop_lt (k a b n : ℕ) (hb : b < 2 ^ n) :
    gf2MulLoop k a b < 2 ^ (k + n) := by
  induction k generalizing a with
  | zero => rw [gf2MulLoop]; positivity
  | succ k ih =>
    rw [gf2MulLoop]
    have h1 : (if a % 2 = 1 then b else 0) < 2 ^ (k + 1 + n) := by
      have hle : 2 ^ n ≤ 2 ^ (k + 1 + n) := Nat.pow_le_pow_right (by decide) (by omega)
      split_ifs <;> omega
    have h2 : 2 * gf2MulLoop k (a / 2) b < 2 ^ (k + 1 + n) := by
      have := ih (a / 2)
      rw [show k + 1 + n = 1 + (k + n) by omega, pow_add, pow_one]
      omega
    exact Nat.xor_lt_two_pow h1 h2

private def gf2RemStep (b d : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a =>
    let a' := if a.testBit (k + d) then a ^^^ (b <<< k) else a
    gf2RemStep b d k a'

private lemma polyOfNat_dvd_sub_gf2RemStep (b d fuel a : ℕ) :
    polyOfNat b ∣ polyOfNat a - polyOfNat (gf2RemStep b d fuel a) := by
  induction fuel generalizing a with
  | zero => simp [gf2RemStep]
  | succ k ih =>
    rw [gf2RemStep]
    split_ifs with hbit
    · have hstep : polyOfNat (a ^^^ (b <<< k)) =
          polyOfNat a + Polynomial.X ^ k * polyOfNat b := by
        rw [polyOfNat_xor, polyOfNat_shiftLeft]
      have hdvd1 : polyOfNat b ∣ polyOfNat a - polyOfNat (a ^^^ (b <<< k)) := by
        rw [hstep]
        exact ⟨-Polynomial.X ^ k, by ring⟩
      have hdvd2 := ih (a ^^^ (b <<< k))
      simpa using dvd_add hdvd1 hdvd2
    · exact ih a

private lemma gf2RemStep_lt {b d fuel a : ℕ} (hb_lo : 2 ^ d ≤ b) (hb_hi : b < 2 ^ (d + 1))
    (ha : a < 2 ^ (fuel + d)) : gf2RemStep b d fuel a < 2 ^ d := by
  induction fuel generalizing a with
  | zero => simpa [gf2RemStep] using ha
  | succ k ih =>
    rw [gf2RemStep]
    have hkd_lt : ∀ x : ℕ, x < 2 ^ (k + 1 + d) → x.testBit (k + d) = false → x < 2 ^ (k + d) := by
      intro x hx hbit
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hbit
      have hmul : 2 ^ (k + 1 + d) = 2 ^ (k + d) * 2 := by
        rw [show k + 1 + d = (k + d) + 1 by omega, pow_succ]
      have hdiv : x / 2 ^ (k + d) < 2 := Nat.div_lt_of_lt_mul (hmul ▸ hx)
      have h0 : x / 2 ^ (k + d) = 0 := by
        have hval : x / 2 ^ (k + d) = 0 ∨ x / 2 ^ (k + d) = 1 := by
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hdiv) with h1 | h0'
          · exact Or.inr h1
          · exact Or.inl (Nat.lt_one_iff.mp h0')
        rcases hval with h0 | h1
        · exact h0
        · simp [h1] at hbit
      exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h0
    split_ifs with hbit
    · have hsh_lo : 2 ^ (k + d) ≤ b <<< k := by
        rw [Nat.shiftLeft_eq, show k + d = d + k by omega, pow_add]
        exact Nat.mul_le_mul_right _ hb_lo
      have hsh_hi : b <<< k < 2 ^ (k + 1 + d) := by
        rw [Nat.shiftLeft_eq, show k + 1 + d = d + 1 + k by omega, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hb_hi (by positivity)
      have hxor_lt : a ^^^ (b <<< k) < 2 ^ (k + 1 + d) := Nat.xor_lt_two_pow ha hsh_hi
      have hb_bit : b.testBit d = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have h1 : 1 ≤ b / 2 ^ d :=
          (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hb_lo)
        have h2 : b / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
        omega
      have hsh_bit : (b <<< k).testBit (k + d) = true := by
        rw [Nat.shiftLeft_eq, show k + d = d + k by omega, Nat.testBit_mul_two_pow]
        simp [hb_bit]
      have hxor_bit : (a ^^^ (b <<< k)).testBit (k + d) = false := by
        rw [Nat.testBit_xor, hbit, hsh_bit]; rfl
      exact ih (hkd_lt _ hxor_lt hxor_bit)
    · exact ih (hkd_lt _ ha (by cases hc : a.testBit (k + d) <;> simp_all))

private lemma exists_polyOfNat_of_coeff_zero {d : ℕ} (q : Polynomial (ZMod 2))
    (hq : ∀ k ≥ d, q.coeff k = 0) : ∃ n < 2 ^ d, polyOfNat n = q := by
  induction d generalizing q with
  | zero =>
    have h0 : q = 0 := by ext k; simpa using hq k (Nat.zero_le k)
    exact ⟨0, by decide, by rw [h0, polyOfNat_zero]⟩
  | succ d ih =>
    have hdivX : ∀ k ≥ d, q.divX.coeff k = 0 := fun k hk ↦ by
      rw [Polynomial.coeff_divX]; exact hq (k + 1) (by omega)
    obtain ⟨m, hm, hm_eq⟩ := ih q.divX hdivX
    let c : ℕ := (q.coeff 0).val
    have hc : c < 2 := ZMod.val_lt _
    refine ⟨2 * m + c, by rw [pow_succ']; omega, ?_⟩
    have hpoly : polyOfNat (2 * m + c) =
        Polynomial.C (q.coeff 0) + Polynomial.X * polyOfNat m := by
      rcases Nat.eq_zero_or_pos (2 * m + c) with h0 | hpos
      · have hm0 : m = 0 := by omega
        have hc0 : c = 0 := by omega
        have hqc : q.coeff 0 = 0 := ZMod.val_injective 2 (by simpa [c] using hc0)
        simp [hm0, hc0, hqc, polyOfNat_zero]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have ht' : 2 * m + c = t + 1 := ht
        rw [ht', polyOfNat, ← ht']
        have hm' : (2 * m + c) % 2 = c := by omega
        have hd' : (2 * m + c) / 2 = m := by omega
        rw [hm', hd', ZMod.natCast_zmod_val]
    rw [hpoly, hm_eq, add_comm, Polynomial.X_mul_divX_add q]

private lemma polyOfNat_natDegree_le {n d : ℕ} (hn : n < 2 ^ (d + 1)) :
    (polyOfNat n).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [polyOfNat_coeff]
  have hbit : n.testBit k = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    have hle : 2 ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hdiv : n / 2 ^ k = 0 :=
      (Nat.div_eq_zero_iff_lt (by positivity)).mpr (lt_of_lt_of_le hn hle)
    simp [hdiv]
  simp [hbit]

private lemma polyOfNat_ne_zero {n : ℕ} (hn : n ≠ 0) : polyOfNat n ≠ 0 := by
  intro h0
  have hlog : n.testBit (Nat.log2 n) = true := Nat.testBit_log2 hn
  have hc := congrArg (fun P : Polynomial (ZMod 2) ↦ P.coeff (Nat.log2 n)) h0
  rw [polyOfNat_coeff, hlog, Polynomial.coeff_zero] at hc
  simp at hc

private lemma irreducible_poly285 : Irreducible (polyOfNat 285) := by
  have hdeg8 : (polyOfNat 285).natDegree = 8 := by
    have hle : (polyOfNat 285).natDegree ≤ 8 := polyOfNat_natDegree_le (by decide)
    have hge : 8 ≤ (polyOfNat 285).natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [polyOfNat_coeff]; decide
    omega
  have hp_ne : polyOfNat 285 ≠ 0 := polyOfNat_ne_zero (by decide)
  have hpu : ¬ IsUnit (polyOfNat 285) := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine (Polynomial.irreducible_iff_degree_lt (polyOfNat 285) hp_ne hpu).mpr
    fun q hq2 hdvd ↦ ?_
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; exact hp_ne hdvd
  by_cases hq_pos : 1 ≤ q.natDegree
  · exfalso
    have hq_le4 : q.natDegree ≤ 4 := by
      have hlt : q.natDegree ≤ (polyOfNat 285).natDegree / 2 :=
        (Polynomial.natDegree_le_iff_degree_le).mpr hq2
      omega
    obtain ⟨n, hn_lt, hn_eq⟩ := exists_polyOfNat_of_coeff_zero (d := 5) q (fun k hk ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have hle1 : n ≤ 1 := by omega
      interval_cases n
      · rw [← hn_eq, polyOfNat_zero] at hq_ne; exact hq_ne rfl
      · rw [← hn_eq, polyOfNat_one] at hq_pos; simp at hq_pos
    let d := Nat.log2 n
    have hd_lo : 1 ≤ d := by dsimp only [d]; rw [Nat.le_log2 (by omega)]; exact hn2
    have hd_hi : d ≤ 4 := by
      dsimp only [d]; exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr hn_lt)
    have hbd_lo : 2 ^ d ≤ n := Nat.log2_self_le (by omega)
    have hbd_hi : n < 2 ^ (d + 1) := Nat.lt_log2_self
    have hdvd_rem : polyOfNat n ∣ polyOfNat (gf2RemStep n d (9 - d) 285) := by
      have h1 := polyOfNat_dvd_sub_gf2RemStep n d (9 - d) 285
      rw [hn_eq] at h1 ⊢
      simpa using dvd_sub hdvd h1
    have hrem_lt : gf2RemStep n d (9 - d) 285 < 2 ^ d :=
      gf2RemStep_lt hbd_lo hbd_hi (by rw [Nat.sub_add_cancel (by omega)]; decide)
    have hrem_zero : gf2RemStep n d (9 - d) 285 = 0 := by
      by_contra hne
      have hr_ne := polyOfNat_ne_zero hne
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_rem hr_ne
      have hq_deg : (polyOfNat n).natDegree = d := by
        have h1 : (polyOfNat n).natDegree ≤ d := polyOfNat_natDegree_le hbd_hi
        have h2 : d ≤ (polyOfNat n).natDegree := by
          apply Polynomial.le_natDegree_of_ne_zero
          rw [polyOfNat_coeff, Nat.testBit_log2 (by omega)]; decide
        omega
      have hr_lt : (polyOfNat (gf2RemStep n d (9 - d) 285)).natDegree < d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · omega
        · have hle : (polyOfNat (gf2RemStep n d (9 - d) 285)).natDegree ≤ d - 1 :=
            polyOfNat_natDegree_le (by rwa [Nat.sub_add_cancel hdpos])
          omega
      omega
    have hcheck : ∀ m : Fin 32, 2 ≤ m.val →
        gf2RemStep m.val (Nat.log2 m.val) (9 - Nat.log2 m.val) 285 ≠ 0 := by decide
    exact hcheck ⟨n, hn_lt⟩ hn2 hrem_zero
  · have hdeg0 : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    have hc0 : q.coeff 0 ≠ 0 := fun hz ↦ hq_ne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hz, map_zero])
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)

private lemma gf28_adjoin_card :
    Nat.card (AdjoinRoot (polyOfNat 285)) = 2 ^ 8 := by
  have hirr : Irreducible (polyOfNat 285) := irreducible_poly285
  let _ : Fact (Irreducible (polyOfNat 285)) := ⟨hirr⟩
  have hp_ne : polyOfNat 285 ≠ 0 := hirr.ne_zero
  have hdeg8 : (polyOfNat 285).natDegree = 8 := by
    have hle : (polyOfNat 285).natDegree ≤ 8 := polyOfNat_natDegree_le (by decide)
    have hge : 8 ≤ (polyOfNat 285).natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [polyOfNat_coeff]; decide
    omega
  let pb := AdjoinRoot.powerBasis (K := ZMod 2) hp_ne
  have hfin : Module.finrank (ZMod 2) (AdjoinRoot (polyOfNat 285)) = 8 := by
    rw [pb.finrank]; dsimp only [pb]; rw [AdjoinRoot.powerBasis_dim hp_ne, hdeg8]
  let _ : Finite (AdjoinRoot (polyOfNat 285)) :=
    Finite.of_equiv _ pb.basis.equivFun.toEquiv.symm
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin]

private def gf2Rem285 (a : ℕ) : ℕ := gf2RemStep 285 8 8 a

private def gf2MulMod (a b : ℕ) : ℕ := gf2Rem285 (gf2MulLoop 8 a b)

private lemma adjoinRoot_mk_gf2Rem285 (a : ℕ) :
    AdjoinRoot.mk (polyOfNat 285) (polyOfNat (gf2Rem285 a)) =
      AdjoinRoot.mk (polyOfNat 285) (polyOfNat a) := by
  symm
  rw [AdjoinRoot.mk_eq_mk]
  exact polyOfNat_dvd_sub_gf2RemStep 285 8 8 a

private lemma adjoinRoot_mk_gf2MulMod {a b : ℕ} (ha : a < 256) :
    AdjoinRoot.mk (polyOfNat 285) (polyOfNat (gf2MulMod a b)) =
      AdjoinRoot.mk (polyOfNat 285) (polyOfNat a) *
        AdjoinRoot.mk (polyOfNat 285) (polyOfNat b) := by
  rw [gf2MulMod, adjoinRoot_mk_gf2Rem285, polyOfNat_gf2MulLoop 8 a b (by omega), map_mul]

/-- **Erratum 3c (`Construction \label{con: hi non-trivial}`, line 1165, `𝔽₂⁸`, `d = 101`)**:
the literal digit order `a₂ + 2a₀ + 4a₁ = f₁ + 2(f₂ + f₁) + 4(f₃ + f₁)` fails gbentness over
`GaloisField 2 8` with `d = 101`, even though `(α₁, α₂, α₃)` satisfy all hypotheses of
`construction_hi_nontrivial`. -/
theorem exists_not_isBivariateGbent_literal_digit_order_gf256 :
    ∃ (α₁ α₂ α₃ : GaloisField 2 8),
      α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
      α₁ ^ 102 = 1 ∧ α₂ ^ 102 = 1 ∧ α₃ ^ 102 = 1 ∧
      (α₁ + α₂ + α₃) ^ 102 = 1 ∧
      let f₁ : GaloisField 2 8 × GaloisField 2 8 → ZMod 2 := fun q ↦
        Algebra.trace (ZMod 2) (GaloisField 2 8) (q.1 * (α₁ * q.2 ^ 101)) +
          Algebra.trace (ZMod 2) (GaloisField 2 8) (α₁ * q.2 ^ 101)
      let f₂ : GaloisField 2 8 × GaloisField 2 8 → ZMod 2 := fun q ↦
        Algebra.trace (ZMod 2) (GaloisField 2 8) (q.1 * (α₂ * q.2 ^ 101)) +
          Algebra.trace (ZMod 2) (GaloisField 2 8) (α₂ * q.2 ^ 101)
      let f₃ : GaloisField 2 8 × GaloisField 2 8 → ZMod 2 := fun q ↦
        Algebra.trace (ZMod 2) (GaloisField 2 8) (q.1 * (α₃ * q.2 ^ 101)) +
          Algebra.trace (ZMod 2) (GaloisField 2 8) (α₃ * q.2 ^ 101)
      ¬ IsBivariateGbent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
  have : CharP (GaloisField 2 8) 2 := charP_two_nt
  let _ := Fintype.ofFinite (GaloisField 2 8)
  let _ : Fact (Irreducible (polyOfNat 285)) := ⟨irreducible_poly285⟩
  let K := AdjoinRoot (polyOfNat 285)
  have : CharP K 2 := charP_two_nt
  let e : K ≃ₐ[ZMod 2] GaloisField 2 8 := GaloisField.algEquivGaloisField 2 8 gf28_adjoin_card
  let mkK : ℕ → K := fun n ↦ AdjoinRoot.mk (polyOfNat 285) (polyOfNat n)
  have mkK_mul : ∀ {a b c : ℕ}, a < 256 → gf2MulMod a b = c → mkK a * mkK b = mkK c := by
    intro a b c ha h
    dsimp only [mkK]
    rw [← h, adjoinRoot_mk_gf2MulMod ha]
  have mkK_sq : ∀ {a c : ℕ}, a < 256 → gf2MulMod a a = c → mkK a ^ 2 = mkK c := by
    intro a c ha h
    rw [sq]
    exact mkK_mul ha h
  have h32_2 : mkK 32 ^ 2 = mkK 116 := mkK_sq (by decide) (by decide)
  have h32_4 : mkK 32 ^ 4 = mkK 180 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h32_2]; exact mkK_sq (by decide) (by decide)
  have h32_8 : mkK 32 ^ 8 = mkK 106 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul, h32_4]; exact mkK_sq (by decide) (by decide)
  have h32_16 : mkK 32 ^ 16 = mkK 253 := by
    rw [show 16 = 8 * 2 by rfl, pow_mul, h32_8]; exact mkK_sq (by decide) (by decide)
  have h32_32 : mkK 32 ^ 32 = mkK 230 := by
    rw [show 32 = 16 * 2 by rfl, pow_mul, h32_16]; exact mkK_sq (by decide) (by decide)
  have h32_51 : mkK 32 ^ 51 = 1 := by
    have h1 : mkK 32 * mkK 116 = mkK 38 := mkK_mul (by decide) (by decide)
    have h2 : mkK 253 * mkK 230 = mkK 44 := mkK_mul (by decide) (by decide)
    have h3 : mkK 38 * mkK 44 = mkK 1 := mkK_mul (by decide) (by decide)
    rw [show (51 : ℕ) = (1 + 2) + (16 + 32) by rfl, pow_add, pow_add, pow_add, pow_one,
      h32_2, h32_16, h32_32, h1, h2, h3]
    simp only [mkK, polyOfNat_one, map_one]
  have h85_2 : mkK 85 ^ 2 = mkK 193 := mkK_sq (by decide) (by decide)
  have h85_4 : mkK 85 ^ 4 = mkK 223 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h85_2]; exact mkK_sq (by decide) (by decide)
  have h85_8 : mkK 85 ^ 8 = mkK 150 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul, h85_4]; exact mkK_sq (by decide) (by decide)
  have h85_16 : mkK 85 ^ 16 = mkK 26 := by
    rw [show 16 = 8 * 2 by rfl, pow_mul, h85_8]; exact mkK_sq (by decide) (by decide)
  have h85_32 : mkK 85 ^ 32 = mkK 89 := by
    rw [show 32 = 16 * 2 by rfl, pow_mul, h85_16]; exact mkK_sq (by decide) (by decide)
  have h85_51 : mkK 85 ^ 51 = 1 := by
    have h1 : mkK 85 * mkK 193 = mkK 100 := mkK_mul (by decide) (by decide)
    have h2 : mkK 26 * mkK 89 = mkK 185 := mkK_mul (by decide) (by decide)
    have h3 : mkK 100 * mkK 185 = mkK 1 := mkK_mul (by decide) (by decide)
    rw [show (51 : ℕ) = (1 + 2) + (16 + 32) by rfl, pow_add, pow_add, pow_add, pow_one,
      h85_2, h85_16, h85_32, h1, h2, h3]
    simp only [mkK, polyOfNat_one, map_one]
  have h117_2 : mkK 117 ^ 2 = mkK 181 := mkK_sq (by decide) (by decide)
  have h117_4 : mkK 117 ^ 4 = mkK 107 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h117_2]; exact mkK_sq (by decide) (by decide)
  have h117_8 : mkK 117 ^ 8 = mkK 252 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul, h117_4]; exact mkK_sq (by decide) (by decide)
  have h117_16 : mkK 117 ^ 16 = mkK 231 := by
    rw [show 16 = 8 * 2 by rfl, pow_mul, h117_8]; exact mkK_sq (by decide) (by decide)
  have h117_32 : mkK 117 ^ 32 = mkK 191 := by
    rw [show 32 = 16 * 2 by rfl, pow_mul, h117_16]; exact mkK_sq (by decide) (by decide)
  have h117_64 : mkK 117 ^ 64 = mkK 47 := by
    rw [show 64 = 32 * 2 by rfl, pow_mul, h117_32]; exact mkK_sq (by decide) (by decide)
  have h117_128 : mkK 117 ^ 128 = mkK 33 := by
    rw [show 128 = 64 * 2 by rfl, pow_mul, h117_64]; exact mkK_sq (by decide) (by decide)
  have h117_154 : mkK 117 ^ 154 = mkK 241 := by
    have h1 : mkK 181 * mkK 252 = mkK 89 := mkK_mul (by decide) (by decide)
    have h2 : mkK 231 * mkK 33 = mkK 86 := mkK_mul (by decide) (by decide)
    have h3 : mkK 89 * mkK 86 = mkK 241 := mkK_mul (by decide) (by decide)
    rw [show (154 : ℕ) = (2 + 8) + (16 + 128) by rfl, pow_add, pow_add, pow_add,
      h117_2, h117_8, h117_16, h117_128, h1, h2, h3]
  have h84_2 : mkK 84 ^ 2 = mkK 192 := mkK_sq (by decide) (by decide)
  have h84_4 : mkK 84 ^ 4 = mkK 222 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h84_2]; exact mkK_sq (by decide) (by decide)
  have h84_8 : mkK 84 ^ 8 = mkK 151 := by
    rw [show 8 = 4 * 2 by rfl, pow_mul, h84_4]; exact mkK_sq (by decide) (by decide)
  have h84_16 : mkK 84 ^ 16 = mkK 27 := by
    rw [show 16 = 8 * 2 by rfl, pow_mul, h84_8]; exact mkK_sq (by decide) (by decide)
  have h84_32 : mkK 84 ^ 32 = mkK 88 := by
    rw [show 32 = 16 * 2 by rfl, pow_mul, h84_16]; exact mkK_sq (by decide) (by decide)
  have h84_64 : mkK 84 ^ 64 = mkK 144 := by
    rw [show 64 = 32 * 2 by rfl, pow_mul, h84_32]; exact mkK_sq (by decide) (by decide)
  have h84_128 : mkK 84 ^ 128 = mkK 14 := by
    rw [show 128 = 64 * 2 by rfl, pow_mul, h84_64]; exact mkK_sq (by decide) (by decide)
  have h84_154 : mkK 84 ^ 154 = mkK 91 := by
    have h1 : mkK 192 * mkK 151 = mkK 114 := mkK_mul (by decide) (by decide)
    have h2 : mkK 27 * mkK 14 = mkK 130 := mkK_mul (by decide) (by decide)
    have h3 : mkK 114 * mkK 130 = mkK 91 := mkK_mul (by decide) (by decide)
    rw [show (154 : ℕ) = (2 + 8) + (16 + 128) by rfl, pow_add, pow_add, pow_add,
      h84_2, h84_8, h84_16, h84_128, h1, h2, h3]
  have hne_mk : ∀ {a b : ℕ}, a < 256 → b < 256 → a ≠ b → mkK a ≠ mkK b := by
    intro a b ha hb hne heq
    have h0 : mkK (a ^^^ b) = 0 := by
      dsimp only [mkK] at heq ⊢
      rw [polyOfNat_xor, map_add, heq, CharTwo.add_self_eq_zero]
    have hdeg8 : (polyOfNat 285).natDegree = 8 := by
      have hle : (polyOfNat 285).natDegree ≤ 8 := polyOfNat_natDegree_le (by decide)
      have hge : 8 ≤ (polyOfNat 285).natDegree := by
        apply Polynomial.le_natDegree_of_ne_zero; rw [polyOfNat_coeff]; decide
      omega
    have hmon : (polyOfNat 285).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg8, polyOfNat_coeff]; decide
    have hxor_ne : a ^^^ b ≠ 0 := fun h0' ↦ hne (Nat.eq_of_testBit_eq fun i ↦ by
      have hi := congrArg (fun n : ℕ ↦ n.testBit i) h0'
      rw [Nat.testBit_xor, Nat.zero_testBit] at hi
      cases ha_i : a.testBit i <;> cases hb_i : b.testBit i <;> simp_all)
    have hxor_lt : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
    have hdeg_lt : (polyOfNat (a ^^^ b)).natDegree < (polyOfNat 285).natDegree := by
      rw [hdeg8]
      exact Nat.lt_succ_iff.mpr (polyOfNat_natDegree_le hxor_lt)
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hmon (polyOfNat_ne_zero hxor_ne) hdeg_lt h0
  let α₁ : GaloisField 2 8 := e (mkK 1)
  let α₂ : GaloisField 2 8 := e (mkK 32)
  let α₃ : GaloisField 2 8 := e (mkK 116)
  have h12 : α₁ ≠ α₂ := fun h ↦ hne_mk (by decide) (by decide) (by decide) (e.injective h)
  have h13 : α₁ ≠ α₃ := fun h ↦ hne_mk (by decide) (by decide) (by decide) (e.injective h)
  have h23 : α₂ ≠ α₃ := fun h ↦ hne_mk (by decide) (by decide) (by decide) (e.injective h)
  have hα₁ : α₁ ^ 102 = 1 := by simp [α₁, mkK, polyOfNat_one]
  have hα₂ : α₂ ^ 102 = 1 := by
    dsimp only [α₂]
    rw [← map_pow, show (102 : ℕ) = 51 * 2 by rfl, pow_mul, h32_51, one_pow, map_one]
  have hα₃ : α₃ ^ 102 = 1 := by
    dsimp only [α₃]
    rw [← map_pow, ← h32_2, ← pow_mul, show 2 * 102 = 51 * 4 by rfl, pow_mul, h32_51, one_pow,
      map_one]
  have hsum85 : mkK 1 + mkK 32 + mkK 116 = mkK 85 := by
    dsimp only [mkK]; rw [← map_add, ← map_add, ← polyOfNat_xor, ← polyOfNat_xor]; rfl
  have hα₄ : (α₁ + α₂ + α₃) ^ 102 = 1 := by
    have h4 : α₁ + α₂ + α₃ = e (mkK 85) := by
      dsimp only [α₁, α₂, α₃]; rw [← map_add, ← map_add, hsum85]
    rw [h4, ← map_pow, show (102 : ℕ) = 51 * 2 by rfl, pow_mul, h85_51, one_pow, map_one]
  have hS_ne : (α₃ + α₁) ^ 154 + α₃ ^ 154 + (α₃ + α₂) ^ 154 + (α₁ + α₂ + α₃) ^ 154 ≠ 0 := by
    have h31 : α₃ + α₁ = e (mkK (116 ^^^ 1)) := by
      dsimp only [α₃, α₁, mkK]; rw [← map_add, ← map_add, polyOfNat_xor]
    have h32 : α₃ + α₂ = e (mkK (116 ^^^ 32)) := by
      dsimp only [α₃, α₂, mkK]; rw [← map_add, ← map_add, polyOfNat_xor]
    have h4 : α₁ + α₂ + α₃ = e (mkK 85) := by
      dsimp only [α₁, α₂, α₃]; rw [← map_add, ← map_add, hsum85]
    have h116_154 : mkK 116 ^ 154 = mkK 116 := by
      rw [← h32_2, ← pow_mul, show 2 * 154 = 51 * 6 + 2 by rfl, pow_add, pow_mul, h32_51,
        one_pow, one_mul]
    have h85_154 : mkK 85 ^ 154 = mkK 85 := by
      rw [show (154 : ℕ) = 51 * 3 + 1 by rfl, pow_add, pow_mul, h85_51, one_pow, one_mul, pow_one]
    have hpow_e : ∀ x : K, (e x) ^ 154 = e (x ^ 154) := fun x ↦ (map_pow e x 154).symm
    rw [h31, h32, h4]; dsimp only [α₃]
    rw [hpow_e, hpow_e, hpow_e, hpow_e,
      show 116 ^^^ 1 = 117 by decide, show 116 ^^^ 32 = 84 by decide,
      h117_154, h116_154, h84_154, h85_154, ← map_add, ← map_add, ← map_add]
    have h139 : mkK 241 + mkK 116 + mkK 91 + mkK 85 = mkK 139 := by
      dsimp only [mkK]
      rw [← map_add, ← map_add, ← map_add, ← polyOfNat_xor, ← polyOfNat_xor, ← polyOfNat_xor,
        show ((241 ^^^ 116) ^^^ 91) ^^^ 85 = 139 by decide]
    rw [h139]
    intro h0
    exact hne_mk (a := 139) (b := 0) (by decide) (by decide) (by decide)
      ((e.injective (h0.trans (map_zero e).symm)).trans (by simp [mkK, polyOfNat_zero]))
  have hcard255 : Fintype.card (GaloisField 2 8) - 1 = 255 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
    norm_num
  let invPerm : ∀ β : GaloisField 2 8, β ≠ 0 → Equiv.Perm (GaloisField 2 8) := fun β hβ ↦
    { toFun := fun y ↦ β * y ^ 101
      invFun := fun u ↦ β ^ 154 * u ^ 101
      left_inv := fun y ↦ by
        dsimp only
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · have hy255 : y ^ 255 = 1 := hcard255 ▸ FiniteField.pow_card_sub_one_eq_one y hy
          have hβ255 : β ^ 255 = 1 := hcard255 ▸ FiniteField.pow_card_sub_one_eq_one β hβ
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
            show 154 + 101 = 255 by decide, hβ255, one_mul,
            show 101 * 101 = 1 + 255 * 40 by decide, pow_add, pow_one, pow_mul, hy255, one_pow,
            mul_one]
      right_inv := fun u ↦ by
        dsimp only
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · have hu255 : u ^ 255 = 1 := hcard255 ▸ FiniteField.pow_card_sub_one_eq_one u hu
          have hβ255 : β ^ 255 = 1 := hcard255 ▸ FiniteField.pow_card_sub_one_eq_one β hβ
          rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ',
            show 154 * 101 + 1 = 255 * 61 by decide, pow_mul, hβ255, one_pow, one_mul,
            show 101 * 101 = 1 + 255 * 40 by decide, pow_add, pow_one, pow_mul, hu255, one_pow,
            mul_one] }
  have h31_ne : α₃ + α₁ ≠ 0 := fun h0 ↦ h13 (CharTwo.add_eq_zero.mp h0).symm
  have h32_ne : α₃ + α₂ ≠ 0 := fun h0 ↦ h23 (CharTwo.add_eq_zero.mp h0).symm
  have hα₃0 : α₃ ≠ 0 := ne_zero_of_pow_succ_eq_one hα₃
  have hα₄0 : α₁ + α₂ + α₃ ≠ 0 := ne_zero_of_pow_succ_eq_one hα₄
  refine ⟨α₁, α₂, α₃, h12, h13, h23, hα₁, hα₂, hα₃, hα₄, ?_⟩
  dsimp only
  refine not_isBivariateGbent_of_dual_add_ne
    (invPerm (α₃ + α₁) h31_ne) (invPerm α₃ hα₃0)
    (invPerm (α₃ + α₂) h32_ne) (invPerm (α₁ + α₂ + α₃) hα₄0)
    (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 8) ((α₃ + α₁) * y ^ 101))
    (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 8) (α₃ * y ^ 101))
    (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 8) ((α₃ + α₂) * y ^ 101))
    (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 8) ((α₁ + α₂ + α₃) * y ^ 101))
    ?_ ?_ ?_ ?_ (by simpa [invPerm] using hS_ne)
  · funext q; simp only [invPerm, Equiv.coe_fn_mk, Pi.add_apply]
    simp only [add_mul, mul_add, map_add]; ring
  · funext q; simp only [invPerm, Equiv.coe_fn_mk, Pi.add_apply]
    have hz2 : ∀ x y : ZMod 2, (x + y) + y = x := by decide
    exact hz2 _ _
  · funext q; simp only [invPerm, Equiv.coe_fn_mk, Pi.add_apply]
    have hz2 : ∀ x y z : ZMod 2, (x + y) + (z + y) = x + z := by decide
    rw [hz2]
    simp only [add_mul, mul_add, map_add]; ring
  · funext q; simp only [invPerm, Equiv.coe_fn_mk, Pi.add_apply]
    have hz2 : ∀ x y z : ZMod 2, (x + y) + y + (z + y) = y + z + x := by decide
    rw [hz2]
    simp only [add_mul, mul_add, map_add]; ring

end Papers.arxiv_2402_05677
