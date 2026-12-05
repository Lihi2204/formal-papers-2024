module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.GeneralizedBent
public import Papers.arxiv_2402_05677.NegaZ2kTransform

/-!
# Nega-`gbent` Functions, the `ℤ_{2^k}` Shift, Theorem `\label{g-shift}`, and Lemma `\label{equiv}`

This module formalizes the nega-`gbent` foundations, the `ℤ_{2^k}` shift correspondence
(Theorem `\label{g-shift}`), and top-bit trace invariance (Lemma `\label{equiv}`) from
Section 3.2 (`\label{sec3.2}`, lines 873–970) of Anbar, Kudin, Meidl, Pasalic, and Polujan
(`arXiv:2402.05677v1`).

## Main declarations

* `IsNegaGbent`, `isNegaGbent_def`, `isNegaGbent_iff`, `isNegaGbent_iff_norm_sq`,
  `IsNegaZ2kBent.isNegaGbent`, `IsUnivariateZ2kBent.isUnivariateGbent`, `isNegaGbent_one_iff`,
  `negaZ2kTransform_two_pow_sub_one_mul`, `IsUnivariateBent4.two_pow_sub_one_mul_isNegaGbent`:
  nega-`gbent` predicate and `k = 1` / Boolean negabent lift properties (lines 873–879).
* `negaShift`, `negaShiftBits`, `genBoolBitsEquiv_negaShiftBits`, `negaShiftBits_two`,
  `negaZ2kTransform_of_odd_shift`, `negaZ2kTransform_one_eq_univariateGenHadamard_negaShift`,
  `isNegaGbent_iff_isUnivariateGbent_negaShift`, `isNegaGbent_iff_isUnivariateGbent_shift`:
  the `ℤ_{2^k}` shift, its base-`2` bit expansion with carry `a_{k-2}(x) Tr(x)`, and
  Theorem `\label{g-shift}` (lines 881–898).
* `negaShiftTopTraceBits`, `genBoolBitsEquiv_add_top_trace`,
  `genBoolBitsEquiv_negaShiftTopTraceBits`, `univariateGenHadamard_add_top_trace`,
  `isUnivariateGbent_add_top_trace_iff`, `IsUnivariateGbent.add_top_trace`,
  `isUnivariateZ2kBent_add_top_trace_iff`, `IsUnivariateZ2kBent.add_top_trace`,
  `isUnivariateGbent_genBoolBitsEquiv_add_top_trace_iff`,
  `isUnivariateZ2kBent_genBoolBitsEquiv_add_top_trace_iff`: top-bit trace shift and
  Lemma `\label{equiv}` (lines 949–970).

## Source correspondence

* Section 3.2 (lines 873–898): `IsNegaGbent`, `negaShift`, `negaShiftBits`,
  `isNegaGbent_iff_isUnivariateGbent_negaShift`, `isNegaGbent_iff_isUnivariateGbent_shift`.
* Section 3.2, Lemma `\label{equiv}` (lines 949–970): `univariateGenHadamard_add_top_trace`,
  `IsUnivariateGbent.add_top_trace`, `IsUnivariateZ2kBent.add_top_trace`,
  `isUnivariateGbent_genBoolBitsEquiv_add_top_trace_iff`,
  `isUnivariateZ2kBent_genBoolBitsEquiv_add_top_trace_iff`.

## Formalization Notes

See `Papers/arxiv_2402_05677/NegaZ2kShiftWitnesses.lean` and `README.md#formalization-notes`
for the `b_{k-1}` typo and missing base-`2` carry disproofs on `GaloisField 2 2` and
`GaloisField 2 4`.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### Private Arithmetic and Character Helpers -/

private lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma ite_eq_left' {α : Type*} (p : Prop) [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_eq_right' {α : Type*} (p : Prop) [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma norm_eq_two_rpow_half_iff_sq (z : ℂ) (n : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hpos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  exact ⟨fun h ↦ by rw [h, hsq], fun h ↦ by nlinarith [norm_nonneg z, h.trans hsq.symm]⟩

private lemma val_one_zmod_two_pow {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 ^ k)).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

private lemma zmod_two_pow_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 ^ k)) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h; rw [val_one_zmod_two_pow hk, ZMod.val_zero] at hv; omega

private lemma two_mul_two_pow_sub_one (k : ℕ) :
    (2 : ZMod (2 ^ k)) * (2 ^ (k - 1) : ZMod (2 ^ k)) = 0 := by
  cases k with
  | zero => decide
  | succ k =>
    have hpow : (2 : ZMod (2 ^ (k + 1))) * 2 ^ k = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) := by
      push_cast; ring
    simp [hpow]

private lemma two_pow_sub_one_mul_zmod2_add (k : ℕ) (a b : ZMod 2) :
    (2 ^ (k - 1) : ZMod (2 ^ k)) * ((a + b).val : ZMod (2 ^ k)) =
      (2 ^ (k - 1) : ZMod (2 ^ k)) * (a.val : ZMod (2 ^ k)) +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (b.val : ZMod (2 ^ k)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
  · rw [zero_add, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add]
  · rw [add_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
  · rw [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, ← two_mul, two_mul_two_pow_sub_one]

private lemma two_pow_sub_two_mul_zmod2_add {k : ℕ} (hk : 2 ≤ k) (a b : ZMod 2) :
    (2 ^ (k - 2) : ZMod (2 ^ k)) * ((a + b).val : ZMod (2 ^ k)) +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((a * b).val : ZMod (2 ^ k)) =
      (2 ^ (k - 2) : ZMod (2 ^ k)) * (a.val : ZMod (2 ^ k)) +
        (2 ^ (k - 2) : ZMod (2 ^ k)) * (b.val : ZMod (2 ^ k)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [zero_add, mul_zero, ZMod.val_zero, Nat.cast_zero]
  · simp only [zero_add, zero_mul, mul_zero, add_zero, ZMod.val_zero, Nat.cast_zero]
  · simp only [add_zero, mul_zero, ZMod.val_zero, Nat.cast_zero]
  · simp only [CharTwo.add_self_eq_zero, mul_one, mul_zero, ZMod.val_zero, ZMod.val_one,
      Nat.cast_zero, Nat.cast_one, zero_add]
    rw [← two_mul, ← pow_succ', show k - 2 + 1 = k - 1 by omega]

private lemma stdAddChar_two_pow_sub_one_mul {k : ℕ} (hk : 1 ≤ k) (t : ZMod 2) :
    ZMod.stdAddChar ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k))) =
      (-1 : ℂ) ^ t.val := by
  rw [show (2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) =
      ((2 ^ (k - 1) * t.val : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
    ← zetaTwoPow_pow_eq_stdAddChar_natCast, pow_mul, zetaTwoPow_pow_half hk]

private lemma stdAddChar_two_pow_sub_two_mul {k : ℕ} (hk : 2 ≤ k) (t : ZMod 2) :
    ZMod.stdAddChar ((2 ^ (k - 2) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k))) =
      Complex.I ^ t.val := by
  rw [show (2 ^ (k - 2) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) =
      ((2 ^ (k - 2) * t.val : ℕ) : ZMod (2 ^ k)) by push_cast; rfl,
    ← zetaTwoPow_pow_eq_stdAddChar_natCast, pow_mul, zetaTwoPow_pow_quarter hk]

private lemma zmod_eq_mul_div_add_mod {k : ℕ} (c : ZMod (2 ^ k)) (d : ℕ) :
    c = (d : ZMod (2 ^ k)) * ((c.val / d : ℕ) : ZMod (2 ^ k)) +
      ((c.val % d : ℕ) : ZMod (2 ^ k)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.div_add_mod c.val d]
  push_cast; ring

private lemma stdAddChar_mul_two_pow_sub_one_zmod2 {k : ℕ} (c : ZMod (2 ^ k)) (t : ZMod 2) :
    ZMod.stdAddChar (c * ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)))) =
      if c.val % 2 = 1 then (-1 : ℂ) ^ t.val else 1 := by
  have h2 := two_mul_two_pow_sub_one k
  rcases Nat.mod_two_eq_zero_or_one c.val with hceven | hcodd
  · rw [ite_eq_right' _ (by omega)]
    have hc2 : c = 2 * ((c.val / 2 : ℕ) : ZMod (2 ^ k)) := by
      simpa [hceven] using zmod_eq_mul_div_add_mod c 2
    rw [show c * ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k))) = 0 by
      rw [hc2]; linear_combination ((c.val / 2 : ℕ) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) * h2,
      ZMod.stdAddChar.map_zero_eq_one]
  · rw [ite_eq_left' _ hcodd]
    have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; have := c.val_lt; omega
    have hc2 : c = 2 * ((c.val / 2 : ℕ) : ZMod (2 ^ k)) + 1 := by
      simpa [hcodd] using zmod_eq_mul_div_add_mod c 2
    rw [show c * ((2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k))) =
        (2 ^ (k - 1) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) by
      rw [hc2]; linear_combination ((c.val / 2 : ℕ) : ZMod (2 ^ k)) * (t.val : ZMod (2 ^ k)) * h2,
      stdAddChar_two_pow_sub_one_mul hk]

/-! ### 1. Nega-`gbent` Functions and Basic Properties -/

section NegaGbentBasics

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- A generalized Boolean function `f : E → ZMod (2 ^ k)` is *nega-`gbent`* if
`‖𝒦_f(1, u)‖ = 2^{[E : 𝔽₂] / 2}` for all `u : E`. -/
def IsNegaGbent {k : ℕ} (f : E → ZMod (2 ^ k)) : Prop :=
  ∀ u : E, ‖negaZ2kTransform f 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)

theorem isNegaGbent_def {k : ℕ} (f : E → ZMod (2 ^ k)) :
    IsNegaGbent f =
      ∀ u : E, ‖negaZ2kTransform f 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by
  rfl

@[simp, grind =]
theorem isNegaGbent_iff {k : ℕ} {f : E → ZMod (2 ^ k)} :
    IsNegaGbent f ↔
      ∀ u : E, ‖negaZ2kTransform f 1 u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := by
  exact Iff.rfl

/-- Squared-norm characterization of `IsNegaGbent`. -/
theorem isNegaGbent_iff_norm_sq {k : ℕ} {f : E → ZMod (2 ^ k)} :
    IsNegaGbent f ↔
      ∀ u : E, ‖negaZ2kTransform f 1 u‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E := by
  rw [isNegaGbent_iff]; exact forall_congr' fun u ↦ norm_eq_two_rpow_half_iff_sq _ _

/-- For `1 ≤ k`, every nega-`ℤ_{2^k}`-bent function is nega-`gbent`. -/
theorem IsNegaZ2kBent.isNegaGbent {k : ℕ} (hk : 1 ≤ k) {f : E → ZMod (2 ^ k)}
    (hf : IsNegaZ2kBent f) : IsNegaGbent f :=
  isNegaGbent_iff.mpr fun u ↦ isNegaZ2kBent_iff.mp hf u 1 (zmod_two_pow_one_ne_zero hk)

/-- For `1 ≤ k`, every univariate `ℤ_{2^k}`-bent function is univariate `gbent`. -/
theorem IsUnivariateZ2kBent.isUnivariateGbent {k : ℕ} (hk : 1 ≤ k) {f : E → ZMod (2 ^ k)}
    (hf : IsUnivariateZ2kBent f) : IsUnivariateGbent f :=
  isUnivariateGbent_iff.mpr fun u ↦ isUnivariateZ2kBent_iff.mp hf 1 (zmod_two_pow_one_ne_zero hk) u

/-- At `k = 1`, `IsNegaGbent` coincides with Boolean univariate negabentness
(`IsUnivariateBent4 1`). -/
theorem isNegaGbent_one_iff (f : E → ZMod 2) :
    IsNegaGbent (k := 1) f ↔ IsUnivariateBent4 1 f := by
  rw [isNegaGbent_iff, isUnivariateBent4_iff]
  exact forall_congr' fun u ↦ by rw [negaZ2kTransform_one_eq_univariateNegaTransform]

/-- For `1 ≤ k` and `g : E → ZMod 2`, the transform `𝒦_{2^{k-1} g}(1, u)` agrees with the
univariate negabent transform `𝒱_g^1(u)`. -/
theorem negaZ2kTransform_two_pow_sub_one_mul {k : ℕ} (hk : 1 ≤ k) (g : E → ZMod 2) (u : E) :
    negaZ2kTransform (fun x ↦ (2 ^ (k - 1) : ZMod (2 ^ k)) * ((g x).val : ZMod (2 ^ k))) 1 u =
      univariateNegaTransform 1 g u := by
  let _ := Fintype.ofFinite E
  rw [negaZ2kTransform_eq_sum, univariateNegaTransform_eq_sum]
  have h1val : (1 : ZMod (2 ^ k)).val = 1 := val_one_zmod_two_pow hk
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sigmaZMod_of_odd (by rw [h1val]), h1val, ite_eq_left' _ rfl, one_mul, one_mul,
    zetaTwoPow_pow_val_eq_stdAddChar, stdAddChar_two_pow_sub_one_mul hk,
    ← neg_one_pow_zmod2_add,
    show Algebra.trace (ZMod 2) E (u * x) + sigmaBool 1 x + g x =
      g x + sigmaBool 1 x + Algebra.trace (ZMod 2) E (u * x) by ring]

/-- If `g : E → ZMod 2` is Boolean negabent (`IsUnivariateBent4 1`), then `2^{k - 1} g` is
nega-`gbent` for every `1 ≤ k`. -/
theorem IsUnivariateBent4.two_pow_sub_one_mul_isNegaGbent {g : E → ZMod 2}
    (hg : IsUnivariateBent4 1 g) {k : ℕ} (hk : 1 ≤ k) :
    IsNegaGbent (fun x ↦ (2 ^ (k - 1) : ZMod (2 ^ k)) * ((g x).val : ZMod (2 ^ k))) :=
  isNegaGbent_iff.mpr fun u ↦ by rw [negaZ2kTransform_two_pow_sub_one_mul hk g u]; exact hg u

end NegaGbentBasics

/-! ### 2. The `ℤ_{2^k}` Shift and Theorem `\label{g-shift}` -/

section NegaShiftDefs

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-- Coordinate-free `ℤ_{2^k}` shift `x ↦ f(x) + 2^{k - 2} Tr(x) + 2^{k - 1} σ(1, x)` on
`E → ZMod (2 ^ k)`. -/
noncomputable def negaShift {k : ℕ} (f : E → ZMod (2 ^ k)) (x : E) : ZMod (2 ^ k) :=
  f x + (2 ^ (k - 2) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) +
    (2 ^ (k - 1) : ZMod (2 ^ k)) * ((sigmaBool 1 x).val : ZMod (2 ^ k))

theorem negaShift_def {k : ℕ} (f : E → ZMod (2 ^ k)) :
    negaShift f = fun x ↦
      f x + (2 ^ (k - 2) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((sigmaBool 1 x).val : ZMod (2 ^ k)) := by rfl

@[simp, grind =]
theorem negaShift_apply {k : ℕ} (f : E → ZMod (2 ^ k)) (x : E) :
    negaShift f x =
      f x + (2 ^ (k - 2) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((sigmaBool 1 x).val : ZMod (2 ^ k)) := by rfl

/-- Exact base-`2` bit expansion of `negaShift (genBoolBitsEquiv a)` for `2 ≤ k`: bit `k - 2`
is `a_{k-2}(x) + Tr(x)`, bit `k - 1` is `a_{k-1}(x) + σ(1, x) + a_{k-2}(x) Tr(x)` (including the
base-`2` carry from `2^{k-2} + 2^{k-2} = 2^{k-1}`), and bits `j < k - 2` are `a_j(x)`. -/
noncomputable def negaShiftBits {k : ℕ} (a : Fin k → E → ZMod 2) (j : Fin k) (x : E) : ZMod 2 :=
  if j.val = k - 2 then a j x + Algebra.trace (ZMod 2) E x
  else if j.val = k - 1 then
    a j x + sigmaBool 1 x +
      (if h : k - 2 < k then a ⟨k - 2, h⟩ x * Algebra.trace (ZMod 2) E x else 0)
  else a j x

theorem negaShiftBits_def {k : ℕ} (a : Fin k → E → ZMod 2) :
    negaShiftBits a = fun j x ↦
      if j.val = k - 2 then a j x + Algebra.trace (ZMod 2) E x
      else if j.val = k - 1 then
        a j x + sigmaBool 1 x +
          (if h : k - 2 < k then a ⟨k - 2, h⟩ x * Algebra.trace (ZMod 2) E x else 0)
      else a j x := by rfl

@[simp, grind =]
theorem negaShiftBits_apply {k : ℕ} (a : Fin k → E → ZMod 2) (j : Fin k) (x : E) :
    negaShiftBits a j x =
      if j.val = k - 2 then a j x + Algebra.trace (ZMod 2) E x
      else if j.val = k - 1 then
        a j x + sigmaBool 1 x +
          (if h : k - 2 < k then a ⟨k - 2, h⟩ x * Algebra.trace (ZMod 2) E x else 0)
      else a j x := by rfl

/-- For `2 ≤ k`, `genBoolBitsEquiv (negaShiftBits a)` equals `negaShift (genBoolBitsEquiv a)`. -/
theorem genBoolBitsEquiv_negaShiftBits {k : ℕ} (hk : 2 ≤ k) (a : Fin k → E → ZMod 2) :
    genBoolBitsEquiv (negaShiftBits a) = negaShift (genBoolBitsEquiv a) := by
  ext x
  rw [genBoolBitsEquiv_apply, negaShift_apply, genBoolBitsEquiv_apply,
    zmodTwoPowFromBits_def, zmodTwoPowFromBits_def]
  let j₁ : Fin k := ⟨k - 1, by omega⟩
  let j₂ : Fin k := ⟨k - 2, by omega⟩
  have hj₂_mem : j₂ ∈ (Finset.univ : Finset (Fin k)).erase j₁ :=
    Finset.mem_erase.mpr ⟨fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [j₁, j₂] at hv; omega, Finset.mem_univ j₂⟩
  have hsum_eq :
      (∑ j ∈ ((Finset.univ : Finset (Fin k)).erase j₁).erase j₂,
          (2 ^ j.val : ZMod (2 ^ k)) * ((negaShiftBits a j x).val : ZMod (2 ^ k))) =
        ∑ j ∈ ((Finset.univ : Finset (Fin k)).erase j₁).erase j₂,
          (2 ^ j.val : ZMod (2 ^ k)) * ((a j x).val : ZMod (2 ^ k)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hv₂ : j.val ≠ k - 2 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hv₁ : j.val ≠ k - 1 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    rw [negaShiftBits_apply, ite_eq_right' _ hv₂, ite_eq_right' _ hv₁]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ _ hj₂_mem, hsum_eq]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), ← Finset.add_sum_erase _ _ hj₂_mem]
  have hb₁ : negaShiftBits a j₁ x =
      a j₁ x + sigmaBool 1 x + a j₂ x * Algebra.trace (ZMod 2) E x := by
    rw [negaShiftBits_apply]; split_ifs <;> first | (dsimp only [j₁] at *; omega) | rfl
  have hb₂ : negaShiftBits a j₂ x = a j₂ x + Algebra.trace (ZMod 2) E x := by
    rw [negaShiftBits_apply]; split_ifs <;> first | (dsimp only [j₂] at *; omega) | rfl
  rw [hb₁, hb₂]; dsimp only [j₁, j₂]
  rw [two_pow_sub_one_mul_zmod2_add, two_pow_sub_one_mul_zmod2_add]
  linear_combination two_pow_sub_two_mul_zmod2_add hk (a ⟨k - 2, by omega⟩ x)
    (Algebra.trace (ZMod 2) E x)

/-- Two-bit specialization of `negaShiftBits` at `k = 2`. -/
theorem negaShiftBits_two (a : Fin 2 → E → ZMod 2) :
    negaShiftBits a =
      ![fun x ↦ a 0 x + Algebra.trace (ZMod 2) E x,
        fun x ↦ a 1 x + sigmaBool 1 x + a 0 x * Algebra.trace (ZMod 2) E x] := by
  ext j x; fin_cases j
  · simp [negaShiftBits_apply]
  · change negaShiftBits a 1 x = a 1 x + sigmaBool 1 x + a 0 x * Algebra.trace (ZMod 2) E x
    rw [negaShiftBits_apply]
    split_ifs with h1 h2 h3
    · exact absurd h1 (by decide)
    · rfl
    · omega
    · exact absurd h2 (by decide)

end NegaShiftDefs

section OddShiftTransform

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- Odd-index transform identity `𝒦_f(c, u) = ℋ_g(c, u)` whenever `2 ≤ k`, `c` is odd, and
`c * g x = c * f x + 2^{k - 2} Tr(x) + 2^{k - 1} σ(1, x)` for all `x`. -/
theorem negaZ2kTransform_of_odd_shift {k : ℕ} (hk : 2 ≤ k) (f g : E → ZMod (2 ^ k))
    {c : ZMod (2 ^ k)} (hcodd : c.val % 2 = 1)
    (hcg : ∀ x : E, c * g x = c * f x +
      (2 ^ (k - 2) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) +
      (2 ^ (k - 1) : ZMod (2 ^ k)) * ((sigmaBool 1 x).val : ZMod (2 ^ k))) (u : E) :
    negaZ2kTransform f c u = univariateGenHadamard g c u := by
  let _ := Fintype.ofFinite E
  rw [negaZ2kTransform_eq_sum, univariateGenHadamard_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod :
      ZMod.stdAddChar (c * f x) *
          ((-1 : ℂ) ^ (sigmaBool 1 x).val * Complex.I ^ (Algebra.trace (ZMod 2) E x).val) =
        ZMod.stdAddChar (c * g x) := by
    rw [← stdAddChar_two_pow_sub_one_mul (by omega : 1 ≤ k) (sigmaBool 1 x),
      ← stdAddChar_two_pow_sub_two_mul hk (Algebra.trace (ZMod 2) E x),
      ← mul_assoc, ← ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_add_eq_mul,
      hcg x, add_right_comm]
  rw [sigmaZMod_of_odd hcodd, ite_eq_left' _ hcodd,
    neg_one_pow_zmod2_add, zetaTwoPow_pow_val_mul_val_eq_stdAddChar,
    zetaTwoPow_pow_val_mul_val_eq_stdAddChar, ← hprod]
  ring

/-- Termwise identity `𝒦_f(1, u) = ℋ_{negaShift f}(1, u)` for `2 ≤ k` (lines 891–895). -/
theorem negaZ2kTransform_one_eq_univariateGenHadamard_negaShift {k : ℕ} (hk : 2 ≤ k)
    (f : E → ZMod (2 ^ k)) (u : E) :
    negaZ2kTransform f 1 u = univariateGenHadamard (negaShift f) 1 u := by
  have h1val : (1 : ZMod (2 ^ k)).val % 2 = 1 := by rw [val_one_zmod_two_pow (by omega)]
  exact negaZ2kTransform_of_odd_shift hk f (negaShift f) h1val
    (fun x ↦ by rw [one_mul, one_mul, negaShift_apply]) u

/-- **Theorem `\label{g-shift}` (coordinate-free form)**: for `2 ≤ k`, `f : E → ZMod (2 ^ k)` is
nega-`gbent` if and only if `negaShift f` is univariate `gbent`. -/
theorem isNegaGbent_iff_isUnivariateGbent_negaShift {k : ℕ} (hk : 2 ≤ k)
    (f : E → ZMod (2 ^ k)) :
    IsNegaGbent f ↔ IsUnivariateGbent (negaShift f) := by
  rw [isNegaGbent_iff, isUnivariateGbent_iff]
  exact forall_congr' fun u ↦ by rw [negaZ2kTransform_one_eq_univariateGenHadamard_negaShift hk]

/-- **Theorem `\label{g-shift}` (base-`2` bit-expansion form, lines 881–898)**: for `2 ≤ k` and
`a : Fin k → E → ZMod 2`, `genBoolBitsEquiv a` is nega-`gbent` if and only if
`genBoolBitsEquiv (negaShiftBits a)` is univariate `gbent`. -/
theorem isNegaGbent_iff_isUnivariateGbent_shift {k : ℕ} (hk : 2 ≤ k)
    (a : Fin k → E → ZMod 2) :
    IsNegaGbent (genBoolBitsEquiv a) ↔ IsUnivariateGbent (genBoolBitsEquiv (negaShiftBits a)) := by
  rw [isNegaGbent_iff_isUnivariateGbent_negaShift hk, genBoolBitsEquiv_negaShiftBits hk]

end OddShiftTransform

/-! ### 3. Top-Bit Trace Shift and Lemma `\label{equiv}` -/

section NegaShiftTopTraceDefs

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-- Base-`2` bit expansion of `negaShift (genBoolBitsEquiv a) + 2^{k-1} Tr`: adds `Tr(x)` to
the top bit `k - 1` of `negaShiftBits a`. -/
noncomputable def negaShiftTopTraceBits {k : ℕ} (a : Fin k → E → ZMod 2)
    (j : Fin k) (x : E) : ZMod 2 :=
  if j.val = k - 1 then negaShiftBits a j x + Algebra.trace (ZMod 2) E x
  else negaShiftBits a j x

theorem negaShiftTopTraceBits_def {k : ℕ} (a : Fin k → E → ZMod 2) :
    negaShiftTopTraceBits a = fun j x ↦
      if j.val = k - 1 then negaShiftBits a j x + Algebra.trace (ZMod 2) E x
      else negaShiftBits a j x := by rfl

@[simp, grind =]
theorem negaShiftTopTraceBits_apply {k : ℕ} (a : Fin k → E → ZMod 2) (j : Fin k) (x : E) :
    negaShiftTopTraceBits a j x =
      if j.val = k - 1 then negaShiftBits a j x + Algebra.trace (ZMod 2) E x
      else negaShiftBits a j x := by rfl

/-- For `1 ≤ k`, adding `Tr(x)` to the top bit `k - 1` of `a` adds `2^{k-1} Tr(x)` in
`ZMod (2 ^ k)`. -/
theorem genBoolBitsEquiv_add_top_trace {k : ℕ} (hk : 1 ≤ k) (a : Fin k → E → ZMod 2) (x : E) :
    genBoolBitsEquiv
        (fun j y ↦ if j.val = k - 1 then a j y + Algebra.trace (ZMod 2) E y else a j y) x =
      genBoolBitsEquiv a x +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) := by
  rw [genBoolBitsEquiv_apply, genBoolBitsEquiv_apply, zmodTwoPowFromBits_def,
    zmodTwoPowFromBits_def]
  let j₁ : Fin k := ⟨k - 1, by omega⟩
  have hsum_eq :
      (∑ j ∈ (Finset.univ : Finset (Fin k)).erase j₁,
          (2 ^ j.val : ZMod (2 ^ k)) *
            ((if j.val = k - 1 then a j x + Algebra.trace (ZMod 2) E x else a j x).val :
              ZMod (2 ^ k))) =
        ∑ j ∈ (Finset.univ : Finset (Fin k)).erase j₁,
          (2 ^ j.val : ZMod (2 ^ k)) * ((a j x).val : ZMod (2 ^ k)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [ite_eq_right' _ fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hsum_eq]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
  rw [ite_eq_left' _ rfl]; dsimp only [j₁]; rw [two_pow_sub_one_mul_zmod2_add]; ring

/-- For `2 ≤ k`, `genBoolBitsEquiv (negaShiftTopTraceBits a)` equals
`negaShift (genBoolBitsEquiv a) + 2^{k-1} Tr`. -/
theorem genBoolBitsEquiv_negaShiftTopTraceBits {k : ℕ} (hk : 2 ≤ k)
    (a : Fin k → E → ZMod 2) (x : E) :
    genBoolBitsEquiv (negaShiftTopTraceBits a) x =
      negaShift (genBoolBitsEquiv a) x +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)) := by
  have heq : negaShiftTopTraceBits a =
      fun j y ↦ if j.val = k - 1 then negaShiftBits a j y + Algebra.trace (ZMod 2) E y
        else negaShiftBits a j y := funext fun j ↦ funext fun y ↦ negaShiftTopTraceBits_apply a j y
  rw [heq, genBoolBitsEquiv_add_top_trace (by omega), genBoolBitsEquiv_negaShiftBits hk]

end NegaShiftTopTraceDefs

section LemmaEquiv

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- Adding `2^{k - 1} Tr(x)` to `g : E → ZMod (2 ^ k)` shifts the frequency argument `u` of
`univariateGenHadamard g c u` by `c₀ = ((c.val % 2 : ℕ) : E)`. -/
theorem univariateGenHadamard_add_top_trace {k : ℕ} (g : E → ZMod (2 ^ k))
    (c : ZMod (2 ^ k)) (u : E) :
    univariateGenHadamard
        (fun x ↦ g x +
          (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k)))
        c u =
      univariateGenHadamard g c (u + ((c.val % 2 : ℕ) : E)) := by
  let _ := Fintype.ofFinite E
  rw [univariateGenHadamard_eq_sum, univariateGenHadamard_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, zetaTwoPow_pow_val_mul_val_eq_stdAddChar,
    mul_add, ZMod.stdAddChar.map_add_eq_mul, stdAddChar_mul_two_pow_sub_one_zmod2, mul_assoc]
  congr 1
  rw [add_mul, map_add, neg_one_pow_zmod2_add]
  rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;> simp [hc, mul_comm]

/-- Adding `2^{k - 1} Tr` preserves and reflects `IsUnivariateGbent` for `1 ≤ k`. -/
theorem isUnivariateGbent_add_top_trace_iff {k : ℕ} (hk : 1 ≤ k) (g : E → ZMod (2 ^ k)) :
    IsUnivariateGbent
        (fun x ↦ g x +
          (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k))) ↔
      IsUnivariateGbent g := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have h1val : (1 : ZMod (2 ^ k)).val % 2 = 1 := by rw [val_one_zmod_two_pow hk]
  rw [isUnivariateGbent_iff, isUnivariateGbent_iff]
  simp_rw [univariateGenHadamard_add_top_trace, h1val, Nat.cast_one]
  refine ⟨fun h u ↦ ?_, fun h u ↦ h (u + 1)⟩
  have hu := h (u + 1); rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hu

/-- **Lemma `\label{equiv}` (for `IsUnivariateGbent`, lines 949–970)**: if `1 ≤ k` and `g` is
univariate `gbent`, then `x ↦ g(x) + 2^{k - 1} Tr(x)` is univariate `gbent`. -/
theorem IsUnivariateGbent.add_top_trace {k : ℕ} (hk : 1 ≤ k) {g : E → ZMod (2 ^ k)}
    (hg : IsUnivariateGbent g) :
    IsUnivariateGbent
      (fun x ↦ g x +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k))) :=
  (isUnivariateGbent_add_top_trace_iff hk g).mpr hg

/-- Adding `2^{k - 1} Tr` preserves and reflects `IsUnivariateZ2kBent`. -/
theorem isUnivariateZ2kBent_add_top_trace_iff {k : ℕ} (g : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent
        (fun x ↦ g x +
          (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k))) ↔
      IsUnivariateZ2kBent g := by
  have hchar : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  rw [isUnivariateZ2kBent_iff, isUnivariateZ2kBent_iff]
  simp_rw [univariateGenHadamard_add_top_trace]
  refine ⟨fun h c hc u ↦ ?_, fun h c hc u ↦ h c hc (u + ((c.val % 2 : ℕ) : E))⟩
  have hu := h c hc (u + ((c.val % 2 : ℕ) : E))
  rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hu

/-- **Lemma `\label{equiv}` (for `IsUnivariateZ2kBent`, lines 949–970)**: if `g` is univariate
`ℤ_{2^k}`-bent, then `x ↦ g(x) + 2^{k - 1} Tr(x)` is univariate `ℤ_{2^k}`-bent. -/
theorem IsUnivariateZ2kBent.add_top_trace {k : ℕ} {g : E → ZMod (2 ^ k)}
    (hg : IsUnivariateZ2kBent g) :
    IsUnivariateZ2kBent
      (fun x ↦ g x +
        (2 ^ (k - 1) : ZMod (2 ^ k)) * ((Algebra.trace (ZMod 2) E x).val : ZMod (2 ^ k))) :=
  (isUnivariateZ2kBent_add_top_trace_iff g).mpr hg

/-- Bit-level corollary of Lemma `\label{equiv}` for `IsUnivariateGbent`: adding `Tr(x)` to the
top bit `k - 1` of `a` preserves and reflects `IsUnivariateGbent (genBoolBitsEquiv a)`. -/
theorem isUnivariateGbent_genBoolBitsEquiv_add_top_trace_iff {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → E → ZMod 2) :
    IsUnivariateGbent
        (genBoolBitsEquiv
          (fun j x ↦ if j.val = k - 1 then a j x + Algebra.trace (ZMod 2) E x else a j x)) ↔
      IsUnivariateGbent (genBoolBitsEquiv a) := by
  rw [funext (genBoolBitsEquiv_add_top_trace hk a), isUnivariateGbent_add_top_trace_iff hk]

/-- Bit-level corollary of Lemma `\label{equiv}` for `IsUnivariateZ2kBent`: adding `Tr(x)` to the
top bit `k - 1` of `a` preserves and reflects `IsUnivariateZ2kBent (genBoolBitsEquiv a)`. -/
theorem isUnivariateZ2kBent_genBoolBitsEquiv_add_top_trace_iff {k : ℕ} (hk : 1 ≤ k)
    (a : Fin k → E → ZMod 2) :
    IsUnivariateZ2kBent
        (genBoolBitsEquiv
          (fun j x ↦ if j.val = k - 1 then a j x + Algebra.trace (ZMod 2) E x else a j x)) ↔
      IsUnivariateZ2kBent (genBoolBitsEquiv a) := by
  rw [funext (genBoolBitsEquiv_add_top_trace hk a), isUnivariateZ2kBent_add_top_trace_iff]

end LemmaEquiv

end Papers.arxiv_2402_05677
