module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.BentPartitions
public import Papers.arxiv_2402_05677.PropertyAm

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# General `(𝒜_m)` Dual-Bent Theorems, AKM22 Example, and `𝔽₈` Primitives

This module formalizes the general `(𝒜_m)` dual-bent theorem, the three-bit `ℤ₈`-bentness
criterion, the Anbar–Kudin–Meidl 2022 example, and the shared `𝔽₈` cubic
identities and non-gbent dual-nonadditivity helper from Section 4 (`\label{sec4}`,
lines 1025–1059) of Anbar, Kudin, Meidl, Pasalic, and Polujan (`arXiv:2402.05677v1`).

## Main declarations

* `isBivariateGbent_of_satisfiesPropertyAm`, `isBivariateZ2kBent_three_bits`,
  `isBivariateZ2kBent_of_satisfiesPropertyAm_linear`, `isBivariateGbent_and_z2k_of_monomial_hi`:
  general `(𝒜_m)` gbent and `ℤ₈`-bent constructions (lines 1050–1059).
* `isBivariateZ2kBent_akm22_example`: Anbar–Kudin–Meidl 2022 `ℤ₈`-bent construction
  (`\label{CEx}`, lines 1025–1035).
* `exists_primitive_root_galoisField_two_three`, `gf8_cubic_powers`, `gf8_cubic_identities`:
  primitive cubic element `a` (`a^3 + a + 1 = 0`) and power table in `GaloisField 2 3`.
* `isBivariateZ2kBent_comp_swap`, `not_isBivariateGbent_of_dual_add_ne`: coordinate-swap
  invariance and dual non-additivity disproof criterion.

## Source correspondence

* Section 4 (`\label{sec4}`, lines 1025–1059): `isBivariateZ2kBent_akm22_example`,
  `isBivariateGbent_of_satisfiesPropertyAm`, `isBivariateZ2kBent_of_satisfiesPropertyAm_linear`.

## Formalization Notes

See `Papers/arxiv_2402_05677/AmExample41AndTrivial.lean`,
`Papers/arxiv_2402_05677/AmNontrivialAndErratum3c.lean`,
`Papers/arxiv_2402_05677/AmExample47Remark48.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### Private Characteristic-2 and Three-Bit Helpers -/

private lemma zmod2_cases_ac : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma charP_two_ac {E : Type*} [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

private lemma zmod2_add3_eq_sum (x y z w : ZMod 2) (hw : x + y + z + w = 0) :
    w = x + y + z := by
  have : ∀ a b c d : ZMod 2, a + b + c + d = 0 → d = a + b + c := by decide
  exact this x y z w hw

private lemma zmod2_add_self_cancel_mid (a b : ZMod 2) : a + (b + a) = b := by
  have : ∀ x y : ZMod 2, x + (y + x) = y := by decide
  exact this a b

private lemma zmod2_sum_three_eq (a b c : ZMod 2) : (b + a) + (c + a) = c + b := by
  have : ∀ x y z : ZMod 2, (y + x) + (z + x) = z + y := by decide
  exact this a b c

private lemma zmod2_sum3_dup (a b c : ZMod 2) : a + (a + b) + (a + c) = a + b + c := by
  have : ∀ x y z : ZMod 2, x + (x + y) + (x + z) = x + y + z := by decide
  exact this a b c

private lemma zmod2_cancel_8 (a b c d e f g h : ZMod 2)
    (h1 : a + b + c + d = 1) (h2 : e + f + g = h) (h3 : (a + e) + (b + f) + (c + g) = d + h) :
    False := by
  have : ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ZMod 2,
      x₁ + x₂ + x₃ + x₄ = 1 → y₁ + y₂ + y₃ = y₄ →
      (x₁ + y₁) + (x₂ + y₂) + (x₃ + y₃) = x₄ + y₄ → False := by decide
  exact this a b c d e f g h h1 h2 h3

private lemma zmod2_affine_four_add (v₀₀ v₁₀ v₀₁ a₀ b₀ a₁ b₁ a₂ b₂ : ZMod 2) :
    let F : ZMod 2 → ZMod 2 → ZMod 2 := fun a b ↦
      v₀₀ + a * (v₀₀ + v₁₀) + b * (v₀₀ + v₀₁)
    F (a₀ + a₁ + a₂) (b₀ + b₁ + b₂) = F a₀ b₀ + F a₁ b₁ + F a₂ b₂ := by
  dsimp only
  have h0 : v₀₀ + v₀₀ = 0 := CharTwo.add_self_eq_zero v₀₀
  linear_combination -h0

private lemma zmod2_affine_four_eval (v₀₀ v₁₀ v₀₁ v₁₁ : ZMod 2)
    (hsum : v₀₀ + v₁₀ + v₀₁ + v₁₁ = 0) (a b : ZMod 2) :
    v₀₀ + a * (v₀₀ + v₁₀) + b * (v₀₀ + v₀₁) =
      if a = 0 then (if b = 0 then v₀₀ else v₀₁) else (if b = 0 then v₁₀ else v₁₁) := by
  have : ∀ x₀₀ x₁₀ x₀₁ x₁₁ x y : ZMod 2, x₀₀ + x₁₀ + x₀₁ + x₁₁ = 0 →
      x₀₀ + x * (x₀₀ + x₁₀) + y * (x₀₀ + x₀₁) =
        if x = 0 then (if y = 0 then x₀₀ else x₀₁) else (if y = 0 then x₁₀ else x₁₁) := by
    decide
  exact this v₀₀ v₁₀ v₀₁ v₁₁ a b hsum

/-- Three-bit `genBoolBitsEquiv ![a₀, a₁, a₂]` expansion in `ZMod 8`. -/
theorem genBoolBitsEquiv_three_apply {α : Type*} (a₀ a₁ a₂ : α → ZMod 2) (q : α) :
    genBoolBitsEquiv ![a₀, a₁, a₂] q =
      ((a₀ q).val : ZMod 8) + 2 * ((a₁ q).val : ZMod 8) + 4 * ((a₂ q).val : ZMod 8) := by
  rw [genBoolBitsEquiv_apply, zmodTwoPowFromBits_def, Fin.sum_univ_three]
  norm_num

/-- Bit-affine space membership characterization for three-bit vectors `![a₀, a₁, a₂]`. -/
theorem bitAffineSpace_three_eq {α : Type*} (a₀ a₁ a₂ : α → ZMod 2) (g : α → ZMod 2) :
    g ∈ bitAffineSpace ![a₀, a₁, a₂] ↔
      ∃ c₀ c₁ : ZMod 2, g = fun x ↦ a₂ x + c₀ * a₀ x + c₁ * a₁ x := by
  rw [mem_bitAffineSpace_iff (by decide : 1 ≤ 3)]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, funext fun x ↦ ?_⟩
    simp [Fin.sum_univ_two]; ring
  · rintro ⟨c₀, c₁, rfl⟩
    refine ⟨![c₀, c₁], funext fun x ↦ ?_⟩
    simp [Fin.sum_univ_two]; ring

/-- Sum of two Maiorana–McFarland functions whose permutations add bijectively is bivariate bent. -/
theorem isBivariateBent_maioranaMcFarland_add {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] (π₁ π₂ : Equiv.Perm E) (h₁ h₂ : E → ZMod 2)
    (hbij : Function.Bijective (fun y ↦ π₁ y + π₂ y)) :
    IsBivariateBent (fun q : E × E ↦
      (Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2) +
        (Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2)) := by
  let π : Equiv.Perm E := Equiv.ofBijective _ hbij
  have hrew : (fun q : E × E ↦
      (Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2) +
        (Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2)) =
      fun q : E × E ↦ Algebra.trace (ZMod 2) E (q.1 * π q.2) + (h₁ q.2 + h₂ q.2) := by
    funext q
    change _ = Algebra.trace (ZMod 2) E (q.1 * (π₁ q.2 + π₂ q.2)) + (h₁ q.2 + h₂ q.2)
    rw [mul_add, map_add]
    ring
  rw [hrew]
  exact isBivariateBent_maioranaMcFarland π (fun y ↦ h₁ y + h₂ y)

/-! ### 1. General `(𝒜_m)` Dual-Bent Theorems -/

/-- **General `(𝒜_m)` dual-bent theorem (lines 1050–1059)**: if `π₁, π₂, π₃` satisfy property
`(𝒜_m)` with witness `π₄ = π₁ + π₂ + π₃` and `h₁, h₂, h₃, h₄ : E → ZMod 2` satisfy
`h₁ + h₂ + h₃ + h₄ = 0` and `∑_{i=1}^4 hᵢ(πᵢ⁻¹(y)) = 0`, then the generalized Boolean function
`(f₂ + f₁) + 2(f₃ + f₁) + 4f₁` built from `fᵢ(x, y) = Tr(x * πᵢ(y)) + hᵢ(y)` is bivariate
gbent. -/
theorem isBivariateGbent_of_satisfiesPropertyAm
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {π₁ π₂ π₃ π₄ : Equiv.Perm E} (hAm : SatisfiesPropertyAm π₁ π₂ π₃)
    (hπ₄ : ∀ y, π₄ y = π₁ y + π₂ y + π₃ y)
    (h₁ h₂ h₃ h₄ : E → ZMod 2)
    (hh_sum : ∀ y, h₁ y + h₂ y + h₃ y + h₄ y = 0)
    (hh_inv : ∀ y,
      h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 0) :
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  intro f₁ f₂ f₃
  obtain ⟨π₄', hfwd', hsymm'⟩ := satisfiesPropertyAm_iff.mp hAm
  have hπ₄_eq : π₄ = π₄' := Equiv.ext fun y ↦ (hπ₄ y).trans (hfwd' y).symm
  have hπ₄_symm : ∀ y, π₄.symm y = π₁.symm y + π₂.symm y + π₃.symm y := by
    rw [hπ₄_eq]; exact hsymm'
  let f₄ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₄ q.2) + h₄ q.2
  have hf₄_eq : f₄ = f₁ + f₂ + f₃ := by
    funext q
    simp only [f₁, f₂, f₃, f₄, Pi.add_apply, hπ₄ q.2, mul_add, map_add]
    have hsum : h₁ q.2 + h₂ q.2 + h₃ q.2 + h₄ q.2 = 0 := hh_sum q.2
    have hh4 := zmod2_add3_eq_sum _ _ _ _ hsum
    rw [hh4]; ring
  let gOf : ZMod 2 → ZMod 2 → E × E → ZMod 2 := fun c₀ c₁ q ↦
    f₁ q + c₀ * (f₂ q + f₁ q) + c₁ * (f₃ q + f₁ q)
  have hgOf_eval : ∀ c₀ c₁ : ZMod 2,
      gOf c₀ c₁ = if c₀ = 0 then (if c₁ = 0 then f₁ else f₃) else (if c₁ = 0 then f₂ else f₄) := by
    intro c₀ c₁
    funext q
    rcases zmod2_cases_ac c₀ with rfl | rfl <;> rcases zmod2_cases_ac c₁ with rfl | rfl
    · simp [gOf]
    · simp only [gOf, zero_mul, add_zero, one_mul, one_ne_zero, ↓reduceIte]
      exact zmod2_add_self_cancel_mid (f₁ q) (f₃ q)
    · simp only [gOf, one_mul, zero_mul, add_zero, one_ne_zero, ↓reduceIte]
      exact zmod2_add_self_cancel_mid (f₁ q) (f₂ q)
    · simp only [gOf, one_mul, one_ne_zero, ↓reduceIte, hf₄_eq, Pi.add_apply]
      rw [add_comm (f₂ q) (f₁ q), add_comm (f₃ q) (f₁ q)]
      exact zmod2_sum3_dup (f₁ q) (f₂ q) (f₃ q)
  have hbent₁ : IsBivariateBent f₁ := isBivariateBent_maioranaMcFarland π₁ h₁
  have hbent₂ : IsBivariateBent f₂ := isBivariateBent_maioranaMcFarland π₂ h₂
  have hbent₃ : IsBivariateBent f₃ := isBivariateBent_maioranaMcFarland π₃ h₃
  have hbent₄ : IsBivariateBent f₄ := isBivariateBent_maioranaMcFarland π₄ h₄
  have hdual_sum :
      bivariateBentDual f₁ + bivariateBentDual f₂ + bivariateBentDual f₃ +
        bivariateBentDual f₄ = 0 := by
    funext p
    simp only [Pi.add_apply, Pi.zero_apply, f₁, f₂, f₃, f₄, bivariateBentDual_maioranaMcFarland]
    have h1 := hπ₄_symm p.1
    have h2 := hh_inv p.1
    have ht : Algebra.trace (ZMod 2) E (p.2 * π₄.symm p.1) =
        Algebra.trace (ZMod 2) E (p.2 * π₁.symm p.1) +
        Algebra.trace (ZMod 2) E (p.2 * π₂.symm p.1) +
        Algebra.trace (ZMod 2) E (p.2 * π₃.symm p.1) := by
      rw [h1, mul_add, mul_add, map_add, map_add]
    rw [ht]
    have hx : ∀ t₁ t₂ t₃ k₁ k₂ k₃ k₄ : ZMod 2, k₁ + k₂ + k₃ + k₄ = 0 →
        (t₁ + k₁) + (t₂ + k₂) + (t₃ + k₃) + (t₁ + t₂ + t₃ + k₄) = 0 := by decide
    exact hx _ _ _ _ _ _ _ h2
  rw [isBivariateGbent_iff_dual_add (by decide : 1 ≤ 3)]
  constructor
  · intro g hg
    rw [bitAffineSpace_three_eq] at hg
    rcases hg with ⟨c₀, c₁, rfl⟩
    change IsBivariateBent (gOf c₀ c₁)
    rw [hgOf_eval c₀ c₁]
    rcases zmod2_cases_ac c₀ with rfl | rfl <;> rcases zmod2_cases_ac c₁ with rfl | rfl <;>
      simp only [one_ne_zero, ↓reduceIte]
    · exact hbent₁
    · exact hbent₃
    · exact hbent₂
    · exact hbent₄
  · intro g₀ hg₀ g₁ hg₁ g₂ hg₂
    rw [bitAffineSpace_three_eq] at hg₀ hg₁ hg₂
    rcases hg₀ with ⟨a₀, b₀, rfl⟩
    rcases hg₁ with ⟨a₁, b₁, rfl⟩
    rcases hg₂ with ⟨a₂, b₂, rfl⟩
    change bivariateBentDual (gOf a₀ b₀ + gOf a₁ b₁ + gOf a₂ b₂) =
      bivariateBentDual (gOf a₀ b₀) + bivariateBentDual (gOf a₁ b₁) +
        bivariateBentDual (gOf a₂ b₂)
    have hcomb : gOf a₀ b₀ + gOf a₁ b₁ + gOf a₂ b₂ = gOf (a₀ + a₁ + a₂) (b₀ + b₁ + b₂) := by
      funext q
      simp only [gOf, Pi.add_apply]
      have hx : ∀ u v w : ZMod 2, u + v + w + u + v + w = 0 := by decide
      have hf1 : f₁ q + f₁ q = 0 := CharTwo.add_self_eq_zero (f₁ q)
      have hc : (f₁ q + a₀ * (f₂ q + f₁ q) + b₀ * (f₃ q + f₁ q)) +
          (f₁ q + a₁ * (f₂ q + f₁ q) + b₁ * (f₃ q + f₁ q)) +
          (f₁ q + a₂ * (f₂ q + f₁ q) + b₂ * (f₃ q + f₁ q)) =
          f₁ q + (a₀ + a₁ + a₂) * (f₂ q + f₁ q) + (b₀ + b₁ + b₂) * (f₃ q + f₁ q) := by
        have h : ∀ p q' r s₀ s₁ s₂ t₀ t₁ t₂ : ZMod 2,
            (p + s₀ * q' + t₀ * r) + (p + s₁ * q' + t₁ * r) + (p + s₂ * q' + t₂ * r) =
              p + (s₀ + s₁ + s₂) * q' + (t₀ + t₁ + t₂) * r := by decide
        exact h _ _ _ _ _ _ _ _ _
      exact hc
    rw [hcomb]
    funext p
    simp only [Pi.add_apply]
    have hdual_eval : ∀ c₀ c₁ : ZMod 2, bivariateBentDual (gOf c₀ c₁) p =
        bivariateBentDual f₁ p + c₀ * (bivariateBentDual f₁ p + bivariateBentDual f₂ p) +
          c₁ * (bivariateBentDual f₁ p + bivariateBentDual f₃ p) := by
      intro c₀ c₁
      rw [hgOf_eval c₀ c₁, zmod2_affine_four_eval _ _ _ (bivariateBentDual f₄ p)
        (congrFun hdual_sum p)]
      rcases zmod2_cases_ac c₀ with rfl | rfl <;> rcases zmod2_cases_ac c₁ with rfl | rfl <;> rfl
    rw [hdual_eval (a₀ + a₁ + a₂) (b₀ + b₁ + b₂), hdual_eval a₀ b₀, hdual_eval a₁ b₁,
      hdual_eval a₂ b₂]
    exact zmod2_affine_four_add (bivariateBentDual f₁ p) (bivariateBentDual f₂ p)
      (bivariateBentDual f₃ p) a₀ b₀ a₁ b₁ a₂ b₂

/-- Three-bit `ℤ₈`-bentness criterion (from dyadic scaling and Proposition 3.1): a function
`f = a₀ + 2a₁ + 4a₂ : E × E → ZMod 8` is `ℤ₈`-bent if and only if `f` is gbent and `a₀, a₁`,
and `a₀ + a₁` are bivariate bent. -/
theorem isBivariateZ2kBent_three_bits {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (a₀ a₁ a₂ : E × E → ZMod 2)
    (hgb : IsBivariateGbent (genBoolBitsEquiv ![a₀, a₁, a₂]))
    (ha₀ : IsBivariateBent a₀) (ha₁ : IsBivariateBent a₁)
    (ha₀₁ : IsBivariateBent (a₀ + a₁)) :
    IsBivariateZ2kBent (genBoolBitsEquiv ![a₀, a₁, a₂]) := by
  rw [isBivariateZ2kBent_iff_forall_two_pow_mul_isBivariateGbent]
  intro t ht
  have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht3 with rfl | rfl | rfl
  · simpa only [pow_zero, one_mul] using hgb
  · have hfun : (fun q ↦ ((2 ^ 1 : ZMod (2 ^ 3)) * genBoolBitsEquiv ![a₀, a₁, a₂] q)) =
        genBoolBitsEquiv ![0, a₀, a₁] := by
      funext q
      simp only [pow_one, genBoolBitsEquiv_three_apply, Pi.zero_apply, ZMod.val_zero]
      rcases zmod2_cases_ac (a₀ q) with h0 | h0 <;>
        rcases zmod2_cases_ac (a₁ q) with h1 | h1 <;>
        rcases zmod2_cases_ac (a₂ q) with h2 | h2 <;>
        rw [h0, h1, h2] <;> decide
    rw [hfun, isBivariateGbent_iff_dual_add (by decide : 1 ≤ 3)]
    have hnorm : ∀ c d : ZMod 2,
        (fun x ↦ a₁ x + c * (0 : E × E → ZMod 2) x + d * a₀ x) =
          if d = 0 then a₁ else a₀ + a₁ := by
      intro c d; funext x
      rcases zmod2_cases_ac d with rfl | rfl
      · simp
      · simp only [one_ne_zero, ↓reduceIte, Pi.zero_apply, mul_zero, add_zero, one_mul,
          Pi.add_apply]
        ring
    constructor
    · intro g hg
      rw [bitAffineSpace_three_eq] at hg
      rcases hg with ⟨c₀, c₁, rfl⟩
      rw [hnorm c₀ c₁]
      split_ifs <;> assumption
    · intro g₀ hg₀ g₁ hg₁ g₂ hg₂
      rw [bitAffineSpace_three_eq] at hg₀ hg₁ hg₂
      rcases hg₀ with ⟨c₀', c₀, rfl⟩
      rcases hg₁ with ⟨c₁', c₁, rfl⟩
      rcases hg₂ with ⟨c₂', c₂, rfl⟩
      have h_aa_a : ∀ g : E × E → ZMod 2, g + g + g = g := fun g ↦ funext fun x ↦ by
        simp only [Pi.add_apply]
        have : ∀ u : ZMod 2, u + u + u = u := by decide
        exact this _
      have h_aa_b : ∀ g h : E × E → ZMod 2, g + g + h = h := fun g h ↦ funext fun x ↦ by
        simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add]
      have h_ab_a : ∀ g h : E × E → ZMod 2, g + h + g = h := fun g h ↦ funext fun x ↦ by
        simp only [Pi.add_apply]
        have : ∀ u v : ZMod 2, u + v + u = v := by decide
        exact this _ _
      have h_ab_b : ∀ g h : E × E → ZMod 2, g + h + h = g := fun g h ↦ funext fun x ↦ by
        simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hnorm c₀' c₀, hnorm c₁' c₁, hnorm c₂' c₂]
      rcases zmod2_cases_ac c₀ with rfl | rfl <;>
        rcases zmod2_cases_ac c₁ with rfl | rfl <;>
        rcases zmod2_cases_ac c₂ with rfl | rfl <;>
        simp only [one_ne_zero, ↓reduceIte]
      · rw [h_aa_a, h_aa_a]
      · rw [h_aa_b, h_aa_b]
      · rw [h_ab_a, h_ab_a]
      · rw [h_ab_b, h_ab_b]
      · rw [h_ab_b, h_ab_b]
      · rw [h_ab_a, h_ab_a]
      · rw [h_aa_b, h_aa_b]
      · rw [h_aa_a, h_aa_a]
  · have hfun : (fun q ↦ ((2 ^ 2 : ZMod (2 ^ 3)) * genBoolBitsEquiv ![a₀, a₁, a₂] q)) =
        genBoolBitsEquiv ![0, 0, a₀] := by
      funext q
      simp only [genBoolBitsEquiv_three_apply, Pi.zero_apply, ZMod.val_zero]
      rcases zmod2_cases_ac (a₀ q) with h0 | h0 <;>
        rcases zmod2_cases_ac (a₁ q) with h1 | h1 <;>
        rcases zmod2_cases_ac (a₂ q) with h2 | h2 <;>
        rw [h0, h1, h2] <;> decide
    rw [hfun, isBivariateGbent_iff_dual_add (by decide : 1 ≤ 3)]
    constructor
    · intro g hg
      rw [bitAffineSpace_three_eq] at hg
      rcases hg with ⟨c₀, c₁, rfl⟩
      simpa using ha₀
    · intro g₀ hg₀ g₁ hg₁ g₂ hg₂
      rw [bitAffineSpace_three_eq] at hg₀ hg₁ hg₂
      rcases hg₀ with ⟨_, _, rfl⟩
      rcases hg₁ with ⟨_, _, rfl⟩
      rcases hg₂ with ⟨_, _, rfl⟩
      have hs : ∀ c d : ZMod 2,
          (fun x ↦ a₀ x + c * (0 : E × E → ZMod 2) x + d * (0 : E × E → ZMod 2) x) = a₀ := by
        intro c d; funext x; simp
      simp only [hs]
      have h3 : a₀ + a₀ + a₀ = a₀ := funext fun x ↦ by
        simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add]
      rw [h3]; funext p
      simp only [Pi.add_apply, CharTwo.add_self_eq_zero, zero_add]

/-- Under the hypotheses of `isBivariateGbent_of_satisfiesPropertyAm`, if `f₂ + f₁`, `f₃ + f₁`,
and `f₃ + f₂` are bivariate bent, then `(f₂ + f₁) + 2(f₃ + f₁) + 4f₁` is bivariate
`ℤ₈`-bent. -/
theorem isBivariateZ2kBent_of_satisfiesPropertyAm_linear
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {π₁ π₂ π₃ π₄ : Equiv.Perm E} (hAm : SatisfiesPropertyAm π₁ π₂ π₃)
    (hπ₄ : ∀ y, π₄ y = π₁ y + π₂ y + π₃ y)
    (h₁ h₂ h₃ h₄ : E → ZMod 2)
    (hh_sum : ∀ y, h₁ y + h₂ y + h₃ y + h₄ y = 0)
    (hh_inv : ∀ y,
      h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 0)
    (hb12 : IsBivariateBent (fun q ↦ (Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2) +
      (Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2)))
    (hb13 : IsBivariateBent (fun q ↦ (Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2) +
      (Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2)))
    (hb23 : IsBivariateBent (fun q ↦ (Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2) +
      (Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2))) :
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  intro f₁ f₂ f₃
  refine isBivariateZ2kBent_three_bits (f₂ + f₁) (f₃ + f₁) f₁
    (isBivariateGbent_of_satisfiesPropertyAm hAm hπ₄ h₁ h₂ h₃ h₄ hh_sum hh_inv) hb12 hb13 ?_
  have hsum : (f₂ + f₁) + (f₃ + f₁) = fun q ↦ f₃ q + f₂ q := by
    funext q; simp only [Pi.add_apply]; exact zmod2_sum_three_eq (f₁ q) (f₂ q) (f₃ q)
  rw [hsum]
  exact hb23

/-- Combined gbent and `ℤ₈`-bentness criterion for monomial `(𝒜_m)` involutions
`πᵢ(y) = αᵢ y ^ d` with offset functions `hᵢ` satisfying the two zero-sum conditions. -/
theorem isBivariateGbent_and_z2k_of_monomial_hi
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    (h₁ h₂ h₃ h₄ : E → ZMod 2)
    (hh_sum : ∀ y, h₁ y + h₂ y + h₃ y + h₄ y = 0)
    (hh_inv : ∀ y,
      h₁ ((monomialInvolutionPerm hm hd hα₁).symm y) +
        h₂ ((monomialInvolutionPerm hm hd hα₂).symm y) +
        h₃ ((monomialInvolutionPerm hm hd hα₃).symm y) +
        h₄ ((monomialInvolutionPerm hm hd hα₄).symm y) = 0) :
    let π₁ := monomialInvolutionPerm hm hd hα₁
    let π₂ := monomialInvolutionPerm hm hd hα₂
    let π₃ := monomialInvolutionPerm hm hd hα₃
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  have : CharP E 2 := charP_two_ac
  let π₁ := monomialInvolutionPerm hm hd hα₁
  let π₂ := monomialInvolutionPerm hm hd hα₂
  let π₃ := monomialInvolutionPerm hm hd hα₃
  let π₄ := monomialInvolutionPerm hm hd hα₄
  have hAm := satisfiesPropertyAm_monomialInvolutionPerm hm hd hα₁ hα₂ hα₃ hα₄
  have hπ₄ : ∀ y, π₄ y = π₁ y + π₂ y + π₃ y := fun y ↦ by
    simp only [π₁, π₂, π₃, π₄, monomialInvolutionPerm_apply]; ring
  have hα₁0 : α₁ ≠ 0 := ne_zero_of_pow_succ_eq_one hα₁
  have hpow_bij : Function.Bijective (fun y : E ↦ y ^ d) := by
    have hmul : (fun y : E ↦ y ^ d) = (fun z ↦ α₁⁻¹ * z) ∘ π₁ := by
      funext y; simp [π₁, inv_mul_cancel_left₀ hα₁0]
    rw [hmul]
    exact (Equiv.mulLeft₀ α₁⁻¹ (inv_ne_zero hα₁0)).bijective.comp π₁.bijective
  have hbij_pair : ∀ {β₁ β₂ : E} (hβ₁ : β₁ ^ (d + 1) = 1) (hβ₂ : β₂ ^ (d + 1) = 1),
      β₁ ≠ β₂ → Function.Bijective (fun y : E ↦
        monomialInvolutionPerm hm hd hβ₁ y + monomialInvolutionPerm hm hd hβ₂ y) := by
    intro β₁ β₂ hβ₁ hβ₂ hne
    have hsum_ne : β₁ + β₂ ≠ 0 := fun h0 ↦ hne (CharTwo.add_eq_zero.mp h0)
    have hmul : (fun y : E ↦
        monomialInvolutionPerm hm hd hβ₁ y + monomialInvolutionPerm hm hd hβ₂ y) =
        (fun z ↦ (β₁ + β₂) * z) ∘ (fun y : E ↦ y ^ d) := by
      funext y; simp only [Function.comp_apply, monomialInvolutionPerm_apply]; ring
    rw [hmul]
    exact (Equiv.mulLeft₀ (β₁ + β₂) hsum_ne).bijective.comp hpow_bij
  refine ⟨isBivariateGbent_of_satisfiesPropertyAm hAm hπ₄ h₁ h₂ h₃ h₄ hh_sum hh_inv,
    isBivariateZ2kBent_of_satisfiesPropertyAm_linear hAm hπ₄ h₁ h₂ h₃ h₄ hh_sum hh_inv
      (isBivariateBent_maioranaMcFarland_add π₂ π₁ h₂ h₁ (hbij_pair hα₂ hα₁ h12.symm))
      (isBivariateBent_maioranaMcFarland_add π₃ π₁ h₃ h₁ (hbij_pair hα₃ hα₁ h13.symm))
      (isBivariateBent_maioranaMcFarland_add π₃ π₂ h₃ h₂ (hbij_pair hα₃ hα₂ h23.symm))⟩

private lemma bivariateGenHadamard_comp_swap {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E × E → ZMod (2 ^ k)) (c : ZMod (2 ^ k)) (u : E × E) :
    bivariateGenHadamard (fun q : E × E ↦ f (q.2, q.1)) c u =
      bivariateGenHadamard f c (u.2, u.1) := by
  let _ := Fintype.ofFinite E
  rw [bivariateGenHadamard_eq_sum, bivariateGenHadamard_eq_sum]
  refine (Fintype.sum_equiv (Equiv.prodComm E E) _ _ fun ⟨x, y⟩ ↦ ?_).symm
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (u.2 * x) (u.1 * y)]

private lemma isBivariateZ2kBent_comp_swap {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {k : ℕ} (f : E × E → ZMod (2 ^ k)) :
    IsBivariateZ2kBent (fun q : E × E ↦ f (q.2, q.1)) ↔ IsBivariateZ2kBent f := by
  simp only [isBivariateZ2kBent_iff, bivariateGenHadamard_comp_swap]
  exact ⟨fun h c hc u ↦ by simpa using h c hc (u.2, u.1), fun h c hc u ↦ h c hc (u.2, u.1)⟩

/-- If the four Maiorana–McFarland components in the three-bit affine span fail
`π₀⁻¹(1) + π₁⁻¹(1) + π₂⁻¹(1) + π₃⁻¹(1) = 0`, then `genBoolBitsEquiv ![a₀, a₁, a₂]` is not
bivariate gbent. -/
theorem not_isBivariateGbent_of_dual_add_ne {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {a₀ a₁ a₂ : E × E → ZMod 2}
    (π₀ π₁ π₂ π₃ : Equiv.Perm E) (h₀ h₁ h₂ h₃ : E → ZMod 2)
    (hg₀ : a₂ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₀ q.2) + h₀ q.2)
    (hg₁ : a₂ + a₀ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2)
    (hg₂ : a₂ + a₁ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2)
    (hg₃ : a₂ + a₀ + a₁ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2)
    (hne : π₀.symm 1 + π₁.symm 1 + π₂.symm 1 + π₃.symm 1 ≠ 0) :
    ¬ IsBivariateGbent (genBoolBitsEquiv ![a₀, a₁, a₂]) := by
  intro hgb
  have hadd := (isBivariateGbent_iff_dual_add (by decide : 1 ≤ 3) ![a₀, a₁, a₂]).mp hgb
  have hm₀ : a₂ ∈ bitAffineSpace ![a₀, a₁, a₂] :=
    (bitAffineSpace_three_eq a₀ a₁ a₂ a₂).mpr ⟨0, 0, funext fun x ↦ by simp⟩
  have hm₁ : a₂ + a₀ ∈ bitAffineSpace ![a₀, a₁, a₂] :=
    (bitAffineSpace_three_eq a₀ a₁ a₂ _).mpr ⟨1, 0, funext fun x ↦ by simp⟩
  have hm₂ : a₂ + a₁ ∈ bitAffineSpace ![a₀, a₁, a₂] :=
    (bitAffineSpace_three_eq a₀ a₁ a₂ _).mpr ⟨0, 1, funext fun x ↦ by simp⟩
  have h3_eq : a₂ + (a₂ + a₀) + (a₂ + a₁) = a₂ + a₀ + a₁ := funext fun q ↦ by
    simp only [Pi.add_apply]; exact zmod2_sum3_dup (a₂ q) (a₀ q) (a₁ q)
  have hdual := hadd.2 a₂ hm₀ (a₂ + a₀) hm₁ (a₂ + a₁) hm₂
  rw [h3_eq] at hdual
  let S : E := π₀.symm 1 + π₁.symm 1 + π₂.symm 1 + π₃.symm 1
  obtain ⟨v, hv⟩ := Algebra.trace_surjective (ZMod 2) E (1 : ZMod 2)
  let v₁ : E := v * S⁻¹
  have hv₁ : Algebra.trace (ZMod 2) E (v₁ * S) = 1 := by
    dsimp only [v₁]; rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, hv]
  have h0 := congrFun hdual (1, 0)
  have h1 := congrFun hdual (1, v₁)
  simp only [Pi.add_apply] at h0 h1
  rw [hg₃, hg₂, hg₁, hg₀, bivariateBentDual_maioranaMcFarland, bivariateBentDual_maioranaMcFarland,
    bivariateBentDual_maioranaMcFarland, bivariateBentDual_maioranaMcFarland] at h0 h1
  simp only [zero_mul, map_zero, zero_add] at h0
  dsimp only at h1
  have hsum_tr : Algebra.trace (ZMod 2) E (v₁ * π₀.symm 1) +
      Algebra.trace (ZMod 2) E (v₁ * π₁.symm 1) +
      Algebra.trace (ZMod 2) E (v₁ * π₂.symm 1) +
      Algebra.trace (ZMod 2) E (v₁ * π₃.symm 1) = 1 := by
    rw [← map_add, ← map_add, ← map_add, ← mul_add, ← mul_add, ← mul_add]
    exact hv₁
  exact zmod2_cancel_8 _ _ _ _ _ _ _ _ hsum_tr h0.symm h1.symm

/-! ### 2. The Anbar–Kudin–Meidl 2022 Example (`\label{CEx}`, lines 1025–1035) -/

private lemma pow_coprime_inv_mod {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {e : ℕ} (he : Nat.Coprime (2 ^ Module.finrank (ZMod 2) E - 1) e)
    (hm : 2 ≤ Module.finrank (ZMod 2) E) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ x : E, (x ^ e) ^ d = x) ∧ (∀ x : E, (x ^ d) ^ e = x) := by
  let _ := Fintype.ofFinite E
  set M := 2 ^ Module.finrank (ZMod 2) E - 1
  have hM3 : 3 ≤ M := by
    have hp : 4 ≤ 2 ^ Module.finrank (ZMod 2) E :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
    omega
  let _ : NeZero M := ⟨by omega⟩
  let _ : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
  have he_ne : e ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at he
    omega
  have he_unit : IsUnit (e : ZMod M) := (ZMod.isUnit_iff_coprime e M).mpr he.symm
  let u := he_unit.unit
  let d0 : ℕ := ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val
  have hd0_ne : d0 ≠ 0 := by
    intro hd0
    have h0 : ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 0 :=
      ZMod.val_injective M (by rw [ZMod.val_zero]; exact hd0)
    exact Units.ne_zero u⁻¹ h0
  have hmod1 : (e * d0) ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hmul : (e : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      have hu : (e : ZMod M) = (u : ZMod M) := rfl
      rw [hu, Units.mul_inv]
    dsimp only [d0]; rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]; exact hmul
  have hdiv : ∃ k : ℕ, e * d0 = 1 + M * k := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < M)] at hmod1
    refine ⟨e * d0 / M, ?_⟩
    have h := (Nat.div_add_mod (e * d0) M).symm
    omega
  rcases hdiv with ⟨k, hk⟩
  refine ⟨d0, Nat.pos_of_ne_zero hd0_ne, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [zero_pow he_ne, zero_pow hd0_ne]
    · have hxM : x ^ M = 1 := by
        dsimp only [M]
        rw [← card_eq_two_pow_finrank (E := E)]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      rw [← pow_mul, hk, pow_add, pow_one, pow_mul, hxM, one_pow, mul_one]
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [zero_pow he_ne, zero_pow hd0_ne]
    · have hxM : x ^ M = 1 := by
        dsimp only [M]
        rw [← card_eq_two_pow_finrank (E := E)]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      rw [← pow_mul, mul_comm d0 e, hk, pow_add, pow_one, pow_mul, hxM, one_pow, mul_one]

/-- **Equation `\label{CEx}` (`\cite[Remark 7]{akm22}`, lines 1025–1035)**: for `e` coprime to
`2 ^ [E : 𝔽₂] - 1` and nonzero pairwise distinct `c₁, c₂, c₃ : E` with `c₁ + c₂ + c₃ ≠ 0` and
`c₁⁻¹^e + c₂⁻¹^e + c₃⁻¹^e = (c₁ + c₂ + c₃)⁻¹^e`, the generalized Boolean function
`Tr((c₁⁻¹^e + c₂⁻¹^e) x^e y) + 2 Tr((c₁⁻¹^e + c₃⁻¹^e) x^e y) + 4 Tr(c₁⁻¹^e x^e y)` is
bivariate `ℤ₈`-bent. -/
theorem isBivariateZ2kBent_akm22_example
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {e : ℕ}
    (he : Nat.Coprime (2 ^ Module.finrank (ZMod 2) E - 1) e)
    {c₁ c₂ c₃ : E} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hc₄ : c₁ + c₂ + c₃ ≠ 0) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hinv : (c₁⁻¹) ^ e + (c₂⁻¹) ^ e + (c₃⁻¹) ^ e = ((c₁ + c₂ + c₃)⁻¹) ^ e) :
    let f : E × E → ZMod (2 ^ 3) := fun q ↦
      ((Algebra.trace (ZMod 2) E ((c₁⁻¹ ^ e + c₂⁻¹ ^ e) * q.1 ^ e * q.2)).val : ZMod 8) +
      2 * ((Algebra.trace (ZMod 2) E ((c₁⁻¹ ^ e + c₃⁻¹ ^ e) * q.1 ^ e * q.2)).val : ZMod 8) +
      4 * ((Algebra.trace (ZMod 2) E (c₁⁻¹ ^ e * q.1 ^ e * q.2)).val : ZMod 8)
    IsBivariateZ2kBent f := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two_ac
  have hcard4 : 4 ≤ Fintype.card E := by
    have hsub : ({0, c₁, c₂, c₃} : Finset E).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h23]
      · simp [h12, h13]
      · simp [hc₁.symm, hc₂.symm, hc₃.symm]
    simpa only [Finset.card_univ] using hsub ▸ Finset.card_le_univ ({0, c₁, c₂, c₃} : Finset E)
  have hm2 : 2 ≤ Module.finrank (ZMod 2) E := by
    rw [card_eq_two_pow_finrank] at hcard4
    by_contra hm
    have hlt : Module.finrank (ZMod 2) E ≤ 1 := by omega
    have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
    omega
  obtain ⟨d, _, hed, hde⟩ := pow_coprime_inv_mod he hm2
  let mkPerm : ∀ c : E, c ≠ 0 → Equiv.Perm E := fun c hc ↦
    { toFun := fun y ↦ (c⁻¹) ^ e * y ^ e
      invFun := fun u ↦ c * u ^ d
      left_inv := fun y ↦ by
        dsimp only
        rw [mul_pow, hed, hed, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      right_inv := fun u ↦ by
        dsimp only
        rw [mul_pow, hde, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul] }
  let π₁ := mkPerm c₁ hc₁
  let π₂ := mkPerm c₂ hc₂
  let π₃ := mkPerm c₃ hc₃
  let π₄ := mkPerm (c₁ + c₂ + c₃) hc₄
  have hπ₄ : ∀ y, π₄ y = π₁ y + π₂ y + π₃ y := fun y ↦ by
    simp only [π₁, π₂, π₃, π₄, mkPerm, Equiv.coe_fn_mk, ← add_mul, hinv]
  have hAm : SatisfiesPropertyAm π₁ π₂ π₃ := by
    refine ⟨π₄, hπ₄, fun y ↦ ?_⟩
    simp only [π₁, π₂, π₃, π₄, mkPerm, Equiv.coe_fn_symm_mk]
    ring
  have hpow_bij : Function.Bijective (fun y : E ↦ y ^ e) :=
    ⟨fun x y hxy ↦ by dsimp only at hxy; rw [← hed x, ← hed y, hxy], fun u ↦ ⟨u ^ d, hde u⟩⟩
  have hpow_inj : Function.Injective (fun y : E ↦ y ^ e) := hpow_bij.injective
  have hbij_add : ∀ {a b : E}, a ≠ 0 → b ≠ 0 → a ≠ b →
      Function.Bijective (fun y : E ↦ (a⁻¹ ^ e + b⁻¹ ^ e) * y ^ e) := by
    intro a b ha hb hab
    have hne : a⁻¹ ^ e + b⁻¹ ^ e ≠ 0 := by
      intro h0
      have heq := CharTwo.add_eq_zero.mp h0
      exact hab (inv_injective (hpow_inj heq))
    exact (Equiv.mulLeft₀ _ hne).bijective.comp hpow_bij
  let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + 0
  let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + 0
  let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + 0
  have hb12 : IsBivariateBent (f₂ + f₁) :=
    isBivariateBent_maioranaMcFarland_add π₂ π₁ 0 0 (by
      rw [show (fun y ↦ π₂ y + π₁ y) = fun y ↦ (c₂⁻¹ ^ e + c₁⁻¹ ^ e) * y ^ e from
        funext fun y ↦ by simp only [π₁, π₂, mkPerm, Equiv.coe_fn_mk]; ring]
      exact hbij_add hc₂ hc₁ h12.symm)
  have hb13 : IsBivariateBent (f₃ + f₁) :=
    isBivariateBent_maioranaMcFarland_add π₃ π₁ 0 0 (by
      rw [show (fun y ↦ π₃ y + π₁ y) = fun y ↦ (c₃⁻¹ ^ e + c₁⁻¹ ^ e) * y ^ e from
        funext fun y ↦ by simp only [π₁, π₃, mkPerm, Equiv.coe_fn_mk]; ring]
      exact hbij_add hc₃ hc₁ h13.symm)
  have hb23 : IsBivariateBent (f₃ + f₂) :=
    isBivariateBent_maioranaMcFarland_add π₃ π₂ 0 0 (by
      rw [show (fun y ↦ π₃ y + π₂ y) = fun y ↦ (c₃⁻¹ ^ e + c₂⁻¹ ^ e) * y ^ e from
        funext fun y ↦ by simp only [π₂, π₃, mkPerm, Equiv.coe_fn_mk]; ring]
      exact hbij_add hc₃ hc₂ h23.symm)
  have hbent := isBivariateZ2kBent_of_satisfiesPropertyAm_linear hAm hπ₄ 0 0 0 0
    (fun _ ↦ by simp) (fun _ ↦ by simp) hb12 hb13 hb23
  rw [← isBivariateZ2kBent_comp_swap] at hbent
  change IsBivariateZ2kBent (fun q : E × E ↦
    genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁] (q.2, q.1)) at hbent
  have heq : (fun q : E × E ↦
      genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁] (q.2, q.1)) =
      fun q ↦
        ((Algebra.trace (ZMod 2) E ((c₁⁻¹ ^ e + c₂⁻¹ ^ e) * q.1 ^ e * q.2)).val : ZMod 8) +
        2 * ((Algebra.trace (ZMod 2) E ((c₁⁻¹ ^ e + c₃⁻¹ ^ e) * q.1 ^ e * q.2)).val : ZMod 8) +
        4 * ((Algebra.trace (ZMod 2) E (c₁⁻¹ ^ e * q.1 ^ e * q.2)).val : ZMod 8) := by
    funext q
    rw [genBoolBitsEquiv_three_apply]
    simp only [f₁, f₂, f₃, π₁, π₂, π₃, mkPerm, Equiv.coe_fn_mk, Pi.add_apply, add_zero]
    have h0' : Algebra.trace (ZMod 2) E (q.2 * (c₂⁻¹ ^ e * q.1 ^ e)) +
        Algebra.trace (ZMod 2) E (q.2 * (c₁⁻¹ ^ e * q.1 ^ e)) =
        Algebra.trace (ZMod 2) E ((c₁⁻¹ ^ e + c₂⁻¹ ^ e) * q.1 ^ e * q.2) := by
      rw [← map_add]; congr 1; ring
    have h1' : Algebra.trace (ZMod 2) E (q.2 * (c₃⁻¹ ^ e * q.1 ^ e)) +
        Algebra.trace (ZMod 2) E (q.2 * (c₁⁻¹ ^ e * q.1 ^ e)) =
        Algebra.trace (ZMod 2) E ((c₁⁻¹ ^ e + c₃⁻¹ ^ e) * q.1 ^ e * q.2) := by
      rw [← map_add]; congr 1; ring
    have h2' : Algebra.trace (ZMod 2) E (q.2 * (c₁⁻¹ ^ e * q.1 ^ e)) =
        Algebra.trace (ZMod 2) E (c₁⁻¹ ^ e * q.1 ^ e * q.2) := by
      congr 1; ring
    rw [h0', h1', h2']
  rw [heq] at hbent
  exact hbent

/-! ### 3. Shared `𝔽₈ = GaloisField 2 3` Primitive Element and Power Table -/

/-- Existence of a primitive element `a : GaloisField 2 3` satisfying `a ^ 3 + a + 1 = 0`. -/
theorem exists_primitive_root_galoisField_two_three :
    ∃ a : (GaloisField 2 3)ˣ, (a : GaloisField 2 3) ^ 3 + (a : GaloisField 2 3) + 1 = 0 ∧
      Subgroup.zpowers a = ⊤ := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have : CharP (GaloisField 2 3) 2 := charP_two_ac
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 3)ˣ)
  have hord : orderOf g = 7 := by
    rw [← Nat.card_zpowers g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg,
      Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hg7 : (g : GaloisField 2 3) ^ 7 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hg_ne : (g : GaloisField 2 3) ≠ 1 := by
    intro h1
    have : g = 1 := Units.ext h1
    rw [this, orderOf_one] at hord
    omega
  have hfac : ((g : GaloisField 2 3) + 1) *
      (((g : GaloisField 2 3) ^ 3 + (g : GaloisField 2 3) + 1) *
        ((g : GaloisField 2 3) ^ 3 + (g : GaloisField 2 3) ^ 2 + 1)) = 0 := by
    have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
    linear_combination hg7 + ((g : GaloisField 2 3) ^ 6 + (g : GaloisField 2 3) ^ 5 +
      2 * (g : GaloisField 2 3) ^ 4 + 2 * (g : GaloisField 2 3) ^ 3 +
      (g : GaloisField 2 3) ^ 2 + (g : GaloisField 2 3) + 1) * h2
  have hg1 : (g : GaloisField 2 3) + 1 ≠ 0 := fun h0 ↦ hg_ne (CharTwo.add_eq_zero.mp h0)
  rcases mul_eq_zero.mp (mul_eq_zero.mp hfac |>.resolve_left hg1) with hcub1 | hcub2
  · exact ⟨g, hcub1, (Subgroup.eq_top_iff' _).mpr hg⟩
  · refine ⟨g⁻¹, ?_, ?_⟩
    · have hcub' : (g⁻¹ : GaloisField 2 3) ^ 3 *
          ((g : GaloisField 2 3) ^ 3 + (g : GaloisField 2 3) ^ 2 + 1) = 0 := by
        rw [hcub2, mul_zero]
      have hid : (g⁻¹ : GaloisField 2 3) ^ 3 *
          ((g : GaloisField 2 3) ^ 3 + (g : GaloisField 2 3) ^ 2 + 1) =
          (g⁻¹ : GaloisField 2 3) ^ 3 + (g⁻¹ : GaloisField 2 3) + 1 := by
        rw [mul_add, mul_add, mul_one, ← mul_pow, inv_mul_cancel₀ g.ne_zero, one_pow]
        rw [show (g⁻¹ : GaloisField 2 3) ^ 3 * (g : GaloisField 2 3) ^ 2 =
            (g⁻¹ : GaloisField 2 3) *
              ((g⁻¹ : GaloisField 2 3) * (g : GaloisField 2 3)) ^ 2 by ring,
          inv_mul_cancel₀ g.ne_zero, one_pow, mul_one]
        ring
      rw [hid] at hcub'
      simpa only [Units.val_inv_eq_inv_val] using hcub'
    · rw [Subgroup.zpowers_inv]; exact (Subgroup.eq_top_iff' _).mpr hg

/-- Power reduction table in `GaloisField 2 3` for any root `a` of `a ^ 3 + a + 1 = 0`. -/
theorem gf8_cubic_powers {a : GaloisField 2 3} (ha : a ^ 3 + a + 1 = 0) :
    a ^ 3 = a + 1 ∧ a ^ 4 = a ^ 2 + a ∧ a ^ 5 = a ^ 2 + a + 1 ∧ a ^ 6 = a ^ 2 + 1 ∧
      a ^ 7 = 1 := by
  have : CharP (GaloisField 2 3) 2 := charP_two_ac
  have ha3 : a ^ 3 = a + 1 := CharTwo.add_eq_zero.mp (by rwa [add_assoc] at ha)
  have ha4 : a ^ 4 = a ^ 2 + a := by
    calc a ^ 4 = a * a ^ 3 := by ring
      _ = a * (a + 1) := by rw [ha3]
      _ = a ^ 2 + a := by ring
  have ha5 : a ^ 5 = a ^ 2 + a + 1 := by
    calc a ^ 5 = a * a ^ 4 := by ring
      _ = a * (a ^ 2 + a) := by rw [ha4]
      _ = a ^ 3 + a ^ 2 := by ring
      _ = a ^ 2 + a + 1 := by rw [ha3]; ring
  have ha6 : a ^ 6 = a ^ 2 + 1 := by
    calc a ^ 6 = a * a ^ 5 := by ring
      _ = a * (a ^ 2 + a + 1) := by rw [ha5]
      _ = a ^ 3 + a ^ 2 + a := by ring
      _ = a ^ 2 + 1 + (a + a) := by rw [ha3]; ring
      _ = a ^ 2 + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have ha7 : a ^ 7 = 1 := by
    calc a ^ 7 = a * a ^ 6 := by ring
      _ = a * (a ^ 2 + 1) := by rw [ha6]
      _ = a ^ 3 + a := by ring
      _ = 1 + (a + a) := by rw [ha3]; ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
  exact ⟨ha3, ha4, ha5, ha6, ha7⟩

/-- Cubic arithmetic identities in `GaloisField 2 3` for any root `a` of `a ^ 3 + a + 1 = 0`. -/
theorem gf8_cubic_identities {a : GaloisField 2 3} (ha : a ^ 3 + a + 1 = 0) :
    a ≠ 0 ∧ a ≠ 1 ∧ a ^ 7 = 1 ∧ a + a ^ 4 + a ^ 6 = 1 ∧
      a ^ 4 + a = a ^ 2 ∧ a ^ 6 + a = a ^ 5 ∧ a ^ 6 + a ^ 4 = a ^ 3 := by
  have : CharP (GaloisField 2 3) 2 := charP_two_ac
  obtain ⟨ha3, ha4, ha5, ha6, ha7⟩ := gf8_cubic_powers ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have ha1 : a ≠ 1 := by
    rintro rfl
    rw [one_pow, CharTwo.add_self_eq_zero, zero_add] at ha
    exact one_ne_zero ha
  refine ⟨ha0, ha1, ha7, ?_, ?_, ?_, ?_⟩
  · rw [ha4, ha6]; ring_nf
    rw [show (2 : GaloisField 2 3) = 0 from CharP.cast_eq_zero _ 2]; ring
  · rw [ha4, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [ha6, ha5]; ring
  · rw [ha6, ha4, ha3]; ring_nf
    rw [show (2 : GaloisField 2 3) = 0 from CharP.cast_eq_zero _ 2]; ring

end Papers.arxiv_2402_05677
