module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00870.SexticSubgroups

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cavallo's Sextic Classification and Degree-4/6 Dodecic Bounds

This module formalizes Cavallo's Galois group characterization for irreducible rational sextic
trinomials `g₆(x) = x⁶ + a x³ + b ∈ ℚ[x]` in terms of `d = 3(4b - a²)`, `b ∈ ℚ³`, and
reducibility of `r(x) = x³ - 3bx + ab`, together with the `HasPermGaloisGroup` forms of the
dodecic discriminant criterion, the degree-4/6 order upper bound, and the mutual exclusion between
`4T1` and `{6T1, 6T2, 6T5}`.

## Main declarations

- `sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6`: realization of `Gal(g₆)` inside
  `wreathGroup6` with coordinate characterizations of `IsSquare (cavalloDiscr a b)`, `IsCube b`,
  and reducibility of `cavalloCubic a b`.
- `hasPermGaloisGroup_sexticTrinomial_6T2_iff`, `hasPermGaloisGroup_sexticTrinomial_6T1_iff`,
  `hasPermGaloisGroup_sexticTrinomial_6T5_iff`, `hasPermGaloisGroup_sexticTrinomial_6T3_iff`,
  `hasPermGaloisGroup_sexticTrinomial_6T9_iff`: five-way Galois group classification for `g₆`.
- `isSquare_discr_dodecicTrinomial_iff_hasPermGaloisGroup_4T2`: `disc(f)` is a square in `ℚ` iff
  `Gal(g₄) = 4T2`.
- `natCard_gal_dodecicTrinomial_le_min`: `|Gal(f)| ≤ min (18 |Gal(g₄)|, 4 |Gal(g₆)|)`.
- `not_hasPermGaloisGroup_4T1_and_6T1_6T2_6T5`: `Gal(g₄) = 4T1` excludes
  `Gal(g₆) ∈ {6T1, 6T2, 6T5}`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Section `\label{prelim}`, Proposition `\label{g6}`, lines 117–126, and Section `\label{proof}`,
Lemmas `\label{lem1}` and `\label{lem4}`, lines 142–225.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm MulAction
open scoped IntermediateField

/-! ### 1. Galois group embedding and Cavallo classification for `x⁶ + a x³ + b` -/

private lemma zmod3_eq_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

private lemma zmod3_val_0 : (0 : ZMod 3).val = 0 := by decide
private lemma zmod3_val_1 : (1 : ZMod 3).val = 1 := by decide
private lemma zmod3_val_2 : (2 : ZMod 3).val = 2 := by decide

private lemma zmod3_pow_add {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 3 = 1) (u v : ZMod 3) :
    ω ^ (u + v).val = ω ^ u.val * ω ^ v.val := by
  rcases zmod3_eq_cases u with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases v with rfl | rfl | rfl
  · rw [show ((0 : ZMod 3) + 0).val = 0 by decide, zmod3_val_0]; ring
  · rw [show ((0 : ZMod 3) + 1).val = 1 by decide, zmod3_val_0, zmod3_val_1]; ring
  · rw [show ((0 : ZMod 3) + 2).val = 2 by decide, zmod3_val_0, zmod3_val_2]; ring
  · rw [show ((1 : ZMod 3) + 0).val = 1 by decide, zmod3_val_1, zmod3_val_0]; ring
  · rw [show ((1 : ZMod 3) + 1).val = 2 by decide, zmod3_val_1]; ring
  · rw [show ((1 : ZMod 3) + 2).val = 0 by decide, zmod3_val_1, zmod3_val_2]
    linear_combination -hω
  · rw [show ((2 : ZMod 3) + 0).val = 2 by decide, zmod3_val_2, zmod3_val_0]; ring
  · rw [show ((2 : ZMod 3) + 1).val = 0 by decide, zmod3_val_2, zmod3_val_1]
    linear_combination -hω
  · rw [show ((2 : ZMod 3) + 2).val = 1 by decide, zmod3_val_2]
    linear_combination -ω * hω

private lemma zmod3_pow_neg {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 3 = 1) (u : ZMod 3) :
    ω ^ (-u).val = (ω ^ u.val) ^ 2 := by
  rcases zmod3_eq_cases u with rfl | rfl | rfl
  · rw [show (-(0 : ZMod 3)).val = 0 by decide, zmod3_val_0]; ring
  · rw [show (-(1 : ZMod 3)).val = 2 by decide, zmod3_val_1]; ring
  · rw [show (-(2 : ZMod 3)).val = 1 by decide, zmod3_val_2]; linear_combination -ω * hω

private lemma zmod3_pow_two_mul {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 3 = 1) (u : ZMod 3) :
    ω ^ (2 * u).val = (ω ^ u.val) ^ 2 := by
  rcases zmod3_eq_cases u with rfl | rfl | rfl
  · rw [show (2 * (0 : ZMod 3)).val = 0 by decide, zmod3_val_0]; ring
  · rw [show (2 * (1 : ZMod 3)).val = 2 by decide, zmod3_val_1]; ring
  · rw [show (2 * (2 : ZMod 3)).val = 1 by decide, zmod3_val_2]; linear_combination -ω * hω

private lemma zmod3_pow_inj {F : Type*} [CommRing F] {ω : F}
    (hω : ω ≠ 1) (hω2 : ω ^ 2 ≠ 1) (hω21 : ω ^ 2 ≠ ω)
    {u v : ZMod 3} (h : ω ^ u.val = ω ^ v.val) : u = v := by
  rcases zmod3_eq_cases u with rfl | rfl | rfl <;>
    rcases zmod3_eq_cases v with rfl | rfl | rfl
  · rfl
  · rw [zmod3_val_0, zmod3_val_1, pow_zero, pow_one] at h; exact absurd h.symm hω
  · rw [zmod3_val_0, zmod3_val_2, pow_zero] at h; exact absurd h.symm hω2
  · rw [zmod3_val_1, zmod3_val_0, pow_one, pow_zero] at h; exact absurd h hω
  · rfl
  · rw [zmod3_val_1, zmod3_val_2, pow_one] at h; exact absurd h.symm hω21
  · rw [zmod3_val_2, zmod3_val_0, pow_zero] at h; exact absurd h hω2
  · rw [zmod3_val_2, zmod3_val_1, pow_one] at h; exact absurd h hω21
  · rfl

private lemma wreathPerm6_inj {k₁ s₁ k₂ s₂ : Bool} {u₁₀ u₁₁ u₂₀ u₂₁ : ZMod 3}
    (h : wreathPerm6 k₁ s₁ u₁₀ u₁₁ = wreathPerm6 k₂ s₂ u₂₀ u₂₁) :
    k₁ = k₂ ∧ s₁ = s₂ ∧ u₁₀ = u₂₀ ∧ u₁₁ = u₂₁ := by
  simpa only [Prod.mk.injEq] using @wreathPerm6_injective (k₁, s₁, u₁₀, u₁₁) (k₂, s₂, u₂₀, u₂₁) h

private lemma X_pow_three_sub_C_cube {F : Type*} [CommRing F] (c ω : F)
    (hcyc : ω ^ 2 + ω + 1 = 0) (hω : ω ^ 3 = 1) :
    (X ^ 3 - C (c ^ 3) : F[X]) =
      (X - C c) * (X - C (c * ω)) * (X - C (c * ω ^ 2)) := by
  have hc : (C ω : F[X]) ^ 2 + C ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one C, ← map_add, hcyc, map_zero]
  have hw : (C ω : F[X]) ^ 3 = 1 := by rw [← map_pow, hω, map_one]
  simp only [map_pow, map_mul]
  linear_combination C c * X ^ 2 * hc - C c ^ 2 * C ω * X * hc + C c ^ 3 * hw

private lemma sub_mul_omega_eq_zero {F : Type*} [CommRing F] {z c ω : F}
    (hcyc : ω ^ 2 + ω + 1 = 0) (hω : ω ^ 3 = 1) (hz : z ^ 3 = c ^ 3) :
    (z - c) * (z - c * ω) * (z - c * ω ^ 2) = 0 := by
  linear_combination hz - c * z ^ 2 * hcyc + c ^ 2 * ω * z * hcyc - c ^ 3 * hω

private lemma fin6_mod3_eq_zmod3_val (m : Fin 6) : m.val % 3 = (m.val : ZMod 3).val := by
  revert m; decide

private lemma wreathPerm6_val_lt_three (k s : Bool) (u₀ u₁ : ZMod 3) (i : Fin 6) :
    (wreathPerm6 k s u₀ u₁ i).val < 3 ↔ (if s then ¬ i.val < 3 else i.val < 3) := by
  revert k s u₀ u₁ i; decide

private lemma wreathPerm6_val_zmod3 (k s : Bool) (u₀ u₁ : ZMod 3) (i : Fin 6) :
    ((wreathPerm6 k s u₀ u₁ i).val : ZMod 3) =
      (if k then (-1 : ZMod 3) else 1) * (i.val : ZMod 3) +
        (if i.val < 3 then u₀ else u₁) := by
  rw [wreathPerm6_apply, wreathStep6_def]
  dsimp only
  push_cast
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h3, zero_mul, zero_add, ZMod.natCast_zmod_val]
  have hi : i.val / 3 = 0 ↔ i.val < 3 := Nat.div_eq_zero_iff_lt (by decide : 0 < 3)
  by_cases hlt : i.val < 3
  · simp [hlt, hi.mpr hlt]
  · simp [hlt, mt hi.mp hlt]

/-- For an irreducible rational trinomial `g₆(x) = x⁶ + a x³ + b`, there is a transitive subgroup
`H ≤ wreathGroup6` realizing `Gal(g₆)` whose wreath coordinates encode `d = 3(4b - a²) ∈ ℚ²`,
`b ∈ ℚ³`, and reducibility of `cavalloCubic a b = x³ - 3bx + ab`. -/
theorem sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6 {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    ∃ H : Subgroup (Perm (Fin 6)),
      (sexticTrinomial a b).HasPermGaloisGroup H ∧
      H ≤ wreathGroup6 ∧
      IsPretransitive H (Fin 6) ∧
      HasComplexConj6 H ∧
      (HasEqualParity6 H ↔ IsSquare (cavalloDiscr a b)) ∧
      (HasInvariantSum6 H ↔ IsCube b) ∧
      (HasInvariantRoot6 H ↔ ¬ Irreducible (cavalloCubic a b)) := by
  classical
  let g₆ : ℚ[X] := sexticTrinomial a b
  let E := g₆.SplittingField
  have hg₆_sep : g₆.Separable := hirr.separable
  have hg₆_deg : g₆.natDegree = 6 := natDegree_sexticTrinomial a b
  have hg₆_mon : g₆.Monic := monic_sexticTrinomial a b
  have hq_irr : Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) := by
    have hcomp := hirr
    rw [sexticTrinomial_eq_quad_comp, Polynomial.irreducible_comp_iff] at hcomp
    exact hcomp.1
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hfac : (X ^ 2 + C a * X + C b : ℚ[X]) = X * (X + C a) := by rw [hb0, C_0, add_zero]; ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hu | hu
    · have h0 := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X] at h0; omega
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h1 : (X + C a : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
  have hd_ne : a ^ 2 - 4 * b ≠ 0 := by
    intro hd0
    have ha2 : a ^ 2 = 4 * b := sub_eq_zero.mp hd0
    have hfac : (X ^ 2 + C a * X + C b : ℚ[X]) = (X + C (a / 2)) * (X + C (a / 2)) := by
      have ha : C a = C (a / 2) + C (a / 2) := by rw [← C_add]; congr 1; ring
      have hbc : C b = C (a / 2) * C (a / 2) := by rw [← C_mul]; congr 1; linarith
      rw [ha, hbc]; ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hu | hu <;>
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h1 : (X + C (a / 2) : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
  have hsplits : (g₆.map (algebraMap ℚ E)).Splits := SplittingField.splits g₆
  have hgE_mon : (g₆.map (algebraMap ℚ E)).Monic := hg₆_mon.map _
  have hgE_deg : (g₆.map (algebraMap ℚ E)).natDegree = 6 := by rw [natDegree_map, hg₆_deg]
  obtain ⟨α₀, hα₀⟩ := hsplits.exists_eval_eq_zero
    (by rw [degree_eq_natDegree hgE_mon.ne_zero, hgE_deg]; decide)
  have hα₀_eq : α₀ ^ 6 + algebraMap ℚ E a * α₀ ^ 3 + algebraMap ℚ E b = 0 := by
    dsimp [g₆] at hα₀; rw [sexticTrinomial_def] at hα₀
    simpa [eval_map] using hα₀
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
      zero_add] at hα₀_eq
    exact hb_ne ((algebraMap ℚ E).injective (hα₀_eq.trans (map_zero _).symm))
  have hgE_fac_cubes : g₆.map (algebraMap ℚ E) =
      (X ^ 3 - C (α₀ ^ 3)) * (X ^ 3 - C (-algebraMap ℚ E a - α₀ ^ 3)) := by
    dsimp [g₆]; rw [sexticTrinomial_def]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C]
    have hc : C (α₀ ^ 3) * C (-algebraMap ℚ E a - α₀ ^ 3) = C (algebraMap ℚ E b) := by
      rw [← C_mul]; congr 1; linear_combination -hα₀_eq
    calc X ^ 6 + C (algebraMap ℚ E a) * X ^ 3 + C (algebraMap ℚ E b)
        = X ^ 6 + C (algebraMap ℚ E a) * X ^ 3 + C (α₀ ^ 3) * C (-algebraMap ℚ E a - α₀ ^ 3) := by
          rw [hc]
      _ = (X ^ 3 - C (α₀ ^ 3)) * (X ^ 3 - C (-algebraMap ℚ E a - α₀ ^ 3)) := by
          simp only [map_neg, map_sub]; ring
  have hsplits_c2 : (X ^ 3 - C (-algebraMap ℚ E a - α₀ ^ 3) : E[X]).Splits :=
    hsplits.of_dvd hgE_mon.ne_zero ⟨X ^ 3 - C (α₀ ^ 3), by rw [hgE_fac_cubes]; ring⟩
  obtain ⟨α₃, hα₃⟩ := hsplits_c2.exists_eval_eq_zero (by
    have hd3 : (X ^ 3 - C (-algebraMap ℚ E a - α₀ ^ 3) : E[X]).natDegree = 3 := by compute_degree!
    rw [degree_eq_natDegree (monic_X_pow_sub_C _ (by decide)).ne_zero, hd3]; decide)
  have hα₃_cube : α₃ ^ 3 = -algebraMap ℚ E a - α₀ ^ 3 := by
    rw [eval_sub, eval_pow, eval_X, eval_C] at hα₃
    exact sub_eq_zero.mp hα₃
  have hsum_cube : α₀ ^ 3 + α₃ ^ 3 = -algebraMap ℚ E a := by linear_combination hα₃_cube
  have hprod_cube : α₀ ^ 3 * α₃ ^ 3 = algebraMap ℚ E b := by
    linear_combination -hα₀_eq + α₀ ^ 3 * hα₃_cube
  have hα₃_ne : α₃ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0), mul_zero] at hprod_cube
    exact hb_ne ((algebraMap ℚ E).injective (hprod_cube.symm.trans (map_zero _).symm))
  have hdiff_sq : (α₀ ^ 3 - α₃ ^ 3) ^ 2 = algebraMap ℚ E (a ^ 2 - 4 * b) := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination (α₀ ^ 3 + α₃ ^ 3 - algebraMap ℚ E a) * hsum_cube - 4 * hprod_cube
  have hα₀_ne_α₃ : α₀ ^ 3 ≠ α₃ ^ 3 := by
    intro heq
    have h0 : algebraMap ℚ E (a ^ 2 - 4 * b) = 0 := by
      rw [← hdiff_sq, heq, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact hd_ne ((algebraMap ℚ E).injective (h0.trans (map_zero _).symm))
  have hsplits_c1 : (X ^ 3 - C (α₀ ^ 3) : E[X]).Splits :=
    hsplits.of_dvd hgE_mon.ne_zero
      ⟨X ^ 3 - C (-algebraMap ℚ E a - α₀ ^ 3), hgE_fac_cubes⟩
  have hfac_c1 : (X ^ 3 - C (α₀ ^ 3) : E[X]) =
      (X - C α₀) * (X ^ 2 + C α₀ * X + C (α₀ ^ 2)) := by
    simp only [map_pow]; ring
  have hsplits_cyc : (X ^ 2 + C α₀ * X + C (α₀ ^ 2) : E[X]).Splits :=
    hsplits_c1.of_dvd (monic_X_pow_sub_C _ (by decide)).ne_zero
      ⟨X - C α₀, by rw [hfac_c1]; ring⟩
  obtain ⟨β₁, hβ₁⟩ := hsplits_cyc.exists_eval_eq_zero (by
    have hd2 : (X ^ 2 + C α₀ * X + C (α₀ ^ 2) : E[X]).natDegree = 2 := by compute_degree!
    have hne : (X ^ 2 + C α₀ * X + C (α₀ ^ 2) : E[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hd2; omega
    rw [degree_eq_natDegree hne, hd2]; decide)
  obtain ⟨ω, hω_def⟩ : ∃ ω : E, ω = β₁ / α₀ := ⟨β₁ / α₀, rfl⟩
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have hβ_eq : β₁ ^ 2 + α₀ * β₁ + α₀ ^ 2 = 0 := by simpa using hβ₁
    rw [hω_def]; field_simp [hα₀_ne]; linear_combination hβ_eq
  have hω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hcyc
  have hω_ne : ω ≠ 1 := by
    intro h1; rw [h1] at hcyc
    have h3 : (3 : E) = 0 := by linear_combination hcyc
    exact (by norm_num : (3 : E) ≠ 0) h3
  have hω_ne0 : ω ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hω_cube
    exact zero_ne_one hω_cube
  have hω_sq_ne : ω ^ 2 ≠ ω := fun h2 ↦
    hω_ne (mul_left_cancel₀ hω_ne0 (by linear_combination h2))
  have hω_sq_ne1 : ω ^ 2 ≠ 1 := by
    intro h2
    have h1 : ω + 2 = 0 := by linear_combination hcyc - h2
    have h3 : (3 : E) = 0 := by linear_combination -(ω - 2) * h1 + h2
    exact (by norm_num : (3 : E) ≠ 0) h3
  -- Define the 6-tuple of roots `r : Fin 6 → E`.
  let r : Fin 6 → E := fun i ↦ (if i.val < 3 then α₀ else α₃) * ω ^ (i.val % 3)
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hcube : (r i) ^ 3 = (r j) ^ 3 := congrArg (fun x ↦ x ^ 3) hij
    have hpow3 : ∀ m : Fin 6, (r m) ^ 3 = if m.val < 3 then α₀ ^ 3 else α₃ ^ 3 := by
      intro m; dsimp [r]; rw [mul_pow, ← pow_mul, mul_comm (m.val % 3) 3, pow_mul, hω_cube, one_pow,
        mul_one]
      split_ifs <;> rfl
    rw [hpow3, hpow3] at hcube
    have hblk : i.val < 3 ↔ j.val < 3 := by
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte] at hcube; exact absurd hcube hα₀_ne_α₃
      · simp only [hi, hj, ↓reduceIte] at hcube; exact absurd hcube.symm hα₀_ne_α₃
      · simp [hi, hj]
    dsimp [r] at hij
    have hbase_ne : (if i.val < 3 then α₀ else α₃) ≠ 0 := by split_ifs <;> assumption
    have hmod_eq : ω ^ (i.val % 3) = ω ^ (j.val % 3) := by
      apply mul_left_cancel₀ hbase_ne
      convert hij using 2
      by_cases hi : i.val < 3
      · simp [hi, hblk.mp hi]
      · simp [hi, mt hblk.mpr hi]
    have hmod : i.val % 3 = j.val % 3 := by
      rw [fin6_mod3_eq_zmod3_val i, fin6_mod3_eq_zmod3_val j] at hmod_eq ⊢
      exact congrArg ZMod.val (zmod3_pow_inj hω_ne hω_sq_ne1 hω_sq_ne hmod_eq)
    ext; omega
  have hr_prod : g₆.map (algebraMap ℚ E) = ∏ i : Fin 6, (X - C (r i)) := by
    rw [hgE_fac_cubes, Fin.prod_univ_six, X_pow_three_sub_C_cube α₀ ω hcyc hω_cube,
      ← hα₃_cube, X_pow_three_sub_C_cube α₃ ω hcyc hω_cube]
    dsimp [r]; simp only [pow_zero, mul_one, pow_one]
    ring
  have : Fact ((g₆.map (algebraMap ℚ E)).Splits) := ⟨hsplits⟩
  have hr_mem : ∀ i : Fin 6, r i ∈ g₆.rootSet E := fun i ↦ by
    rw [mem_rootSet]
    refine ⟨hg₆_mon.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hr_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let e_inv : Fin 6 ≃ g₆.rootSet E := Equiv.ofBijective (fun i ↦ ⟨r i, hr_mem i⟩)
    ⟨fun i j h ↦ hr_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      have hx0 := (mem_rootSet.mp hx).2
      rw [aeval_def, eval₂_eq_eval_map, hr_prod, eval_prod, Finset.prod_eq_zero_iff] at hx0
      obtain ⟨i, -, hi⟩ := hx0
      exact ⟨i, Subtype.ext (sub_eq_zero.mp (by simpa using hi)).symm⟩⟩
  let e : g₆.rootSet E ≃ Fin 6 := e_inv.symm
  have he_symm : ∀ i : Fin 6, (e.symm i : E) = r i := fun _ ↦ rfl
  let ψ : (E ≃ₐ[ℚ] E) →* Perm (Fin 6) :=
    e.permCongrHom.toMonoidHom.comp ((Gal.galActionHom g₆ E).comp (Gal.restrict g₆ E))
  let H : Subgroup (Perm (Fin 6)) := ψ.range
  have hH_range : (Gal.galActionHom g₆ E).range.map e.permCongrHom.toMonoidHom = H := by
    ext τ
    simp only [H, ψ, Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.coe_comp,
      Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
      obtain ⟨σ, rfl⟩ := Gal.restrict_surjective (p := g₆) (E := E) γ
      exact ⟨σ, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨_, ⟨Gal.restrict g₆ E σ, rfl⟩, rfl⟩
  have hperm_gal : g₆.HasPermGaloisGroup H :=
    Polynomial.HasPermGaloisGroup.mk hg₆_sep e hH_range
  have hgal_eq : ∀ (σ : E ≃ₐ[ℚ] E) (i : Fin 6), σ (r i) = r (ψ σ i) := fun σ i ↦ by
    have h1 := Gal.galActionHom_restrict (p := g₆) (E := E) σ (e.symm i)
    rw [he_symm i] at h1
    rw [← h1, ← he_symm (ψ σ i)]
    congr 1
    dsimp [ψ]
    exact (e.symm_apply_apply _).symm
  -- Classify action of every `σ : E ≃ₐ[ℚ] E` in wreath coordinates.
  have hσ_coord : ∀ σ : E ≃ₐ[ℚ] E, ∃ k s u₀ u₁,
      ψ σ = wreathPerm6 k s u₀ u₁ ∧
      σ ω = (if k then ω ^ 2 else ω) ∧
      σ α₀ = (if s then α₃ else α₀) * ω ^ u₀.val ∧
      σ α₃ = (if s then α₀ else α₃) * ω ^ u₁.val := by
    intro σ
    have hσω_cyc : (σ ω) ^ 2 + σ ω + 1 = 0 := by
      have h := congrArg σ hcyc
      simpa only [map_add, map_pow, map_one, map_zero] using h
    have hk_cases : σ ω = ω ∨ σ ω = ω ^ 2 := by
      have hfac : (σ ω - ω) * (σ ω - ω ^ 2) = 0 := by
        linear_combination hσω_cyc - σ ω * hcyc + hω_cube
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    obtain ⟨k, hk_def⟩ : ∃ k : Bool, k = decide (σ ω = ω ^ 2) := ⟨_, rfl⟩
    have hσω : σ ω = if k then ω ^ 2 else ω := by
      rw [hk_def]; rcases hk_cases with h1 | h2
      · simp [h1, hω_sq_ne.symm]
      · simp [h2]
    have hσα₀_cube : (σ α₀) ^ 3 = α₀ ^ 3 ∨ (σ α₀) ^ 3 = α₃ ^ 3 := by
      have h := congrArg σ hα₀_eq
      simp only [map_add, map_pow, map_mul, AlgEquiv.commutes, map_zero] at h
      have hfac : ((σ α₀) ^ 3 - α₀ ^ 3) * ((σ α₀) ^ 3 - α₃ ^ 3) = 0 := by
        linear_combination h - (σ α₀) ^ 3 * hsum_cube + hprod_cube
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    obtain ⟨s, hs_def⟩ : ∃ s : Bool, s = decide ((σ α₀) ^ 3 = α₃ ^ 3) := ⟨_, rfl⟩
    have hσα₀_c : (σ α₀) ^ 3 = if s then α₃ ^ 3 else α₀ ^ 3 := by
      rw [hs_def]; rcases hσα₀_cube with h1 | h2
      · simp [h1, hα₀_ne_α₃]
      · simp [h2]
    have hσα₃_c : (σ α₃) ^ 3 = if s then α₀ ^ 3 else α₃ ^ 3 := by
      have hsum' : (σ α₀) ^ 3 + (σ α₃) ^ 3 = -algebraMap ℚ E a := by
        have h := congrArg σ hsum_cube
        simpa only [map_add, map_pow, map_neg, AlgEquiv.commutes] using h
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hσα₀_c ⊢ <;>
        linear_combination hsum' - hσα₀_c - hsum_cube
    have hex_u : ∀ (z c : E), z ^ 3 = c ^ 3 → ∃ u : ZMod 3, z = c * ω ^ u.val := by
      intro z c hz
      rcases mul_eq_zero.mp (sub_mul_omega_eq_zero hcyc hω_cube hz) with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact ⟨0, by rw [zmod3_val_0, pow_zero, mul_one]; exact sub_eq_zero.mp h1⟩
        · exact ⟨1, by rw [zmod3_val_1, pow_one]; exact sub_eq_zero.mp h2⟩
      · exact ⟨2, by rw [zmod3_val_2]; exact sub_eq_zero.mp h3⟩
    obtain ⟨u₀, hu₀⟩ := hex_u (σ α₀) (if s then α₃ else α₀)
      (by rw [hσα₀_c]; split_ifs <;> rfl)
    obtain ⟨u₁, hu₁⟩ := hex_u (σ α₃) (if s then α₀ else α₃)
      (by rw [hσα₃_c]; split_ifs <;> rfl)
    refine ⟨k, s, u₀, u₁, ?_, hσω, hu₀, hu₁⟩
    apply Equiv.Perm.ext
    intro i
    apply hr_inj
    rw [← hgal_eq σ i]
    have hi_pow : ∀ m : Fin 6,
        r m = (if m.val < 3 then α₀ else α₃) * ω ^ (m.val : ZMod 3).val := fun m ↦ by
      dsimp [r]; rw [fin6_mod3_eq_zmod3_val]
    rw [hi_pow i, hi_pow (wreathPerm6 k s u₀ u₁ i)]
    simp only [map_mul, map_pow]
    simp_rw [wreathPerm6_val_lt_three]
    rw [wreathPerm6_val_zmod3, zmod3_pow_add hω_cube]
    have hω_i : (if k then ω ^ 2 else ω) ^ (i.val : ZMod 3).val =
        ω ^ ((if k then (-1 : ZMod 3) else 1) * (i.val : ZMod 3)).val := by
      cases k
      · simp
      · simp only [↓reduceIte, neg_mul, one_mul, zmod3_pow_neg hω_cube]
        ring
    rw [hσω, hω_i]
    cases s <;> by_cases hi : i.val < 3 <;> simp [hi, hu₀, hu₁] <;> ring
  have hH_le : H ≤ wreathGroup6 := by
    intro τ hτ
    rw [mem_wreathGroup6_iff]
    obtain ⟨σ, rfl⟩ := hτ
    obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ
    exact ⟨k, s, u₀, u₁, heq⟩
  have hH_trans : IsPretransitive H (Fin 6) :=
    (hperm_gal.irreducible_iff (by decide)).mp hirr
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field hg₆_sep
  have hfixed_iff : ∀ z : E, (∃ q : ℚ, algebraMap ℚ E q = z) ↔ ∀ σ : E ≃ₐ[ℚ] E, σ z = z := by
    intro z
    rw [← Set.mem_range, ← IntermediateField.mem_bot, ← IsGalois.fixedField_top,
      IntermediateField.mem_fixedField_iff]
    exact ⟨fun h σ ↦ h σ (Subgroup.mem_top σ), fun h σ _ ↦ h σ⟩
  -- 1. `HasComplexConj6 H`: `ω ∉ ℚ` implies some `σ : E ≃ₐ[ℚ] E` moves `ω` to `ω ^ 2`.
  have hH_cc : HasComplexConj6 H := by
    rw [hasComplexConj6_def]
    have hω_not_rat : ¬ ∃ q : ℚ, algebraMap ℚ E q = ω := by
      rintro ⟨q, hq⟩
      have hq_cyc : q ^ 2 + q + 1 = 0 := (algebraMap ℚ E).injective (by
        rw [map_add, map_add, map_pow, map_one, map_zero, hq]; exact hcyc)
      nlinarith [sq_nonneg (2 * q + 1)]
    rw [hfixed_iff] at hω_not_rat
    push Not at hω_not_rat
    obtain ⟨σ, hσω_ne⟩ := hω_not_rat
    obtain ⟨k, s, u₀, u₁, heq, hσω, _, _⟩ := hσ_coord σ
    have hk : k = true := by
      cases k
      · simp only [Bool.false_eq_true, ↓reduceIte] at hσω; exact absurd hσω hσω_ne
      · rfl
    subst hk
    exact ⟨s, u₀, u₁, ⟨σ, heq⟩⟩
  -- 2. `HasEqualParity6 H ↔ IsSquare (cavalloDiscr a b)`.
  have hH_par : HasEqualParity6 H ↔ IsSquare (cavalloDiscr a b) := by
    rw [hasEqualParity6_def]
    let Δ : E := (α₀ ^ 3 - α₃ ^ 3) * (ω - ω ^ 2)
    have hΔ_sq : Δ ^ 2 = algebraMap ℚ E (cavalloDiscr a b) := by
      have hω_diff_sq : (ω - ω ^ 2) ^ 2 = -3 := by
        linear_combination hcyc + (ω - 2) * hω_cube
      dsimp [Δ]; rw [mul_pow, hdiff_sq, hω_diff_sq, cavalloDiscr_def]
      simp only [map_mul, map_ofNat, map_sub]
      ring
    have hωu_cube : ∀ u : ZMod 3, (ω ^ u.val) ^ 3 = 1 := fun u ↦ by
      rw [← pow_mul, mul_comm _ 3, pow_mul, hω_cube, one_pow]
    have hΔ_act : ∀ (σ : E ≃ₐ[ℚ] E) (k s : Bool) (u₀ u₁ : ZMod 3),
        ψ σ = wreathPerm6 k s u₀ u₁ →
        (σ Δ = Δ ↔ k = s) := by
      intro σ k s u₀ u₁ heq
      obtain ⟨k', s', u₀', u₁', heq', hσω, hu₀, hu₁⟩ := hσ_coord σ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj (heq'.symm.trans heq)
      have h1 : σ (α₀ ^ 3 - α₃ ^ 3) = if s' then -(α₀ ^ 3 - α₃ ^ 3) else (α₀ ^ 3 - α₃ ^ 3) := by
        simp only [map_sub, map_pow, hu₀, hu₁, mul_pow, hωu_cube, mul_one]
        cases s' <;> simp
      have h2 : σ (ω - ω ^ 2) = if k' then -(ω - ω ^ 2) else (ω - ω ^ 2) := by
        simp only [map_sub, map_pow, hσω]
        cases k'
        · simp
        · simp only [↓reduceIte]; linear_combination -ω * hω_cube
      have hΔ_ne : Δ ≠ 0 := by
        intro h0
        have hd0 : cavalloDiscr a b = 0 := (algebraMap ℚ E).injective (by
          rw [← hΔ_sq, h0, zero_pow (by decide : 2 ≠ 0), map_zero])
        rw [cavalloDiscr_def] at hd0
        exact hd_ne (by linarith)
      have hsign : σ Δ = if xor k' s' then -Δ else Δ := by
        dsimp only [Δ]; rw [map_mul, h1, h2]
        cases k' <;> cases s' <;> simp <;> ring
      have hneg_ne : -Δ ≠ Δ := fun hneg ↦ hΔ_ne (by
        have h20 : (2 : E) * Δ = 0 := by linear_combination -hneg
        exact (mul_eq_zero.mp h20).resolve_left (by norm_num))
      rw [hsign]
      cases k' <;> cases s' <;> simp [hneg_ne]
    constructor
    · intro hpar
      obtain ⟨q, hq⟩ := (hfixed_iff Δ).mpr fun σ ↦ by
        obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ
        exact (hΔ_act σ k s u₀ u₁ heq).mpr (hpar k s u₀ u₁ ⟨σ, heq⟩)
      refine ⟨q, (algebraMap ℚ E).injective ?_⟩
      rw [map_mul, ← sq, hq, hΔ_sq]
    · rintro ⟨q, hq⟩ k s u₀ u₁ ⟨σ, heq⟩
      have hΔ_fix : ∀ τ : E ≃ₐ[ℚ] E, τ Δ = Δ := (hfixed_iff Δ).mp (by
        have hqE : (algebraMap ℚ E q) ^ 2 = Δ ^ 2 := by
          rw [hΔ_sq, ← map_pow, sq, ← hq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hqE with h1 | h2
        · exact ⟨q, h1⟩
        · exact ⟨-q, by rw [map_neg, h2, neg_neg]⟩)
      exact (hΔ_act σ k s u₀ u₁ heq).mp (hΔ_fix σ)
  -- 3. `HasInvariantSum6 H ↔ IsCube b`.
  have hH_sum : HasInvariantSum6 H ↔ IsCube b := by
    rw [hasInvariantSum6_def, isCube_iff]
    let p : ZMod 3 → E := fun r ↦ α₀ * α₃ * ω ^ r.val
    have hp_act : ∀ (σ : E ≃ₐ[ℚ] E) (k s : Bool) (u₀ u₁ r : ZMod 3),
        ψ σ = wreathPerm6 k s u₀ u₁ →
        σ (p r) = p ((if k then -r else r) + (u₀ + u₁)) := by
      intro σ k s u₀ u₁ r heq
      obtain ⟨k', s', u₀', u₁', heq', hσω, hu₀, hu₁⟩ := hσ_coord σ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj (heq'.symm.trans heq)
      dsimp [p]; simp only [map_mul, map_pow, hσω, hu₀, hu₁]
      rw [zmod3_pow_add hω_cube, zmod3_pow_add hω_cube]
      have hωr : (if k' then ω ^ 2 else ω) ^ r.val = ω ^ (if k' then -r else r).val := by
        cases k'
        · simp
        · simp only [↓reduceIte, zmod3_pow_neg hω_cube]; ring
      rw [hωr]
      cases s' <;> simp <;> ring
    have hp_inj : Function.Injective p := fun r₁ r₂ hr ↦
      zmod3_pow_inj hω_ne hω_sq_ne1 hω_sq_ne (mul_left_cancel₀ (mul_ne_zero hα₀_ne hα₃_ne) hr)
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨c, hc⟩ := (hfixed_iff (p r)).mpr fun σ ↦ by
        obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ
        rw [hp_act σ k s u₀ u₁ r heq, hr k s u₀ u₁ ⟨σ, heq⟩]
      refine ⟨c, (algebraMap ℚ E).injective ?_⟩
      have hcube : (p r) ^ 3 = algebraMap ℚ E b := by
        dsimp [p]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm _ 3, pow_mul, hω_cube, one_pow,
          mul_one, hprod_cube]
      rw [map_pow, hc, hcube]
    · rintro ⟨c, hc⟩
      have hroot_eq : (algebraMap ℚ E c - p 0) * (algebraMap ℚ E c - p 1) *
          (algebraMap ℚ E c - p 2) = 0 := by
        dsimp [p]; rw [zmod3_val_0, zmod3_val_1, zmod3_val_2, pow_zero, mul_one, pow_one]
        exact sub_mul_omega_eq_zero hcyc hω_cube
          (by rw [← map_pow, ← hc, ← hprod_cube, mul_pow])
      have hex_r : ∃ r : ZMod 3, ∃ q : ℚ, algebraMap ℚ E q = p r := by
        rcases mul_eq_zero.mp hroot_eq with h01 | h2
        · rcases mul_eq_zero.mp h01 with h0 | h1
          · exact ⟨0, c, sub_eq_zero.mp h0⟩
          · exact ⟨1, c, sub_eq_zero.mp h1⟩
        · exact ⟨2, c, sub_eq_zero.mp h2⟩
      obtain ⟨r, hr_rat⟩ := hex_r
      have hr_fix := (hfixed_iff (p r)).mp hr_rat
      refine ⟨r, fun k s u₀ u₁ ⟨σ, heq⟩ ↦ hp_inj ?_⟩
      rw [← hp_act σ k s u₀ u₁ r heq]
      exact hr_fix σ
  -- 4. `HasInvariantRoot6 H ↔ ¬ Irreducible (cavalloCubic a b)`.
  have hH_root : HasInvariantRoot6 H ↔ ¬ Irreducible (cavalloCubic a b) := by
    rw [hasInvariantRoot6_def]
    let m : ZMod 3 → E := fun j ↦
      α₀ ^ 2 * α₃ * ω ^ j.val + α₀ * α₃ ^ 2 * ω ^ (2 * j).val
    have hm0_eq : m 0 = α₀ ^ 2 * α₃ + α₀ * α₃ ^ 2 := by
      dsimp [m]; rw [zmod3_val_0, show (2 * (0 : ZMod 3)).val = 0 by decide, pow_zero, mul_one,
        mul_one]
    have hm1_eq : m 1 = α₀ ^ 2 * α₃ * ω + α₀ * α₃ ^ 2 * ω ^ 2 := by
      dsimp [m]; rw [zmod3_val_1, show (2 * (1 : ZMod 3)).val = 2 by decide, pow_one]
    have hm2_eq : m 2 = α₀ ^ 2 * α₃ * ω ^ 2 + α₀ * α₃ ^ 2 * ω := by
      dsimp [m]; rw [zmod3_val_2, show (2 * (2 : ZMod 3)).val = 1 by decide, pow_one]
    have hy0 : ∀ a0 b0 c0 : ZMod 3, 2 * (a0 + (2 * b0 + c0)) = 2 * a0 + (b0 + 2 * c0) := by
      decide
    have hx1 : ∀ (k0 : Bool) (j0 u0 u1 : ZMod 3),
        (if xor k0 true then -j0 else j0) + (u0 + 2 * u1) =
          2 * (if k0 then -j0 else j0) + (u0 + 2 * u1) := by decide
    have hy1 : ∀ a0 b0 c0 : ZMod 3, 2 * (2 * a0 + (b0 + 2 * c0)) = a0 + (2 * b0 + c0) := by
      decide
    have hm_act : ∀ (σ : E ≃ₐ[ℚ] E) (k s : Bool) (u₀ u₁ j : ZMod 3),
        ψ σ = wreathPerm6 k s u₀ u₁ →
        σ (m j) =
          m ((if xor k s then -j else j) + (if s then u₀ + 2 * u₁ else 2 * u₀ + u₁)) := by
      intro σ k s u₀ u₁ j heq
      obtain ⟨k', s', u₀', u₁', heq', hσω, hu₀, hu₁⟩ := hσ_coord σ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm6_inj (heq'.symm.trans heq)
      dsimp [m]; simp only [map_add, map_mul, map_pow, hσω, hu₀, hu₁]
      set j' : ZMod 3 := if k' then -j else j
      have hω1 : (if k' then ω ^ 2 else ω) ^ j.val = ω ^ j'.val := by
        cases k'
        · simp [j']
        · simp only [↓reduceIte, zmod3_pow_neg hω_cube, j']; ring
      have hω2 : (if k' then ω ^ 2 else ω) ^ (2 * j).val = ω ^ (2 * j').val := by
        cases k'
        · simp [j']
        · simp only [↓reduceIte, j']
          rw [show (2 * -j : ZMod 3) = -(2 * j) by ring, zmod3_pow_neg hω_cube]
          ring
      rw [hω1, hω2]
      cases s'
      · have hx : (if xor k' false then -j else j) +
            (if false then u₀' + 2 * u₁' else 2 * u₀' + u₁') =
            j' + (2 * u₀' + u₁') := by cases k' <;> simp [j']
        rw [hx, hy0 j' u₀' u₁']
        simp only [zmod3_pow_add hω_cube, zmod3_pow_two_mul hω_cube, Bool.false_eq_true, ↓reduceIte]
        ring
      · have hx : (if xor k' true then -j else j) +
            (if true then u₀' + 2 * u₁' else 2 * u₀' + u₁') =
            2 * j' + (u₀' + 2 * u₁') := hx1 k' j u₀' u₁'
        rw [hx, hy1 j' u₀' u₁']
        simp only [zmod3_pow_add hω_cube, zmod3_pow_two_mul hω_cube, ↓reduceIte]
        ring
    have hm_inj : Function.Injective m := by
      have hno_ratio : ∀ c : E, c ^ 3 = 1 → α₀ - α₃ * c ≠ 0 := fun c hc h0 ↦ by
        have heq : α₀ = α₃ * c := sub_eq_zero.mp h0
        apply hα₀_ne_α₃
        rw [heq, mul_pow, hc, mul_one]
      have hm01 : m 0 ≠ m 1 := fun h01 ↦ by
        rw [hm0_eq, hm1_eq] at h01
        have hprod0 : α₀ * α₃ * (1 - ω) * (α₀ - α₃ * ω ^ 2) = 0 := by
          linear_combination h01 + α₀ * α₃ ^ 2 * hω_cube
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα₀_ne hα₃_ne)
          (sub_ne_zero.mpr hω_ne.symm))
          (hno_ratio (ω ^ 2) (by rw [← pow_mul, mul_comm 2 3, pow_mul, hω_cube, one_pow])) hprod0
      have hm02 : m 0 ≠ m 2 := fun h02 ↦ by
        rw [hm0_eq, hm2_eq] at h02
        have hprod0 : α₀ * α₃ * (1 - ω ^ 2) * (α₀ - α₃ * ω) = 0 := by
          linear_combination h02 + α₀ * α₃ ^ 2 * hω_cube
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα₀_ne hα₃_ne)
          (sub_ne_zero.mpr hω_sq_ne1.symm)) (hno_ratio ω hω_cube) hprod0
      have hm12 : m 1 ≠ m 2 := fun h12 ↦ by
        rw [hm1_eq, hm2_eq] at h12
        have hprod0 : α₀ * α₃ * (ω - ω ^ 2) * (α₀ - α₃ * 1) = 0 := by
          linear_combination h12
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα₀_ne hα₃_ne)
          (sub_ne_zero.mpr hω_sq_ne.symm)) (hno_ratio 1 (one_pow 3)) hprod0
      intro j₁ j₂ hj
      rcases zmod3_eq_cases j₁ with rfl | rfl | rfl <;>
        rcases zmod3_eq_cases j₂ with rfl | rfl | rfl
      · rfl
      · exact absurd hj hm01
      · exact absurd hj hm02
      · exact absurd hj.symm hm01
      · rfl
      · exact absurd hj hm12
      · exact absurd hj.symm hm02
      · exact absurd hj.symm hm12
      · rfl
    have hdeg_cub : (cavalloCubic a b).natDegree = 3 := by rw [cavalloCubic_def]; compute_degree!
    have hmon_cub : (cavalloCubic a b).Monic := by rw [cavalloCubic_def]; monicity!
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨ρ, hρ⟩ := (hfixed_iff (m j)).mpr fun σ ↦ by
        obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ
        rw [hm_act σ k s u₀ u₁ j heq, hj k s u₀ u₁ ⟨σ, heq⟩]
      have hroot_ρ : aeval ρ (cavalloCubic a b) = 0 := by
        apply (algebraMap ℚ E).injective
        rw [map_zero, ← aeval_algebraMap_apply, hρ]
        have hfac := cavalloCubic_eq_prod hsum_cube hprod_cube hω_cube hω_ne
        rw [aeval_def, eval₂_eq_eval_map, hfac]
        rcases zmod3_eq_cases j with rfl | rfl | rfl
        · simp [hm0_eq]
        · simp [hm1_eq]
        · simp [hm2_eq]
      intro hirr_cub
      have hu := hirr_cub.isUnit_or_isUnit (dvd_iff_isRoot.mpr hroot_ρ).choose_spec
      rcases hu with hu1 | hu2
      · have h0 := natDegree_eq_zero_of_isUnit hu1
        have h1 : (X - C ρ : ℚ[X]).natDegree = 1 := by compute_degree!
        omega
      · have h0 := natDegree_eq_zero_of_isUnit hu2
        have hdeg_q := congrArg natDegree (dvd_iff_isRoot.mpr hroot_ρ).choose_spec
        rw [hdeg_cub, natDegree_mul (X_sub_C_ne_zero ρ)
          (fun h0 ↦ by simp [h0] at hdeg_q)] at hdeg_q
        have h1 : (X - C ρ : ℚ[X]).natDegree = 1 := by compute_degree!
        omega
    · intro hnot_irr
      obtain ⟨p_fac, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
        (by intro hu; have h0 := natDegree_eq_zero_of_isUnit hu; omega) hmon_cub.ne_zero
      rcases hp_dvd with ⟨q_fac, hq_eq⟩
      have hp_ne : p_fac ≠ 0 := hp_irr.ne_zero
      have hq_ne : q_fac ≠ 0 := fun h0 ↦ hmon_cub.ne_zero (by rw [hq_eq, h0, mul_zero])
      have hdeg_sum : p_fac.natDegree + q_fac.natDegree = 3 := by
        rw [← natDegree_mul hp_ne hq_ne, ← hq_eq, hdeg_cub]
      have hp_pos : 0 < p_fac.natDegree := by
        by_contra h0; push Not at h0
        have heq0 : p_fac.natDegree = 0 := Nat.le_zero.mp h0
        exact hp_irr.1
          (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp_ne, heq0]; rfl))
      have hq_pos : 0 < q_fac.natDegree := by
        by_contra h0; push Not at h0
        have heq0 : q_fac.natDegree = 0 := Nat.le_zero.mp h0
        have huq : IsUnit q_fac :=
          isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq_ne, heq0]; rfl)
        exact hnot_irr
          (by rw [hq_eq]; exact (associated_mul_unit_right p_fac q_fac huq).irreducible hp_irr)
      have hex_lin : ∃ l : ℚ[X], l.natDegree = 1 ∧ l ∣ cavalloCubic a b := by
        by_cases hp1 : p_fac.natDegree = 1
        · exact ⟨p_fac, hp1, ⟨q_fac, hq_eq⟩⟩
        · exact ⟨q_fac, by omega, ⟨p_fac, by rw [hq_eq, mul_comm]⟩⟩
      obtain ⟨l, hl1, hl_dvd⟩ := hex_lin
      obtain ⟨ρ, hρ_l⟩ := Polynomial.exists_root_of_natDegree_eq_one hl1
      have hρ_cub : (cavalloCubic a b).eval ρ = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hl_dvd hρ_l
      have hfac := cavalloCubic_eq_prod hsum_cube hprod_cube hω_cube hω_ne
      have heval_E : ((cavalloCubic a b).map (algebraMap ℚ E)).eval (algebraMap ℚ E ρ) = 0 := by
        rw [eval_map, eval₂_hom, hρ_cub, map_zero]
      rw [hfac, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C]
        at heval_E
      have hex_j : ∃ j : ZMod 3, ∃ q : ℚ, algebraMap ℚ E q = m j := by
        rcases mul_eq_zero.mp heval_E with h01 | h2
        · rcases mul_eq_zero.mp h01 with h0 | h1
          · exact ⟨0, ρ, by rw [hm0_eq]; exact sub_eq_zero.mp h0⟩
          · exact ⟨1, ρ, by rw [hm1_eq]; exact sub_eq_zero.mp h1⟩
        · exact ⟨2, ρ, by rw [hm2_eq]; exact sub_eq_zero.mp h2⟩
      obtain ⟨j, hj_rat⟩ := hex_j
      have hj_fix := (hfixed_iff (m j)).mp hj_rat
      refine ⟨j, fun k s u₀ u₁ ⟨σ, heq⟩ ↦ hm_inj ?_⟩
      rw [← hm_act σ k s u₀ u₁ j heq]
      exact hj_fix σ
  exact ⟨H, hperm_gal, hH_le, hH_trans, hH_cc, hH_par, hH_sum, hH_root⟩

/-- Cavallo's criterion (case `6T2`): an irreducible rational sextic `g₆(x) = x⁶ + a x³ + b` has
Galois group `6T2` (`group6T2`) if and only if `d = 3(4b - a²)` is a rational square and
`r(x) = x³ - 3bx + ab` is reducible over `ℚ`. -/
theorem hasPermGaloisGroup_sexticTrinomial_6T2_iff {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T2 ↔
      IsSquare (cavalloDiscr a b) ∧ ¬ Irreducible (cavalloCubic a b) := by
  obtain ⟨H, hperm, hle, htrans, hcc, hpar, _, hroot⟩ :=
    sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6 hirr
  rw [← hpar, ← hroot, (subgroup_wreathGroup6_classification hle htrans hcc).1]
  refine ⟨fun hG ↦ hperm.exists_map_conj_eq hG, ?_⟩
  rintro ⟨τ, hτ⟩
  rw [← hτ]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mpr hperm

/-- Cavallo's criterion (case `6T1`): an irreducible rational sextic `g₆(x) = x⁶ + a x³ + b` has
Galois group `6T1` (`group6T1`) if and only if `d = 3(4b - a²)` is a rational square, `b` is a
rational cube, and `r(x) = x³ - 3bx + ab` is irreducible over `ℚ`. -/
theorem hasPermGaloisGroup_sexticTrinomial_6T1_iff {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T1 ↔
      IsSquare (cavalloDiscr a b) ∧ IsCube b ∧ Irreducible (cavalloCubic a b) := by
  obtain ⟨H, hperm, hle, htrans, hcc, hpar, hsum, hroot⟩ :=
    sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6 hirr
  have hroot' : ¬ HasInvariantRoot6 H ↔ Irreducible (cavalloCubic a b) := by
    rw [hroot, Classical.not_not]
  rw [← hpar, ← hsum, ← hroot', (subgroup_wreathGroup6_classification hle htrans hcc).2.1]
  refine ⟨fun hG ↦ hperm.exists_map_conj_eq hG, ?_⟩
  rintro ⟨τ, hτ⟩
  rw [← hτ]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mpr hperm

/-- Cavallo's criterion (case `6T5`): an irreducible rational sextic `g₆(x) = x⁶ + a x³ + b` has
Galois group `6T5` (`group6T5`) if and only if `d = 3(4b - a²)` is a rational square, `b` is not a
rational cube, and `r(x) = x³ - 3bx + ab` is irreducible over `ℚ`. -/
theorem hasPermGaloisGroup_sexticTrinomial_6T5_iff {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T5 ↔
      IsSquare (cavalloDiscr a b) ∧ ¬ IsCube b ∧ Irreducible (cavalloCubic a b) := by
  obtain ⟨H, hperm, hle, htrans, hcc, hpar, hsum, hroot⟩ :=
    sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6 hirr
  have hroot' : ¬ HasInvariantRoot6 H ↔ Irreducible (cavalloCubic a b) := by
    rw [hroot, Classical.not_not]
  rw [← hpar, ← hsum, ← hroot', (subgroup_wreathGroup6_classification hle htrans hcc).2.2.1]
  refine ⟨fun hG ↦ hperm.exists_map_conj_eq hG, ?_⟩
  rintro ⟨τ, hτ⟩
  rw [← hτ]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mpr hperm

/-- Cavallo's criterion (case `6T3`): an irreducible rational sextic `g₆(x) = x⁶ + a x³ + b` has
Galois group `6T3` (`group6T3`) if and only if `d = 3(4b - a²)` is not a rational square and either
`b` is a rational cube or `r(x) = x³ - 3bx + ab` is reducible over `ℚ`. -/
theorem hasPermGaloisGroup_sexticTrinomial_6T3_iff {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T3 ↔
      ¬ IsSquare (cavalloDiscr a b) ∧ (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) := by
  obtain ⟨H, hperm, hle, htrans, hcc, hpar, hsum, hroot⟩ :=
    sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6 hirr
  rw [← hpar, ← hsum, ← hroot, (subgroup_wreathGroup6_classification hle htrans hcc).2.2.2.1]
  refine ⟨fun hG ↦ hperm.exists_map_conj_eq hG, ?_⟩
  rintro ⟨τ, hτ⟩
  rw [← hτ]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mpr hperm

/-- Cavallo's criterion (case `6T9`): an irreducible rational sextic `g₆(x) = x⁶ + a x³ + b` has
Galois group `6T9` (`group6T9`) if and only if `d = 3(4b - a²)` is not a rational square, `b` is
not a rational cube, and `r(x) = x³ - 3bx + ab` is irreducible over `ℚ`. -/
theorem hasPermGaloisGroup_sexticTrinomial_6T9_iff {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    (sexticTrinomial a b).HasPermGaloisGroup group6T9 ↔
      ¬ IsSquare (cavalloDiscr a b) ∧ ¬ IsCube b ∧ Irreducible (cavalloCubic a b) := by
  obtain ⟨H, hperm, hle, htrans, hcc, hpar, hsum, hroot⟩ :=
    sexticTrinomial_hasPermGaloisGroup_subgroup_wreathGroup6 hirr
  have hroot' : ¬ HasInvariantRoot6 H ↔ Irreducible (cavalloCubic a b) := by
    rw [hroot, Classical.not_not]
  rw [← hpar, ← hsum, ← hroot', (subgroup_wreathGroup6_classification hle htrans hcc).2.2.2.2]
  refine ⟨fun hG ↦ hperm.exists_map_conj_eq hG, ?_⟩
  rintro ⟨τ, hτ⟩
  rw [← hτ]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mpr hperm

/-! ### 2. Degree-4 and degree-6 consequences for `x¹² + a x⁶ + b` -/

/-- For an irreducible rational dodecic `f(x) = x¹² + a x⁶ + b`, `disc(f)` is a rational square if
and only if `g₄(x) = x⁴ + a x² + b` realizes `group4T2` (`4T2`). -/
theorem isSquare_discr_dodecicTrinomial_iff_hasPermGaloisGroup_4T2 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    IsSquare (dodecicTrinomial a b).discr ↔
      (quarticBiquad a b).HasPermGaloisGroup group4T2 := by
  rw [isSquare_discr_dodecicTrinomial_iff hirr,
    hasPermGaloisGroup_quarticBiquad_4T2_iff (irreducible_quarticBiquad_of_dodecic hirr)]

/-- Combined Galois group order bound for an irreducible rational dodecic `f(x) = x¹² + a x⁶ + b`
in terms of permutation Galois groups `G₄` of `g₄` and `G₆` of `g₆`:
`|Gal(f)| ≤ min (18 · |G₄|, 4 · |G₆|)`. -/
theorem natCard_gal_dodecicTrinomial_le_min {a b : ℚ}
    {G₄ : Subgroup (Perm (Fin 4))} {G₆ : Subgroup (Perm (Fin 6))}
    (hirr : Irreducible (dodecicTrinomial a b))
    (hG₄ : (quarticBiquad a b).HasPermGaloisGroup G₄)
    (hG₆ : (sexticTrinomial a b).HasPermGaloisGroup G₆) :
    Nat.card (dodecicTrinomial a b).Gal ≤ min (18 * Nat.card G₄) (4 * Nat.card G₆) := by
  rw [le_min_iff, ← hG₄.natCard_gal, ← hG₆.natCard_gal]
  exact ⟨natCard_gal_dodecicTrinomial_le_eighteen_mul hirr,
    natCard_gal_dodecicTrinomial_le_four_mul hirr⟩

/-- When `f(x) = x¹² + a x⁶ + b` is irreducible over `ℚ` and `g₄(x) = x⁴ + a x² + b` has Galois
group `4T1` (`group4T1`), the sextic `g₆(x) = x⁶ + a x³ + b` cannot have Galois group `6T1`, `6T2`,
or `6T5`. -/
theorem not_hasPermGaloisGroup_4T1_and_6T1_6T2_6T5 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T1) :
    ¬ (sexticTrinomial a b).HasPermGaloisGroup group6T1 ∧
    ¬ (sexticTrinomial a b).HasPermGaloisGroup group6T2 ∧
    ¬ (sexticTrinomial a b).HasPermGaloisGroup group6T5 := by
  have hirr₄ : Irreducible (quarticBiquad a b) := irreducible_quarticBiquad_of_dodecic hirr
  have hirr₆ : Irreducible (sexticTrinomial a b) := irreducible_sexticTrinomial_of_dodecic hirr
  have hsq4 : IsSquare (b * (a ^ 2 - 4 * b)) :=
    (hasPermGaloisGroup_quarticBiquad_4T1_iff hirr₄).mp h4
  have hnot_cav : ¬ IsSquare (cavalloDiscr a b) := by
    rw [cavalloDiscr_def]
    exact fun hd ↦ not_isSquare_b_mul_and_three_mul hirr ⟨hsq4, hd⟩
  refine ⟨fun h1 ↦ hnot_cav ((hasPermGaloisGroup_sexticTrinomial_6T1_iff hirr₆).mp h1).1,
    fun h2 ↦ hnot_cav ((hasPermGaloisGroup_sexticTrinomial_6T2_iff hirr₆).mp h2).1,
    fun h5 ↦ hnot_cav ((hasPermGaloisGroup_sexticTrinomial_6T5_iff hirr₆).mp h5).1⟩

end Papers.arxiv_2410_00870

end
