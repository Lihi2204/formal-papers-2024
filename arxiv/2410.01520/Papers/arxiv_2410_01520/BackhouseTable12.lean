module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Ana-Maria Radu,
   "Lagrangian extensions and left symmetric structures on the four-dimensional real Lie
   superalgebras", arXiv:2410.01520, https://arxiv.org/abs/2410.01520. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01520.BackhouseCore

/-!
# Four-Dimensional Real Lie Superalgebras of Superdimension `2|2` (Tables 1 and 2)

This module defines all 23 families of four-dimensional real Lie superalgebras of superdimension
`2|2` (even basis `e₁, e₂`, odd basis `e₃, e₄`, grading `grading22`) from Tables 1 (trivial
odd-odd bracket) and 2 (nontrivial odd-odd bracket) of Bouarroudj–Radu, together with `@[simp]`
closed-form bracket evaluation lemmas. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Table 1: Trivial Lie superalgebras of superdimension `2|2` -/

/-- Lie superalgebra `D^5` (Table 1, sdim `2|2`, trivial):
`[e₁, e₃] = e₃`, `[e₁, e₄] = e₄`, `[e₂, e₄] = e₃`. -/
@[instance_reducible]
def lsaD5 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 e3 e4 0 e3 0 0 0)
    (fun x y ↦ vec4 0 0
      ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1))
      (x 0 * y 3 - x 3 * y 0))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD5` (`D^5`). -/
@[simp] theorem lsaD5_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD5.bracket x y =
      vec4 0 0 ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1)) (x 0 * y 3 - x 3 * y 0) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^6` (Table 1, sdim `2|2`, trivial):
`[e₁, e₃] = e₃`, `[e₁, e₄] = e₄`, `[e₂, e₃] = -e₄`, `[e₂, e₄] = e₃`. -/
@[instance_reducible]
def lsaD6 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 e3 e4 (-e4) e3 0 0 0)
    (fun x y ↦ vec4 0 0
      ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1))
      ((x 0 * y 3 - x 3 * y 0) - (x 1 * y 2 - x 2 * y 1)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD6` (`D^6`). -/
@[simp] theorem lsaD6_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD6.bracket x y =
      vec4 0 0
        ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1))
        ((x 0 * y 3 - x 3 * y 0) - (x 1 * y 2 - x 2 * y 1)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^7_{pq}` (Table 1, sdim `2|2`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃`, `[e₁, e₄] = q e₄`. -/
@[instance_reducible]
def lsaD7 (p q : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 (p • e3) (q • e4) 0 0 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 1 - x 1 * y 0)
      (p * (x 0 * y 2 - x 2 * y 0))
      (q * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD7 p q` (`D^7_{pq}`). -/
@[simp] theorem lsaD7_bracket_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD7 p q).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0)
        (p * (x 0 * y 2 - x 2 * y 0))
        (q * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^8_p` (Table 1, sdim `2|2`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃`, `[e₁, e₄] = e₃ + p e₄`. -/
@[instance_reducible]
def lsaD8 (p : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 (p • e3) (e3 + p • e4) 0 0 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 1 - x 1 * y 0)
      (p * (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
      (p * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD8 p` (`D^8_p`). -/
@[simp] theorem lsaD8_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD8 p).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0)
        (p * (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
        (p * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^9_{pq}` (Table 1, sdim `2|2`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃ - q e₄`, `[e₁, e₄] = q e₃ + p e₄`. -/
@[instance_reducible]
def lsaD9 (p q : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 (p • e3 - q • e4) (q • e3 + p • e4) 0 0 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 1 - x 1 * y 0)
      (p * (x 0 * y 2 - x 2 * y 0) + q * (x 0 * y 3 - x 3 * y 0))
      (-q * (x 0 * y 2 - x 2 * y 0) + p * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD9 p q` (`D^9_{pq}`). -/
@[simp] theorem lsaD9_bracket_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD9 p q).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0)
        (p * (x 0 * y 2 - x 2 * y 0) + q * (x 0 * y 3 - x 3 * y 0))
        (-q * (x 0 * y 2 - x 2 * y 0) + p * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^{10}_q` (Table 1, sdim `2|2`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (q + 1) e₃`, `[e₁, e₄] = q e₄`, `[e₂, e₄] = e₃`. -/
@[instance_reducible]
def lsaD10 (q : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 ((q + 1) • e3) (q • e4) 0 e3 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 1 - x 1 * y 0)
      ((q + 1) * (x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1))
      (q * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD10 q` (`D^{10}_q`). -/
@[simp] theorem lsaD10_bracket_apply (q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD10 q).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0)
        ((q + 1) * (x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1))
        (q * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-! ### Table 2: Nontrivial Lie superalgebras of superdimension `2|2` -/

/-- Lie superalgebra `(D^7_{1/2,1/2})^1` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (1/2) e₃`, `[e₁, e₄] = (1/2) e₄`, `[e₃, e₃] = e₂`,
`[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaD7Half1 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 ((1 / 2 : ℝ) • e3) ((1 / 2 : ℝ) • e4) 0 0 e2 0 e2)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2 + x 3 * y 3)
      ((1 / 2) * (x 0 * y 2 - x 2 * y 0))
      ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD7Half1` (`(D^7_{1/2,1/2})^1`). -/
@[simp] theorem lsaD7Half1_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD7Half1.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2 + x 3 * y 3)
        ((1 / 2) * (x 0 * y 2 - x 2 * y 0))
        ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^7_{1/2,1/2})^2` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (1/2) e₃`, `[e₁, e₄] = (1/2) e₄`, `[e₃, e₃] = e₂`,
`[e₄, e₄] = -e₂`. -/
@[instance_reducible]
def lsaD7Half2 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 ((1 / 2 : ℝ) • e3) ((1 / 2 : ℝ) • e4) 0 0 e2 0 (-e2))
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2 - x 3 * y 3)
      ((1 / 2) * (x 0 * y 2 - x 2 * y 0))
      ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD7Half2` (`(D^7_{1/2,1/2})^2`). -/
@[simp] theorem lsaD7Half2_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD7Half2.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2 - x 3 * y 3)
        ((1 / 2) * (x 0 * y 2 - x 2 * y 0))
        ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^7_{1/2,1/2})^3` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (1/2) e₃`, `[e₁, e₄] = (1/2) e₄`, `[e₃, e₃] = e₂`. -/
@[instance_reducible]
def lsaD7Half3 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 ((1 / 2 : ℝ) • e3) ((1 / 2 : ℝ) • e4) 0 0 e2 0 0)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2)
      ((1 / 2) * (x 0 * y 2 - x 2 * y 0))
      ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD7Half3` (`(D^7_{1/2,1/2})^3`). -/
@[simp] theorem lsaD7Half3_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD7Half3.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2)
        ((1 / 2) * (x 0 * y 2 - x 2 * y 0))
        ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^7_{1-p,p})` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃`, `[e₁, e₄] = (1 - p) e₄`, `[e₃, e₄] = e₂`. -/
@[instance_reducible]
def lsaD7OneMinusP (p : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 (p • e3) ((1 - p) • e4) 0 0 0 e2 0)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2))
      (p * (x 0 * y 2 - x 2 * y 0))
      ((1 - p) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD7OneMinusP p` (`(D^7_{1-p,p})`). -/
@[simp] theorem lsaD7OneMinusP_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD7OneMinusP p).bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2))
        (p * (x 0 * y 2 - x 2 * y 0))
        ((1 - p) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^8_{1/2})` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (1/2) e₃`, `[e₁, e₄] = e₃ + (1/2) e₄`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaD8Half : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 ((1 / 2 : ℝ) • e3) (e3 + (1 / 2 : ℝ) • e4) 0 0 0 0 e2)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 3 * y 3)
      ((1 / 2) * (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
      ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD8Half` (`(D^8_{1/2})`). -/
@[simp] theorem lsaD8Half_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD8Half.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 3 * y 3)
        ((1 / 2) * (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
        ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^9_{1/2,p})` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (1/2) e₃ - p e₄`, `[e₁, e₄] = p e₃ + (1/2) e₄`,
`[e₃, e₃] = e₂`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaD9Half (p : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22
    (mkUpper22 e2 ((1 / 2 : ℝ) • e3 - p • e4) (p • e3 + (1 / 2 : ℝ) • e4) 0 0 e2 0 e2)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2 + x 3 * y 3)
      ((1 / 2) * (x 0 * y 2 - x 2 * y 0) + p * (x 0 * y 3 - x 3 * y 0))
      (-p * (x 0 * y 2 - x 2 * y 0) + (1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD9Half p` (`(D^9_{1/2,p})`). -/
@[simp] theorem lsaD9Half_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD9Half p).bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2 + x 3 * y 3)
        ((1 / 2) * (x 0 * y 2 - x 2 * y 0) + p * (x 0 * y 3 - x 3 * y 0))
        (-p * (x 0 * y 2 - x 2 * y 0) + (1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^{10}_0)^1` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = e₃`, `[e₂, e₄] = e₃`, `[e₄, e₄] = e₁`,
`[e₃, e₄] = -(1/2) e₂`. -/
@[instance_reducible]
def lsaD10Zero1 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 e3 0 0 e3 0 (-(1 / 2 : ℝ) • e2) e1)
    (fun x y ↦ vec4 (x 3 * y 3)
      ((x 0 * y 1 - x 1 * y 0) - (1 / 2) * (x 2 * y 3 + x 3 * y 2))
      ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1)) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD10Zero1` (`(D^{10}_0)^1`). -/
@[simp] theorem lsaD10Zero1_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD10Zero1.bracket x y =
      vec4 (x 3 * y 3)
        ((x 0 * y 1 - x 1 * y 0) - (1 / 2) * (x 2 * y 3 + x 3 * y 2))
        ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1)) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^{10}_0)^2` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = e₃`, `[e₂, e₄] = e₃`, `[e₄, e₄] = -e₁`,
`[e₃, e₄] = (1/2) e₂`. -/
@[instance_reducible]
def lsaD10Zero2 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 e3 0 0 e3 0 ((1 / 2 : ℝ) • e2) (-e1))
    (fun x y ↦ vec4 (-(x 3 * y 3))
      ((x 0 * y 1 - x 1 * y 0) + (1 / 2) * (x 2 * y 3 + x 3 * y 2))
      ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1)) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD10Zero2` (`(D^{10}_0)^2`). -/
@[simp] theorem lsaD10Zero2_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD10Zero2.bracket x y =
      vec4 (-(x 3 * y 3))
        ((x 0 * y 1 - x 1 * y 0) + (1 / 2) * (x 2 * y 3 + x 3 * y 2))
        ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 3 - x 3 * y 1)) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(2A_{1,1}+2A)^1` (Table 2, sdim `2|2`, nontrivial):
`[e₃, e₃] = e₁`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsa2A11Plus2A1 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 0 0 0 0 e1 0 e2)
    (fun x y ↦ vec4 (x 2 * y 2) (x 3 * y 3) 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsa2A11Plus2A1` (`(2A_{1,1}+2A)^1`). -/
@[simp] theorem lsa2A11Plus2A1_bracket_apply (x y : Fin 4 → ℝ) :
    lsa2A11Plus2A1.bracket x y = vec4 (x 2 * y 2) (x 3 * y 3) 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(2A_{1,1}+2A)^2` (Table 2, sdim `2|2`, nontrivial):
`[e₃, e₃] = e₁`, `[e₄, e₄] = e₂`, `[e₃, e₄] = e₁`. -/
@[instance_reducible]
def lsa2A11Plus2A2 : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 0 0 0 0 e1 e1 e2)
    (fun x y ↦ vec4 (x 2 * y 2 + (x 2 * y 3 + x 3 * y 2)) (x 3 * y 3) 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsa2A11Plus2A2` (`(2A_{1,1}+2A)^2`). -/
@[simp] theorem lsa2A11Plus2A2_bracket_apply (x y : Fin 4 → ℝ) :
    lsa2A11Plus2A2.bracket x y =
      vec4 (x 2 * y 2 + (x 2 * y 3 + x 3 * y 2)) (x 3 * y 3) 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(2A_{1,1}+2A)^3_p` (Table 2, sdim `2|2`, nontrivial):
`[e₃, e₃] = e₁`, `[e₄, e₄] = e₂`, `[e₃, e₄] = p (e₁ + e₂)`. -/
@[instance_reducible]
def lsa2A11Plus2A3 (p : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 0 0 0 0 e1 (p • (e1 + e2)) e2)
    (fun x y ↦ vec4
      (x 2 * y 2 + p * (x 2 * y 3 + x 3 * y 2))
      (x 3 * y 3 + p * (x 2 * y 3 + x 3 * y 2)) 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsa2A11Plus2A3 p` (`(2A_{1,1}+2A)^3_p`). -/
@[simp] theorem lsa2A11Plus2A3_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsa2A11Plus2A3 p).bracket x y =
      vec4 (x 2 * y 2 + p * (x 2 * y 3 + x 3 * y 2))
        (x 3 * y 3 + p * (x 2 * y 3 + x 3 * y 2)) 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(2A_{1,1}+2A)^4_p` (Table 2, sdim `2|2`, nontrivial):
`[e₃, e₃] = e₁`, `[e₄, e₄] = e₂`, `[e₃, e₄] = p (e₁ - e₂)`. -/
@[instance_reducible]
def lsa2A11Plus2A4 (p : ℝ) : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 0 0 0 0 e1 (p • (e1 - e2)) e2)
    (fun x y ↦ vec4
      (x 2 * y 2 + p * (x 2 * y 3 + x 3 * y 2))
      (x 3 * y 3 - p * (x 2 * y 3 + x 3 * y 2)) 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsa2A11Plus2A4 p` (`(2A_{1,1}+2A)^4_p`). -/
@[simp] theorem lsa2A11Plus2A4_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsa2A11Plus2A4 p).bracket x y =
      vec4 (x 2 * y 2 + p * (x 2 * y 3 + x 3 * y 2))
        (x 3 * y 3 - p * (x 2 * y 3 + x 3 * y 2)) 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(C^1_1+A)` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = e₃`, `[e₃, e₄] = e₂`. -/
@[instance_reducible]
def lsaC1OnePlusA : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 e3 0 0 0 0 e2 0)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2))
      (x 0 * y 2 - x 2 * y 0) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaC1OnePlusA` (`(C^1_1+A)`). -/
@[simp] theorem lsaC1OnePlusA_bracket_apply (x y : Fin 4 → ℝ) :
    lsaC1OnePlusA.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 + x 3 * y 2))
        (x 0 * y 2 - x 2 * y 0) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(C^1_{1/2}+A)` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = (1/2) e₃`, `[e₃, e₃] = e₂`. -/
@[instance_reducible]
def lsaC1HalfPlusA : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 e2 ((1 / 2 : ℝ) • e3) 0 0 0 e2 0 0)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2)
      ((1 / 2) * (x 0 * y 2 - x 2 * y 0)) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaC1HalfPlusA` (`(C^1_{1/2}+A)`). -/
@[simp] theorem lsaC1HalfPlusA_bracket_apply (x y : Fin 4 → ℝ) :
    lsaC1HalfPlusA.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2)
        ((1 / 2) * (x 0 * y 2 - x 2 * y 0)) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(C^2_{-1}+A)` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₃] = e₃`, `[e₁, e₄] = -e₄`, `[e₃, e₄] = e₂`. -/
@[instance_reducible]
def lsaC2Neg1PlusA : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 e3 (-e4) 0 0 0 e2 0)
    (fun x y ↦ vec4 0 (x 2 * y 3 + x 3 * y 2)
      (x 0 * y 2 - x 2 * y 0) (-(x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaC2Neg1PlusA` (`(C^2_{-1}+A)`). -/
@[simp] theorem lsaC2Neg1PlusA_bracket_apply (x y : Fin 4 → ℝ) :
    lsaC2Neg1PlusA.bracket x y =
      vec4 0 (x 2 * y 3 + x 3 * y 2)
        (x 0 * y 2 - x 2 * y 0) (-(x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(C^3+A)` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₄] = e₃`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaC3PlusA : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 0 e3 0 0 0 0 e2)
    (fun x y ↦ vec4 0 (x 3 * y 3) (x 0 * y 3 - x 3 * y 0) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaC3PlusA` (`(C^3+A)`). -/
@[simp] theorem lsaC3PlusA_bracket_apply (x y : Fin 4 → ℝ) :
    lsaC3PlusA.bracket x y = vec4 0 (x 3 * y 3) (x 0 * y 3 - x 3 * y 0) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(C^5_0+A)` (Table 2, sdim `2|2`, nontrivial):
`[e₁, e₃] = -e₄`, `[e₁, e₄] = e₃`, `[e₃, e₃] = e₂`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaC5ZeroPlusA : LieSuperalgebra ℝ grading22 :=
  mkLieSuper4OfUpperEq par22 (mkUpper22 0 (-e4) e3 0 0 e2 0 e2)
    (fun x y ↦ vec4 0 (x 2 * y 2 + x 3 * y 3)
      (x 0 * y 3 - x 3 * y 0) (-(x 0 * y 2 - x 2 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper22]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading22_zero_iff, mem_grading22_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaC5ZeroPlusA` (`(C^5_0+A)`). -/
@[simp] theorem lsaC5ZeroPlusA_bracket_apply (x y : Fin 4 → ℝ) :
    lsaC5ZeroPlusA.bracket x y =
      vec4 0 (x 2 * y 2 + x 3 * y 3)
        (x 0 * y 3 - x 3 * y 0) (-(x 0 * y 2 - x 2 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

end Papers.arxiv_2410_01520
