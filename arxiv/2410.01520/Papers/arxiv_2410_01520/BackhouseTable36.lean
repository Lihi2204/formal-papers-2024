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
# Four-Dimensional Real Lie Superalgebras of Superdimensions `3|1` and `1|3` (Tables 3–6)

This module defines all 15 families of four-dimensional real Lie superalgebras of superdimensions
`3|1` (grading `grading31`) and `1|3` (grading `grading13`) from Tables 3–6 of Bouarroudj–Radu,
together with `@[simp]` closed-form bracket evaluation lemmas. All results are proved under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Table 3: Trivial Lie superalgebras of superdimension `3|1` -/

/-- Lie superalgebra `D^1` (Table 3, sdim `3|1`, trivial):
`[e₂, e₃] = e₁`, `[e₂, e₄] = e₄`. -/
@[instance_reducible]
def lsaD1 : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 0 0 0 e1 e4 0 0)
    (fun x y ↦ vec4 (x 1 * y 2 - x 2 * y 1) 0 0 (x 1 * y 3 - x 3 * y 1))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD1` (`D^1`). -/
@[simp] theorem lsaD1_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD1.bracket x y = vec4 (x 1 * y 2 - x 2 * y 1) 0 0 (x 1 * y 3 - x 3 * y 1) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^2_q` (Table 3, sdim `3|1`, trivial):
`[e₁, e₃] = e₁`, `[e₂, e₃] = e₁ + e₂`, `[e₃, e₄] = q e₄`. -/
@[instance_reducible]
def lsaD2 (q : ℝ) : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 0 e1 0 (e1 + e2) 0 (q • e4) 0)
    (fun x y ↦ vec4 ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 2 - x 2 * y 1))
      (x 1 * y 2 - x 2 * y 1) 0 (q * (x 2 * y 3 - x 3 * y 2)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD2 q` (`D^2_q`). -/
@[simp] theorem lsaD2_bracket_apply (q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD2 q).bracket x y =
      vec4 ((x 0 * y 2 - x 2 * y 0) + (x 1 * y 2 - x 2 * y 1))
        (x 1 * y 2 - x 2 * y 1) 0 (q * (x 2 * y 3 - x 3 * y 2)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^3_{pq}` (Table 3, sdim `3|1`, trivial):
`[e₁, e₃] = p e₁ - e₂`, `[e₂, e₃] = e₁ + p e₂`, `[e₃, e₄] = q e₄`. -/
@[instance_reducible]
def lsaD3 (p q : ℝ) : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 0 (p • e1 - e2) 0 (e1 + p • e2) 0 (q • e4) 0)
    (fun x y ↦ vec4
      (p * (x 0 * y 2 - x 2 * y 0) + (x 1 * y 2 - x 2 * y 1))
      (-(x 0 * y 2 - x 2 * y 0) + p * (x 1 * y 2 - x 2 * y 1))
      0 (q * (x 2 * y 3 - x 3 * y 2)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD3 p q` (`D^3_{pq}`). -/
@[simp] theorem lsaD3_bracket_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD3 p q).bracket x y =
      vec4
        (p * (x 0 * y 2 - x 2 * y 0) + (x 1 * y 2 - x 2 * y 1))
        (-(x 0 * y 2 - x 2 * y 0) + p * (x 1 * y 2 - x 2 * y 1))
        0 (q * (x 2 * y 3 - x 3 * y 2)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-! ### Table 4: Trivial Lie superalgebras of superdimension `1|3` -/

/-- Lie superalgebra `D^{11}_{pq}` (Table 4, sdim `1|3`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃`, `[e₁, e₄] = q e₄`. -/
@[instance_reducible]
def lsaD11 (p q : ℝ) : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 e2 (p • e3) (q • e4) 0 0 0 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 1 - x 1 * y 0)
      (p * (x 0 * y 2 - x 2 * y 0)) (q * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD11 p q` (`D^{11}_{pq}`). -/
@[simp] theorem lsaD11_bracket_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD11 p q).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0)
        (p * (x 0 * y 2 - x 2 * y 0)) (q * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^{12}` (Table 4, sdim `1|3`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₄] = e₃`. -/
@[instance_reducible]
def lsaD12 : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 e2 0 e3 0 0 0 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 1 - x 1 * y 0) (x 0 * y 3 - x 3 * y 0) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD12` (`D^{12}`). -/
@[simp] theorem lsaD12_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD12.bracket x y = vec4 0 (x 0 * y 1 - x 1 * y 0) (x 0 * y 3 - x 3 * y 0) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^{13}_p` (Table 4, sdim `1|3`, trivial):
`[e₁, e₂] = p e₂`, `[e₁, e₃] = e₃`, `[e₁, e₄] = e₃ + e₄`. -/
@[instance_reducible]
def lsaD13 (p : ℝ) : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 (p • e2) e3 (e3 + e4) 0 0 0 0 0 0)
    (fun x y ↦ vec4 0 (p * (x 0 * y 1 - x 1 * y 0))
      ((x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0)) (x 0 * y 3 - x 3 * y 0))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD13 p` (`D^{13}_p`). -/
@[simp] theorem lsaD13_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD13 p).bracket x y =
      vec4 0 (p * (x 0 * y 1 - x 1 * y 0))
        ((x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0)) (x 0 * y 3 - x 3 * y 0) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^{14}_{pq}` (Table 4, sdim `1|3`, trivial):
`[e₁, e₂] = p e₂`, `[e₁, e₃] = q e₃ - e₄`, `[e₁, e₄] = e₃ + q e₄`. -/
@[instance_reducible]
def lsaD14 (p q : ℝ) : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 (p • e2) (q • e3 - e4) (e3 + q • e4) 0 0 0 0 0 0)
    (fun x y ↦ vec4 0 (p * (x 0 * y 1 - x 1 * y 0))
      (q * (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
      (-(x 0 * y 2 - x 2 * y 0) + q * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD14 p q` (`D^{14}_{pq}`). -/
@[simp] theorem lsaD14_bracket_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD14 p q).bracket x y =
      vec4 0 (p * (x 0 * y 1 - x 1 * y 0))
        (q * (x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
        (-(x 0 * y 2 - x 2 * y 0) + q * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^{15}` (Table 4, sdim `1|3`, trivial):
`[e₁, e₃] = e₂`, `[e₁, e₄] = e₃`. -/
@[instance_reducible]
def lsaD15 : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 0 e2 e3 0 0 0 0 0 0)
    (fun x y ↦ vec4 0 (x 0 * y 2 - x 2 * y 0) (x 0 * y 3 - x 3 * y 0) 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD15` (`D^{15}`). -/
@[simp] theorem lsaD15_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD15.bracket x y = vec4 0 (x 0 * y 2 - x 2 * y 0) (x 0 * y 3 - x 3 * y 0) 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `D^{16}` (Table 4, sdim `1|3`, trivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = e₂ + e₃`, `[e₁, e₄] = e₃ + e₄`. -/
@[instance_reducible]
def lsaD16 : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 e2 (e2 + e3) (e3 + e4) 0 0 0 0 0 0)
    (fun x y ↦ vec4 0
      ((x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0))
      ((x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
      (x 0 * y 3 - x 3 * y 0))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD16` (`D^{16}`). -/
@[simp] theorem lsaD16_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD16.bracket x y =
      vec4 0
        ((x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0))
        ((x 0 * y 2 - x 2 * y 0) + (x 0 * y 3 - x 3 * y 0))
        (x 0 * y 3 - x 3 * y 0) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-! ### Table 5: Nontrivial Lie superalgebras of superdimension `3|1` -/

/-- Lie superalgebra `(A_{3,1}+A)` (Table 5, sdim `3|1`, nontrivial):
`[e₂, e₃] = e₁`, `[e₄, e₄] = e₁`. -/
@[instance_reducible]
def lsaA31PlusA : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 0 0 0 e1 0 0 e1)
    (fun x y ↦ vec4 ((x 1 * y 2 - x 2 * y 1) + x 3 * y 3) 0 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaA31PlusA` (`(A_{3,1}+A)`). -/
@[simp] theorem lsaA31PlusA_bracket_apply (x y : Fin 4 → ℝ) :
    lsaA31PlusA.bracket x y = vec4 ((x 1 * y 2 - x 2 * y 1) + x 3 * y 3) 0 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^3_{p,-1/2})` (Table 5, sdim `3|1`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃`, `[e₁, e₄] = (1/2) e₄`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaD3PMinusHalf (p : ℝ) : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 e2 (p • e3) ((1 / 2 : ℝ) • e4) 0 0 0 e2)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 3 * y 3)
      (p * (x 0 * y 2 - x 2 * y 0)) ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD3PMinusHalf p` (`(D^3_{p,-1/2})`). -/
@[simp] theorem lsaD3PMinusHalf_bracket_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    (lsaD3PMinusHalf p).bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 3 * y 3)
        (p * (x 0 * y 2 - x 2 * y 0)) ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^2_{-1/2})^1` (Table 5, sdim `3|1`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = e₂ + e₃`, `[e₁, e₄] = (1/2) e₄`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaD2MinusHalf1 : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 e2 (e2 + e3) ((1 / 2 : ℝ) • e4) 0 0 0 e2)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) + x 3 * y 3)
      (x 0 * y 2 - x 2 * y 0) ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD2MinusHalf1` (`(D^2_{-1/2})^1`). -/
@[simp] theorem lsaD2MinusHalf1_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD2MinusHalf1.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) + x 3 * y 3)
        (x 0 * y 2 - x 2 * y 0) ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(D^2_{-1/2})^2` (Table 5, sdim `3|1`, nontrivial):
`[e₁, e₂] = e₂`, `[e₁, e₃] = -e₂ + e₃`, `[e₁, e₄] = (1/2) e₄`, `[e₄, e₄] = e₂`. -/
@[instance_reducible]
def lsaD2MinusHalf2 : LieSuperalgebra ℝ grading31 :=
  mkLieSuper4OfUpperEq par31 (mkUpper31 e2 (-e2 + e3) ((1 / 2 : ℝ) • e4) 0 0 0 e2)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) - (x 0 * y 2 - x 2 * y 0) + x 3 * y 3)
      (x 0 * y 2 - x 2 * y 0) ((1 / 2) * (x 0 * y 3 - x 3 * y 0)))
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper31]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading31_zero_iff, mem_grading31_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaD2MinusHalf2` (`(D^2_{-1/2})^2`). -/
@[simp] theorem lsaD2MinusHalf2_bracket_apply (x y : Fin 4 → ℝ) :
    lsaD2MinusHalf2.bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) - (x 0 * y 2 - x 2 * y 0) + x 3 * y 3)
        (x 0 * y 2 - x 2 * y 0) ((1 / 2) * (x 0 * y 3 - x 3 * y 0)) :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-! ### Table 6: Nontrivial Lie superalgebras of superdimension `1|3` -/

/-- Lie superalgebra `(A_{1,1}+3A)^1` (Table 6, sdim `1|3`, nontrivial):
`[e₂, e₂] = e₁`, `[e₃, e₃] = e₁`, `[e₄, e₄] = e₁`. -/
@[instance_reducible]
def lsaA11Plus3A1 : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 0 0 0 e1 0 0 e1 0 e1)
    (fun x y ↦ vec4 (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) 0 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaA11Plus3A1` (`(A_{1,1}+3A)^1`). -/
@[simp] theorem lsaA11Plus3A1_bracket_apply (x y : Fin 4 → ℝ) :
    lsaA11Plus3A1.bracket x y = vec4 (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) 0 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

/-- Lie superalgebra `(A_{1,1}+3A)^2` (Table 6, sdim `1|3`, nontrivial):
`[e₂, e₂] = e₁`, `[e₃, e₃] = e₁`, `[e₄, e₄] = -e₁`. -/
@[instance_reducible]
def lsaA11Plus3A2 : LieSuperalgebra ℝ grading13 :=
  mkLieSuper4OfUpperEq par13 (mkUpper13 0 0 0 e1 0 0 e1 0 (-e1))
    (fun x y ↦ vec4 (x 1 * y 1 + x 2 * y 2 - x 3 * y 3) 0 0 0)
    (fun x y k ↦ by
      rw [bilinOfTable_skewTable_mkUpper13]
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
        grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
          e1_apply, e2_apply, e3_apply, e4_apply])
    (fun i j x y hx hy ↦ by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [zero_add, add_zero, h11, mem_grading13_zero_iff, mem_grading13_one_iff]
          at hx hy ⊢ <;>
        simp [hx, hy])
    (fun i j x y z hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
          simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign] <;> grind)

/-- Bracket evaluation for `lsaA11Plus3A2` (`(A_{1,1}+3A)^2`). -/
@[simp] theorem lsaA11Plus3A2_bracket_apply (x y : Fin 4 → ℝ) :
    lsaA11Plus3A2.bracket x y = vec4 (x 1 * y 1 + x 2 * y 2 - x 3 * y 3) 0 0 0 :=
  mkLieSuper4OfUpperEq_bracket _ _ _ _ _ _ x y

end Papers.arxiv_2410_01520
