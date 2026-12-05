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

public import PaperLib.Algebra.Superalgebra.LeftSymmetric
public import Mathlib.Algebra.CharP.Invertible
public import Papers.arxiv_2410_01520.BackhouseTable36

/-!
# Balinsky–Novikov Structures on `3|1`- and `1|3`-Dimensional Algebras (Section 5, Tables 3–6)

This module constructs all 15 Balinsky–Novikov superalgebra multiplications from Section 5
(items 24–38) of Bouarroudj–Radu on the four-dimensional real Lie superalgebras of superdimensions
`3|1` (Tables 3 and 5) and `1|3` (Tables 4 and 6) and proves
`Superalgebra.IsCompatibleBalinskyNovikov` for every family.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Coordinate verification helpers for superdimensions `3|1` and `1|3` -/

private theorem eq_vec4_of_mem_grading31_zero {x : Fin 4 → ℝ} (hx : x ∈ grading31 0) :
    x = vec4 (x 0) (x 1) (x 2) 0 := by
  have h3 := mem_grading31_zero_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h3]

private theorem eq_vec4_of_mem_grading31_one {x : Fin 4 → ℝ} (hx : x ∈ grading31 1) :
    x = vec4 0 0 0 (x 3) := by
  have ⟨h0, h1, h2⟩ := mem_grading31_one_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h0, h1, h2]

private theorem eq_vec4_of_mem_grading13_zero {x : Fin 4 → ℝ} (hx : x ∈ grading13 0) :
    x = vec4 (x 0) 0 0 0 := by
  have ⟨h1, h2, h3⟩ := mem_grading13_zero_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h1, h2, h3]

private theorem eq_vec4_of_mem_grading13_one {x : Fin 4 → ℝ} (hx : x ∈ grading13 1) :
    x = vec4 0 (x 1) (x 2) (x 3) := by
  have h0 := mem_grading13_one_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h0]

private theorem invOf_two_smul_apply36 (u : Fin 4 → ℝ) (k : Fin 4) :
    (⅟(2 : ℝ) • u) k = (1 / 2 : ℝ) * u k := by
  rw [smul4_apply, invOf_eq_inv, one_div]

private theorem isCompatibleBN31_of_apply
    (L : LieSuperalgebra ℝ grading31)
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (F B : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hF : ∀ x y, mul x y = F x y)
    (hB : ∀ x y, L.bracket x y = B x y)
    (hcheck : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) (k : Fin 4),
      (F (vec4 a₁ b₁ c₁ 0) (vec4 a₂ b₂ c₂ 0) 3 = 0 ∧
       F (vec4 a₁ b₁ c₁ 0) (vec4 0 0 0 a₂) 0 = 0 ∧
       F (vec4 a₁ b₁ c₁ 0) (vec4 0 0 0 a₂) 1 = 0 ∧
       F (vec4 a₁ b₁ c₁ 0) (vec4 0 0 0 a₂) 2 = 0 ∧
       F (vec4 0 0 0 a₁) (vec4 a₂ b₂ c₂ 0) 0 = 0 ∧
       F (vec4 0 0 0 a₁) (vec4 a₂ b₂ c₂ 0) 1 = 0 ∧
       F (vec4 0 0 0 a₁) (vec4 a₂ b₂ c₂ 0) 2 = 0 ∧
       F (vec4 0 0 0 a₁) (vec4 0 0 0 a₂) 3 = 0) ∧
      ((let x := vec4 a₁ b₁ c₁ 0; let y := vec4 a₂ b₂ c₂ 0; let z := vec4 a₃ b₃ c₃ 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ b₁ c₁ 0; let y := vec4 a₂ b₂ c₂ 0; let z := vec4 0 0 0 a₃
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ b₁ c₁ 0; let y := vec4 0 0 0 a₂; let z := vec4 a₃ b₃ c₃ 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 0 0 0 a₁; let y := vec4 a₂ b₂ c₂ 0; let z := vec4 a₃ b₃ c₃ 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k)) ∧
      ((let x := vec4 0 0 0 a₁; let y := vec4 0 0 0 a₂
        F x y k = F y x k) ∧
       (let x := vec4 0 0 0 a₂; let y := vec4 0 0 0 a₃; let z := vec4 a₁ b₁ c₁ 0
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ b₁ c₁ 0; let y := vec4 0 0 0 a₂; let z := vec4 0 0 0 a₃
        F x (F y z) k = F (F x y) z k + F y (F x z) k) ∧
       (let x := vec4 0 0 0 a₁; let y := vec4 0 0 0 a₂; let z := vec4 0 0 0 a₃
        F x (F y z) k = F (F x y) z k + F (F x z) y k)) ∧
      ((let x := vec4 a₁ b₁ c₁ 0; let y := vec4 a₂ b₂ c₂ 0
        F x y k - F y x k = B x y k) ∧
       (let x := vec4 a₁ b₁ c₁ 0; let y := vec4 0 0 0 a₂
        F x y k - (1 / 2 : ℝ) * F y x k = B x y k) ∧
       (let x := vec4 0 0 0 a₁; let y := vec4 0 0 0 a₂
        F x y k = B x y k))) :
    let _ := L
    IsCompatibleBalinskyNovikov grading31 mul := by
  let _ := L
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hodd : ∀ ⦃x y : Fin 4 → ℝ⦄, x ∈ grading31 1 → y ∈ grading31 1 → mul x y = mul y x := by
    intro x y hx hy
    rw [eq_vec4_of_mem_grading31_one hx, eq_vec4_of_mem_grading31_one hy, hF, hF]
    exact funext fun k ↦ (hcheck (x 3) 0 0 (y 3) 0 0 0 0 0 k).2.2.1.1
  rw [isCompatibleBalinskyNovikov_iff, isBalinskyNovikovSuper_iff]
  refine ⟨⟨?_, ?_, fun _ _ hx hy ↦ hodd hx hy, ?_, ?_, ?_⟩, ?_⟩
  · intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [add_zero, add_zero, eq_vec4_of_mem_grading31_zero hx,
        eq_vec4_of_mem_grading31_zero hy, hF, mem_grading31_zero_iff]
      exact (hcheck (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) 0 0 0 0).1.1
    · rw [zero_add, add_zero, eq_vec4_of_mem_grading31_zero hx,
        eq_vec4_of_mem_grading31_one hy, hF, mem_grading31_one_iff]
      have hg := (hcheck (x 0) (x 1) (x 2) (y 3) 0 0 0 0 0 0).1
      exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
    · rw [add_zero, add_zero, eq_vec4_of_mem_grading31_one hx,
        eq_vec4_of_mem_grading31_zero hy, hF, mem_grading31_one_iff]
      have hg := (hcheck (x 3) 0 0 (y 0) (y 1) (y 2) 0 0 0 0).1
      exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1⟩
    · rw [h11, zero_add, eq_vec4_of_mem_grading31_one hx,
        eq_vec4_of_mem_grading31_one hy, hF, mem_grading31_zero_iff]
      exact (hcheck (x 3) 0 0 (y 3) 0 0 0 0 0 0).1.2.2.2.2.2.2.2
  · intro i j k x y z hij hik hjk hx hy hz
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [eq_vec4_of_mem_grading31_zero hx, eq_vec4_of_mem_grading31_zero hy,
        eq_vec4_of_mem_grading31_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) m).2.1.1.1,
        funext fun m ↦ by
          simp only [hF]
          exact (hcheck (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) m).2.1.1.2⟩
    · rw [eq_vec4_of_mem_grading31_zero hx, eq_vec4_of_mem_grading31_zero hy,
        eq_vec4_of_mem_grading31_one hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 3) 0 0 m).2.1.2.1.1,
        funext fun m ↦ by
          simp only [hF]
          exact (hcheck (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 3) 0 0 m).2.1.2.1.2⟩
    · rw [eq_vec4_of_mem_grading31_zero hx, eq_vec4_of_mem_grading31_one hy,
        eq_vec4_of_mem_grading31_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) (x 1) (x 2) (y 3) 0 0 (z 0) (z 1) (z 2) m).2.1.2.2.1.1,
        funext fun m ↦ by
          simp only [hF]
          exact (hcheck (x 0) (x 1) (x 2) (y 3) 0 0 (z 0) (z 1) (z 2) m).2.1.2.2.1.2⟩
    · exact absurd ⟨rfl, rfl⟩ hjk
    · rw [eq_vec4_of_mem_grading31_one hx, eq_vec4_of_mem_grading31_zero hy,
        eq_vec4_of_mem_grading31_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 3) 0 0 (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) m).2.1.2.2.2.1,
        funext fun m ↦ by
          simp only [hF]
          exact (hcheck (x 3) 0 0 (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) m).2.1.2.2.2.2⟩
    · exact absurd ⟨rfl, rfl⟩ hik
    · exact absurd ⟨rfl, rfl⟩ hij
    · exact absurd ⟨rfl, rfl⟩ hij
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading31_one hx, eq_vec4_of_mem_grading31_one hy,
      eq_vec4_of_mem_grading31_zero hz]
    exact funext fun m ↦ by
      simp only [hF]; exact (hcheck (z 0) (z 1) (z 2) (x 3) 0 0 (y 3) 0 0 m).2.2.1.2.1
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading31_zero hx, eq_vec4_of_mem_grading31_one hy,
      eq_vec4_of_mem_grading31_one hz]
    exact funext fun m ↦ by
      simp only [add4_apply, hF]
      exact (hcheck (x 0) (x 1) (x 2) (y 3) 0 0 (z 3) 0 0 m).2.2.1.2.2.1
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading31_one hx, eq_vec4_of_mem_grading31_one hy,
      eq_vec4_of_mem_grading31_one hz]
    exact funext fun m ↦ by
      simp only [add4_apply, hF]
      exact (hcheck (x 3) 0 0 (y 3) 0 0 (z 3) 0 0 m).2.2.1.2.2.2
  · have h00 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading31 0 → y ∈ grading31 0 →
        bnBracket grading31 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_zero_zero grading31 mul hx hy, eq_vec4_of_mem_grading31_zero hx,
        eq_vec4_of_mem_grading31_zero hy]
      exact funext fun m ↦ by
        simp only [sub4_apply, hF, hB]
        exact (hcheck (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) 0 0 0 m).2.2.2.1
    have h01 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading31 0 → y ∈ grading31 1 →
        bnBracket grading31 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_zero_one grading31 mul hx hy, eq_vec4_of_mem_grading31_zero hx,
        eq_vec4_of_mem_grading31_one hy]
      exact funext fun m ↦ by
        simp only [sub4_apply, invOf_two_smul_apply36, hF, hB]
        exact (hcheck (x 0) (x 1) (x 2) (y 3) 0 0 0 0 0 m).2.2.2.2.1
    have h10 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading31 1 → y ∈ grading31 0 →
        bnBracket grading31 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [isSuperSkewBilin_bnBracket grading31 hodd hx hy, L.bracket_skew hx hy, h01 hy hx]
    have h11b : ∀ {x y : Fin 4 → ℝ}, x ∈ grading31 1 → y ∈ grading31 1 →
        bnBracket grading31 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_one_one grading31 mul hx hy, eq_vec4_of_mem_grading31_one hx,
        eq_vec4_of_mem_grading31_one hy]
      exact funext fun m ↦ by
        simp only [hF, hB]; exact (hcheck (x 3) 0 0 (y 3) 0 0 0 0 0 m).2.2.2.2.2
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [← proj_zero_add_proj_one grading31 x, ← proj_zero_add_proj_one grading31 y]
    simp only [map_add, LinearMap.add_apply]
    rw [h00 (proj_mem grading31 0 x) (proj_mem grading31 0 y),
      h01 (proj_mem grading31 0 x) (proj_mem grading31 1 y),
      h10 (proj_mem grading31 1 x) (proj_mem grading31 0 y),
      h11b (proj_mem grading31 1 x) (proj_mem grading31 1 y)]

private theorem isCompatibleBN13_of_apply
    (L : LieSuperalgebra ℝ grading13)
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (F B : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hF : ∀ x y, mul x y = F x y)
    (hB : ∀ x y, L.bracket x y = B x y)
    (hcheck : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) (k : Fin 4),
      (F (vec4 a₁ 0 0 0) (vec4 a₂ 0 0 0) 1 = 0 ∧
       F (vec4 a₁ 0 0 0) (vec4 a₂ 0 0 0) 2 = 0 ∧
       F (vec4 a₁ 0 0 0) (vec4 a₂ 0 0 0) 3 = 0 ∧
       F (vec4 a₁ 0 0 0) (vec4 0 a₂ b₂ c₂) 0 = 0 ∧
       F (vec4 0 a₁ b₁ c₁) (vec4 a₂ 0 0 0) 0 = 0 ∧
       F (vec4 0 a₁ b₁ c₁) (vec4 0 a₂ b₂ c₂) 1 = 0 ∧
       F (vec4 0 a₁ b₁ c₁) (vec4 0 a₂ b₂ c₂) 2 = 0 ∧
       F (vec4 0 a₁ b₁ c₁) (vec4 0 a₂ b₂ c₂) 3 = 0) ∧
      ((let x := vec4 a₁ 0 0 0; let y := vec4 a₂ 0 0 0; let z := vec4 a₃ 0 0 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₂ 0 0 0; let y := vec4 a₃ 0 0 0; let z := vec4 0 a₁ b₁ c₁
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₂ 0 0 0; let y := vec4 0 a₁ b₁ c₁; let z := vec4 a₃ 0 0 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 0 a₁ b₁ c₁; let y := vec4 a₂ 0 0 0; let z := vec4 a₃ 0 0 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k)) ∧
      ((let x := vec4 0 a₁ b₁ c₁; let y := vec4 0 a₂ b₂ c₂
        F x y k = F y x k) ∧
       (let x := vec4 0 a₁ b₁ c₁; let y := vec4 0 a₂ b₂ c₂; let z := vec4 a₃ 0 0 0
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ 0 0 0; let y := vec4 0 a₂ b₂ c₂; let z := vec4 0 a₃ b₃ c₃
        F x (F y z) k = F (F x y) z k + F y (F x z) k) ∧
       (let x := vec4 0 a₁ b₁ c₁; let y := vec4 0 a₂ b₂ c₂; let z := vec4 0 a₃ b₃ c₃
        F x (F y z) k = F (F x y) z k + F (F x z) y k)) ∧
      ((let x := vec4 a₁ 0 0 0; let y := vec4 a₂ 0 0 0
        F x y k - F y x k = B x y k) ∧
       (let x := vec4 a₁ 0 0 0; let y := vec4 0 a₂ b₂ c₂
        F x y k - (1 / 2 : ℝ) * F y x k = B x y k) ∧
       (let x := vec4 0 a₁ b₁ c₁; let y := vec4 0 a₂ b₂ c₂
        F x y k = B x y k))) :
    let _ := L
    IsCompatibleBalinskyNovikov grading13 mul := by
  let _ := L
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hodd : ∀ ⦃x y : Fin 4 → ℝ⦄, x ∈ grading13 1 → y ∈ grading13 1 → mul x y = mul y x := by
    intro x y hx hy
    rw [eq_vec4_of_mem_grading13_one hx, eq_vec4_of_mem_grading13_one hy, hF, hF]
    exact funext fun k ↦ (hcheck (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) 0 0 0 k).2.2.1.1
  rw [isCompatibleBalinskyNovikov_iff, isBalinskyNovikovSuper_iff]
  refine ⟨⟨?_, ?_, fun _ _ hx hy ↦ hodd hx hy, ?_, ?_, ?_⟩, ?_⟩
  · intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [add_zero, add_zero, eq_vec4_of_mem_grading13_zero hx,
        eq_vec4_of_mem_grading13_zero hy, hF, mem_grading13_zero_iff]
      have hg := (hcheck (x 0) 0 0 (y 0) 0 0 0 0 0 0).1
      exact ⟨hg.1, hg.2.1, hg.2.2.1⟩
    · rw [zero_add, add_zero, eq_vec4_of_mem_grading13_zero hx,
        eq_vec4_of_mem_grading13_one hy, hF, mem_grading13_one_iff]
      exact (hcheck (x 0) 0 0 (y 1) (y 2) (y 3) 0 0 0 0).1.2.2.2.1
    · rw [add_zero, add_zero, eq_vec4_of_mem_grading13_one hx,
        eq_vec4_of_mem_grading13_zero hy, hF, mem_grading13_one_iff]
      exact (hcheck (x 1) (x 2) (x 3) (y 0) 0 0 0 0 0 0).1.2.2.2.2.1
    · rw [h11, zero_add, eq_vec4_of_mem_grading13_one hx,
        eq_vec4_of_mem_grading13_one hy, hF, mem_grading13_zero_iff]
      have hg := (hcheck (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) 0 0 0 0).1
      exact ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩
  · intro i j k x y z hij hik hjk hx hy hz
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [eq_vec4_of_mem_grading13_zero hx, eq_vec4_of_mem_grading13_zero hy,
        eq_vec4_of_mem_grading13_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) 0 0 (y 0) 0 0 (z 0) 0 0 m).2.1.1.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (x 0) 0 0 (y 0) 0 0 (z 0) 0 0 m).2.1.1.2⟩
    · rw [eq_vec4_of_mem_grading13_zero hx, eq_vec4_of_mem_grading13_zero hy,
        eq_vec4_of_mem_grading13_one hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (z 1) (z 2) (z 3) (x 0) 0 0 (y 0) 0 0 m).2.1.2.1.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (z 1) (z 2) (z 3) (x 0) 0 0 (y 0) 0 0 m).2.1.2.1.2⟩
    · rw [eq_vec4_of_mem_grading13_zero hx, eq_vec4_of_mem_grading13_one hy,
        eq_vec4_of_mem_grading13_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (y 1) (y 2) (y 3) (x 0) 0 0 (z 0) 0 0 m).2.1.2.2.1.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (y 1) (y 2) (y 3) (x 0) 0 0 (z 0) 0 0 m).2.1.2.2.1.2⟩
    · exact absurd ⟨rfl, rfl⟩ hjk
    · rw [eq_vec4_of_mem_grading13_one hx, eq_vec4_of_mem_grading13_zero hy,
        eq_vec4_of_mem_grading13_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 1) (x 2) (x 3) (y 0) 0 0 (z 0) 0 0 m).2.1.2.2.2.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (x 1) (x 2) (x 3) (y 0) 0 0 (z 0) 0 0 m).2.1.2.2.2.2⟩
    · exact absurd ⟨rfl, rfl⟩ hik
    · exact absurd ⟨rfl, rfl⟩ hij
    · exact absurd ⟨rfl, rfl⟩ hij
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading13_one hx, eq_vec4_of_mem_grading13_one hy,
      eq_vec4_of_mem_grading13_zero hz]
    exact funext fun m ↦ by
      simp only [hF]; exact (hcheck (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) (z 0) 0 0 m).2.2.1.2.1
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading13_zero hx, eq_vec4_of_mem_grading13_one hy,
      eq_vec4_of_mem_grading13_one hz]
    exact funext fun m ↦ by
      simp only [add4_apply, hF]
      exact (hcheck (x 0) 0 0 (y 1) (y 2) (y 3) (z 1) (z 2) (z 3) m).2.2.1.2.2.1
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading13_one hx, eq_vec4_of_mem_grading13_one hy,
      eq_vec4_of_mem_grading13_one hz]
    exact funext fun m ↦ by
      simp only [add4_apply, hF]
      exact (hcheck (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) (z 1) (z 2) (z 3) m).2.2.1.2.2.2
  · have h00 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading13 0 → y ∈ grading13 0 →
        bnBracket grading13 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_zero_zero grading13 mul hx hy, eq_vec4_of_mem_grading13_zero hx,
        eq_vec4_of_mem_grading13_zero hy]
      exact funext fun m ↦ by
        simp only [sub4_apply, hF, hB]
        exact (hcheck (x 0) 0 0 (y 0) 0 0 0 0 0 m).2.2.2.1
    have h01 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading13 0 → y ∈ grading13 1 →
        bnBracket grading13 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_zero_one grading13 mul hx hy, eq_vec4_of_mem_grading13_zero hx,
        eq_vec4_of_mem_grading13_one hy]
      exact funext fun m ↦ by
        simp only [sub4_apply, invOf_two_smul_apply36, hF, hB]
        exact (hcheck (x 0) 0 0 (y 1) (y 2) (y 3) 0 0 0 m).2.2.2.2.1
    have h10 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading13 1 → y ∈ grading13 0 →
        bnBracket grading13 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [isSuperSkewBilin_bnBracket grading13 hodd hx hy, L.bracket_skew hx hy, h01 hy hx]
    have h11b : ∀ {x y : Fin 4 → ℝ}, x ∈ grading13 1 → y ∈ grading13 1 →
        bnBracket grading13 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_one_one grading13 mul hx hy, eq_vec4_of_mem_grading13_one hx,
        eq_vec4_of_mem_grading13_one hy]
      exact funext fun m ↦ by
        simp only [hF, hB]
        exact (hcheck (x 1) (x 2) (x 3) (y 1) (y 2) (y 3) 0 0 0 m).2.2.2.2.2
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [← proj_zero_add_proj_one grading13 x, ← proj_zero_add_proj_one grading13 y]
    simp only [map_add, LinearMap.add_apply]
    rw [h00 (proj_mem grading13 0 x) (proj_mem grading13 0 y),
      h01 (proj_mem grading13 0 x) (proj_mem grading13 1 y),
      h10 (proj_mem grading13 1 x) (proj_mem grading13 0 y),
      h11b (proj_mem grading13 1 x) (proj_mem grading13 1 y)]

/-! ### Table 3: Balinsky–Novikov structures on trivial `3|1` Lie superalgebras (Items 24–26) -/

/-- Balinsky–Novikov multiplication on `D^1` (Section 5, item 24):
`e₂ · e₂ = γ e₁ + λ e₃`, `e₂ · e₄ = e₄`, `e₃ · e₂ = -e₁`. -/
def bnMulD1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 1, 1 => γ • e1 + lam • e3
    | 1, 3 => e4
    | 2, 1 => -e1
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD1`. -/
@[simp] theorem bnMulD1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD1 lam γ x y =
      vec4 (γ * x 1 * y 1 - x 2 * y 1) 0 (lam * x 1 * y 1) (x 1 * y 3) := by
  funext k; simp only [bnMulD1, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD1 lam γ` is a compatible Balinsky–Novikov structure on `D^1` (Section 5, item 24). -/
theorem isCompatibleBalinskyNovikov_D1 (lam γ : ℝ) :
    let _ := lsaD1
    IsCompatibleBalinskyNovikov grading31 (bnMulD1 lam γ) :=
  isCompatibleBN31_of_apply lsaD1 (bnMulD1 lam γ) _ _
    (bnMulD1_apply lam γ) lsaD1_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^2_q` (Section 5, item 25):
`e₃ · e₁ = -e₁`, `e₃ · e₂ = -e₁ - e₂`, `e₃ · e₃ = λ e₁ + γ e₂`, `e₃ · e₄ = q e₄`. -/
def bnMulD2 (q lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 2, 0 => -e1
    | 2, 1 => -e1 - e2
    | 2, 2 => lam • e1 + γ • e2
    | 2, 3 => q • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD2`. -/
@[simp] theorem bnMulD2_apply (q lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD2 q lam γ x y =
      vec4 (-x 2 * y 0 - x 2 * y 1 + lam * x 2 * y 2)
        (-x 2 * y 1 + γ * x 2 * y 2) 0 (q * x 2 * y 3) := by
  funext k; simp only [bnMulD2, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD2 q lam γ` is a compatible Balinsky–Novikov structure on `D^2_q`
(Section 5, item 25). -/
theorem isCompatibleBalinskyNovikov_D2 (q lam γ : ℝ) :
    let _ := lsaD2 q
    IsCompatibleBalinskyNovikov grading31 (bnMulD2 q lam γ) :=
  isCompatibleBN31_of_apply (lsaD2 q) (bnMulD2 q lam γ) _ _
    (bnMulD2_apply q lam γ) (lsaD2_bracket_apply q) fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^3_{pq}` (Section 5, item 26):
`e₃ · e₁ = -p e₁ + e₂`, `e₃ · e₂ = -e₁ - p e₂`, `e₃ · e₃ = λ e₁ + γ e₂`, `e₃ · e₄ = q e₄`. -/
def bnMulD3 (p q lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 2, 0 => (-p) • e1 + e2
    | 2, 1 => -e1 - p • e2
    | 2, 2 => lam • e1 + γ • e2
    | 2, 3 => q • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD3`. -/
@[simp] theorem bnMulD3_apply (p q lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD3 p q lam γ x y =
      vec4 (-p * x 2 * y 0 - x 2 * y 1 + lam * x 2 * y 2)
        (x 2 * y 0 - p * x 2 * y 1 + γ * x 2 * y 2) 0 (q * x 2 * y 3) := by
  funext k; simp only [bnMulD3, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD3 p q lam γ` is a compatible Balinsky–Novikov structure on `D^3_{pq}`
(Section 5, item 26). -/
theorem isCompatibleBalinskyNovikov_D3 (p q lam γ : ℝ) :
    let _ := lsaD3 p q
    IsCompatibleBalinskyNovikov grading31 (bnMulD3 p q lam γ) :=
  isCompatibleBN31_of_apply (lsaD3 p q) (bnMulD3 p q lam γ) _ _
    (bnMulD3_apply p q lam γ) (lsaD3_bracket_apply p q) fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-! ### Table 4: Balinsky–Novikov structures on trivial `1|3` Lie superalgebras (Items 27–32) -/

/-- Balinsky–Novikov multiplication on `D^{11}_{pq}` (Section 5, item 27):
`e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = q e₄`. -/
def bnMulD11 (p q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 1 => e2
    | 0, 2 => p • e3
    | 0, 3 => q • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD11`. -/
@[simp] theorem bnMulD11_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD11 p q x y = vec4 0 (x 0 * y 1) (p * x 0 * y 2) (q * x 0 * y 3) := by
  funext k; simp only [bnMulD11, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD11 p q` is a compatible Balinsky–Novikov structure on `D^{11}_{pq}`
(Section 5, item 27). -/
theorem isCompatibleBalinskyNovikov_D11 (p q : ℝ) :
    let _ := lsaD11 p q
    IsCompatibleBalinskyNovikov grading13 (bnMulD11 p q) :=
  isCompatibleBN13_of_apply (lsaD11 p q) (bnMulD11 p q) _ _
    (bnMulD11_apply p q) (lsaD11_bracket_apply p q) fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^{12}` (Section 5, item 28):
`e₁ · e₁ = -2 e₁`, `e₁ · e₃ = -e₃`, `e₁ · e₄ = e₃ - e₄`, `e₂ · e₁ = -2 e₂`,
`e₃ · e₁ = -2 e₃`, `e₄ · e₁ = -2 e₄`. -/
def bnMulD12 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (-2 : ℝ) • e1
    | 0, 2 => -e3
    | 0, 3 => e3 - e4
    | 1, 0 => (-2 : ℝ) • e2
    | 2, 0 => (-2 : ℝ) • e3
    | 3, 0 => (-2 : ℝ) • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD12`. -/
@[simp] theorem bnMulD12_apply (x y : Fin 4 → ℝ) :
    bnMulD12 x y =
      vec4 (-2 * x 0 * y 0) (-2 * x 1 * y 0)
        (-x 0 * y 2 + x 0 * y 3 - 2 * x 2 * y 0)
        (-x 0 * y 3 - 2 * x 3 * y 0) := by
  funext k; simp only [bnMulD12, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD12` is a compatible Balinsky–Novikov structure on `D^{12}` (Section 5, item 28). -/
theorem isCompatibleBalinskyNovikov_D12 :
    let _ := lsaD12
    IsCompatibleBalinskyNovikov grading13 bnMulD12 :=
  isCompatibleBN13_of_apply lsaD12 bnMulD12 _ _
    bnMulD12_apply lsaD12_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^{13}_p` (Section 5, item 29). -/
def bnMulD13 (p γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (2 * (γ - 1)) • e1
    | 0, 1 => (p - 1 + γ) • e2
    | 0, 2 => γ • e3
    | 0, 3 => e3 + γ • e4
    | 1, 0 => (2 * (γ - 1)) • e2
    | 2, 0 => (2 * (γ - 1)) • e3
    | 3, 0 => (2 * (γ - 1)) • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD13`. -/
@[simp] theorem bnMulD13_apply (p γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD13 p γ x y =
      vec4 (2 * (γ - 1) * x 0 * y 0)
        ((p - 1 + γ) * x 0 * y 1 + 2 * (γ - 1) * x 1 * y 0)
        (γ * x 0 * y 2 + x 0 * y 3 + 2 * (γ - 1) * x 2 * y 0)
        (γ * x 0 * y 3 + 2 * (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulD13, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD13 p γ` is a compatible Balinsky–Novikov structure on `D^{13}_p`
(Section 5, item 29). -/
theorem isCompatibleBalinskyNovikov_D13 (p γ : ℝ) :
    let _ := lsaD13 p
    IsCompatibleBalinskyNovikov grading13 (bnMulD13 p γ) :=
  isCompatibleBN13_of_apply (lsaD13 p) (bnMulD13 p γ) _ _
    (bnMulD13_apply p γ) (lsaD13_bracket_apply p) fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^{14}_{pq}` (Section 5, item 30). -/
def bnMulD14 (p q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (-2 * q) • e1
    | 0, 1 => (p - q) • e2
    | 0, 2 => -e4
    | 0, 3 => e3
    | 1, 0 => (-2 * q) • e2
    | 2, 0 => (-2 * q) • e3
    | 3, 0 => (-2 * q) • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD14`. -/
@[simp] theorem bnMulD14_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD14 p q x y =
      vec4 (-2 * q * x 0 * y 0)
        ((p - q) * x 0 * y 1 - 2 * q * x 1 * y 0)
        (x 0 * y 3 - 2 * q * x 2 * y 0)
        (-x 0 * y 2 - 2 * q * x 3 * y 0) := by
  funext k; simp only [bnMulD14, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD14 p q` is a compatible Balinsky–Novikov structure on `D^{14}_{pq}`
(Section 5, item 30). -/
theorem isCompatibleBalinskyNovikov_D14 (p q : ℝ) :
    let _ := lsaD14 p q
    IsCompatibleBalinskyNovikov grading13 (bnMulD14 p q) :=
  isCompatibleBN13_of_apply (lsaD14 p q) (bnMulD14 p q) _ _
    (bnMulD14_apply p q) (lsaD14_bracket_apply p q) fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^{15}` (Section 5, item 31). -/
def bnMulD15 (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (2 * γ) • e1
    | 0, 1 => γ • e2
    | 0, 2 => e2 + γ • e3
    | 0, 3 => e3 + γ • e4
    | 1, 0 => (2 * γ) • e2
    | 2, 0 => (2 * γ) • e3
    | 3, 0 => (2 * γ) • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD15`. -/
@[simp] theorem bnMulD15_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD15 γ x y =
      vec4 (2 * γ * x 0 * y 0)
        (γ * x 0 * y 1 + x 0 * y 2 + 2 * γ * x 1 * y 0)
        (γ * x 0 * y 2 + x 0 * y 3 + 2 * γ * x 2 * y 0)
        (γ * x 0 * y 3 + 2 * γ * x 3 * y 0) := by
  funext k; simp only [bnMulD15, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD15 γ` is a compatible Balinsky–Novikov structure on `D^{15}` (Section 5, item 31). -/
theorem isCompatibleBalinskyNovikov_D15 (γ : ℝ) :
    let _ := lsaD15
    IsCompatibleBalinskyNovikov grading13 (bnMulD15 γ) :=
  isCompatibleBN13_of_apply lsaD15 (bnMulD15 γ) _ _
    (bnMulD15_apply γ) lsaD15_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^{16}` (Section 5, item 32). -/
def bnMulD16 (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (2 * (γ - 1)) • e1
    | 0, 1 => γ • e2
    | 0, 2 => e2 + γ • e3
    | 0, 3 => e3 + γ • e4
    | 1, 0 => (2 * (γ - 1)) • e2
    | 2, 0 => (2 * (γ - 1)) • e3
    | 3, 0 => (2 * (γ - 1)) • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD16`. -/
@[simp] theorem bnMulD16_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD16 γ x y =
      vec4 (2 * (γ - 1) * x 0 * y 0)
        (γ * x 0 * y 1 + x 0 * y 2 + 2 * (γ - 1) * x 1 * y 0)
        (γ * x 0 * y 2 + x 0 * y 3 + 2 * (γ - 1) * x 2 * y 0)
        (γ * x 0 * y 3 + 2 * (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulD16, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD16 γ` is a compatible Balinsky–Novikov structure on `D^{16}` (Section 5, item 32). -/
theorem isCompatibleBalinskyNovikov_D16 (γ : ℝ) :
    let _ := lsaD16
    IsCompatibleBalinskyNovikov grading13 (bnMulD16 γ) :=
  isCompatibleBN13_of_apply lsaD16 (bnMulD16 γ) _ _
    (bnMulD16_apply γ) lsaD16_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-! ### Table 5: Balinsky–Novikov structures on nontrivial `3|1` Lie superalgebras (Items 33–36) -/

/-- Balinsky–Novikov multiplication on `(A_{3,1}+A)` (Section 5, item 33):
`e₂ · e₂ = γ e₁`, `e₂ · e₃ = λ e₁`, `e₃ · e₂ = (λ - 1) e₁`, `e₃ · e₃ = μ e₁`, `e₄ · e₄ = e₁`. -/
def bnMulA31PlusA (lam μ γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 1, 1 => γ • e1
    | 1, 2 => lam • e1
    | 2, 1 => (lam - 1) • e1
    | 2, 2 => μ • e1
    | 3, 3 => e1
    | _, _ => 0

/-- Coordinate evaluation of `bnMulA31PlusA`. -/
@[simp] theorem bnMulA31PlusA_apply (lam μ γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulA31PlusA lam μ γ x y =
      vec4 (γ * x 1 * y 1 + lam * x 1 * y 2 + (lam - 1) * x 2 * y 1 +
        μ * x 2 * y 2 + x 3 * y 3) 0 0 0 := by
  funext k; simp only [bnMulA31PlusA, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulA31PlusA lam μ γ` is a compatible Balinsky–Novikov structure on `(A_{3,1}+A)`
(Section 5, item 33). -/
theorem isCompatibleBalinskyNovikov_A31PlusA (lam μ γ : ℝ) :
    let _ := lsaA31PlusA
    IsCompatibleBalinskyNovikov grading31 (bnMulA31PlusA lam μ γ) :=
  isCompatibleBN31_of_apply lsaA31PlusA (bnMulA31PlusA lam μ γ) _ _
    (bnMulA31PlusA_apply lam μ γ) lsaA31PlusA_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^3_{p,-1/2})` (Section 5, item 34):
`e₁ · e₁ = γ e₂ + λ e₃`, `e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = (1/2) e₄`,
`e₄ · e₄ = e₂`. -/
def bnMulD3PMinusHalf (p lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e2 + lam • e3
    | 0, 1 => e2
    | 0, 2 => p • e3
    | 0, 3 => (1 / 2 : ℝ) • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD3PMinusHalf`. -/
@[simp] theorem bnMulD3PMinusHalf_apply (p lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD3PMinusHalf p lam γ x y =
      vec4 0 (γ * x 0 * y 0 + x 0 * y 1 + x 3 * y 3)
        (lam * x 0 * y 0 + p * x 0 * y 2) ((1 / 2) * x 0 * y 3) := by
  funext k; simp only [bnMulD3PMinusHalf, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD3PMinusHalf p lam γ` is a compatible Balinsky–Novikov structure on `(D^3_{p,-1/2})`
(Section 5, item 34). -/
theorem isCompatibleBalinskyNovikov_D3PMinusHalf (p lam γ : ℝ) :
    let _ := lsaD3PMinusHalf p
    IsCompatibleBalinskyNovikov grading31 (bnMulD3PMinusHalf p lam γ) :=
  isCompatibleBN31_of_apply (lsaD3PMinusHalf p) (bnMulD3PMinusHalf p lam γ) _ _
    (bnMulD3PMinusHalf_apply p lam γ) (lsaD3PMinusHalf_bracket_apply p) fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^2_{-1/2})^1` (Section 5, item 35):
`e₁ · e₁ = γ e₂ + λ e₃`, `e₁ · e₂ = e₂`, `e₁ · e₃ = e₂ + e₃`, `e₁ · e₄ = (1/2) e₄`,
`e₄ · e₄ = e₂`. -/
def bnMulD2MinusHalf1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e2 + lam • e3
    | 0, 1 => e2
    | 0, 2 => e2 + e3
    | 0, 3 => (1 / 2 : ℝ) • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD2MinusHalf1`. -/
@[simp] theorem bnMulD2MinusHalf1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD2MinusHalf1 lam γ x y =
      vec4 0 (γ * x 0 * y 0 + x 0 * y 1 + x 0 * y 2 + x 3 * y 3)
        (lam * x 0 * y 0 + x 0 * y 2) ((1 / 2) * x 0 * y 3) := by
  funext k; simp only [bnMulD2MinusHalf1, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD2MinusHalf1 lam γ` is a compatible Balinsky–Novikov structure on `(D^2_{-1/2})^1`
(Section 5, item 35). -/
theorem isCompatibleBalinskyNovikov_D2MinusHalf1 (lam γ : ℝ) :
    let _ := lsaD2MinusHalf1
    IsCompatibleBalinskyNovikov grading31 (bnMulD2MinusHalf1 lam γ) :=
  isCompatibleBN31_of_apply lsaD2MinusHalf1 (bnMulD2MinusHalf1 lam γ) _ _
    (bnMulD2MinusHalf1_apply lam γ) lsaD2MinusHalf1_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^2_{-1/2})^2` (Section 5, item 36):
`e₁ · e₁ = γ e₂ + λ e₃`, `e₁ · e₂ = e₂`, `e₁ · e₃ = -e₂ + e₃`, `e₁ · e₄ = (1/2) e₄`,
`e₄ · e₄ = e₂`. -/
def bnMulD2MinusHalf2 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e2 + lam • e3
    | 0, 1 => e2
    | 0, 2 => -e2 + e3
    | 0, 3 => (1 / 2 : ℝ) • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD2MinusHalf2`. -/
@[simp] theorem bnMulD2MinusHalf2_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD2MinusHalf2 lam γ x y =
      vec4 0 (γ * x 0 * y 0 + x 0 * y 1 - x 0 * y 2 + x 3 * y 3)
        (lam * x 0 * y 0 + x 0 * y 2) ((1 / 2) * x 0 * y 3) := by
  funext k; simp only [bnMulD2MinusHalf2, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD2MinusHalf2 lam γ` is a compatible Balinsky–Novikov structure on `(D^2_{-1/2})^2`
(Section 5, item 36). -/
theorem isCompatibleBalinskyNovikov_D2MinusHalf2 (lam γ : ℝ) :
    let _ := lsaD2MinusHalf2
    IsCompatibleBalinskyNovikov grading31 (bnMulD2MinusHalf2 lam γ) :=
  isCompatibleBN31_of_apply lsaD2MinusHalf2 (bnMulD2MinusHalf2 lam γ) _ _
    (bnMulD2MinusHalf2_apply lam γ) lsaD2MinusHalf2_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-! ### Table 6: Balinsky–Novikov structures on nontrivial `1|3` Lie superalgebras (Items 37–38) -/

/-- Balinsky–Novikov multiplication on `(A_{1,1}+3A)^1` (Section 5, item 37):
`e₂ · e₂ = e₁`, `e₃ · e₃ = e₁`, `e₄ · e₄ = e₁`. -/
def bnMulA11Plus3A1 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 1, 1 => e1
    | 2, 2 => e1
    | 3, 3 => e1
    | _, _ => 0

/-- Coordinate evaluation of `bnMulA11Plus3A1`. -/
@[simp] theorem bnMulA11Plus3A1_apply (x y : Fin 4 → ℝ) :
    bnMulA11Plus3A1 x y = vec4 (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) 0 0 0 := by
  funext k; simp only [bnMulA11Plus3A1, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulA11Plus3A1` is a compatible Balinsky–Novikov structure on `(A_{1,1}+3A)^1`
(Section 5, item 37). -/
theorem isCompatibleBalinskyNovikov_A11Plus3A1 :
    let _ := lsaA11Plus3A1
    IsCompatibleBalinskyNovikov grading13 bnMulA11Plus3A1 :=
  isCompatibleBN13_of_apply lsaA11Plus3A1 bnMulA11Plus3A1 _ _
    bnMulA11Plus3A1_apply lsaA11Plus3A1_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(A_{1,1}+3A)^2` (Section 5, item 38):
`e₂ · e₂ = e₁`, `e₃ · e₃ = e₁`, `e₄ · e₄ = -e₁`. -/
def bnMulA11Plus3A2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 1, 1 => e1
    | 2, 2 => e1
    | 3, 3 => -e1
    | _, _ => 0

/-- Coordinate evaluation of `bnMulA11Plus3A2`. -/
@[simp] theorem bnMulA11Plus3A2_apply (x y : Fin 4 → ℝ) :
    bnMulA11Plus3A2 x y = vec4 (x 1 * y 1 + x 2 * y 2 - x 3 * y 3) 0 0 0 := by
  funext k; simp only [bnMulA11Plus3A2, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulA11Plus3A2` is a compatible Balinsky–Novikov structure on `(A_{1,1}+3A)^2`
(Section 5, item 38). -/
theorem isCompatibleBalinskyNovikov_A11Plus3A2 :
    let _ := lsaA11Plus3A2
    IsCompatibleBalinskyNovikov grading13 bnMulA11Plus3A2 :=
  isCompatibleBN13_of_apply lsaA11Plus3A2 bnMulA11Plus3A2 _ _
    bnMulA11Plus3A2_apply lsaA11Plus3A2_bracket_apply fun _ _ _ _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

end Papers.arxiv_2410_01520
