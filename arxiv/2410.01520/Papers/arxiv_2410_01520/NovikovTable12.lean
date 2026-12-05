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

public import Papers.arxiv_2410_01520.BackhouseTable12
public import PaperLib.Algebra.Superalgebra.LeftSymmetric

/-!
# Section 5 LSSA and Novikov Structures on `2|2` Lie Superalgebras (Tables 1 and 2)

This module formalizes the explicit left-symmetric superalgebra (LSSA) and Novikov structures from
Section 5 (items 1–23) of Bouarroudj–Radu for all 23 families of four-dimensional real Lie
superalgebras of superdimension `2|2` (Tables 1 and 2), together with the explicit nonzero
associators of `D^5` and the two non-existence claims showing that neither `(D^{10}_0)^1` nor
`(D^{10}_0)^2` admits a compatible Novikov structure. All results are proved under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Private coordinate helpers for `2|2` LSSA and Novikov structures -/

private theorem koszulSign_zsmul_real12 (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem zmod2_one_add_one12 : (1 : ZMod 2) + 1 = 0 := by decide

private def mkBilin4 (M : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hLR : ∀ a b u₁ u₂ v k,
      M (a • u₁ + b • u₂) v k = a * M u₁ v k + b * M u₂ v k ∧
      M v (a • u₁ + b • u₂) k = a * M v u₁ k + b * M v u₂ k) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ M
    (fun x₁ x₂ y ↦ funext fun k ↦ by simpa using (hLR 1 1 x₁ x₂ y k).1)
    (fun r x y ↦ funext fun k ↦ by simpa using (hLR r 0 x 0 y k).1)
    (fun x y₁ y₂ ↦ funext fun k ↦ by simpa using (hLR 1 1 y₁ y₂ x k).2)
    (fun r x y ↦ funext fun k ↦ by simpa using (hLR r 0 y 0 x k).2)

private theorem isCompatibleLSSA_of_coord22 (L : LieSuperalgebra ℝ grading22)
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hall : ∀ (i j : ZMod 2) (x y z : Fin 4 → ℝ),
      x ∈ grading22 i → y ∈ grading22 j → ∀ k : Fin 4,
        (par22 k ≠ i + j → mul x y k = 0) ∧
        mul x y k - ((koszulSign i j : ℤ) : ℝ) * mul y x k = L.bracket x y k ∧
        mul (mul x y) z k - mul x (mul y z) k =
          ((koszulSign i j : ℤ) : ℝ) * (mul (mul y x) z k - mul y (mul x z) k)) :
    let _ := L
    IsCompatibleLSSA grading22 mul := by
  let _ := L
  rw [isCompatibleLSSA_iff, isLeftSymmetricSuper_iff]
  refine ⟨⟨fun {i j x y} hx hy ↦ mem_coordGrading_iff.mpr fun k hk ↦
      (hall i j x y 0 hx hy k).1 (by simpa using hk),
    fun i j x y z hx hy ↦ funext fun k ↦ ?_⟩, ?_⟩
  · change mul (mul x y) z k - mul x (mul y z) k =
      koszulSign i j • (mul (mul y x) z k - mul y (mul x z) k)
    rw [koszulSign_zsmul_real12]
    exact (hall i j x y z hx hy k).2.2
  · refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    have hx := proj_zero_add_proj_one grading22 x
    have hy := proj_zero_add_proj_one grading22 y
    have hhom : ∀ (i j : ZMod 2) (u v : Fin 4 → ℝ),
        u ∈ grading22 i → v ∈ grading22 j →
        unnormSuperComm grading22 mul u v = L.bracket u v := fun i j u v hu hv ↦ by
      rw [unnormSuperComm_apply_of_mem grading22 mul hu hv]
      funext m
      change mul u v m - koszulSign i j • mul v u m = L.bracket u v m
      rw [koszulSign_zsmul_real12]
      exact (hall i j u v 0 hu hv m).2.1
    rw [← hx, ← hy]
    simp only [map_add, LinearMap.add_apply,
      hhom 0 0 _ _ (proj_mem grading22 0 x) (proj_mem grading22 0 y),
      hhom 0 1 _ _ (proj_mem grading22 0 x) (proj_mem grading22 1 y),
      hhom 1 0 _ _ (proj_mem grading22 1 x) (proj_mem grading22 0 y),
      hhom 1 1 _ _ (proj_mem grading22 1 x) (proj_mem grading22 1 y)]

private theorem isCompatibleNovikov_of_coord22 (L : LieSuperalgebra ℝ grading22)
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hall : ∀ (i j : ZMod 2) (x y z : Fin 4 → ℝ),
      x ∈ grading22 i → y ∈ grading22 j → ∀ k : Fin 4,
        (par22 k ≠ i + j → mul x y k = 0) ∧
        mul x y k - ((koszulSign i j : ℤ) : ℝ) * mul y x k = L.bracket x y k ∧
        mul (mul x y) z k - mul x (mul y z) k =
          ((koszulSign i j : ℤ) : ℝ) * (mul (mul y x) z k - mul y (mul x z) k) ∧
        mul (mul z x) y k = ((koszulSign i j : ℤ) : ℝ) * mul (mul z y) x k) :
    let _ := L
    IsCompatibleNovikov grading22 mul := by
  let _ := L
  have hl := isCompatibleLSSA_of_coord22 L mul fun i j x y z hx hy k ↦
    ⟨(hall i j x y z hx hy k).1, (hall i j x y z hx hy k).2.1, (hall i j x y z hx hy k).2.2.1⟩
  rw [isCompatibleNovikov_iff, isNovikovSuper_iff, isRightSuperCommMul_iff]
  refine ⟨⟨hl.isLeftSymmetricSuper, fun i j z x y hx hy ↦ funext fun k ↦ ?_⟩,
    hl.unnormSuperComm_eq_bracket⟩
  change mul (mul z x) y k = koszulSign i j • mul (mul z y) x k
  rw [koszulSign_zsmul_real12]
  exact (hall i j x y z hx hy k).2.2.2

/-! ### 1. `D^5` -/

/-- Compatible Novikov product on `D^5` (Section 5, item 1):
`e₁ · e₃ = e₃`, `e₁ · e₄ = e₄`, `e₂ · e₄ = e₃`. -/
def novMulD5 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4 (fun x y ↦ vec4 0 0 (x 0 * y 2 + x 1 * y 3) (x 0 * y 3)) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD5`. -/
@[simp] theorem novMulD5_apply (x y : Fin 4 → ℝ) :
    novMulD5 x y = vec4 0 0 (x 0 * y 2 + x 1 * y 3) (x 0 * y 3) := by rfl

/-- `novMulD5` is a compatible Novikov structure on `lsaD5` (`D^5`). -/
theorem isCompatibleNovikov_novMulD5 :
    let _ := lsaD5
    IsCompatibleNovikov grading22 novMulD5 :=
  isCompatibleNovikov_of_coord22 lsaD5 novMulD5 fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD5_apply, lsaD5_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero, zmod2_one_add_one12,
        coe_koszulSign] <;> grind

/-- Explicit nonzero basis associators of `novMulD5` (`D^5`, Section 5, item 1):
`(e₁, e₁, e₄) = -e₄`, `(e₂, e₁, e₄) = -e₃`, `(e₁, e₁, e₃) = -e₃`, `(e₁, e₂, e₄) = -e₃`. -/
theorem novMulD5_associators :
    LinearMap.mulAssociator novMulD5 e1 e1 e4 = -e4 ∧
    LinearMap.mulAssociator novMulD5 e2 e1 e4 = -e3 ∧
    LinearMap.mulAssociator novMulD5 e1 e1 e3 = -e3 ∧
    LinearMap.mulAssociator novMulD5 e1 e2 e4 = -e3 := by
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;>
    (simp only [LinearMap.mulAssociator_apply, novMulD5_apply]
     rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
       simp only [sub4_apply, neg4_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
         e1_apply, e2_apply, e3_apply, e4_apply] <;> norm_num)

/-! ### 2. `D^6` -/

/-- Compatible Novikov product on `D^6` (Section 5, item 2):
`e₁ · e₃ = e₃`, `e₁ · e₄ = e₄`, `e₂ · e₃ = -e₄`, `e₂ · e₄ = e₃`. -/
def novMulD6 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4 (fun x y ↦ vec4 0 0 (x 0 * y 2 + x 1 * y 3) (x 0 * y 3 - x 1 * y 2))
    fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD6`. -/
@[simp] theorem novMulD6_apply (x y : Fin 4 → ℝ) :
    novMulD6 x y = vec4 0 0 (x 0 * y 2 + x 1 * y 3) (x 0 * y 3 - x 1 * y 2) := by rfl

/-- `novMulD6` is a compatible Novikov structure on `lsaD6` (`D^6`). -/
theorem isCompatibleNovikov_novMulD6 :
    let _ := lsaD6
    IsCompatibleNovikov grading22 novMulD6 :=
  isCompatibleNovikov_of_coord22 lsaD6 novMulD6 fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD6_apply, lsaD6_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero, zmod2_one_add_one12,
        coe_koszulSign] <;> grind

/-! ### 3. `D^7_{pq}` -/

/-- Compatible Novikov product on `D^7_{pq}` (Section 5, item 3):
`e₁ · e₁ = γ e₂`, `e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = q e₄`. -/
def novMulD7 (p q γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4 (fun x y ↦ vec4 0 (γ * (x 0 * y 0) + x 0 * y 1) (p * (x 0 * y 2)) (q * (x 0 * y 3)))
    fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD7 p q γ`. -/
@[simp] theorem novMulD7_apply (p q γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD7 p q γ x y =
      vec4 0 (γ * (x 0 * y 0) + x 0 * y 1) (p * (x 0 * y 2)) (q * (x 0 * y 3)) := by rfl

/-- `novMulD7 p q γ` is a compatible Novikov structure on `lsaD7 p q` (`D^7_{pq}`). -/
theorem isCompatibleNovikov_novMulD7 (p q γ : ℝ) :
    let _ := lsaD7 p q
    IsCompatibleNovikov grading22 (novMulD7 p q γ) :=
  isCompatibleNovikov_of_coord22 (lsaD7 p q) (novMulD7 p q γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD7_apply, lsaD7_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero, zmod2_one_add_one12,
        coe_koszulSign] <;> grind

/-! ### 4. `D^8_p` -/

/-- Compatible Novikov product on `D^8_p` (Section 5, item 4):
`e₁ · e₁ = γ e₂`, `e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = e₃ + p e₄`. -/
def novMulD8 (p γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4 0 (γ * (x 0 * y 0) + x 0 * y 1)
      (p * (x 0 * y 2) + x 0 * y 3) (p * (x 0 * y 3))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD8 p γ`. -/
@[simp] theorem novMulD8_apply (p γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD8 p γ x y =
      vec4 0 (γ * (x 0 * y 0) + x 0 * y 1)
        (p * (x 0 * y 2) + x 0 * y 3) (p * (x 0 * y 3)) := by rfl

/-- `novMulD8 p γ` is a compatible Novikov structure on `lsaD8 p` (`D^8_p`). -/
theorem isCompatibleNovikov_novMulD8 (p γ : ℝ) :
    let _ := lsaD8 p
    IsCompatibleNovikov grading22 (novMulD8 p γ) :=
  isCompatibleNovikov_of_coord22 (lsaD8 p) (novMulD8 p γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD8_apply, lsaD8_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero, zmod2_one_add_one12,
        coe_koszulSign] <;> grind

/-! ### 5. `D^9_{pq}` -/

/-- Compatible Novikov product on `D^9_{pq}` (Section 5, item 5). -/
def novMulD9 (p q γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (γ * (x 0 * y 0))
      ((1 + γ) * (x 0 * y 1) + γ * (x 1 * y 0))
      ((p + γ) * (x 0 * y 2) + q * (x 0 * y 3) + γ * (x 2 * y 0))
      (-q * (x 0 * y 2) + (p + γ) * (x 0 * y 3) + γ * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD9 p q γ`. -/
@[simp] theorem novMulD9_apply (p q γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD9 p q γ x y =
      vec4 (γ * (x 0 * y 0))
        ((1 + γ) * (x 0 * y 1) + γ * (x 1 * y 0))
        ((p + γ) * (x 0 * y 2) + q * (x 0 * y 3) + γ * (x 2 * y 0))
        (-q * (x 0 * y 2) + (p + γ) * (x 0 * y 3) + γ * (x 3 * y 0)) := by rfl

/-- `novMulD9 p q γ` is a compatible Novikov structure on `lsaD9 p q` (`D^9_{pq}`). -/
theorem isCompatibleNovikov_novMulD9 (p q γ : ℝ) :
    let _ := lsaD9 p q
    IsCompatibleNovikov grading22 (novMulD9 p q γ) :=
  isCompatibleNovikov_of_coord22 (lsaD9 p q) (novMulD9 p q γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD9_apply, lsaD9_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero, zmod2_one_add_one12,
        coe_koszulSign] <;> grind

/-! ### 6. `D^{10}_q` -/

/-- Compatible Novikov product on `D^{10}_q` (Section 5, item 6). -/
def novMulD10 (q γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-q * (x 0 * y 0))
      (γ * (q - 1) * (x 0 * y 0) + (1 - q) * (x 0 * y 1) - q * (x 1 * y 0))
      (x 0 * y 2 + γ * (x 0 * y 3) - q * (x 2 * y 0) + γ * (x 3 * y 0) - x 3 * y 1)
      (-q * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD10 q γ`. -/
@[simp] theorem novMulD10_apply (q γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD10 q γ x y =
      vec4 (-q * (x 0 * y 0))
        (γ * (q - 1) * (x 0 * y 0) + (1 - q) * (x 0 * y 1) - q * (x 1 * y 0))
        (x 0 * y 2 + γ * (x 0 * y 3) - q * (x 2 * y 0) + γ * (x 3 * y 0) - x 3 * y 1)
        (-q * (x 3 * y 0)) := by rfl

/-- `novMulD10 q γ` is a compatible Novikov structure on `lsaD10 q` (`D^{10}_q`). -/
theorem isCompatibleNovikov_novMulD10 (q γ : ℝ) :
    let _ := lsaD10 q
    IsCompatibleNovikov grading22 (novMulD10 q γ) :=
  isCompatibleNovikov_of_coord22 (lsaD10 q) (novMulD10 q γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD10_apply, lsaD10_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero, zmod2_one_add_one12,
        coe_koszulSign] <;> grind

/-! ### 7. `(D^7_{1/2,1/2})^1` -/

/-- Compatible Novikov product on `(D^7_{1/2,1/2})^1` (Section 5, item 7). -/
def novMulD7Half1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
        (1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) - γ * (x 3 * y 2) + (1 / 2) * (x 3 * y 3))
      (-(1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD7Half1 lam γ`. -/
@[simp] theorem novMulD7Half1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD7Half1 lam γ x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) - γ * (x 3 * y 2) + (1 / 2) * (x 3 * y 3))
        (-(1 / 2) * (x 2 * y 0)) (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD7Half1 lam γ` is a compatible Novikov structure on `lsaD7Half1`. -/
theorem isCompatibleNovikov_novMulD7Half1 (lam γ : ℝ) :
    let _ := lsaD7Half1
    IsCompatibleNovikov grading22 (novMulD7Half1 lam γ) :=
  isCompatibleNovikov_of_coord22 lsaD7Half1 (novMulD7Half1 lam γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD7Half1_apply, lsaD7Half1_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 8. `(D^7_{1/2,1/2})^2` -/

/-- Compatible Novikov product on `(D^7_{1/2,1/2})^2` (Section 5, item 8). -/
def novMulD7Half2 (lam : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
        (1 / 2) * (x 2 * y 2) - (1 / 2) * (x 3 * y 3))
      (-(1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD7Half2 lam`. -/
@[simp] theorem novMulD7Half2_apply (lam : ℝ) (x y : Fin 4 → ℝ) :
    novMulD7Half2 lam x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 2 * y 2) - (1 / 2) * (x 3 * y 3))
        (-(1 / 2) * (x 2 * y 0)) (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD7Half2 lam` is a compatible Novikov structure on `lsaD7Half2`. -/
theorem isCompatibleNovikov_novMulD7Half2 (lam : ℝ) :
    let _ := lsaD7Half2
    IsCompatibleNovikov grading22 (novMulD7Half2 lam) :=
  isCompatibleNovikov_of_coord22 lsaD7Half2 (novMulD7Half2 lam) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD7Half2_apply, lsaD7Half2_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 9. `(D^7_{1/2,1/2})^3` -/

/-- Compatible Novikov product on `(D^7_{1/2,1/2})^3` (Section 5, item 9). -/
def novMulD7Half3 (lam : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) + (1 / 2) * (x 2 * y 2))
      (-(1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD7Half3 lam`. -/
@[simp] theorem novMulD7Half3_apply (lam : ℝ) (x y : Fin 4 → ℝ) :
    novMulD7Half3 lam x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 2 * y 2))
        (-(1 / 2) * (x 2 * y 0)) (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD7Half3 lam` is a compatible Novikov structure on `lsaD7Half3`. -/
theorem isCompatibleNovikov_novMulD7Half3 (lam : ℝ) :
    let _ := lsaD7Half3
    IsCompatibleNovikov grading22 (novMulD7Half3 lam) :=
  isCompatibleNovikov_of_coord22 lsaD7Half3 (novMulD7Half3 lam) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD7Half3_apply, lsaD7Half3_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 10. `(D^7_{1-p,p})` -/

/-- Compatible Novikov product on `(D^7_{1-p,p})` (Section 5, item 10). -/
def novMulD7OneMinusP (p lam : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-p * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 - p) * (x 0 * y 1) - p * (x 1 * y 0) + x 2 * y 3)
      (-p * (x 2 * y 0))
      ((1 - 2 * p) * (x 0 * y 3) - p * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD7OneMinusP p lam`. -/
@[simp] theorem novMulD7OneMinusP_apply (p lam : ℝ) (x y : Fin 4 → ℝ) :
    novMulD7OneMinusP p lam x y =
      vec4 (-p * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 - p) * (x 0 * y 1) - p * (x 1 * y 0) + x 2 * y 3)
        (-p * (x 2 * y 0))
        ((1 - 2 * p) * (x 0 * y 3) - p * (x 3 * y 0)) := by rfl

/-- `novMulD7OneMinusP p lam` is a compatible Novikov structure on `lsaD7OneMinusP p`. -/
theorem isCompatibleNovikov_novMulD7OneMinusP (p lam : ℝ) :
    let _ := lsaD7OneMinusP p
    IsCompatibleNovikov grading22 (novMulD7OneMinusP p lam) :=
  isCompatibleNovikov_of_coord22 (lsaD7OneMinusP p) (novMulD7OneMinusP p lam)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD7OneMinusP_apply, lsaD7OneMinusP_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 11. `(D^8_{1/2})` -/

/-- Compatible Novikov product on `(D^8_{1/2})` (Section 5, item 11). -/
def novMulD8Half (lam : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) + (1 / 2) * (x 3 * y 3))
      (x 0 * y 3 - (1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD8Half lam`. -/
@[simp] theorem novMulD8Half_apply (lam : ℝ) (x y : Fin 4 → ℝ) :
    novMulD8Half lam x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 3 * y 3))
        (x 0 * y 3 - (1 / 2) * (x 2 * y 0)) (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD8Half lam` is a compatible Novikov structure on `lsaD8Half`. -/
theorem isCompatibleNovikov_novMulD8Half (lam : ℝ) :
    let _ := lsaD8Half
    IsCompatibleNovikov grading22 (novMulD8Half lam) :=
  isCompatibleNovikov_of_coord22 lsaD8Half (novMulD8Half lam) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD8Half_apply, lsaD8Half_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 12. `(D^9_{1/2,p})` -/

/-- Compatible Novikov product on `(D^9_{1/2,p})` (Section 5, item 12). -/
def novMulD9Half (p lam : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
        (1 / 2) * (x 2 * y 2) + (1 / 2) * (x 3 * y 3))
      (p * (x 0 * y 3) - (1 / 2) * (x 2 * y 0))
      (-p * (x 0 * y 2) - (1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD9Half p lam`. -/
@[simp] theorem novMulD9Half_apply (p lam : ℝ) (x y : Fin 4 → ℝ) :
    novMulD9Half p lam x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 2 * y 2) + (1 / 2) * (x 3 * y 3))
        (p * (x 0 * y 3) - (1 / 2) * (x 2 * y 0))
        (-p * (x 0 * y 2) - (1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD9Half p lam` is a compatible Novikov structure on `lsaD9Half p`. -/
theorem isCompatibleNovikov_novMulD9Half (p lam : ℝ) :
    let _ := lsaD9Half p
    IsCompatibleNovikov grading22 (novMulD9Half p lam) :=
  isCompatibleNovikov_of_coord22 (lsaD9Half p) (novMulD9Half p lam) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD9Half_apply, lsaD9Half_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 13 & 14. `(D^{10}_0)^1` and `(D^{10}_0)^2`: LSSA Structures and Novikov Non-Existence -/

private theorem no_compatible_novikov_D10Zero_aux (L : LieSuperalgebra ℝ grading22) (s : ℝ)
    (hs : s ≠ 0) (h12 : L.bracket e1 e2 = e2) (h13 : L.bracket e1 e3 = e3)
    (h14 : L.bracket e1 e4 = 0) (h44 : L.bracket e4 e4 = s • e1)
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :
    ¬ (let _ := L; IsCompatibleNovikov grading22 mul) := by
  let _ := L
  intro hnov
  have hlssa := hnov.isNovikovSuper.isLeftSymmetricSuper
  have hrc := hnov.isNovikovSuper.isRightSuperCommMul
  have hbr := hnov.isCompatibleLSSA.unnormSuperComm_eq_bracket
  have hcompat : ∀ {i j : ZMod 2} {x y : Fin 4 → ℝ},
      x ∈ grading22 i → y ∈ grading22 j →
      mul x y - koszulSign i j • mul y x = L.bracket x y := fun hx hy ↦ by
    rw [← unnormSuperComm_apply_of_mem grading22 mul hx hy, hbr]
  have hmem0 : ∀ x : Fin 4 → ℝ, x ∈ grading22 0 → x = x 0 • e1 + x 1 • e2 := fun x hx ↦ by
    have ⟨h2, h3⟩ := mem_grading22_zero_iff.mp hx
    funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [h2, h3]
  have hmem1 : ∀ x : Fin 4 → ℝ, x ∈ grading22 1 → x = x 2 • e3 + x 3 • e4 := fun x hx ↦ by
    have ⟨h0, h1⟩ := mem_grading22_one_iff.mp hx
    funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [h0, h1]
  have hmul44 : mul e4 e4 = (s / 2) • e1 := by
    have h := hcompat e4_mem_grading22 e4_mem_grading22
    rw [h44, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add] at h
    funext k
    have hk := congrFun h k
    simp only [add4_apply, smul4_apply] at hk ⊢; linarith
  have hmul14 : mul e1 e4 = 0 := by
    have h := hrc.mul_right_comm e4 e4_mem_grading22 e4_mem_grading22
    rw [hmul44, koszulSign_one_one, Units.neg_smul, one_smul, map_smul, LinearMap.smul_apply] at h
    funext k
    have hk := congrFun h k
    simp only [neg4_apply, smul4_apply, zero4_apply] at hk ⊢
    exact (mul_eq_zero.mp (by linarith : s * mul e1 e4 k = 0)).resolve_left hs
  have hmul41 : mul e4 e1 = 0 := by
    have h := hcompat e1_mem_grading22 e4_mem_grading22
    rw [h14, hmul14, koszulSign_zero_left, one_smul, zero_sub, neg_eq_zero] at h
    exact h
  have hmul11 : mul e1 e1 = 0 := by
    have h := hrc.mul_right_comm e4 e4_mem_grading22 e1_mem_grading22
    rw [hmul44, hmul41, koszulSign_zero_right, one_smul, map_zero, LinearMap.zero_apply,
      map_smul, LinearMap.smul_apply] at h
    funext k
    have hk := congrFun h k
    simp only [smul4_apply, zero4_apply] at hk ⊢
    exact (mul_eq_zero.mp (by linarith : s * mul e1 e1 k = 0)).resolve_left hs
  have h12_eq : mul e1 e2 - mul e2 e1 = e2 := by
    simpa [koszulSign_zero_left, h12] using hcompat e1_mem_grading22 e2_mem_grading22
  have h13_eq : mul e1 e3 - mul e3 e1 = e3 := by
    simpa [koszulSign_zero_left, h13] using hcompat e1_mem_grading22 e3_mem_grading22
  have hm21_1 : mul e2 e1 1 = 0 := by
    have hT := hlssa.associator_swap e1 e1_mem_grading22 e2_mem_grading22
    simp only [LinearMap.mulAssociator_apply, koszulSign_zero_left, one_smul, hmul11,
      map_zero, sub_zero] at hT
    have heq : mul e2 e1 = mul e1 (mul e2 e1) := by
      have hsub : mul (mul e1 e2 - mul e2 e1) e1 = mul e1 (mul e2 e1) := by
        rw [map_sub, LinearMap.sub_apply]; exact sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp hT)
      rwa [h12_eq] at hsub
    have h21_mem : mul e2 e1 ∈ grading22 0 := by
      simpa using hlssa.isHomogeneous e2_mem_grading22 e1_mem_grading22
    have h1_21 : mul e1 (mul e2 e1) = mul e2 e1 1 • mul e1 e2 := by
      conv_lhs => rw [hmem0 (mul e2 e1) h21_mem]
      rw [map_add, map_smul, map_smul, hmul11, smul_zero, zero_add]
    rw [h1_21] at heq
    have h12_1 : mul e1 e2 1 = mul e2 e1 1 + 1 := by
      have hk := congrFun h12_eq 1
      simp only [sub4_apply, e2_apply, ↓reduceIte] at hk; linarith
    have hk := congrFun heq 1
    simp only [smul4_apply, h12_1] at hk
    exact sq_eq_zero_iff.mp (by nlinarith : (mul e2 e1 1) ^ 2 = 0)
  have hm31_2 : mul e3 e1 2 = 0 := by
    have hT := hlssa.associator_swap e1 e1_mem_grading22 e3_mem_grading22
    simp only [LinearMap.mulAssociator_apply, koszulSign_zero_left, one_smul, hmul11,
      map_zero, sub_zero] at hT
    have heq : mul e3 e1 = mul e1 (mul e3 e1) := by
      have hsub : mul (mul e1 e3 - mul e3 e1) e1 = mul e1 (mul e3 e1) := by
        rw [map_sub, LinearMap.sub_apply]; exact sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp hT)
      rwa [h13_eq] at hsub
    have h31_mem : mul e3 e1 ∈ grading22 1 := by
      simpa using hlssa.isHomogeneous e3_mem_grading22 e1_mem_grading22
    have h1_31 : mul e1 (mul e3 e1) = mul e3 e1 2 • mul e1 e3 := by
      conv_lhs => rw [hmem1 (mul e3 e1) h31_mem]
      rw [map_add, map_smul, map_smul, hmul14, smul_zero, add_zero]
    rw [h1_31] at heq
    have h13_2 : mul e1 e3 2 = mul e3 e1 2 + 1 := by
      have hk := congrFun h13_eq 2
      simp only [sub4_apply, e3_apply, ↓reduceIte] at hk; linarith
    have hk := congrFun heq 2
    simp only [smul4_apply, h13_2] at hk
    exact sq_eq_zero_iff.mp (by nlinarith : (mul e3 e1 2) ^ 2 = 0)
  have hmul24 : mul e2 e4 = 0 := by
    have hN := hrc.mul_right_comm e1 e2_mem_grading22 e4_mem_grading22
    rw [hmul14, koszulSign_zero_left, one_smul, map_zero, LinearMap.zero_apply] at hN
    have h12_mem : mul e1 e2 ∈ grading22 0 := by
      simpa using hlssa.isHomogeneous e1_mem_grading22 e2_mem_grading22
    have h12_1 : mul e1 e2 1 = 1 := by
      have hk := congrFun h12_eq 1
      simp only [sub4_apply, e2_apply, ↓reduceIte, hm21_1, sub_zero] at hk; exact hk
    have h12_exp := hmem0 (mul e1 e2) h12_mem
    rw [h12_1, one_smul] at h12_exp
    rw [h12_exp, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hmul14,
      smul_zero, zero_add] at hN
    exact hN
  have hN34 := hrc.mul_right_comm e4 e3_mem_grading22 e4_mem_grading22
  rw [hmul44, koszulSign_one_one, Units.neg_smul, one_smul, map_smul, LinearMap.smul_apply] at hN34
  have h43_mem : mul e4 e3 ∈ grading22 0 := by
    simpa [zmod2_one_add_one12] using hlssa.isHomogeneous e4_mem_grading22 e3_mem_grading22
  have h43_4 : mul (mul e4 e3) e4 = 0 := by
    rw [hmem0 (mul e4 e3) h43_mem, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, hmul14, hmul24, smul_zero, smul_zero, add_zero]
  rw [h43_4] at hN34
  have h13_2 : mul e1 e3 2 = 1 := by
    have hk := congrFun h13_eq 2
    simp only [sub4_apply, e3_apply, ↓reduceIte, hm31_2, sub_zero] at hk; exact hk
  have hk := congrFun hN34 2
  simp only [zero4_apply, neg4_apply, smul4_apply, h13_2, mul_one] at hk
  exact hs (by linarith)

/-- Compatible LSSA product on `(D^{10}_0)^1` (Section 5, item 13). -/
def lssaMulD10Zero1 (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(x 0 * y 0) + (1 / 2) * (x 3 * y 3))
      (-(x 1 * y 0) - (1 / 2) * (x 2 * y 3))
      ((1 + γ) * (x 1 * y 3) - x 2 * y 0 + γ * (x 3 * y 1))
      (-(x 0 * y 3) - x 3 * y 0)) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `lssaMulD10Zero1 γ`. -/
@[simp] theorem lssaMulD10Zero1_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    lssaMulD10Zero1 γ x y =
      vec4 (-(x 0 * y 0) + (1 / 2) * (x 3 * y 3))
        (-(x 1 * y 0) - (1 / 2) * (x 2 * y 3))
        ((1 + γ) * (x 1 * y 3) - x 2 * y 0 + γ * (x 3 * y 1))
        (-(x 0 * y 3) - x 3 * y 0) := by rfl

/-- `lssaMulD10Zero1 γ` is a compatible LSSA structure on `lsaD10Zero1` (`(D^{10}_0)^1`). -/
theorem isCompatibleLSSA_lssaMulD10Zero1 (γ : ℝ) :
    let _ := lsaD10Zero1
    IsCompatibleLSSA grading22 (lssaMulD10Zero1 γ) :=
  isCompatibleLSSA_of_coord22 lsaD10Zero1 (lssaMulD10Zero1 γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [lssaMulD10Zero1_apply, lsaD10Zero1_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-- **Claim (Section 5, item 13)**: `(D^{10}_0)^1` admits no compatible Novikov structure. -/
theorem no_compatible_novikov_D10Zero1
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :
    ¬ (let _ := lsaD10Zero1; IsCompatibleNovikov grading22 mul) :=
  no_compatible_novikov_D10Zero_aux lsaD10Zero1 1 one_ne_zero
    (funext fun k ↦ by
      rw [lsaD10Zero1_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    (funext fun k ↦ by
      rw [lsaD10Zero1_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    (funext fun k ↦ by
      rw [lsaD10Zero1_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    (funext fun k ↦ by
      rw [lsaD10Zero1_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    mul

/-- Compatible LSSA product on `(D^{10}_0)^2` (Section 5, item 14). -/
def lssaMulD10Zero2 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(x 0 * y 0) - (1 / 2) * (x 3 * y 3))
      (-2 * lam * γ * (x 0 * y 0) - x 1 * y 0 + (1 / 2) * (1 - 2 * lam) * (x 2 * y 3) +
        lam * (x 3 * y 2))
      (γ * (x 0 * y 3) + x 1 * y 3 - x 2 * y 0 + γ * (x 3 * y 0))
      (-(x 0 * y 3) - x 3 * y 0)) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `lssaMulD10Zero2 lam γ`. -/
@[simp] theorem lssaMulD10Zero2_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    lssaMulD10Zero2 lam γ x y =
      vec4 (-(x 0 * y 0) - (1 / 2) * (x 3 * y 3))
        (-2 * lam * γ * (x 0 * y 0) - x 1 * y 0 + (1 / 2) * (1 - 2 * lam) * (x 2 * y 3) +
          lam * (x 3 * y 2))
        (γ * (x 0 * y 3) + x 1 * y 3 - x 2 * y 0 + γ * (x 3 * y 0))
        (-(x 0 * y 3) - x 3 * y 0) := by rfl

/-- `lssaMulD10Zero2 lam γ` is a compatible LSSA structure on `lsaD10Zero2` (`(D^{10}_0)^2`). -/
theorem isCompatibleLSSA_lssaMulD10Zero2 (lam γ : ℝ) :
    let _ := lsaD10Zero2
    IsCompatibleLSSA grading22 (lssaMulD10Zero2 lam γ) :=
  isCompatibleLSSA_of_coord22 lsaD10Zero2 (lssaMulD10Zero2 lam γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [lssaMulD10Zero2_apply, lsaD10Zero2_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-- **Claim (Section 5, item 14)**: `(D^{10}_0)^2` admits no compatible Novikov structure. -/
theorem no_compatible_novikov_D10Zero2
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :
    ¬ (let _ := lsaD10Zero2; IsCompatibleNovikov grading22 mul) :=
  no_compatible_novikov_D10Zero_aux lsaD10Zero2 (-1) (by norm_num)
    (funext fun k ↦ by
      rw [lsaD10Zero2_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    (funext fun k ↦ by
      rw [lsaD10Zero2_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    (funext fun k ↦ by
      rw [lsaD10Zero2_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    (funext fun k ↦ by
      rw [lsaD10Zero2_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp)
    mul

/-! ### 15. `(2A_{1,1}+2A)^1` -/

/-- Compatible Novikov product on `(2A_{1,1}+2A)^1` (Section 5, item 15). -/
def novMul2A11Plus2A1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      ((1 / 2) * (x 2 * y 2) + lam * (x 2 * y 3) - lam * (x 3 * y 2))
      (γ * (x 2 * y 3) - γ * (x 3 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMul2A11Plus2A1 lam γ`. -/
@[simp] theorem novMul2A11Plus2A1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMul2A11Plus2A1 lam γ x y =
      vec4 ((1 / 2) * (x 2 * y 2) + lam * (x 2 * y 3) - lam * (x 3 * y 2))
        (γ * (x 2 * y 3) - γ * (x 3 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0 := by rfl

/-- `novMul2A11Plus2A1 lam γ` is a compatible Novikov structure on `lsa2A11Plus2A1`. -/
theorem isCompatibleNovikov_novMul2A11Plus2A1 (lam γ : ℝ) :
    let _ := lsa2A11Plus2A1
    IsCompatibleNovikov grading22 (novMul2A11Plus2A1 lam γ) :=
  isCompatibleNovikov_of_coord22 lsa2A11Plus2A1 (novMul2A11Plus2A1 lam γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMul2A11Plus2A1_apply, lsa2A11Plus2A1_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 16. `(2A_{1,1}+2A)^2` -/

/-- Compatible Novikov product on `(2A_{1,1}+2A)^2` (Section 5, item 16). -/
def novMul2A11Plus2A2 (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      ((1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) + (1 - γ) * (x 3 * y 2))
      ((1 / 2) * (x 3 * y 3)) 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMul2A11Plus2A2 γ`. -/
@[simp] theorem novMul2A11Plus2A2_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    novMul2A11Plus2A2 γ x y =
      vec4 ((1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) + (1 - γ) * (x 3 * y 2))
        ((1 / 2) * (x 3 * y 3)) 0 0 := by rfl

/-- `novMul2A11Plus2A2 γ` is a compatible Novikov structure on `lsa2A11Plus2A2`. -/
theorem isCompatibleNovikov_novMul2A11Plus2A2 (γ : ℝ) :
    let _ := lsa2A11Plus2A2
    IsCompatibleNovikov grading22 (novMul2A11Plus2A2 γ) :=
  isCompatibleNovikov_of_coord22 lsa2A11Plus2A2 (novMul2A11Plus2A2 γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMul2A11Plus2A2_apply, lsa2A11Plus2A2_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 17. `(2A_{1,1}+2A)^3_p` -/

/-- Compatible Novikov product on `(2A_{1,1}+2A)^3_p` (Section 5, item 17). -/
def novMul2A11Plus2A3 (p γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      ((1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) + (p - γ) * (x 3 * y 2))
      (p * (x 3 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMul2A11Plus2A3 p γ`. -/
@[simp] theorem novMul2A11Plus2A3_apply (p γ : ℝ) (x y : Fin 4 → ℝ) :
    novMul2A11Plus2A3 p γ x y =
      vec4 ((1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) + (p - γ) * (x 3 * y 2))
        (p * (x 3 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0 := by rfl

/-- `novMul2A11Plus2A3 p γ` is a compatible Novikov structure on `lsa2A11Plus2A3 p`. -/
theorem isCompatibleNovikov_novMul2A11Plus2A3 (p γ : ℝ) :
    let _ := lsa2A11Plus2A3 p
    IsCompatibleNovikov grading22 (novMul2A11Plus2A3 p γ) :=
  isCompatibleNovikov_of_coord22 (lsa2A11Plus2A3 p) (novMul2A11Plus2A3 p γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMul2A11Plus2A3_apply, lsa2A11Plus2A3_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 18. `(2A_{1,1}+2A)^4_p` -/

/-- Compatible Novikov product on `(2A_{1,1}+2A)^4_p` (Section 5, item 18). -/
def novMul2A11Plus2A4 (p γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      ((1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) + (p - γ) * (x 3 * y 2))
      (-p * (x 3 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMul2A11Plus2A4 p γ`. -/
@[simp] theorem novMul2A11Plus2A4_apply (p γ : ℝ) (x y : Fin 4 → ℝ) :
    novMul2A11Plus2A4 p γ x y =
      vec4 ((1 / 2) * (x 2 * y 2) + γ * (x 2 * y 3) + (p - γ) * (x 3 * y 2))
        (-p * (x 3 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0 := by rfl

/-- `novMul2A11Plus2A4 p γ` is a compatible Novikov structure on `lsa2A11Plus2A4 p`. -/
theorem isCompatibleNovikov_novMul2A11Plus2A4 (p γ : ℝ) :
    let _ := lsa2A11Plus2A4 p
    IsCompatibleNovikov grading22 (novMul2A11Plus2A4 p γ) :=
  isCompatibleNovikov_of_coord22 (lsa2A11Plus2A4 p) (novMul2A11Plus2A4 p γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMul2A11Plus2A4_apply, lsa2A11Plus2A4_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 19. `(C^1_1+A)` -/

/-- Compatible Novikov product on `(C^1_1+A)` (Section 5, item 19). -/
def novMulC1OnePlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (lam * (x 0 * y 0))
      (γ * (x 0 * y 0) + (1 + lam) * (x 0 * y 1) + lam * (x 1 * y 0) -
        lam * (x 2 * y 3) + (1 + lam) * (x 3 * y 2))
      ((1 + lam) * (x 0 * y 2) + lam * (x 2 * y 0))
      (lam * (x 0 * y 3) + lam * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulC1OnePlusA lam γ`. -/
@[simp] theorem novMulC1OnePlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulC1OnePlusA lam γ x y =
      vec4 (lam * (x 0 * y 0))
        (γ * (x 0 * y 0) + (1 + lam) * (x 0 * y 1) + lam * (x 1 * y 0) -
          lam * (x 2 * y 3) + (1 + lam) * (x 3 * y 2))
        ((1 + lam) * (x 0 * y 2) + lam * (x 2 * y 0))
        (lam * (x 0 * y 3) + lam * (x 3 * y 0)) := by rfl

/-- `novMulC1OnePlusA lam γ` is a compatible Novikov structure on `lsaC1OnePlusA`. -/
theorem isCompatibleNovikov_novMulC1OnePlusA (lam γ : ℝ) :
    let _ := lsaC1OnePlusA
    IsCompatibleNovikov grading22 (novMulC1OnePlusA lam γ) :=
  isCompatibleNovikov_of_coord22 lsaC1OnePlusA (novMulC1OnePlusA lam γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulC1OnePlusA_apply, lsaC1OnePlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 20. `(C^1_{1/2}+A)` -/

/-- Compatible Novikov product on `(C^1_{1/2}+A)` (Section 5, item 20). -/
def novMulC1HalfPlusA (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (γ * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) + (1 / 2) * (x 2 * y 2))
      (-(1 / 2) * (x 2 * y 0)) 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulC1HalfPlusA γ`. -/
@[simp] theorem novMulC1HalfPlusA_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulC1HalfPlusA γ x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (γ * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 2 * y 2))
        (-(1 / 2) * (x 2 * y 0)) 0 := by rfl

/-- `novMulC1HalfPlusA γ` is a compatible Novikov structure on `lsaC1HalfPlusA`. -/
theorem isCompatibleNovikov_novMulC1HalfPlusA (γ : ℝ) :
    let _ := lsaC1HalfPlusA
    IsCompatibleNovikov grading22 (novMulC1HalfPlusA γ) :=
  isCompatibleNovikov_of_coord22 lsaC1HalfPlusA (novMulC1HalfPlusA γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulC1HalfPlusA_apply, lsaC1HalfPlusA_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 21. `(C^2_{-1}+A)` -/

/-- Compatible Novikov product on `(C^2_{-1}+A)` (Section 5, item 21). -/
def novMulC2Neg1PlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      ((2 * lam - 1) * (x 0 * y 0))
      (γ * (x 0 * y 0) + (2 * lam - 1) * (x 0 * y 1) + (2 * lam - 1) * (x 1 * y 0) +
        (1 - lam) * (x 2 * y 3) + lam * (x 3 * y 2))
      (2 * lam * (x 0 * y 2) + (2 * lam - 1) * (x 2 * y 0))
      (2 * (lam - 1) * (x 0 * y 3) + (2 * lam - 1) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulC2Neg1PlusA lam γ`. -/
@[simp] theorem novMulC2Neg1PlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulC2Neg1PlusA lam γ x y =
      vec4 ((2 * lam - 1) * (x 0 * y 0))
        (γ * (x 0 * y 0) + (2 * lam - 1) * (x 0 * y 1) + (2 * lam - 1) * (x 1 * y 0) +
          (1 - lam) * (x 2 * y 3) + lam * (x 3 * y 2))
        (2 * lam * (x 0 * y 2) + (2 * lam - 1) * (x 2 * y 0))
        (2 * (lam - 1) * (x 0 * y 3) + (2 * lam - 1) * (x 3 * y 0)) := by rfl

/-- `novMulC2Neg1PlusA lam γ` is a compatible Novikov structure on `lsaC2Neg1PlusA`. -/
theorem isCompatibleNovikov_novMulC2Neg1PlusA (lam γ : ℝ) :
    let _ := lsaC2Neg1PlusA
    IsCompatibleNovikov grading22 (novMulC2Neg1PlusA lam γ) :=
  isCompatibleNovikov_of_coord22 lsaC2Neg1PlusA (novMulC2Neg1PlusA lam γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulC2Neg1PlusA_apply, lsaC2Neg1PlusA_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 22. `(C^3+A)` -/

/-- Compatible Novikov product on `(C^3+A)` (Section 5, item 22):
`e₄ · e₁ = -e₃`, `e₄ · e₄ = (1/2) e₂`. -/
def novMulC3PlusA : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4 (fun x y ↦ vec4 0 ((1 / 2) * (x 3 * y 3)) (-(x 3 * y 0)) 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulC3PlusA`. -/
@[simp] theorem novMulC3PlusA_apply (x y : Fin 4 → ℝ) :
    novMulC3PlusA x y = vec4 0 ((1 / 2) * (x 3 * y 3)) (-(x 3 * y 0)) 0 := by rfl

/-- `novMulC3PlusA` is a compatible Novikov structure on `lsaC3PlusA`. -/
theorem isCompatibleNovikov_novMulC3PlusA :
    let _ := lsaC3PlusA
    IsCompatibleNovikov grading22 novMulC3PlusA :=
  isCompatibleNovikov_of_coord22 lsaC3PlusA novMulC3PlusA fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulC3PlusA_apply, lsaC3PlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

/-! ### 23. `(C^5_0+A)` -/

/-- Compatible Novikov product on `(C^5_0+A)` (Section 5, item 23). -/
def novMulC5ZeroPlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4
    (fun x y ↦ vec4
      (2 * lam * (x 0 * y 0))
      (γ * (x 0 * y 0) + 2 * lam * (x 0 * y 1) + 2 * lam * (x 1 * y 0) +
        (1 / 2) * (x 2 * y 2) - lam * (x 2 * y 3) + lam * (x 3 * y 2) + (1 / 2) * (x 3 * y 3))
      (2 * lam * (x 0 * y 2) + x 0 * y 3 + 2 * lam * (x 2 * y 0))
      (-(x 0 * y 2) + 2 * lam * (x 0 * y 3) + 2 * lam * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulC5ZeroPlusA lam γ`. -/
@[simp] theorem novMulC5ZeroPlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulC5ZeroPlusA lam γ x y =
      vec4 (2 * lam * (x 0 * y 0))
        (γ * (x 0 * y 0) + 2 * lam * (x 0 * y 1) + 2 * lam * (x 1 * y 0) +
          (1 / 2) * (x 2 * y 2) - lam * (x 2 * y 3) + lam * (x 3 * y 2) + (1 / 2) * (x 3 * y 3))
        (2 * lam * (x 0 * y 2) + x 0 * y 3 + 2 * lam * (x 2 * y 0))
        (-(x 0 * y 2) + 2 * lam * (x 0 * y 3) + 2 * lam * (x 3 * y 0)) := by rfl

/-- `novMulC5ZeroPlusA lam γ` is a compatible Novikov structure on `lsaC5ZeroPlusA`. -/
theorem isCompatibleNovikov_novMulC5ZeroPlusA (lam γ : ℝ) :
    let _ := lsaC5ZeroPlusA
    IsCompatibleNovikov grading22 (novMulC5ZeroPlusA lam γ) :=
  isCompatibleNovikov_of_coord22 lsaC5ZeroPlusA (novMulC5ZeroPlusA lam γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading22_zero_iff, mem_grading22_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulC5ZeroPlusA_apply, lsaC5ZeroPlusA_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par22_zero, par22_one, par22_two, par22_three, zero_add, add_zero,
        zmod2_one_add_one12, coe_koszulSign] <;> grind

end Papers.arxiv_2410_01520
