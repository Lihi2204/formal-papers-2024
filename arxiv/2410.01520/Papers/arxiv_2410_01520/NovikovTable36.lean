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

public import Papers.arxiv_2410_01520.BackhouseTable36
public import PaperLib.Algebra.Superalgebra.LeftSymmetric

/-!
# Section 5 Novikov Structures on `3|1` and `1|3` Lie Superalgebras (Tables 3–6)

This module formalizes the explicit compatible Novikov superalgebra structures from Section 5
(items 24–38) of Bouarroudj–Radu for all 15 families of four-dimensional real Lie superalgebras of
superdimensions `3|1` (Tables 3 and 5) and `1|3` (Tables 4 and 6). All results are proved under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Private coordinate helpers for `3|1` and `1|3` Novikov structures -/

private theorem koszulSign_zsmul_real36 (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private def mkBilin4_36 (M : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hLR : ∀ a b u₁ u₂ v k,
      M (a • u₁ + b • u₂) v k = a * M u₁ v k + b * M u₂ v k ∧
      M v (a • u₁ + b • u₂) k = a * M v u₁ k + b * M v u₂ k) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ M
    (fun x₁ x₂ y ↦ funext fun k ↦ by simpa using (hLR 1 1 x₁ x₂ y k).1)
    (fun r x y ↦ funext fun k ↦ by simpa using (hLR r 0 x 0 y k).1)
    (fun x y₁ y₂ ↦ funext fun k ↦ by simpa using (hLR 1 1 y₁ y₂ x k).2)
    (fun r x y ↦ funext fun k ↦ by simpa using (hLR r 0 y 0 x k).2)

private theorem isCompatibleNovikov_of_coord (p : Fin 4 → ZMod 2)
    (L : LieSuperalgebra ℝ (coordGrading p))
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hall : ∀ (i j : ZMod 2) (x y z : Fin 4 → ℝ),
      x ∈ coordGrading p i → y ∈ coordGrading p j → ∀ k : Fin 4,
        (p k ≠ i + j → mul x y k = 0) ∧
        mul x y k - ((koszulSign i j : ℤ) : ℝ) * mul y x k = L.bracket x y k ∧
        mul (mul x y) z k - mul x (mul y z) k =
          ((koszulSign i j : ℤ) : ℝ) * (mul (mul y x) z k - mul y (mul x z) k) ∧
        mul (mul z x) y k = ((koszulSign i j : ℤ) : ℝ) * mul (mul z y) x k) :
    let _ := L
    IsCompatibleNovikov (coordGrading p) mul := by
  let _ := L
  rw [isCompatibleNovikov_iff, isNovikovSuper_iff, isLeftSymmetricSuper_iff,
    isRightSuperCommMul_iff]
  refine ⟨⟨⟨fun {i j x y} hx hy ↦ mem_coordGrading_iff.mpr fun k hk ↦
      (hall i j x y 0 hx hy k).1 (by simpa using hk),
    fun i j x y z hx hy ↦ funext fun k ↦ ?_⟩,
    fun i j z x y hx hy ↦ funext fun k ↦ ?_⟩, ?_⟩
  · change mul (mul x y) z k - mul x (mul y z) k =
      koszulSign i j • (mul (mul y x) z k - mul y (mul x z) k)
    rw [koszulSign_zsmul_real36]
    exact (hall i j x y z hx hy k).2.2.1
  · change mul (mul z x) y k = koszulSign i j • mul (mul z y) x k
    rw [koszulSign_zsmul_real36]
    exact (hall i j x y z hx hy k).2.2.2
  · refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    have hx := proj_zero_add_proj_one (coordGrading p) x
    have hy := proj_zero_add_proj_one (coordGrading p) y
    have hhom : ∀ (i j : ZMod 2) (u v : Fin 4 → ℝ),
        u ∈ coordGrading p i → v ∈ coordGrading p j →
        unnormSuperComm (coordGrading p) mul u v = L.bracket u v := fun i j u v hu hv ↦ by
      rw [unnormSuperComm_apply_of_mem (coordGrading p) mul hu hv]
      funext m
      change mul u v m - koszulSign i j • mul v u m = L.bracket u v m
      rw [koszulSign_zsmul_real36]
      exact (hall i j u v 0 hu hv m).2.1
    rw [← hx, ← hy]
    simp only [map_add, LinearMap.add_apply,
      hhom 0 0 _ _ (proj_mem (coordGrading p) 0 x) (proj_mem (coordGrading p) 0 y),
      hhom 0 1 _ _ (proj_mem (coordGrading p) 0 x) (proj_mem (coordGrading p) 1 y),
      hhom 1 0 _ _ (proj_mem (coordGrading p) 1 x) (proj_mem (coordGrading p) 0 y),
      hhom 1 1 _ _ (proj_mem (coordGrading p) 1 x) (proj_mem (coordGrading p) 1 y)]

private theorem zmod2_one_add_one36 : (1 : ZMod 2) + 1 = 0 := by decide

/-! ### 24. `D^1` (Table 3, sdim `3|1`) -/

/-- Compatible Novikov product on `D^1` (Section 5, item 24):
`e₂ · e₂ = λ e₁ + γ e₃`, `e₂ · e₃ = (1 + μ) e₁`, `e₂ · e₄ = e₄`, `e₃ · e₂ = μ e₁`. -/
def novMulD1 (lam μ γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      (lam * (x 1 * y 1) + (1 + μ) * (x 1 * y 2) + μ * (x 2 * y 1)) 0
      (γ * (x 1 * y 1)) (x 1 * y 3)) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD1 lam μ γ`. -/
@[simp] theorem novMulD1_apply (lam μ γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD1 lam μ γ x y =
      vec4 (lam * (x 1 * y 1) + (1 + μ) * (x 1 * y 2) + μ * (x 2 * y 1)) 0
        (γ * (x 1 * y 1)) (x 1 * y 3) := by rfl

/-- `novMulD1 lam μ γ` is a compatible Novikov structure on `lsaD1` (`D^1`). -/
theorem isCompatibleNovikov_novMulD1 (lam μ γ : ℝ) :
    let _ := lsaD1
    IsCompatibleNovikov grading31 (novMulD1 lam μ γ) :=
  isCompatibleNovikov_of_coord par31 lsaD1 (novMulD1 lam μ γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD1_apply, lsaD1_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 25. `D^2_q` (Table 3, sdim `3|1`) -/

/-- Compatible Novikov product on `D^2_q` (Section 5, item 25). -/
def novMulD2 (q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      (-q * (x 0 * y 2) - (1 + q) * (x 2 * y 0) - x 2 * y 1)
      (-q * (x 1 * y 2) - (q + 1) * (x 2 * y 1))
      (-q * (x 2 * y 2))
      (-q * (x 3 * y 2))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD2 q`. -/
@[simp] theorem novMulD2_apply (q : ℝ) (x y : Fin 4 → ℝ) :
    novMulD2 q x y =
      vec4 (-q * (x 0 * y 2) - (1 + q) * (x 2 * y 0) - x 2 * y 1)
        (-q * (x 1 * y 2) - (q + 1) * (x 2 * y 1))
        (-q * (x 2 * y 2)) (-q * (x 3 * y 2)) := by rfl

/-- `novMulD2 q` is a compatible Novikov structure on `lsaD2 q` (`D^2_q`). -/
theorem isCompatibleNovikov_novMulD2 (q : ℝ) :
    let _ := lsaD2 q
    IsCompatibleNovikov grading31 (novMulD2 q) :=
  isCompatibleNovikov_of_coord par31 (lsaD2 q) (novMulD2 q) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD2_apply, lsaD2_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 26. `D^3_{pq}` (Table 3, sdim `3|1`) -/

/-- Compatible Novikov product on `D^3_{pq}` (Section 5, item 26). -/
def novMulD3 (p q lam μ γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      ((p + γ) * (x 0 * y 2) + γ * (x 2 * y 0) - x 2 * y 1 + lam * (x 2 * y 2))
      ((p + γ) * (x 1 * y 2) + x 2 * y 0 + γ * (x 2 * y 1) + μ * (x 2 * y 2))
      ((p + γ) * (x 2 * y 2))
      ((p + q + γ) * (x 2 * y 3) + (p + γ) * (x 3 * y 2))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD3 p q lam μ γ`. -/
@[simp] theorem novMulD3_apply (p q lam μ γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD3 p q lam μ γ x y =
      vec4 ((p + γ) * (x 0 * y 2) + γ * (x 2 * y 0) - x 2 * y 1 + lam * (x 2 * y 2))
        ((p + γ) * (x 1 * y 2) + x 2 * y 0 + γ * (x 2 * y 1) + μ * (x 2 * y 2))
        ((p + γ) * (x 2 * y 2))
        ((p + q + γ) * (x 2 * y 3) + (p + γ) * (x 3 * y 2)) := by rfl

/-- `novMulD3 p q lam μ γ` is a compatible Novikov structure on `lsaD3 p q` (`D^3_{pq}`). -/
theorem isCompatibleNovikov_novMulD3 (p q lam μ γ : ℝ) :
    let _ := lsaD3 p q
    IsCompatibleNovikov grading31 (novMulD3 p q lam μ γ) :=
  isCompatibleNovikov_of_coord par31 (lsaD3 p q) (novMulD3 p q lam μ γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD3_apply, lsaD3_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 27. `D^{11}_{pq}` (Table 4, sdim `1|3`) -/

/-- Compatible Novikov product on `D^{11}_{pq}` (Section 5, item 27):
`e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = q e₄`. -/
def novMulD11 (p q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4 0 (x 0 * y 1) (p * (x 0 * y 2)) (q * (x 0 * y 3))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD11 p q`. -/
@[simp] theorem novMulD11_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    novMulD11 p q x y = vec4 0 (x 0 * y 1) (p * (x 0 * y 2)) (q * (x 0 * y 3)) := by rfl

/-- `novMulD11 p q` is a compatible Novikov structure on `lsaD11 p q` (`D^{11}_{pq}`). -/
theorem isCompatibleNovikov_novMulD11 (p q : ℝ) :
    let _ := lsaD11 p q
    IsCompatibleNovikov grading13 (novMulD11 p q) :=
  isCompatibleNovikov_of_coord par13 (lsaD11 p q) (novMulD11 p q) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD11_apply, lsaD11_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 28. `D^{12}` (Table 4, sdim `1|3`) -/

/-- Compatible Novikov product on `D^{12}` (Section 5, item 28):
`e₁ · e₂ = e₂`, `e₁ · e₄ = (1 + γ) e₃`, `e₄ · e₁ = γ e₃`. -/
def novMulD12 (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4 0 (x 0 * y 1) ((1 + γ) * (x 0 * y 3) + γ * (x 3 * y 0)) 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD12 γ`. -/
@[simp] theorem novMulD12_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD12 γ x y = vec4 0 (x 0 * y 1) ((1 + γ) * (x 0 * y 3) + γ * (x 3 * y 0)) 0 := by rfl

/-- `novMulD12 γ` is a compatible Novikov structure on `lsaD12` (`D^{12}`). -/
theorem isCompatibleNovikov_novMulD12 (γ : ℝ) :
    let _ := lsaD12
    IsCompatibleNovikov grading13 (novMulD12 γ) :=
  isCompatibleNovikov_of_coord par13 lsaD12 (novMulD12 γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD12_apply, lsaD12_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 29. `D^{13}_p` (Table 4, sdim `1|3`) -/

/-- Compatible Novikov product on `D^{13}_p` (Section 5, item 29):
`e₁ · e₂ = p e₂`, `e₁ · e₃ = e₃`, `e₁ · e₄ = e₃ + e₄`. -/
def novMulD13 (p : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4 0 (p * (x 0 * y 1)) (x 0 * y 2 + x 0 * y 3) (x 0 * y 3)) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD13 p`. -/
@[simp] theorem novMulD13_apply (p : ℝ) (x y : Fin 4 → ℝ) :
    novMulD13 p x y = vec4 0 (p * (x 0 * y 1)) (x 0 * y 2 + x 0 * y 3) (x 0 * y 3) := by rfl

/-- `novMulD13 p` is a compatible Novikov structure on `lsaD13 p` (`D^{13}_p`). -/
theorem isCompatibleNovikov_novMulD13 (p : ℝ) :
    let _ := lsaD13 p
    IsCompatibleNovikov grading13 (novMulD13 p) :=
  isCompatibleNovikov_of_coord par13 (lsaD13 p) (novMulD13 p) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD13_apply, lsaD13_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 30. `D^{14}_{pq}` (Table 4, sdim `1|3`) -/

/-- Compatible Novikov product on `D^{14}_{pq}` (Section 5, item 30):
`e₁ · e₂ = p e₂`, `e₁ · e₃ = q e₃ - e₄`, `e₁ · e₄ = e₃ + q e₄`. -/
def novMulD14 (p q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4 0 (p * (x 0 * y 1)) (q * (x 0 * y 2) + x 0 * y 3)
      (-(x 0 * y 2) + q * (x 0 * y 3))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD14 p q`. -/
@[simp] theorem novMulD14_apply (p q : ℝ) (x y : Fin 4 → ℝ) :
    novMulD14 p q x y =
      vec4 0 (p * (x 0 * y 1)) (q * (x 0 * y 2) + x 0 * y 3)
        (-(x 0 * y 2) + q * (x 0 * y 3)) := by rfl

/-- `novMulD14 p q` is a compatible Novikov structure on `lsaD14 p q` (`D^{14}_{pq}`). -/
theorem isCompatibleNovikov_novMulD14 (p q : ℝ) :
    let _ := lsaD14 p q
    IsCompatibleNovikov grading13 (novMulD14 p q) :=
  isCompatibleNovikov_of_coord par13 (lsaD14 p q) (novMulD14 p q) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD14_apply, lsaD14_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 31. `D^{15}` (Table 4, sdim `1|3`) -/

/-- Compatible Novikov product on `D^{15}` (Section 5, item 31):
`e₁ · e₃ = e₂`, `e₁ · e₄ = γ e₂ + e₃`, `e₄ · e₁ = γ e₂`. -/
def novMulD15 (γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4 0 (x 0 * y 2 + γ * (x 0 * y 3) + γ * (x 3 * y 0)) (x 0 * y 3) 0)
    fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD15 γ`. -/
@[simp] theorem novMulD15_apply (γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD15 γ x y =
      vec4 0 (x 0 * y 2 + γ * (x 0 * y 3) + γ * (x 3 * y 0)) (x 0 * y 3) 0 := by rfl

/-- `novMulD15 γ` is a compatible Novikov structure on `lsaD15` (`D^{15}`). -/
theorem isCompatibleNovikov_novMulD15 (γ : ℝ) :
    let _ := lsaD15
    IsCompatibleNovikov grading13 (novMulD15 γ) :=
  isCompatibleNovikov_of_coord par13 lsaD15 (novMulD15 γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD15_apply, lsaD15_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 32. `D^{16}` (Table 4, sdim `1|3`) -/

/-- Compatible Novikov product on `D^{16}` (Section 5, item 32):
`e₁ · e₂ = e₂`, `e₁ · e₃ = e₂ + e₃`, `e₁ · e₄ = e₃ + e₄`. -/
def novMulD16 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4 0 (x 0 * y 1 + x 0 * y 2) (x 0 * y 2 + x 0 * y 3) (x 0 * y 3))
    fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD16`. -/
@[simp] theorem novMulD16_apply (x y : Fin 4 → ℝ) :
    novMulD16 x y =
      vec4 0 (x 0 * y 1 + x 0 * y 2) (x 0 * y 2 + x 0 * y 3) (x 0 * y 3) := by rfl

/-- `novMulD16` is a compatible Novikov structure on `lsaD16` (`D^{16}`). -/
theorem isCompatibleNovikov_novMulD16 :
    let _ := lsaD16
    IsCompatibleNovikov grading13 novMulD16 :=
  isCompatibleNovikov_of_coord par13 lsaD16 novMulD16 fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD16_apply, lsaD16_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero, zmod2_one_add_one36,
        coe_koszulSign] <;> grind

/-! ### 33. `(A_{3,1}+A)` (Table 5, sdim `3|1`) -/

/-- Compatible Novikov product on `(A_{3,1}+A)` (Section 5, item 33):
`e₂ · e₂ = γ e₁`, `e₂ · e₃ = (1 + λ) e₁`, `e₃ · e₂ = λ e₁`, `e₃ · e₃ = μ e₁`,
`e₄ · e₄ = (1/2) e₁`. -/
def novMulA31PlusA (lam μ γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      (γ * (x 1 * y 1) + (1 + lam) * (x 1 * y 2) + lam * (x 2 * y 1) +
        μ * (x 2 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulA31PlusA lam μ γ`. -/
@[simp] theorem novMulA31PlusA_apply (lam μ γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulA31PlusA lam μ γ x y =
      vec4 (γ * (x 1 * y 1) + (1 + lam) * (x 1 * y 2) + lam * (x 2 * y 1) +
        μ * (x 2 * y 2) + (1 / 2) * (x 3 * y 3)) 0 0 0 := by rfl

/-- `novMulA31PlusA lam μ γ` is a compatible Novikov structure on `lsaA31PlusA`. -/
theorem isCompatibleNovikov_novMulA31PlusA (lam μ γ : ℝ) :
    let _ := lsaA31PlusA
    IsCompatibleNovikov grading31 (novMulA31PlusA lam μ γ) :=
  isCompatibleNovikov_of_coord par31 lsaA31PlusA (novMulA31PlusA lam μ γ) fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulA31PlusA_apply, lsaA31PlusA_bracket_apply, vec4_zero, vec4_one, vec4_two,
        vec4_three, par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero,
        zmod2_one_add_one36, coe_koszulSign] <;> grind

/-! ### 34. `(D^3_{p,-1/2})` (Table 5, sdim `3|1`) -/

/-- Compatible Novikov product on `(D^3_{p,-1/2})` (Section 5, item 34). -/
def novMulD3PMinusHalf (p lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) + (1 / 2) * (x 3 * y 3))
      (γ * (x 0 * y 0) + (1 / 2) * (2 * p - 1) * (x 0 * y 2) - (1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD3PMinusHalf p lam γ`. -/
@[simp] theorem novMulD3PMinusHalf_apply (p lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD3PMinusHalf p lam γ x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 3 * y 3))
        (γ * (x 0 * y 0) + (1 / 2) * (2 * p - 1) * (x 0 * y 2) - (1 / 2) * (x 2 * y 0))
        (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD3PMinusHalf p lam γ` is a compatible Novikov structure on `lsaD3PMinusHalf p`. -/
theorem isCompatibleNovikov_novMulD3PMinusHalf (p lam γ : ℝ) :
    let _ := lsaD3PMinusHalf p
    IsCompatibleNovikov grading31 (novMulD3PMinusHalf p lam γ) :=
  isCompatibleNovikov_of_coord par31 (lsaD3PMinusHalf p) (novMulD3PMinusHalf p lam γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD3PMinusHalf_apply, lsaD3PMinusHalf_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero,
        zmod2_one_add_one36, coe_koszulSign] <;> grind

/-! ### 35. `(D^2_{-1/2})^1` (Table 5, sdim `3|1`) -/

/-- Compatible Novikov product on `(D^2_{-1/2})^1` (Section 5, item 35). -/
def novMulD2MinusHalf1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) + x 0 * y 2 - (1 / 2) * (x 1 * y 0) +
        (1 / 2) * (x 3 * y 3))
      (γ * (x 0 * y 0) + (1 / 2) * (x 0 * y 2) - (1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD2MinusHalf1 lam γ`. -/
@[simp] theorem novMulD2MinusHalf1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD2MinusHalf1 lam γ x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) + x 0 * y 2 - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 3 * y 3))
        (γ * (x 0 * y 0) + (1 / 2) * (x 0 * y 2) - (1 / 2) * (x 2 * y 0))
        (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD2MinusHalf1 lam γ` is a compatible Novikov structure on `lsaD2MinusHalf1`. -/
theorem isCompatibleNovikov_novMulD2MinusHalf1 (lam γ : ℝ) :
    let _ := lsaD2MinusHalf1
    IsCompatibleNovikov grading31 (novMulD2MinusHalf1 lam γ) :=
  isCompatibleNovikov_of_coord par31 lsaD2MinusHalf1 (novMulD2MinusHalf1 lam γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD2MinusHalf1_apply, lsaD2MinusHalf1_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero,
        zmod2_one_add_one36, coe_koszulSign] <;> grind

/-! ### 36. `(D^2_{-1/2})^2` (Table 5, sdim `3|1`) -/

/-- Compatible Novikov product on `(D^2_{-1/2})^2` (Section 5, item 36). -/
def novMulD2MinusHalf2 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      (-(1 / 2) * (x 0 * y 0))
      (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - x 0 * y 2 - (1 / 2) * (x 1 * y 0) +
        (1 / 2) * (x 3 * y 3))
      (γ * (x 0 * y 0) + (1 / 2) * (x 0 * y 2) - (1 / 2) * (x 2 * y 0))
      (-(1 / 2) * (x 3 * y 0))) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulD2MinusHalf2 lam γ`. -/
@[simp] theorem novMulD2MinusHalf2_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulD2MinusHalf2 lam γ x y =
      vec4 (-(1 / 2) * (x 0 * y 0))
        (lam * (x 0 * y 0) + (1 / 2) * (x 0 * y 1) - x 0 * y 2 - (1 / 2) * (x 1 * y 0) +
          (1 / 2) * (x 3 * y 3))
        (γ * (x 0 * y 0) + (1 / 2) * (x 0 * y 2) - (1 / 2) * (x 2 * y 0))
        (-(1 / 2) * (x 3 * y 0)) := by rfl

/-- `novMulD2MinusHalf2 lam γ` is a compatible Novikov structure on `lsaD2MinusHalf2`. -/
theorem isCompatibleNovikov_novMulD2MinusHalf2 (lam γ : ℝ) :
    let _ := lsaD2MinusHalf2
    IsCompatibleNovikov grading31 (novMulD2MinusHalf2 lam γ) :=
  isCompatibleNovikov_of_coord par31 lsaD2MinusHalf2 (novMulD2MinusHalf2 lam γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading31_zero_iff, mem_grading31_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulD2MinusHalf2_apply, lsaD2MinusHalf2_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par31_zero, par31_one, par31_two, par31_three, zero_add, add_zero,
        zmod2_one_add_one36, coe_koszulSign] <;> grind

/-! ### 37. `(A_{1,1}+3A)^1` (Table 6, sdim `1|3`) -/

/-- Compatible Novikov product on `(A_{1,1}+3A)^1` (Section 5, item 37). -/
def novMulA11Plus3A1 (lam μ γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      ((1 / 2) * (x 1 * y 1) + lam * (x 1 * y 2) + γ * (x 1 * y 3) - lam * (x 2 * y 1) +
        (1 / 2) * (x 2 * y 2) + μ * (x 2 * y 3) - γ * (x 3 * y 1) - μ * (x 3 * y 2) +
        (1 / 2) * (x 3 * y 3)) 0 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulA11Plus3A1 lam μ γ`. -/
@[simp] theorem novMulA11Plus3A1_apply (lam μ γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulA11Plus3A1 lam μ γ x y =
      vec4 ((1 / 2) * (x 1 * y 1) + lam * (x 1 * y 2) + γ * (x 1 * y 3) - lam * (x 2 * y 1) +
        (1 / 2) * (x 2 * y 2) + μ * (x 2 * y 3) - γ * (x 3 * y 1) - μ * (x 3 * y 2) +
        (1 / 2) * (x 3 * y 3)) 0 0 0 := by rfl

/-- `novMulA11Plus3A1 lam μ γ` is a compatible Novikov structure on `lsaA11Plus3A1`. -/
theorem isCompatibleNovikov_novMulA11Plus3A1 (lam μ γ : ℝ) :
    let _ := lsaA11Plus3A1
    IsCompatibleNovikov grading13 (novMulA11Plus3A1 lam μ γ) :=
  isCompatibleNovikov_of_coord par13 lsaA11Plus3A1 (novMulA11Plus3A1 lam μ γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulA11Plus3A1_apply, lsaA11Plus3A1_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero,
        zmod2_one_add_one36, coe_koszulSign] <;> grind

/-! ### 38. `(A_{1,1}+3A)^2` (Table 6, sdim `1|3`) -/

/-- Compatible Novikov product on `(A_{1,1}+3A)^2` (Section 5, item 38). -/
def novMulA11Plus3A2 (lam μ γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  mkBilin4_36
    (fun x y ↦ vec4
      ((1 / 2) * (x 1 * y 1) + lam * (x 1 * y 2) + γ * (x 1 * y 3) - lam * (x 2 * y 1) +
        (1 / 2) * (x 2 * y 2) + μ * (x 2 * y 3) - γ * (x 3 * y 1) - μ * (x 3 * y 2) -
        (1 / 2) * (x 3 * y 3)) 0 0 0) fun _ _ _ _ _ k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply]

/-- Coordinate evaluation of `novMulA11Plus3A2 lam μ γ`. -/
@[simp] theorem novMulA11Plus3A2_apply (lam μ γ : ℝ) (x y : Fin 4 → ℝ) :
    novMulA11Plus3A2 lam μ γ x y =
      vec4 ((1 / 2) * (x 1 * y 1) + lam * (x 1 * y 2) + γ * (x 1 * y 3) - lam * (x 2 * y 1) +
        (1 / 2) * (x 2 * y 2) + μ * (x 2 * y 3) - γ * (x 3 * y 1) - μ * (x 3 * y 2) -
        (1 / 2) * (x 3 * y 3)) 0 0 0 := by rfl

/-- `novMulA11Plus3A2 lam μ γ` is a compatible Novikov structure on `lsaA11Plus3A2`. -/
theorem isCompatibleNovikov_novMulA11Plus3A2 (lam μ γ : ℝ) :
    let _ := lsaA11Plus3A2
    IsCompatibleNovikov grading13 (novMulA11Plus3A2 lam μ γ) :=
  isCompatibleNovikov_of_coord par13 lsaA11Plus3A2 (novMulA11Plus3A2 lam μ γ)
    fun i j x y z hx hy k ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_grading13_zero_iff, mem_grading13_one_iff] at hx hy <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [novMulA11Plus3A2_apply, lsaA11Plus3A2_bracket_apply, vec4_zero, vec4_one,
        vec4_two, vec4_three, par13_zero, par13_one, par13_two, par13_three, zero_add, add_zero,
        zmod2_one_add_one36, coe_koszulSign] <;> grind

end Papers.arxiv_2410_01520
