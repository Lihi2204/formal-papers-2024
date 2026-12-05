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
public import Papers.arxiv_2410_01520.BackhouseTable12

/-!
# Balinsky–Novikov Structures on `2|2`-Dimensional Real Lie Superalgebras (Section 5, Tables 1–2)

This module constructs all 23 Balinsky–Novikov superalgebra multiplications from Section 5
(items 1–23) of Bouarroudj–Radu on the four-dimensional real Lie superalgebras of superdimension
`2|2` (Tables 1 and 2) and proves `Superalgebra.IsCompatibleBalinskyNovikov` for every family.
For `D^5` (item 1), the exact list of four nonzero basis associators is also verified.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Coordinate and basis verification helpers for superdimension `2|2` -/

private theorem eq_vec4_of_mem_grading22_zero {x : Fin 4 → ℝ} (hx : x ∈ grading22 0) :
    x = vec4 (x 0) (x 1) 0 0 := by
  have ⟨h2, h3⟩ := mem_grading22_zero_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h2, h3]

private theorem eq_vec4_of_mem_grading22_one {x : Fin 4 → ℝ} (hx : x ∈ grading22 1) :
    x = vec4 0 0 (x 2) (x 3) := by
  have ⟨h0, h1⟩ := mem_grading22_one_iff.mp hx
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, h0, h1]

private theorem invOf_two_smul_apply (u : Fin 4 → ℝ) (k : Fin 4) :
    (⅟(2 : ℝ) • u) k = (1 / 2 : ℝ) * u k := by
  rw [smul4_apply, invOf_eq_inv, one_div]

private theorem isCompatibleBN22_of_apply
    (L : LieSuperalgebra ℝ grading22)
    (mul : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (F B : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hF : ∀ x y, mul x y = F x y)
    (hB : ∀ x y, L.bracket x y = B x y)
    (hcheck : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (k : Fin 4),
      (F (vec4 a₁ b₁ 0 0) (vec4 a₂ b₂ 0 0) 2 = 0 ∧
       F (vec4 a₁ b₁ 0 0) (vec4 a₂ b₂ 0 0) 3 = 0 ∧
       F (vec4 a₁ b₁ 0 0) (vec4 0 0 a₂ b₂) 0 = 0 ∧
       F (vec4 a₁ b₁ 0 0) (vec4 0 0 a₂ b₂) 1 = 0 ∧
       F (vec4 0 0 a₁ b₁) (vec4 a₂ b₂ 0 0) 0 = 0 ∧
       F (vec4 0 0 a₁ b₁) (vec4 a₂ b₂ 0 0) 1 = 0 ∧
       F (vec4 0 0 a₁ b₁) (vec4 0 0 a₂ b₂) 2 = 0 ∧
       F (vec4 0 0 a₁ b₁) (vec4 0 0 a₂ b₂) 3 = 0) ∧
      ((let x := vec4 a₁ b₁ 0 0; let y := vec4 a₂ b₂ 0 0; let z := vec4 a₃ b₃ 0 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ b₁ 0 0; let y := vec4 a₂ b₂ 0 0; let z := vec4 0 0 a₃ b₃
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ b₁ 0 0; let y := vec4 0 0 a₂ b₂; let z := vec4 a₃ b₃ 0 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 0 0 a₁ b₁; let y := vec4 a₂ b₂ 0 0; let z := vec4 a₃ b₃ 0 0
        F (F x y) z k - F x (F y z) k = F (F y x) z k - F y (F x z) k ∧
        F (F x y) z k = F (F x z) y k)) ∧
      ((let x := vec4 0 0 a₁ b₁; let y := vec4 0 0 a₂ b₂
        F x y k = F y x k) ∧
       (let x := vec4 0 0 a₁ b₁; let y := vec4 0 0 a₂ b₂; let z := vec4 a₃ b₃ 0 0
        F (F x y) z k = F (F x z) y k) ∧
       (let x := vec4 a₁ b₁ 0 0; let y := vec4 0 0 a₂ b₂; let z := vec4 0 0 a₃ b₃
        F x (F y z) k = F (F x y) z k + F y (F x z) k) ∧
       (let x := vec4 0 0 a₁ b₁; let y := vec4 0 0 a₂ b₂; let z := vec4 0 0 a₃ b₃
        F x (F y z) k = F (F x y) z k + F (F x z) y k)) ∧
      ((let x := vec4 a₁ b₁ 0 0; let y := vec4 a₂ b₂ 0 0
        F x y k - F y x k = B x y k) ∧
       (let x := vec4 a₁ b₁ 0 0; let y := vec4 0 0 a₂ b₂
        F x y k - (1 / 2 : ℝ) * F y x k = B x y k) ∧
       (let x := vec4 0 0 a₁ b₁; let y := vec4 0 0 a₂ b₂
        F x y k = B x y k))) :
    let _ := L
    IsCompatibleBalinskyNovikov grading22 mul := by
  let _ := L
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hodd : ∀ ⦃x y : Fin 4 → ℝ⦄, x ∈ grading22 1 → y ∈ grading22 1 → mul x y = mul y x := by
    intro x y hx hy
    rw [eq_vec4_of_mem_grading22_one hx, eq_vec4_of_mem_grading22_one hy, hF, hF]
    exact funext fun k ↦ (hcheck (x 2) (x 3) (y 2) (y 3) 0 0 k).2.2.1.1
  rw [isCompatibleBalinskyNovikov_iff, isBalinskyNovikovSuper_iff]
  refine ⟨⟨?_, ?_, fun _ _ hx hy ↦ hodd hx hy, ?_, ?_, ?_⟩, ?_⟩
  · intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [add_zero, add_zero, eq_vec4_of_mem_grading22_zero hx,
        eq_vec4_of_mem_grading22_zero hy, hF, mem_grading22_zero_iff]
      have hg := (hcheck (x 0) (x 1) (y 0) (y 1) 0 0 0).1
      exact ⟨hg.1, hg.2.1⟩
    · rw [zero_add, add_zero, eq_vec4_of_mem_grading22_zero hx,
        eq_vec4_of_mem_grading22_one hy, hF, mem_grading22_one_iff]
      have hg := (hcheck (x 0) (x 1) (y 2) (y 3) 0 0 0).1
      exact ⟨hg.2.2.1, hg.2.2.2.1⟩
    · rw [add_zero, add_zero, eq_vec4_of_mem_grading22_one hx,
        eq_vec4_of_mem_grading22_zero hy, hF, mem_grading22_one_iff]
      have hg := (hcheck (x 2) (x 3) (y 0) (y 1) 0 0 0).1
      exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1⟩
    · rw [h11, zero_add, eq_vec4_of_mem_grading22_one hx,
        eq_vec4_of_mem_grading22_one hy, hF, mem_grading22_zero_iff]
      have hg := (hcheck (x 2) (x 3) (y 2) (y 3) 0 0 0).1
      exact ⟨hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩
  · intro i j k x y z hij hik hjk hx hy hz
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · rw [eq_vec4_of_mem_grading22_zero hx, eq_vec4_of_mem_grading22_zero hy,
        eq_vec4_of_mem_grading22_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) (x 1) (y 0) (y 1) (z 0) (z 1) m).2.1.1.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (x 0) (x 1) (y 0) (y 1) (z 0) (z 1) m).2.1.1.2⟩
    · rw [eq_vec4_of_mem_grading22_zero hx, eq_vec4_of_mem_grading22_zero hy,
        eq_vec4_of_mem_grading22_one hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) (x 1) (y 0) (y 1) (z 2) (z 3) m).2.1.2.1.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (x 0) (x 1) (y 0) (y 1) (z 2) (z 3) m).2.1.2.1.2⟩
    · rw [eq_vec4_of_mem_grading22_zero hx, eq_vec4_of_mem_grading22_one hy,
        eq_vec4_of_mem_grading22_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 0) (x 1) (y 2) (y 3) (z 0) (z 1) m).2.1.2.2.1.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (x 0) (x 1) (y 2) (y 3) (z 0) (z 1) m).2.1.2.2.1.2⟩
    · exact absurd ⟨rfl, rfl⟩ hjk
    · rw [eq_vec4_of_mem_grading22_one hx, eq_vec4_of_mem_grading22_zero hy,
        eq_vec4_of_mem_grading22_zero hz]
      exact ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply, hF]
          exact (hcheck (x 2) (x 3) (y 0) (y 1) (z 0) (z 1) m).2.1.2.2.2.1,
        funext fun m ↦ by
          simp only [hF]; exact (hcheck (x 2) (x 3) (y 0) (y 1) (z 0) (z 1) m).2.1.2.2.2.2⟩
    · exact absurd ⟨rfl, rfl⟩ hik
    · exact absurd ⟨rfl, rfl⟩ hij
    · exact absurd ⟨rfl, rfl⟩ hij
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading22_one hx, eq_vec4_of_mem_grading22_one hy,
      eq_vec4_of_mem_grading22_zero hz]
    exact funext fun m ↦ by
      simp only [hF]; exact (hcheck (x 2) (x 3) (y 2) (y 3) (z 0) (z 1) m).2.2.1.2.1
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading22_zero hx, eq_vec4_of_mem_grading22_one hy,
      eq_vec4_of_mem_grading22_one hz]
    exact funext fun m ↦ by
      simp only [add4_apply, hF]
      exact (hcheck (x 0) (x 1) (y 2) (y 3) (z 2) (z 3) m).2.2.1.2.2.1
  · intro x y z hx hy hz
    rw [eq_vec4_of_mem_grading22_one hx, eq_vec4_of_mem_grading22_one hy,
      eq_vec4_of_mem_grading22_one hz]
    exact funext fun m ↦ by
      simp only [add4_apply, hF]
      exact (hcheck (x 2) (x 3) (y 2) (y 3) (z 2) (z 3) m).2.2.1.2.2.2
  · have h00 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading22 0 → y ∈ grading22 0 →
        bnBracket grading22 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_zero_zero grading22 mul hx hy, eq_vec4_of_mem_grading22_zero hx,
        eq_vec4_of_mem_grading22_zero hy]
      exact funext fun m ↦ by
        simp only [sub4_apply, hF, hB]; exact (hcheck (x 0) (x 1) (y 0) (y 1) 0 0 m).2.2.2.1
    have h01 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading22 0 → y ∈ grading22 1 →
        bnBracket grading22 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_zero_one grading22 mul hx hy, eq_vec4_of_mem_grading22_zero hx,
        eq_vec4_of_mem_grading22_one hy]
      exact funext fun m ↦ by
        simp only [sub4_apply, invOf_two_smul_apply, hF, hB]
        exact (hcheck (x 0) (x 1) (y 2) (y 3) 0 0 m).2.2.2.2.1
    have h10 : ∀ {x y : Fin 4 → ℝ}, x ∈ grading22 1 → y ∈ grading22 0 →
        bnBracket grading22 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [isSuperSkewBilin_bnBracket grading22 hodd hx hy, L.bracket_skew hx hy, h01 hy hx]
    have h11b : ∀ {x y : Fin 4 → ℝ}, x ∈ grading22 1 → y ∈ grading22 1 →
        bnBracket grading22 mul x y = L.bracket x y := fun {x y} hx hy ↦ by
      rw [bnBracket_apply_one_one grading22 mul hx hy, eq_vec4_of_mem_grading22_one hx,
        eq_vec4_of_mem_grading22_one hy]
      exact funext fun m ↦ by
        simp only [hF, hB]; exact (hcheck (x 2) (x 3) (y 2) (y 3) 0 0 m).2.2.2.2.2
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    rw [← proj_zero_add_proj_one grading22 x, ← proj_zero_add_proj_one grading22 y]
    simp only [map_add, LinearMap.add_apply]
    rw [h00 (proj_mem grading22 0 x) (proj_mem grading22 0 y),
      h01 (proj_mem grading22 0 x) (proj_mem grading22 1 y),
      h10 (proj_mem grading22 1 x) (proj_mem grading22 0 y),
      h11b (proj_mem grading22 1 x) (proj_mem grading22 1 y)]

private theorem bilinOfTable_mul_left (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k m : Fin 4) :
    bilinOfTable t (bilinOfTable t (stdBasis4 i) (stdBasis4 j)) (stdBasis4 k) m =
      ∑ a : Fin 4, t i j a * t a k m := by
  rw [bilinOfTable_stdBasis4, bilinOfTable_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp [stdBasis4_apply]
  · intro b _ hbk; simp [stdBasis4_apply, hbk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem bilinOfTable_mul_right (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k m : Fin 4) :
    bilinOfTable t (stdBasis4 i) (bilinOfTable t (stdBasis4 j) (stdBasis4 k)) m =
      ∑ a : Fin 4, t j k a * t i a m := by
  rw [bilinOfTable_stdBasis4, bilinOfTable_apply, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [stdBasis4_apply, mul_comm]
  · intro b _ hbi; exact Finset.sum_eq_zero fun a _ ↦ by simp [stdBasis4_apply, hbi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem fin4_of_par22_zero {i : Fin 4} (h : par22 i = 0) : i = 0 ∨ i = 1 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rw [par22_two] at h; exact absurd h (by decide)
  · rw [par22_three] at h; exact absurd h (by decide)

private theorem fin4_of_par22_one {i : Fin 4} (h : par22 i = 1) : i = 2 ∨ i = 3 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [par22_zero] at h; exact absurd h (by decide)
  · rw [par22_one] at h; exact absurd h (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

private abbrev tableCond1 (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k m : Fin 4) : Prop :=
  ((∑ a : Fin 4, t i j a * t a k m) - (∑ a : Fin 4, t j k a * t i a m) =
    (∑ a : Fin 4, t j i a * t a k m) - (∑ a : Fin 4, t i k a * t j a m)) ∧
  (∑ a : Fin 4, t i j a * t a k m = ∑ a : Fin 4, t i k a * t a j m)

private abbrev tableCond3 (t : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k m : Fin 4) : Prop :=
  (par22 i = 1 → par22 j = 1 → par22 k = 0 →
    ∑ a : Fin 4, t i j a * t a k m = ∑ a : Fin 4, t i k a * t a j m) ∧
  (par22 i = 0 → par22 j = 1 → par22 k = 1 →
    ∑ a : Fin 4, t j k a * t i a m =
      (∑ a : Fin 4, t i j a * t a k m) + ∑ a : Fin 4, t i k a * t j a m) ∧
  (par22 i = 1 → par22 j = 1 → par22 k = 1 →
    ∑ a : Fin 4, t j k a * t i a m =
      (∑ a : Fin 4, t i j a * t a k m) + ∑ a : Fin 4, t i k a * t a j m)

private theorem isCompatibleBN22_of_table
    (L : LieSuperalgebra ℝ grading22) (t : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (heven : ∀ i j m : Fin 4, par22 m ≠ par22 i + par22 j → t i j m = 0)
    (h1_0 : ∀ j k m : Fin 4, ¬(par22 j = 1 ∧ par22 k = 1) → tableCond1 t 0 j k m)
    (h1_1 : ∀ j k m : Fin 4, ¬(par22 j = 1 ∧ par22 k = 1) → tableCond1 t 1 j k m)
    (h1_odd : ∀ i : Fin 4, (i = 2 ∨ i = 3) → ∀ j k m : Fin 4,
      par22 j = 0 → par22 k = 0 → tableCond1 t i j k m)
    (h2 : ∀ i j m : Fin 4, par22 i = 1 → par22 j = 1 → t i j m = t j i m)
    (h3 : ∀ i j k m : Fin 4, tableCond3 t i j k m)
    (hbr : ∀ i j m : Fin 4,
      (par22 i = 0 → par22 j = 0 →
        t i j m - t j i m = L.bracket (stdBasis4 i) (stdBasis4 j) m) ∧
      (par22 i = 0 → par22 j = 1 →
        t i j m - (1 / 2 : ℝ) * t j i m = L.bracket (stdBasis4 i) (stdBasis4 j) m) ∧
      (par22 i = 1 → par22 j = 1 →
        t i j m = L.bracket (stdBasis4 i) (stdBasis4 j) m)) :
    let _ := L
    IsCompatibleBalinskyNovikov grading22 (bilinOfTable t) := by
  let _ := L
  have h1 : ∀ i j k m : Fin 4,
      ¬(par22 i = 1 ∧ par22 j = 1) → ¬(par22 i = 1 ∧ par22 k = 1) →
      ¬(par22 j = 1 ∧ par22 k = 1) → tableCond1 t i j k m := by
    intro i j k m hij hik hjk
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact h1_0 j k m hjk
    · exact h1_1 j k m hjk
    · exact h1_odd 2 (Or.inl rfl) j k m
        ((eq_zero_or_eq_one _).resolve_right fun h ↦ hij ⟨par22_two, h⟩)
        ((eq_zero_or_eq_one _).resolve_right fun h ↦ hik ⟨par22_two, h⟩)
    · exact h1_odd 3 (Or.inr rfl) j k m
        ((eq_zero_or_eq_one _).resolve_right fun h ↦ hij ⟨par22_three, h⟩)
        ((eq_zero_or_eq_one _).resolve_right fun h ↦ hik ⟨par22_three, h⟩)
  have hbn : IsBalinskyNovikovSuper grading22 (bilinOfTable t) :=
    isBalinskyNovikovSuper_of_basis grading22 stdBasis4 par22
      (stdBasis4_mem_coordGrading par22)
      (fun i j ↦ by
        rw [bilinOfTable_stdBasis4, mem_coordGrading_iff]
        exact fun m hm ↦ heven i j m hm)
      (fun i j k hij hik hjk ↦ ⟨funext fun m ↦ by
          simp only [LinearMap.mulAssociator_apply, sub4_apply,
            bilinOfTable_mul_left, bilinOfTable_mul_right]
          exact (h1 i j k m hij hik hjk).1,
        funext fun m ↦ by
          simp only [bilinOfTable_mul_left]
          exact (h1 i j k m hij hik hjk).2⟩)
      (fun i j hi hj ↦ funext fun m ↦ by
        simp only [bilinOfTable_stdBasis4]; exact h2 i j m hi hj)
      (fun i j k hi hj hk ↦ funext fun m ↦ by
        simp only [bilinOfTable_mul_left]; exact (h3 i j k m).1 hi hj hk)
      (fun i j k hi hj hk ↦ funext fun m ↦ by
        simp only [add4_apply, bilinOfTable_mul_left, bilinOfTable_mul_right]
        exact (h3 i j k m).2.1 hi hj hk)
      (fun i j k hi hj hk ↦ funext fun m ↦ by
        simp only [add4_apply, bilinOfTable_mul_left, bilinOfTable_mul_right]
        exact (h3 i j k m).2.2 hi hj hk)
  rw [isCompatibleBalinskyNovikov_iff]
  refine ⟨hbn, ?_⟩
  refine stdBasis4.ext fun i ↦ stdBasis4.ext fun j ↦ ?_
  have hi := stdBasis4_mem_coordGrading par22 i
  have hj := stdBasis4_mem_coordGrading par22 j
  rcases eq_zero_or_eq_one (par22 i) with hpi | hpi <;>
    rcases eq_zero_or_eq_one (par22 j) with hpj | hpj
  · rw [bnBracket_apply_zero_zero grading22 _ (hpi ▸ hi) (hpj ▸ hj),
      bilinOfTable_stdBasis4, bilinOfTable_stdBasis4]
    exact funext fun m ↦ (hbr i j m).1 hpi hpj
  · rw [bnBracket_apply_zero_one grading22 _ (hpi ▸ hi) (hpj ▸ hj),
      bilinOfTable_stdBasis4, bilinOfTable_stdBasis4]
    exact funext fun m ↦ by
      rw [sub4_apply, invOf_two_smul_apply]; exact (hbr i j m).2.1 hpi hpj
  · rw [isSuperSkewBilin_bnBracket grading22 (fun _ _ hx hy ↦ hbn.mul_comm_odd hx hy)
        (hpi ▸ hi) (hpj ▸ hj),
      L.bracket_skew (hpi ▸ hi) (hpj ▸ hj)]
    congr 2
    rw [bnBracket_apply_zero_one grading22 _ (hpj ▸ hj) (hpi ▸ hi),
      bilinOfTable_stdBasis4, bilinOfTable_stdBasis4]
    exact funext fun m ↦ by
      rw [sub4_apply, invOf_two_smul_apply]; exact (hbr j i m).2.1 hpj hpi
  · rw [bnBracket_apply_one_one grading22 _ (hpi ▸ hi) (hpj ▸ hj), bilinOfTable_stdBasis4]
    exact funext fun m ↦ (hbr i j m).2.2 hpi hpj

/-! ### Table 1: Balinsky–Novikov structures on trivial `2|2` Lie superalgebras (Items 1–6) -/

/-- Balinsky–Novikov multiplication on `D^5` (Section 5, item 1):
`e₁ · e₃ = e₃`, `e₁ · e₄ = e₄`, `e₂ · e₄ = e₃`. -/
def bnMulD5 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 2 => e3
    | 0, 3 => e4
    | 1, 3 => e3
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD5`. -/
@[simp] theorem bnMulD5_apply (x y : Fin 4 → ℝ) :
    bnMulD5 x y = vec4 0 0 (x 0 * y 2 + x 1 * y 3) (x 0 * y 3) := by
  funext k; simp only [bnMulD5, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD5` is a compatible Balinsky–Novikov structure on `D^5` (Section 5, item 1). -/
theorem isCompatibleBalinskyNovikov_D5 :
    let _ := lsaD5
    IsCompatibleBalinskyNovikov grading22 bnMulD5 :=
  isCompatibleBN22_of_apply lsaD5 bnMulD5 _ _
    bnMulD5_apply lsaD5_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Nonzero basis associators of `bnMulD5` (Section 5, item 1):
`(e₁, e₁, e₄) = -e₄`, `(e₂, e₁, e₄) = -e₃`, `(e₁, e₁, e₃) = -e₃`, `(e₁, e₂, e₄) = -e₃`,
and all other basis associators vanish. -/
theorem bnMulD5_associators :
    LinearMap.mulAssociator bnMulD5 e1 e1 e4 = -e4 ∧
    LinearMap.mulAssociator bnMulD5 e2 e1 e4 = -e3 ∧
    LinearMap.mulAssociator bnMulD5 e1 e1 e3 = -e3 ∧
    LinearMap.mulAssociator bnMulD5 e1 e2 e4 = -e3 ∧
    ∀ i j k : Fin 4,
      (i, j, k) ≠ (0, 0, 3) → (i, j, k) ≠ (1, 0, 3) →
      (i, j, k) ≠ (0, 0, 2) → (i, j, k) ≠ (0, 1, 3) →
      LinearMap.mulAssociator bnMulD5 (stdBasis4 i) (stdBasis4 j) (stdBasis4 k) = 0 := by
  have hcoord : ∀ x y z w : Fin 4 → ℝ,
      (∀ m, (bnMulD5 (bnMulD5 x y) z) m - (bnMulD5 x (bnMulD5 y z)) m = w m) →
      LinearMap.mulAssociator bnMulD5 x y z = w := fun _ _ _ _ h ↦
    funext fun m ↦ by rw [LinearMap.mulAssociator_apply, sub4_apply]; exact h m
  refine ⟨hcoord _ _ _ _ fun m ↦ ?_, hcoord _ _ _ _ fun m ↦ ?_,
    hcoord _ _ _ _ fun m ↦ ?_, hcoord _ _ _ _ fun m ↦ ?_, fun i j k h1 h2 h3 h4 ↦ ?_⟩
  · rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [bnMulD5_apply, vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [neg4_apply, e1_apply, e2_apply, e3_apply, e4_apply]
  · rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [bnMulD5_apply, vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [neg4_apply, e1_apply, e2_apply, e3_apply, e4_apply]
  · rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [bnMulD5_apply, vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [neg4_apply, e1_apply, e2_apply, e3_apply, e4_apply]
  · rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [bnMulD5_apply, vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [neg4_apply, e1_apply, e2_apply, e3_apply, e4_apply]
  · refine hcoord _ _ _ _ fun m ↦ ?_
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl h1
    all_goals try exact absurd rfl h2
    all_goals try exact absurd rfl h3
    all_goals try exact absurd rfl h4
    all_goals
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [bnMulD5_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
          stdBasis4_apply, zero4_apply] <;>
        grind

/-- Balinsky–Novikov multiplication on `D^6` (Section 5, item 2):
`e₁ · e₃ = e₃`, `e₁ · e₄ = e₄`, `e₂ · e₃ = -e₄`, `e₂ · e₄ = e₃`. -/
def bnMulD6 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 2 => e3
    | 0, 3 => e4
    | 1, 2 => -e4
    | 1, 3 => e3
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD6`. -/
@[simp] theorem bnMulD6_apply (x y : Fin 4 → ℝ) :
    bnMulD6 x y = vec4 0 0 (x 0 * y 2 + x 1 * y 3) (x 0 * y 3 - x 1 * y 2) := by
  funext k; simp only [bnMulD6, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD6` is a compatible Balinsky–Novikov structure on `D^6` (Section 5, item 2). -/
theorem isCompatibleBalinskyNovikov_D6 :
    let _ := lsaD6
    IsCompatibleBalinskyNovikov grading22 bnMulD6 :=
  isCompatibleBN22_of_apply lsaD6 bnMulD6 _ _
    bnMulD6_apply lsaD6_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^7_{pq}` (Section 5, item 3):
`e₁ · e₁ = γ e₂`, `e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = q e₄`. -/
def bnMulD7 (p q γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e2
    | 0, 1 => e2
    | 0, 2 => p • e3
    | 0, 3 => q • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD7`. -/
@[simp] theorem bnMulD7_apply (p q γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD7 p q γ x y =
      vec4 0 (γ * x 0 * y 0 + x 0 * y 1) (p * x 0 * y 2) (q * x 0 * y 3) := by
  funext k; simp only [bnMulD7, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD7 p q γ` is a compatible Balinsky–Novikov structure on `D^7_{pq}` (Section 5, item 3). -/
theorem isCompatibleBalinskyNovikov_D7 (p q γ : ℝ) :
    let _ := lsaD7 p q
    IsCompatibleBalinskyNovikov grading22 (bnMulD7 p q γ) :=
  isCompatibleBN22_of_apply (lsaD7 p q) (bnMulD7 p q γ) _ _
    (bnMulD7_apply p q γ) (lsaD7_bracket_apply p q) fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^8_p` (Section 5, item 4):
`e₁ · e₁ = γ e₂`, `e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃`, `e₁ · e₄ = e₃ + p e₄`. -/
def bnMulD8 (p γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e2
    | 0, 1 => e2
    | 0, 2 => p • e3
    | 0, 3 => e3 + p • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD8`. -/
@[simp] theorem bnMulD8_apply (p γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD8 p γ x y =
      vec4 0 (γ * x 0 * y 0 + x 0 * y 1)
        (p * x 0 * y 2 + x 0 * y 3) (p * x 0 * y 3) := by
  funext k; simp only [bnMulD8, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD8 p γ` is a compatible Balinsky–Novikov structure on `D^8_p` (Section 5, item 4). -/
theorem isCompatibleBalinskyNovikov_D8 (p γ : ℝ) :
    let _ := lsaD8 p
    IsCompatibleBalinskyNovikov grading22 (bnMulD8 p γ) :=
  isCompatibleBN22_of_apply (lsaD8 p) (bnMulD8 p γ) _ _
    (bnMulD8_apply p γ) (lsaD8_bracket_apply p) fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^9_{pq}` (Section 5, item 5):
`e₁ · e₁ = γ e₂`, `e₁ · e₂ = e₂`, `e₁ · e₃ = p e₃ - q e₄`, `e₁ · e₄ = q e₃ + p e₄`. -/
def bnMulD9 (p q γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e2
    | 0, 1 => e2
    | 0, 2 => p • e3 - q • e4
    | 0, 3 => q • e3 + p • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD9`. -/
@[simp] theorem bnMulD9_apply (p q γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD9 p q γ x y =
      vec4 0 (γ * x 0 * y 0 + x 0 * y 1)
        (p * x 0 * y 2 + q * x 0 * y 3)
        (-q * x 0 * y 2 + p * x 0 * y 3) := by
  funext k; simp only [bnMulD9, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD9 p q γ` is a compatible Balinsky–Novikov structure on `D^9_{pq}` (Section 5, item 5). -/
theorem isCompatibleBalinskyNovikov_D9 (p q γ : ℝ) :
    let _ := lsaD9 p q
    IsCompatibleBalinskyNovikov grading22 (bnMulD9 p q γ) :=
  isCompatibleBN22_of_apply (lsaD9 p q) (bnMulD9 p q γ) _ _
    (bnMulD9_apply p q γ) (lsaD9_bracket_apply p q) fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `D^{10}_q` (Section 5, item 6):
`e₁ · e₁ = -e₁`, `e₁ · e₃ = (1/2)(1 + 2q) e₃`, `e₁ · e₄ = (1/2)(2q - 1) e₄`,
`e₂ · e₁ = -e₂`, `e₂ · e₄ = e₃`, `e₃ · e₁ = -e₃`, `e₄ · e₁ = -e₄`. -/
def bnMulD10 (q : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => -e1
    | 0, 2 => ((1 / 2 : ℝ) * (1 + 2 * q)) • e3
    | 0, 3 => ((1 / 2 : ℝ) * (2 * q - 1)) • e4
    | 1, 0 => -e2
    | 1, 3 => e3
    | 2, 0 => -e3
    | 3, 0 => -e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD10`. -/
@[simp] theorem bnMulD10_apply (q : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD10 q x y =
      vec4 (-(x 0 * y 0)) (-(x 1 * y 0))
        ((1 / 2) * (1 + 2 * q) * x 0 * y 2 + x 1 * y 3 - x 2 * y 0)
        ((1 / 2) * (2 * q - 1) * x 0 * y 3 - x 3 * y 0) := by
  funext k; simp only [bnMulD10, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD10 q` is a compatible Balinsky–Novikov structure on `D^{10}_q` (Section 5, item 6). -/
theorem isCompatibleBalinskyNovikov_D10 (q : ℝ) :
    let _ := lsaD10 q
    IsCompatibleBalinskyNovikov grading22 (bnMulD10 q) :=
  isCompatibleBN22_of_apply (lsaD10 q) (bnMulD10 q) _ _
    (bnMulD10_apply q) (lsaD10_bracket_apply q) fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-! ### Table 2: Balinsky–Novikov structures on nontrivial `2|2` Lie superalgebras (Items 7–23) -/

/-- Balinsky–Novikov multiplication on `(D^7_{1/2,1/2})^1` (Section 5, item 7). -/
def bnMulD7Half1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (γ - 1) • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => (γ / 2) • e3
    | 0, 3 => (γ / 2) • e4
    | 1, 0 => (γ - 1) • e2
    | 2, 0 => (γ - 1) • e3
    | 2, 2 => e2
    | 3, 0 => (γ - 1) • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD7Half1`. -/
@[simp] theorem bnMulD7Half1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD7Half1 lam γ x y =
      vec4 ((γ - 1) * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + (γ - 1) * x 1 * y 0 + x 2 * y 2 + x 3 * y 3)
        ((γ / 2) * x 0 * y 2 + (γ - 1) * x 2 * y 0)
        ((γ / 2) * x 0 * y 3 + (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulD7Half1, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD7Half1 lam γ` is a compatible Balinsky–Novikov structure on `(D^7_{1/2,1/2})^1`
(Section 5, item 7). -/
theorem isCompatibleBalinskyNovikov_D7Half1 (lam γ : ℝ) :
    let _ := lsaD7Half1
    IsCompatibleBalinskyNovikov grading22 (bnMulD7Half1 lam γ) :=
  isCompatibleBN22_of_apply lsaD7Half1 (bnMulD7Half1 lam γ) _ _
    (bnMulD7Half1_apply lam γ) lsaD7Half1_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^7_{1/2,1/2})^2` (Section 5, item 8). -/
def bnMulD7Half2 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => (1 + γ) • e2
    | 0, 2 => ((1 / 2 : ℝ) * (1 + γ)) • e3
    | 0, 3 => ((1 / 2 : ℝ) * (1 + γ)) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 2, 2 => e2
    | 3, 0 => γ • e4
    | 3, 3 => -e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD7Half2`. -/
@[simp] theorem bnMulD7Half2_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD7Half2 lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + (1 + γ) * x 0 * y 1 + γ * x 1 * y 0 + x 2 * y 2 - x 3 * y 3)
        ((1 / 2) * (1 + γ) * x 0 * y 2 + γ * x 2 * y 0)
        ((1 / 2) * (1 + γ) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulD7Half2, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD7Half2 lam γ` is a compatible Balinsky–Novikov structure on `(D^7_{1/2,1/2})^2`
(Section 5, item 8). -/
theorem isCompatibleBalinskyNovikov_D7Half2 (lam γ : ℝ) :
    let _ := lsaD7Half2
    IsCompatibleBalinskyNovikov grading22 (bnMulD7Half2 lam γ) :=
  isCompatibleBN22_of_apply lsaD7Half2 (bnMulD7Half2 lam γ) _ _
    (bnMulD7Half2_apply lam γ) lsaD7Half2_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^7_{1/2,1/2})^3` (Section 5, item 9). -/
def bnMulD7Half3 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => (1 + γ) • e2
    | 0, 2 => ((1 / 2 : ℝ) * (1 + γ)) • e3
    | 0, 3 => ((1 / 2 : ℝ) * (1 + γ)) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 2, 2 => e2
    | 3, 0 => γ • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD7Half3`. -/
@[simp] theorem bnMulD7Half3_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD7Half3 lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + (1 + γ) * x 0 * y 1 + γ * x 1 * y 0 + x 2 * y 2)
        ((1 / 2) * (1 + γ) * x 0 * y 2 + γ * x 2 * y 0)
        ((1 / 2) * (1 + γ) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulD7Half3, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD7Half3 lam γ` is a compatible Balinsky–Novikov structure on `(D^7_{1/2,1/2})^3`
(Section 5, item 9). -/
theorem isCompatibleBalinskyNovikov_D7Half3 (lam γ : ℝ) :
    let _ := lsaD7Half3
    IsCompatibleBalinskyNovikov grading22 (bnMulD7Half3 lam γ) :=
  isCompatibleBN22_of_apply lsaD7Half3 (bnMulD7Half3 lam γ) _ _
    (bnMulD7Half3_apply lam γ) lsaD7Half3_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^7_{1-p,p})` (Section 5, item 10). -/
def bnMulD7OneMinusP (p lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (γ - 1) • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => ((1 / 2 : ℝ) * (2 * p + γ - 1)) • e3
    | 0, 3 => ((1 / 2 : ℝ) * (1 - 2 * p + γ)) • e4
    | 1, 0 => (γ - 1) • e2
    | 2, 0 => (γ - 1) • e3
    | 2, 3 => e2
    | 3, 0 => (γ - 1) • e4
    | 3, 2 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD7OneMinusP`. -/
@[simp] theorem bnMulD7OneMinusP_apply (p lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD7OneMinusP p lam γ x y =
      vec4 ((γ - 1) * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + (γ - 1) * x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
        ((1 / 2) * (2 * p + γ - 1) * x 0 * y 2 + (γ - 1) * x 2 * y 0)
        ((1 / 2) * (1 - 2 * p + γ) * x 0 * y 3 + (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulD7OneMinusP, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD7OneMinusP p lam γ` is a compatible Balinsky–Novikov structure on `(D^7_{1-p,p})`
(Section 5, item 10). -/
theorem isCompatibleBalinskyNovikov_D7OneMinusP (p lam γ : ℝ) :
    let _ := lsaD7OneMinusP p
    IsCompatibleBalinskyNovikov grading22 (bnMulD7OneMinusP p lam γ) :=
  isCompatibleBN22_of_apply (lsaD7OneMinusP p) (bnMulD7OneMinusP p lam γ) _ _
    (bnMulD7OneMinusP_apply p lam γ) (lsaD7OneMinusP_bracket_apply p) fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^8_{1/2})` (Section 5, item 11). -/
def bnMulD8Half (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => (1 + γ) • e2
    | 0, 2 => ((1 / 2 : ℝ) * (1 + γ)) • e3
    | 0, 3 => e3 + ((1 / 2 : ℝ) * (1 + γ)) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 3, 0 => γ • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD8Half`. -/
@[simp] theorem bnMulD8Half_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD8Half lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + (1 + γ) * x 0 * y 1 + γ * x 1 * y 0 + x 3 * y 3)
        ((1 / 2) * (1 + γ) * x 0 * y 2 + x 0 * y 3 + γ * x 2 * y 0)
        ((1 / 2) * (1 + γ) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulD8Half, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD8Half lam γ` is a compatible Balinsky–Novikov structure on `(D^8_{1/2})`
(Section 5, item 11). -/
theorem isCompatibleBalinskyNovikov_D8Half (lam γ : ℝ) :
    let _ := lsaD8Half
    IsCompatibleBalinskyNovikov grading22 (bnMulD8Half lam γ) :=
  isCompatibleBN22_of_apply lsaD8Half (bnMulD8Half lam γ) _ _
    (bnMulD8Half_apply lam γ) lsaD8Half_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^9_{1/2,p})` (Section 5, item 12). -/
def bnMulD9Half (p lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (γ - 1) • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => (γ / 2) • e3 - p • e4
    | 0, 3 => p • e3 + (γ / 2) • e4
    | 1, 0 => (γ - 1) • e2
    | 2, 0 => (γ - 1) • e3
    | 2, 2 => e2
    | 3, 0 => (γ - 1) • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD9Half`. -/
@[simp] theorem bnMulD9Half_apply (p lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD9Half p lam γ x y =
      vec4 ((γ - 1) * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + (γ - 1) * x 1 * y 0 + x 2 * y 2 + x 3 * y 3)
        ((γ / 2) * x 0 * y 2 + p * x 0 * y 3 + (γ - 1) * x 2 * y 0)
        (-p * x 0 * y 2 + (γ / 2) * x 0 * y 3 + (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulD9Half, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD9Half p lam γ` is a compatible Balinsky–Novikov structure on `(D^9_{1/2,p})`
(Section 5, item 12). -/
theorem isCompatibleBalinskyNovikov_D9Half (p lam γ : ℝ) :
    let _ := lsaD9Half p
    IsCompatibleBalinskyNovikov grading22 (bnMulD9Half p lam γ) :=
  isCompatibleBN22_of_apply (lsaD9Half p) (bnMulD9Half p lam γ) _ _
    (bnMulD9Half_apply p lam γ) (lsaD9Half_bracket_apply p) fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^{10}_0)^1` (Section 5, item 13). -/
def bnMulD10Zero1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => (1 + γ) • e2
    | 0, 2 => ((1 / 2 : ℝ) * (2 + γ)) • e3
    | 0, 3 => (-lam) • e3 + (γ / 2) • e4
    | 1, 0 => γ • e2
    | 1, 3 => (-γ) • e3
    | 2, 0 => γ • e3
    | 2, 3 => (-(1 / 2 : ℝ)) • e2
    | 3, 0 => (-2 * lam) • e3 + γ • e4
    | 3, 1 => (-2 * (1 + γ)) • e3
    | 3, 2 => (-(1 / 2 : ℝ)) • e2
    | 3, 3 => e1
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD10Zero1`. -/
@[simp] theorem bnMulD10Zero1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD10Zero1 lam γ x y =
      vec4 (γ * x 0 * y 0 + x 3 * y 3)
        (lam * x 0 * y 0 + (1 + γ) * x 0 * y 1 + γ * x 1 * y 0 -
          (1 / 2) * x 2 * y 3 - (1 / 2) * x 3 * y 2)
        ((1 / 2) * (2 + γ) * x 0 * y 2 - lam * x 0 * y 3 - γ * x 1 * y 3 +
          γ * x 2 * y 0 - 2 * lam * x 3 * y 0 - 2 * (1 + γ) * x 3 * y 1)
        ((γ / 2) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulD10Zero1, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD10Zero1 lam γ` is a compatible Balinsky–Novikov structure on `(D^{10}_0)^1`
(Section 5, item 13). -/
theorem isCompatibleBalinskyNovikov_D10Zero1 (lam γ : ℝ) :
    let _ := lsaD10Zero1
    IsCompatibleBalinskyNovikov grading22 (bnMulD10Zero1 lam γ) :=
  isCompatibleBN22_of_apply lsaD10Zero1 (bnMulD10Zero1 lam γ) _ _
    (bnMulD10Zero1_apply lam γ) lsaD10Zero1_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(D^{10}_0)^2` (Section 5, item 14). -/
def bnMulD10Zero2 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (γ - 1) • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => ((1 / 2 : ℝ) * (1 + γ)) • e3
    | 0, 3 => (-lam) • e3 + ((1 / 2 : ℝ) * (γ - 1)) • e4
    | 1, 0 => (γ - 1) • e2
    | 1, 3 => (1 - γ) • e3
    | 2, 0 => (γ - 1) • e3
    | 2, 3 => (1 / 2 : ℝ) • e2
    | 3, 0 => (-2 * lam) • e3 + (γ - 1) • e4
    | 3, 1 => (-2 * γ) • e3
    | 3, 2 => (1 / 2 : ℝ) • e2
    | 3, 3 => -e1
    | _, _ => 0

/-- Coordinate evaluation of `bnMulD10Zero2`. -/
@[simp] theorem bnMulD10Zero2_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulD10Zero2 lam γ x y =
      vec4 ((γ - 1) * x 0 * y 0 - x 3 * y 3)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + (γ - 1) * x 1 * y 0 +
          (1 / 2) * x 2 * y 3 + (1 / 2) * x 3 * y 2)
        ((1 / 2) * (1 + γ) * x 0 * y 2 - lam * x 0 * y 3 + (1 - γ) * x 1 * y 3 +
          (γ - 1) * x 2 * y 0 - 2 * lam * x 3 * y 0 - 2 * γ * x 3 * y 1)
        ((1 / 2) * (γ - 1) * x 0 * y 3 + (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulD10Zero2, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulD10Zero2 lam γ` is a compatible Balinsky–Novikov structure on `(D^{10}_0)^2`
(Section 5, item 14). -/
theorem isCompatibleBalinskyNovikov_D10Zero2 (lam γ : ℝ) :
    let _ := lsaD10Zero2
    IsCompatibleBalinskyNovikov grading22 (bnMulD10Zero2 lam γ) :=
  isCompatibleBN22_of_apply lsaD10Zero2 (bnMulD10Zero2 lam γ) _ _
    (bnMulD10Zero2_apply lam γ) lsaD10Zero2_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(2A_{1,1}+2A)^1` (Section 5, item 15). -/
def bnMul2A11Plus2A1 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1
    | 0, 2 => (γ / 2) • e3
    | 1, 1 => (2 * lam) • e2
    | 1, 3 => lam • e4
    | 2, 0 => γ • e3
    | 2, 2 => e1
    | 3, 1 => (2 * lam) • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMul2A11Plus2A1`. -/
@[simp] theorem bnMul2A11Plus2A1_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMul2A11Plus2A1 lam γ x y =
      vec4 (γ * x 0 * y 0 + x 2 * y 2)
        (2 * lam * x 1 * y 1 + x 3 * y 3)
        ((γ / 2) * x 0 * y 2 + γ * x 2 * y 0)
        (lam * x 1 * y 3 + 2 * lam * x 3 * y 1) := by
  funext k; simp only [bnMul2A11Plus2A1, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMul2A11Plus2A1 lam γ` is a compatible Balinsky–Novikov structure on `(2A_{1,1}+2A)^1`
(Section 5, item 15). -/
theorem isCompatibleBalinskyNovikov_2A11Plus2A1 (lam γ : ℝ) :
    let _ := lsa2A11Plus2A1
    IsCompatibleBalinskyNovikov grading22 (bnMul2A11Plus2A1 lam γ) :=
  isCompatibleBN22_of_apply lsa2A11Plus2A1 (bnMul2A11Plus2A1 lam γ) _ _
    (bnMul2A11Plus2A1_apply lam γ) lsa2A11Plus2A1_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(2A_{1,1}+2A)^2` (Section 5, item 16). -/
def bnMul2A11Plus2A2 (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (2 * γ) • e1
    | 0, 1 => (2 * γ) • e1
    | 0, 2 => γ • e3
    | 0, 3 => γ • e3
    | 1, 0 => (2 * γ) • e1
    | 1, 1 => (-2 * (lam - γ)) • e1 + (2 * lam) • e2
    | 1, 2 => γ • e3
    | 1, 3 => (γ - lam) • e3 + lam • e4
    | 2, 0 => (2 * γ) • e3
    | 2, 1 => (2 * γ) • e3
    | 2, 2 => e1
    | 2, 3 => e1
    | 3, 0 => (2 * γ) • e3
    | 3, 1 => (-2 * (lam - γ)) • e3 + (2 * lam) • e4
    | 3, 2 => e1
    | 3, 3 => e2

/-- Coordinate evaluation of `bnMul2A11Plus2A2`. -/
@[simp] theorem bnMul2A11Plus2A2_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMul2A11Plus2A2 lam γ x y =
      vec4
        (2 * γ * x 0 * y 0 + 2 * γ * x 0 * y 1 + 2 * γ * x 1 * y 0 -
          2 * (lam - γ) * x 1 * y 1 + x 2 * y 2 + x 2 * y 3 + x 3 * y 2)
        (2 * lam * x 1 * y 1 + x 3 * y 3)
        (γ * x 0 * y 2 + γ * x 0 * y 3 + γ * x 1 * y 2 + (γ - lam) * x 1 * y 3 +
          2 * γ * x 2 * y 0 + 2 * γ * x 2 * y 1 + 2 * γ * x 3 * y 0 -
          2 * (lam - γ) * x 3 * y 1)
        (lam * x 1 * y 3 + 2 * lam * x 3 * y 1) := by
  funext k; simp only [bnMul2A11Plus2A2, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMul2A11Plus2A2 lam γ` is a compatible Balinsky–Novikov structure on `(2A_{1,1}+2A)^2`
(Section 5, item 16). -/
theorem isCompatibleBalinskyNovikov_2A11Plus2A2 (lam γ : ℝ) :
    let _ := lsa2A11Plus2A2
    IsCompatibleBalinskyNovikov grading22 (bnMul2A11Plus2A2 lam γ) :=
  isCompatibleBN22_of_apply lsa2A11Plus2A2 (bnMul2A11Plus2A2 lam γ) _ _
    (bnMul2A11Plus2A2_apply lam γ) lsa2A11Plus2A2_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

private def tab2A11Plus2A3 (p lam γ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 0 => vec4 ((2 / p) * (p ^ 2 * γ + lam * (2 * p ^ 2 - 1))) (2 * p * lam) 0 0
  | 0, 1 => vec4 (-2 * p * lam) (2 * p * γ) 0 0
  | 0, 2 => vec4 0 0 ((1 / p) * (p ^ 2 * γ + lam * (p ^ 2 - 1))) lam
  | 0, 3 => vec4 0 0 (-lam) (p * (γ + lam))
  | 1, 0 => vec4 (-2 * p * lam) (2 * p * γ) 0 0
  | 1, 1 => vec4 (-2 * p * γ) (-(2 / p) * (p ^ 2 * lam + (2 * p ^ 2 - 1) * γ)) 0 0
  | 1, 2 => vec4 0 0 (-p * (lam + γ)) γ
  | 1, 3 => vec4 0 0 (-γ) ((1 / p) * ((1 - p ^ 2) * γ - p ^ 2 * lam))
  | 2, 0 => vec4 0 0 ((2 / p) * (p ^ 2 * γ + (p ^ 2 - 1) * lam)) (2 * lam)
  | 2, 1 => vec4 0 0 (-2 * p * (γ + lam)) (2 * γ)
  | 2, 2 => vec4 1 0 0 0
  | 2, 3 => vec4 p p 0 0
  | 3, 0 => vec4 0 0 (-2 * lam) (2 * p * (γ + lam))
  | 3, 1 => vec4 0 0 (-2 * γ) (-(2 / p) * ((p ^ 2 - 1) * γ + p ^ 2 * lam))
  | 3, 2 => vec4 p p 0 0
  | 3, 3 => vec4 0 1 0 0

/-- Balinsky–Novikov multiplication on `(2A_{1,1}+2A)^3_p` (Section 5, item 17, `p ≠ 0`). -/
def bnMul2A11Plus2A3 (p lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable (tab2A11Plus2A3 p lam γ)

/-- Coordinate evaluation of `bnMul2A11Plus2A3`. -/
@[simp] theorem bnMul2A11Plus2A3_apply (p lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMul2A11Plus2A3 p lam γ x y =
      vec4
        ((2 / p) * (p ^ 2 * γ + lam * (2 * p ^ 2 - 1)) * x 0 * y 0 -
          2 * p * lam * x 0 * y 1 - 2 * p * lam * x 1 * y 0 - 2 * p * γ * x 1 * y 1 +
          x 2 * y 2 + p * x 2 * y 3 + p * x 3 * y 2)
        (2 * p * lam * x 0 * y 0 + 2 * p * γ * x 0 * y 1 + 2 * p * γ * x 1 * y 0 -
          (2 / p) * (p ^ 2 * lam + (2 * p ^ 2 - 1) * γ) * x 1 * y 1 +
          p * x 2 * y 3 + p * x 3 * y 2 + x 3 * y 3)
        ((1 / p) * (p ^ 2 * γ + lam * (p ^ 2 - 1)) * x 0 * y 2 - lam * x 0 * y 3 -
          p * (lam + γ) * x 1 * y 2 - γ * x 1 * y 3 +
          (2 / p) * (p ^ 2 * γ + (p ^ 2 - 1) * lam) * x 2 * y 0 -
          2 * p * (γ + lam) * x 2 * y 1 - 2 * lam * x 3 * y 0 - 2 * γ * x 3 * y 1)
        (lam * x 0 * y 2 + p * (γ + lam) * x 0 * y 3 + γ * x 1 * y 2 +
          (1 / p) * ((1 - p ^ 2) * γ - p ^ 2 * lam) * x 1 * y 3 +
          2 * lam * x 2 * y 0 + 2 * γ * x 2 * y 1 + 2 * p * (γ + lam) * x 3 * y 0 -
          (2 / p) * ((p ^ 2 - 1) * γ + p ^ 2 * lam) * x 3 * y 1) := by
  funext k
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [bnMul2A11Plus2A3, tab2A11Plus2A3, bilinOfTable_apply, Fin.sum_univ_four,
      vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring

private theorem tab2A11Plus2A3_h1_0 (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (j k m : Fin 4)
    (hjk : ¬(par22 j = 1 ∧ par22 k = 1)) : tableCond1 (tab2A11Plus2A3 p lam γ) 0 j k m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rcases fin4_cases k with rfl | rfl | rfl | rfl
  all_goals try simp only [par22_two, par22_three, and_self, not_true_eq_false] at hjk
  all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [tableCond1, Fin.sum_univ_four, tab2A11Plus2A3, vec4_zero, vec4_one,
    vec4_two, vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals grind

private theorem tab2A11Plus2A3_h1_1 (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (j k m : Fin 4)
    (hjk : ¬(par22 j = 1 ∧ par22 k = 1)) : tableCond1 (tab2A11Plus2A3 p lam γ) 1 j k m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rcases fin4_cases k with rfl | rfl | rfl | rfl
  all_goals try simp only [par22_two, par22_three, and_self, not_true_eq_false] at hjk
  all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [tableCond1, Fin.sum_univ_four, tab2A11Plus2A3, vec4_zero, vec4_one,
    vec4_two, vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals grind

private theorem tab2A11Plus2A3_h1_odd (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i : Fin 4)
    (hi : i = 2 ∨ i = 3) (j k m : Fin 4) (hj : par22 j = 0) (hk : par22 k = 0) :
    tableCond1 (tab2A11Plus2A3 p lam γ) i j k m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases hi with rfl | rfl <;> rcases fin4_of_par22_zero hj with rfl | rfl <;>
    rcases fin4_of_par22_zero hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [tableCond1, Fin.sum_univ_four, tab2A11Plus2A3, vec4_zero, vec4_one,
    vec4_two, vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals grind

private theorem tab2A11Plus2A3_h3a (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i j k m : Fin 4)
    (hi : par22 i = 1) (hj : par22 j = 1) (hk : par22 k = 0) :
    ∑ a : Fin 4, tab2A11Plus2A3 p lam γ i j a * tab2A11Plus2A3 p lam γ a k m =
      ∑ a : Fin 4, tab2A11Plus2A3 p lam γ i k a * tab2A11Plus2A3 p lam γ a j m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
    rcases fin4_of_par22_zero hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_four, tab2A11Plus2A3, vec4_zero, vec4_one, vec4_two,
    vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add]
  all_goals grind

private theorem tab2A11Plus2A3_h3b (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i j k m : Fin 4)
    (hi : par22 i = 0) (hj : par22 j = 1) (hk : par22 k = 1) :
    ∑ a : Fin 4, tab2A11Plus2A3 p lam γ j k a * tab2A11Plus2A3 p lam γ i a m =
      (∑ a : Fin 4, tab2A11Plus2A3 p lam γ i j a * tab2A11Plus2A3 p lam γ a k m) +
        ∑ a : Fin 4, tab2A11Plus2A3 p lam γ i k a * tab2A11Plus2A3 p lam γ j a m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_of_par22_zero hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
    rcases fin4_of_par22_one hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_four, tab2A11Plus2A3, vec4_zero, vec4_one, vec4_two,
    vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add]
  all_goals grind

private theorem tab2A11Plus2A3_h3c (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i j k m : Fin 4)
    (hi : par22 i = 1) (hj : par22 j = 1) (hk : par22 k = 1) :
    ∑ a : Fin 4, tab2A11Plus2A3 p lam γ j k a * tab2A11Plus2A3 p lam γ i a m =
      (∑ a : Fin 4, tab2A11Plus2A3 p lam γ i j a * tab2A11Plus2A3 p lam γ a k m) +
        ∑ a : Fin 4, tab2A11Plus2A3 p lam γ i k a * tab2A11Plus2A3 p lam γ a j m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
    rcases fin4_of_par22_one hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_four, tab2A11Plus2A3, vec4_zero, vec4_one, vec4_two,
    vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add]
  all_goals grind

/-- `bnMul2A11Plus2A3 p lam γ` is a compatible Balinsky–Novikov structure on `(2A_{1,1}+2A)^3_p`
for every `p ≠ 0` (Section 5, item 17). -/
theorem isCompatibleBalinskyNovikov_2A11Plus2A3 (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) :
    let _ := lsa2A11Plus2A3 p
    IsCompatibleBalinskyNovikov grading22 (bnMul2A11Plus2A3 p lam γ) := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  refine isCompatibleBN22_of_table (lsa2A11Plus2A3 p) (tab2A11Plus2A3 p lam γ)
    (fun i j m hm ↦ ?_) (tab2A11Plus2A3_h1_0 p hp lam γ) (tab2A11Plus2A3_h1_1 p hp lam γ)
    (tab2A11Plus2A3_h1_odd p hp lam γ) (fun i j m hi hj ↦ ?_)
    (fun i j k m ↦ ⟨tab2A11Plus2A3_h3a p hp lam γ i j k m,
      tab2A11Plus2A3_h3b p hp lam γ i j k m, tab2A11Plus2A3_h3c p hp lam γ i j k m⟩)
    (fun i j m ↦ ?_)
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [par22_zero, par22_one, par22_two, par22_three] at hm <;>
      first | exact absurd (by decide) hm | rfl
  · rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
      rfl
  · refine ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩
    · rcases fin4_of_par22_zero hi with rfl | rfl <;> rcases fin4_of_par22_zero hj with rfl | rfl
      all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [lsa2A11Plus2A3_bracket_apply, tab2A11Plus2A3, stdBasis4_apply,
          vec4_zero, vec4_one, vec4_two, vec4_three, div_eq_mul_inv] <;> grind
    · rcases fin4_of_par22_zero hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl
      all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [lsa2A11Plus2A3_bracket_apply, tab2A11Plus2A3, stdBasis4_apply,
          vec4_zero, vec4_one, vec4_two, vec4_three, div_eq_mul_inv] <;> grind
    · rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl
      all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [lsa2A11Plus2A3_bracket_apply, tab2A11Plus2A3, stdBasis4_apply,
          vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

private def tab2A11Plus2A4 (p lam γ : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 0 => vec4 (-(2 / p) * (p ^ 2 * γ - lam * (2 * p ^ 2 + 1))) (-2 * p * lam) 0 0
  | 0, 1 => vec4 (2 * p * lam) (-2 * p * γ) 0 0
  | 0, 2 => vec4 0 0 ((1 / p) * (-p ^ 2 * γ + lam * (p ^ 2 + 1))) lam
  | 0, 3 => vec4 0 0 lam (p * (-γ + lam))
  | 1, 0 => vec4 (2 * p * lam) (-2 * p * γ) 0 0
  | 1, 1 => vec4 (2 * p * γ) (-(2 / p) * (-p ^ 2 * lam + (2 * p ^ 2 + 1) * γ)) 0 0
  | 1, 2 => vec4 0 0 (p * (-γ + lam)) γ
  | 1, 3 => vec4 0 0 γ ((1 / p) * ((-1 - p ^ 2) * γ + p ^ 2 * lam))
  | 2, 0 => vec4 0 0 ((2 / p) * (-p ^ 2 * γ + (p ^ 2 + 1) * lam)) (2 * lam)
  | 2, 1 => vec4 0 0 (-2 * p * (γ - lam)) (2 * γ)
  | 2, 2 => vec4 1 0 0 0
  | 2, 3 => vec4 p (-p) 0 0
  | 3, 0 => vec4 0 0 (2 * lam) (-2 * p * (γ - lam))
  | 3, 1 => vec4 0 0 (2 * γ) (-(2 / p) * ((p ^ 2 + 1) * γ - p ^ 2 * lam))
  | 3, 2 => vec4 p (-p) 0 0
  | 3, 3 => vec4 0 1 0 0

/-- Balinsky–Novikov multiplication on `(2A_{1,1}+2A)^4_p` (Section 5, item 18, `p ≠ 0`). -/
def bnMul2A11Plus2A4 (p lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable (tab2A11Plus2A4 p lam γ)

/-- Coordinate evaluation of `bnMul2A11Plus2A4`. -/
@[simp] theorem bnMul2A11Plus2A4_apply (p lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMul2A11Plus2A4 p lam γ x y =
      vec4
        (-(2 / p) * (p ^ 2 * γ - lam * (2 * p ^ 2 + 1)) * x 0 * y 0 +
          2 * p * lam * x 0 * y 1 + 2 * p * lam * x 1 * y 0 + 2 * p * γ * x 1 * y 1 +
          x 2 * y 2 + p * x 2 * y 3 + p * x 3 * y 2)
        (-2 * p * lam * x 0 * y 0 - 2 * p * γ * x 0 * y 1 - 2 * p * γ * x 1 * y 0 -
          (2 / p) * (-p ^ 2 * lam + (2 * p ^ 2 + 1) * γ) * x 1 * y 1 -
          p * x 2 * y 3 - p * x 3 * y 2 + x 3 * y 3)
        ((1 / p) * (-p ^ 2 * γ + lam * (p ^ 2 + 1)) * x 0 * y 2 + lam * x 0 * y 3 +
          p * (-γ + lam) * x 1 * y 2 + γ * x 1 * y 3 +
          (2 / p) * (-p ^ 2 * γ + (p ^ 2 + 1) * lam) * x 2 * y 0 -
          2 * p * (γ - lam) * x 2 * y 1 + 2 * lam * x 3 * y 0 + 2 * γ * x 3 * y 1)
        (lam * x 0 * y 2 + p * (-γ + lam) * x 0 * y 3 + γ * x 1 * y 2 +
          (1 / p) * ((-1 - p ^ 2) * γ + p ^ 2 * lam) * x 1 * y 3 +
          2 * lam * x 2 * y 0 + 2 * γ * x 2 * y 1 - 2 * p * (γ - lam) * x 3 * y 0 -
          (2 / p) * ((p ^ 2 + 1) * γ - p ^ 2 * lam) * x 3 * y 1) := by
  funext k
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [bnMul2A11Plus2A4, tab2A11Plus2A4, bilinOfTable_apply, Fin.sum_univ_four,
      vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring

private theorem tab2A11Plus2A4_h1_0 (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (j k m : Fin 4)
    (hjk : ¬(par22 j = 1 ∧ par22 k = 1)) : tableCond1 (tab2A11Plus2A4 p lam γ) 0 j k m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rcases fin4_cases k with rfl | rfl | rfl | rfl
  all_goals try simp only [par22_two, par22_three, and_self, not_true_eq_false] at hjk
  all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [tableCond1, Fin.sum_univ_four, tab2A11Plus2A4, vec4_zero, vec4_one,
    vec4_two, vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals grind

private theorem tab2A11Plus2A4_h1_1 (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (j k m : Fin 4)
    (hjk : ¬(par22 j = 1 ∧ par22 k = 1)) : tableCond1 (tab2A11Plus2A4 p lam γ) 1 j k m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rcases fin4_cases k with rfl | rfl | rfl | rfl
  all_goals try simp only [par22_two, par22_three, and_self, not_true_eq_false] at hjk
  all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [tableCond1, Fin.sum_univ_four, tab2A11Plus2A4, vec4_zero, vec4_one,
    vec4_two, vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals grind

private theorem tab2A11Plus2A4_h1_odd (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i : Fin 4)
    (hi : i = 2 ∨ i = 3) (j k m : Fin 4) (hj : par22 j = 0) (hk : par22 k = 0) :
    tableCond1 (tab2A11Plus2A4 p lam γ) i j k m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases hi with rfl | rfl <;> rcases fin4_of_par22_zero hj with rfl | rfl <;>
    rcases fin4_of_par22_zero hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [tableCond1, Fin.sum_univ_four, tab2A11Plus2A4, vec4_zero, vec4_one,
    vec4_two, vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  all_goals grind

private theorem tab2A11Plus2A4_h3a (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i j k m : Fin 4)
    (hi : par22 i = 1) (hj : par22 j = 1) (hk : par22 k = 0) :
    ∑ a : Fin 4, tab2A11Plus2A4 p lam γ i j a * tab2A11Plus2A4 p lam γ a k m =
      ∑ a : Fin 4, tab2A11Plus2A4 p lam γ i k a * tab2A11Plus2A4 p lam γ a j m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
    rcases fin4_of_par22_zero hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_four, tab2A11Plus2A4, vec4_zero, vec4_one, vec4_two,
    vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add]
  all_goals grind

private theorem tab2A11Plus2A4_h3b (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i j k m : Fin 4)
    (hi : par22 i = 0) (hj : par22 j = 1) (hk : par22 k = 1) :
    ∑ a : Fin 4, tab2A11Plus2A4 p lam γ j k a * tab2A11Plus2A4 p lam γ i a m =
      (∑ a : Fin 4, tab2A11Plus2A4 p lam γ i j a * tab2A11Plus2A4 p lam γ a k m) +
        ∑ a : Fin 4, tab2A11Plus2A4 p lam γ i k a * tab2A11Plus2A4 p lam γ j a m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_of_par22_zero hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
    rcases fin4_of_par22_one hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_four, tab2A11Plus2A4, vec4_zero, vec4_one, vec4_two,
    vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add]
  all_goals grind

private theorem tab2A11Plus2A4_h3c (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) (i j k m : Fin 4)
    (hi : par22 i = 1) (hj : par22 j = 1) (hk : par22 k = 1) :
    ∑ a : Fin 4, tab2A11Plus2A4 p lam γ j k a * tab2A11Plus2A4 p lam γ i a m =
      (∑ a : Fin 4, tab2A11Plus2A4 p lam γ i j a * tab2A11Plus2A4 p lam γ a k m) +
        ∑ a : Fin 4, tab2A11Plus2A4 p lam γ i k a * tab2A11Plus2A4 p lam γ a j m := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
    rcases fin4_of_par22_one hk with rfl | rfl <;> rcases fin4_cases m with rfl | rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_four, tab2A11Plus2A4, vec4_zero, vec4_one, vec4_two,
    vec4_three, div_eq_mul_inv, mul_zero, zero_mul, add_zero, zero_add]
  all_goals grind

/-- `bnMul2A11Plus2A4 p lam γ` is a compatible Balinsky–Novikov structure on `(2A_{1,1}+2A)^4_p`
for every `p ≠ 0` (Section 5, item 18). -/
theorem isCompatibleBalinskyNovikov_2A11Plus2A4 (p : ℝ) (hp : p ≠ 0) (lam γ : ℝ) :
    let _ := lsa2A11Plus2A4 p
    IsCompatibleBalinskyNovikov grading22 (bnMul2A11Plus2A4 p lam γ) := by
  have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
  refine isCompatibleBN22_of_table (lsa2A11Plus2A4 p) (tab2A11Plus2A4 p lam γ)
    (fun i j m hm ↦ ?_) (tab2A11Plus2A4_h1_0 p hp lam γ) (tab2A11Plus2A4_h1_1 p hp lam γ)
    (tab2A11Plus2A4_h1_odd p hp lam γ) (fun i j m hi hj ↦ ?_)
    (fun i j k m ↦ ⟨tab2A11Plus2A4_h3a p hp lam γ i j k m,
      tab2A11Plus2A4_h3b p hp lam γ i j k m, tab2A11Plus2A4_h3c p hp lam γ i j k m⟩)
    (fun i j m ↦ ?_)
  · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
      simp only [par22_zero, par22_one, par22_two, par22_three] at hm <;>
      first | exact absurd (by decide) hm | rfl
  · rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl <;>
      rfl
  · refine ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩
    · rcases fin4_of_par22_zero hi with rfl | rfl <;> rcases fin4_of_par22_zero hj with rfl | rfl
      all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [lsa2A11Plus2A4_bracket_apply, tab2A11Plus2A4, stdBasis4_apply,
          vec4_zero, vec4_one, vec4_two, vec4_three, div_eq_mul_inv] <;> grind
    · rcases fin4_of_par22_zero hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl
      all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [lsa2A11Plus2A4_bracket_apply, tab2A11Plus2A4, stdBasis4_apply,
          vec4_zero, vec4_one, vec4_two, vec4_three, div_eq_mul_inv] <;> grind
    · rcases fin4_of_par22_one hi with rfl | rfl <;> rcases fin4_of_par22_one hj with rfl | rfl
      all_goals rcases fin4_cases m with rfl | rfl | rfl | rfl <;>
        simp only [lsa2A11Plus2A4_bracket_apply, tab2A11Plus2A4, stdBasis4_apply,
          vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(C^1_1+A)` (Section 5, item 19). -/
def bnMulC1OnePlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => (γ - 1) • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => ((1 / 2 : ℝ) * (1 + γ)) • e3
    | 0, 3 => ((1 / 2 : ℝ) * (γ - 1)) • e4
    | 1, 0 => (γ - 1) • e2
    | 2, 0 => (γ - 1) • e3
    | 2, 3 => e2
    | 3, 0 => (γ - 1) • e4
    | 3, 2 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulC1OnePlusA`. -/
@[simp] theorem bnMulC1OnePlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulC1OnePlusA lam γ x y =
      vec4 ((γ - 1) * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + (γ - 1) * x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
        ((1 / 2) * (1 + γ) * x 0 * y 2 + (γ - 1) * x 2 * y 0)
        ((1 / 2) * (γ - 1) * x 0 * y 3 + (γ - 1) * x 3 * y 0) := by
  funext k; simp only [bnMulC1OnePlusA, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulC1OnePlusA lam γ` is a compatible Balinsky–Novikov structure on `(C^1_1+A)`
(Section 5, item 19). -/
theorem isCompatibleBalinskyNovikov_C1OnePlusA (lam γ : ℝ) :
    let _ := lsaC1OnePlusA
    IsCompatibleBalinskyNovikov grading22 (bnMulC1OnePlusA lam γ) :=
  isCompatibleBN22_of_apply lsaC1OnePlusA (bnMulC1OnePlusA lam γ) _ _
    (bnMulC1OnePlusA_apply lam γ) lsaC1OnePlusA_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(C^1_{1/2}+A)` (Section 5, item 20). -/
def bnMulC1HalfPlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => (1 + γ) • e2
    | 0, 2 => ((1 / 2 : ℝ) * (1 + γ)) • e3
    | 0, 3 => (γ / 2) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 2, 2 => e2
    | 3, 0 => γ • e4
    | _, _ => 0

/-- Coordinate evaluation of `bnMulC1HalfPlusA`. -/
@[simp] theorem bnMulC1HalfPlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulC1HalfPlusA lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + (1 + γ) * x 0 * y 1 + γ * x 1 * y 0 + x 2 * y 2)
        ((1 / 2) * (1 + γ) * x 0 * y 2 + γ * x 2 * y 0)
        ((γ / 2) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulC1HalfPlusA, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulC1HalfPlusA lam γ` is a compatible Balinsky–Novikov structure on `(C^1_{1/2}+A)`
(Section 5, item 20). -/
theorem isCompatibleBalinskyNovikov_C1HalfPlusA (lam γ : ℝ) :
    let _ := lsaC1HalfPlusA
    IsCompatibleBalinskyNovikov grading22 (bnMulC1HalfPlusA lam γ) :=
  isCompatibleBN22_of_apply lsaC1HalfPlusA (bnMulC1HalfPlusA lam γ) _ _
    (bnMulC1HalfPlusA_apply lam γ) lsaC1HalfPlusA_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(C^2_{-1}+A)` (Section 5, item 21). -/
def bnMulC2Neg1PlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => ((1 / 2 : ℝ) * (2 + γ)) • e3
    | 0, 3 => ((1 / 2 : ℝ) * (γ - 2)) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 2, 3 => e2
    | 3, 0 => γ • e4
    | 3, 2 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulC2Neg1PlusA`. -/
@[simp] theorem bnMulC2Neg1PlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulC2Neg1PlusA lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + γ * x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
        ((1 / 2) * (2 + γ) * x 0 * y 2 + γ * x 2 * y 0)
        ((1 / 2) * (γ - 2) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulC2Neg1PlusA, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulC2Neg1PlusA lam γ` is a compatible Balinsky–Novikov structure on `(C^2_{-1}+A)`
(Section 5, item 21). -/
theorem isCompatibleBalinskyNovikov_C2Neg1PlusA (lam γ : ℝ) :
    let _ := lsaC2Neg1PlusA
    IsCompatibleBalinskyNovikov grading22 (bnMulC2Neg1PlusA lam γ) :=
  isCompatibleBN22_of_apply lsaC2Neg1PlusA (bnMulC2Neg1PlusA lam γ) _ _
    (bnMulC2Neg1PlusA_apply lam γ) lsaC2Neg1PlusA_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(C^3+A)` (Section 5, item 22). -/
def bnMulC3PlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => (γ / 2) • e3
    | 0, 3 => e3 + (γ / 2) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 3, 0 => γ • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulC3PlusA`. -/
@[simp] theorem bnMulC3PlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulC3PlusA lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + γ * x 1 * y 0 + x 3 * y 3)
        ((γ / 2) * x 0 * y 2 + x 0 * y 3 + γ * x 2 * y 0)
        ((γ / 2) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulC3PlusA, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulC3PlusA lam γ` is a compatible Balinsky–Novikov structure on `(C^3+A)`
(Section 5, item 22). -/
theorem isCompatibleBalinskyNovikov_C3PlusA (lam γ : ℝ) :
    let _ := lsaC3PlusA
    IsCompatibleBalinskyNovikov grading22 (bnMulC3PlusA lam γ) :=
  isCompatibleBN22_of_apply lsaC3PlusA (bnMulC3PlusA lam γ) _ _
    (bnMulC3PlusA_apply lam γ) lsaC3PlusA_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

/-- Balinsky–Novikov multiplication on `(C^5_0+A)` (Section 5, item 23). -/
def bnMulC5ZeroPlusA (lam γ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  bilinOfTable fun
    | 0, 0 => γ • e1 + lam • e2
    | 0, 1 => γ • e2
    | 0, 2 => (γ / 2) • e3 - e4
    | 0, 3 => e3 + (γ / 2) • e4
    | 1, 0 => γ • e2
    | 2, 0 => γ • e3
    | 2, 2 => e2
    | 3, 0 => γ • e4
    | 3, 3 => e2
    | _, _ => 0

/-- Coordinate evaluation of `bnMulC5ZeroPlusA`. -/
@[simp] theorem bnMulC5ZeroPlusA_apply (lam γ : ℝ) (x y : Fin 4 → ℝ) :
    bnMulC5ZeroPlusA lam γ x y =
      vec4 (γ * x 0 * y 0)
        (lam * x 0 * y 0 + γ * x 0 * y 1 + γ * x 1 * y 0 + x 2 * y 2 + x 3 * y 3)
        ((γ / 2) * x 0 * y 2 + x 0 * y 3 + γ * x 2 * y 0)
        (-(x 0 * y 2) + (γ / 2) * x 0 * y 3 + γ * x 3 * y 0) := by
  funext k; simp only [bnMulC5ZeroPlusA, bilinOfTable_apply, Fin.sum_univ_four]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
    grind [zero4_apply, add4_apply, sub4_apply, neg4_apply, smul4_apply,
      e1_apply, e2_apply, e3_apply, e4_apply]

/-- `bnMulC5ZeroPlusA lam γ` is a compatible Balinsky–Novikov structure on `(C^5_0+A)`
(Section 5, item 23). -/
theorem isCompatibleBalinskyNovikov_C5ZeroPlusA (lam γ : ℝ) :
    let _ := lsaC5ZeroPlusA
    IsCompatibleBalinskyNovikov grading22 (bnMulC5ZeroPlusA lam γ) :=
  isCompatibleBN22_of_apply lsaC5ZeroPlusA (bnMulC5ZeroPlusA lam γ) _ _
    (bnMulC5ZeroPlusA_apply lam γ) lsaC5ZeroPlusA_bracket_apply fun _ _ _ _ _ _ k ↦ by
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind

end Papers.arxiv_2410_01520
