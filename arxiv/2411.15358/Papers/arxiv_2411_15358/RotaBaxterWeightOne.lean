module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Rota-type
   operators on 2-dimensional dendriform algebras", arXiv:2411.15358,
   https://arxiv.org/abs/2411.15358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15358.Algebras

/-!
# Rota–Baxter Operators of Weight `1` on `Dend_2^2(\alpha)` through `Dend_2^{12}`

Complete classification of `ℂ`-linear Rota–Baxter operators `P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ` of weight `1`
on each of the eleven two-dimensional complex dendriform algebras `Dend_2^2(\alpha)` (`\alpha : ℂ`)
and `Dend_2^3, ..., Dend_2^{12}` (`main.tex`, Table 2). All proofs are verified under standard
Lean axioms.
-/

namespace Papers.arxiv_2411_15358

open DendriformAlgebra hiding Equiv

public section

section Helpers

private theorem sq_eq_zero_of_complex {x : ℂ} (h : x ^ 2 = 0) : x = 0 := by
  have h' : x * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').elim id id

private theorem zero_or_neg_one_of_mul_add_one {x : ℂ} (h : x * (x + 1) = 0) :
    x = 0 ∨ x = -1 := by
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

private def rotaBaxterOneEq (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ)
    (u v : Vec2 ℂ) : Prop :=
  (A.prec (P u) (P v) 0 = P (A.prec (P u) v + A.prec u (P v) + A.prec u v) 0) ∧
  (A.prec (P u) (P v) 1 = P (A.prec (P u) v + A.prec u (P v) + A.prec u v) 1) ∧
  (A.succ (P u) (P v) 0 = P (A.succ (P u) v + A.succ u (P v) + A.succ u v) 0) ∧
  (A.succ (P u) (P v) 1 = P (A.succ (P u) v + A.succ u (P v) + A.succ u v) 1)

private theorem isDendriformRotaBaxterOne_iff_eq
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter A 1 P ↔
      rotaBaxterOneEq A P (e₁ ℂ) (e₁ ℂ) ∧ rotaBaxterOneEq A P (e₁ ℂ) (e₂ ℂ) ∧
      rotaBaxterOneEq A P (e₂ ℂ) (e₁ ℂ) ∧ rotaBaxterOneEq A P (e₂ ℂ) (e₂ ℂ) := by
  rw [isRotaBaxter_iff_basis A (stdBasis2 ℂ) 1 P,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [stdBasis2_zero, stdBasis2_one, one_smul, funext_iff, Fin.forall_fin_two,
    rotaBaxterOneEq]
  tauto

private theorem isDendriformRotaBaxterOne_linOpOfMat_iff
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) :
    IsRotaBaxter A 1 (linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂) ↔
      let P := linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![a₁₁, a₁₂] ![1, 0] + A.prec ![1, 0] ![a₁₁, a₁₂] +
          A.prec ![1, 0] ![1, 0]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![a₁₁, a₁₂] ![1, 0] + A.prec ![1, 0] ![a₁₁, a₁₂] +
          A.prec ![1, 0] ![1, 0]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![a₁₁, a₁₂] ![1, 0] + A.succ ![1, 0] ![a₁₁, a₁₂] +
          A.succ ![1, 0] ![1, 0]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![a₁₁, a₁₂] ![1, 0] + A.succ ![1, 0] ![a₁₁, a₁₂] +
          A.succ ![1, 0] ![1, 0]) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![a₁₁, a₁₂] ![0, 1] + A.prec ![1, 0] ![a₂₁, a₂₂] +
          A.prec ![1, 0] ![0, 1]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![a₁₁, a₁₂] ![0, 1] + A.prec ![1, 0] ![a₂₁, a₂₂] +
          A.prec ![1, 0] ![0, 1]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![a₁₁, a₁₂] ![0, 1] + A.succ ![1, 0] ![a₂₁, a₂₂] +
          A.succ ![1, 0] ![0, 1]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![a₁₁, a₁₂] ![0, 1] + A.succ ![1, 0] ![a₂₁, a₂₂] +
          A.succ ![1, 0] ![0, 1]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![a₂₁, a₂₂] ![1, 0] + A.prec ![0, 1] ![a₁₁, a₁₂] +
          A.prec ![0, 1] ![1, 0]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![a₂₁, a₂₂] ![1, 0] + A.prec ![0, 1] ![a₁₁, a₁₂] +
          A.prec ![0, 1] ![1, 0]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![a₂₁, a₂₂] ![1, 0] + A.succ ![0, 1] ![a₁₁, a₁₂] +
          A.succ ![0, 1] ![1, 0]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![a₂₁, a₂₂] ![1, 0] + A.succ ![0, 1] ![a₁₁, a₁₂] +
          A.succ ![0, 1] ![1, 0]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![a₂₁, a₂₂] ![0, 1] + A.prec ![0, 1] ![a₂₁, a₂₂] +
          A.prec ![0, 1] ![0, 1]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![a₂₁, a₂₂] ![0, 1] + A.prec ![0, 1] ![a₂₁, a₂₂] +
          A.prec ![0, 1] ![0, 1]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![a₂₁, a₂₂] ![0, 1] + A.succ ![0, 1] ![a₂₁, a₂₂] +
          A.succ ![0, 1] ![0, 1]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![a₂₁, a₂₂] ![0, 1] + A.succ ![0, 1] ![a₂₁, a₂₂] +
          A.succ ![0, 1] ![0, 1]) 1) := by
  rw [isDendriformRotaBaxterOne_iff_eq]
  simp only [rotaBaxterOneEq, linOpOfMat_e₁, linOpOfMat_e₂]
  simp only [e₁_def, e₂_def]
  tauto

end Helpers

section Classification

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^2(\alpha)` over `ℂ`. -/
theorem rotaBaxterOne_dend2_2 (α : ℂ) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_2 α) 1 P ↔
      ∃ a₁₁ a₁₂ a₂₂ : ℂ, a₁₁ ^ 2 = (2 * a₁₁ + 1) * a₂₂ ∧
        P = linOpOfMat a₁₁ a₁₂ 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_2_prec, dend2_2_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, _, _, _, _, _, _, _, _, _, _, h22p1, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22p1)
    refine ⟨a₁₁, a₁₂, a₂₂, ?_, by simp [ha21]⟩
    linear_combination h11p1
  · rintro ⟨b₁₁, b₁₂, b₂₂, h_eq, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨by ring, ?_, by ring, ?_, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · linear_combination h_eq
    · linear_combination α * h_eq

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^3` over `ℂ`. -/
theorem rotaBaxterOne_dend2_3 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_3 ℂ) 1 P ↔
      P = 0 ∨ P = linOpOfMat (-1) 0 0 (-1) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat (-1) a₁₂ 0 0) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 (-1)) ∨
      (∃ a₁₂ a₂₁ a₂₂ : ℂ, a₂₁ ≠ 0 ∧ a₂₁ * a₁₂ = -a₂₂ * (a₂₂ + 1) ∧
        P = linOpOfMat (-a₂₂ - 1) a₁₂ a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_3_prec, dend2_3_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, _, _, _, h12s0, h12s1, _, _, _, _, _, _, _, _⟩
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha11 := zero_or_neg_one_of_mul_add_one
        (by linear_combination -h11p0 : a₁₁ * (a₁₁ + 1) = 0)
      have ha22 := zero_or_neg_one_of_mul_add_one
        (by linear_combination -h12s1 : a₂₂ * (a₂₂ + 1) = 0)
      rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 0 := by linear_combination -h11p1
        exact Or.inl (by simp [ha12, linOpOfMat_zero])
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁₂, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨a₁₂, rfl⟩))
      · have ha12 : a₁₂ = 0 := by linear_combination h11p1
        exact Or.inr (Or.inl (by simp [ha12]))
    · have hsum : a₁₁ + a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h12s0 :
          (a₁₁ + a₂₂ + 1) * a₂₁ = 0)).resolve_right ha21
      have ha11 : a₁₁ = -a₂₂ - 1 := by linear_combination hsum
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁₂, a₂₁, a₂₂, ha21, ?_, by rw [ha11]⟩)))
      linear_combination -h12s1
  · rintro (h0 | h11 | ⟨b₁₂, h10⟩ | ⟨b₁₂, h01⟩ | ⟨b₁₂, b₂₁, b₂₂, hb21, h_rel, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h11.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h10.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h01.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      have hb12 : b₁₂ = -b₂₂ * (b₂₂ + 1) / b₂₁ :=
        eq_div_of_mul_eq hb21 (by linear_combination h_rel)
      subst hb12
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^4` over `ℂ`. -/
theorem rotaBaxterOne_dend2_4 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_4 ℂ) 1 P ↔
      ∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_4_prec, dend2_4_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, h11s1, _, _, _, _, _, h21p1, _, _, _, _, h22s0, _⟩
    have ha11 := zero_or_neg_one_of_mul_add_one
      (by linear_combination -h11s0 : a₁₁ * (a₁₁ + 1) = 0)
    have ha22 := zero_or_neg_one_of_mul_add_one
      (by linear_combination -h21p1 : a₂₂ * (a₂₂ + 1) = 0)
    have ha21 : a₂₁ = 0 := mul_self_eq_zero.mp (by linear_combination h22s0 : a₂₁ * a₂₁ = 0)
    have ha12 : a₁₂ = 0 := by
      rcases ha11 with rfl | rfl
      · linear_combination -h11s1
      · linear_combination h11s1
    exact ⟨a₁₁, a₂₂, ha11, ha22, by simp [ha12, ha21]⟩
  · rintro ⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^5` over `ℂ`. -/
theorem rotaBaxterOne_dend2_5 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_5 ℂ) 1 P ↔
      P = 0 ∨ P = linOpOfMat (-1) 0 0 (-1) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat (-1) a₁₂ 0 0) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 (-1)) ∨
      (∃ a₁₂ a₂₁ a₂₂ : ℂ, a₂₁ ≠ 0 ∧ a₂₁ * a₁₂ = -a₂₂ * (a₂₂ + 1) ∧
        P = linOpOfMat (-a₂₂ - 1) a₁₂ a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_5_prec, dend2_5_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, h11s1, h12p0, h12p1, _, _, _, _, _, _, _, _, _, _⟩
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha11 := zero_or_neg_one_of_mul_add_one
        (by linear_combination -h11s0 : a₁₁ * (a₁₁ + 1) = 0)
      have ha22 := zero_or_neg_one_of_mul_add_one
        (by linear_combination h12p1 : a₂₂ * (a₂₂ + 1) = 0)
      rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 0 := by linear_combination -h11s1
        exact Or.inl (by simp [ha12, linOpOfMat_zero])
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁₂, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨a₁₂, rfl⟩))
      · have ha12 : a₁₂ = 0 := by linear_combination h11s1
        exact Or.inr (Or.inl (by simp [ha12]))
    · have hsum : a₁₁ + a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h12p0 :
          (a₁₁ + a₂₂ + 1) * a₂₁ = 0)).resolve_right ha21
      have ha11 : a₁₁ = -a₂₂ - 1 := by linear_combination hsum
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁₂, a₂₁, a₂₂, ha21, ?_, by rw [ha11]⟩)))
      linear_combination h12p1
  · rintro (h0 | h11 | ⟨b₁₂, h10⟩ | ⟨b₁₂, h01⟩ | ⟨b₁₂, b₂₁, b₂₂, hb21, h_rel, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h11.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h10.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h01.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      have hb12 : b₁₂ = -b₂₂ * (b₂₂ + 1) / b₂₁ :=
        eq_div_of_mul_eq hb21 (by linear_combination h_rel)
      subst hb12
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^6` over `ℂ`. -/
theorem rotaBaxterOne_dend2_6 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_6 ℂ) 1 P ↔
      ∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_6_prec, dend2_6_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, _, _, _, _, _, _, _, _, _, _, _, h22s0, h22s1⟩
    have ha11 := zero_or_neg_one_of_mul_add_one
      (by linear_combination -h11p0 : a₁₁ * (a₁₁ + 1) = 0)
    have ha22 := zero_or_neg_one_of_mul_add_one
      (by linear_combination -h22s1 : a₂₂ * (a₂₂ + 1) = 0)
    have ha12 : a₁₂ = 0 := by
      rcases ha11 with rfl | rfl
      · linear_combination -h11p1
      · linear_combination h11p1
    have ha21 : a₂₁ = 0 := by
      rcases ha22 with rfl | rfl
      · linear_combination -h22s0
      · linear_combination h22s0
    exact ⟨a₁₁, a₂₂, ha11, ha22, by simp [ha12, ha21]⟩
  · rintro ⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^7` over `ℂ`. -/
theorem rotaBaxterOne_dend2_7 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_7 ℂ) 1 P ↔
      (∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
      P = linOpOfMat (-1) (-1) 0 0 ∨ P = linOpOfMat 0 1 0 (-1) ∨
      P = linOpOfMat (-1) 0 1 0 ∨ P = linOpOfMat 0 0 (-1) (-1) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_7_prec, dend2_7_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, h11s0, h11s1, _, h12p1, h12s0, _, _, _, _, _, h22p0, _, _, _⟩
    have ha12_21 : a₁₂ * a₂₁ = 0 := by linear_combination h11p0
    have ha11 := zero_or_neg_one_of_mul_add_one
      (by linear_combination -h11s0 - ha12_21 : a₁₁ * (a₁₁ + 1) = 0)
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      rcases ha11 with rfl | rfl
      · have h1 : a₁₂ * (a₂₂ + 1) = 0 := by linear_combination -h11s1
        rcases mul_eq_zero.mp h1 with rfl | h22
        · have ha22 := zero_or_neg_one_of_mul_add_one
            (by linear_combination h12p1 : a₂₂ * (a₂₂ + 1) = 0)
          exact Or.inl ⟨0, a₂₂, Or.inl rfl, ha22, rfl⟩
        · have ha22 : a₂₂ = -1 := eq_neg_of_add_eq_zero_left h22
          subst ha22
          rcases mul_eq_zero.mp (by linear_combination h11p1 : a₁₂ * (a₁₂ - 1) = 0) with
            rfl | h12
          · exact Or.inl ⟨0, -1, Or.inl rfl, Or.inr rfl, rfl⟩
          · have ha12 : a₁₂ = 1 := sub_eq_zero.mp h12
            subst ha12
            exact Or.inr (Or.inr (Or.inl rfl))
      · have h1 : a₁₂ * a₂₂ = 0 := by linear_combination -h11s1
        rcases mul_eq_zero.mp h1 with rfl | rfl
        · have ha22 := zero_or_neg_one_of_mul_add_one
            (by linear_combination h12p1 : a₂₂ * (a₂₂ + 1) = 0)
          exact Or.inl ⟨-1, a₂₂, Or.inr rfl, ha22, rfl⟩
        · have h12 := zero_or_neg_one_of_mul_add_one
            (by linear_combination h11p1 : a₁₂ * (a₁₂ + 1) = 0)
          rcases h12 with rfl | rfl
          · exact Or.inl ⟨-1, 0, Or.inr rfl, Or.inl rfl, rfl⟩
          · exact Or.inr (Or.inl rfl)
    · have ha12 : a₁₂ = 0 := (mul_eq_zero.mp ha12_21).resolve_right ha21
      subst ha12
      have hsum : a₁₁ + a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h12s0 : (a₁₁ + a₂₂ + 1) * a₂₁ = 0)).resolve_right
          ha21
      have h22p : -a₂₁ + 2 * a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h22p0 :
          (-a₂₁ + 2 * a₂₂ + 1) * a₂₁ = 0)).resolve_right ha21
      rcases ha11 with rfl | rfl
      · have ha22 : a₂₂ = -1 := by linear_combination hsum
        have ha21' : a₂₁ = -1 := by linear_combination -h22p + 2 * ha22
        subst ha22 ha21'
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · have ha22 : a₂₂ = 0 := by linear_combination hsum
        have ha21' : a₂₁ = 1 := by linear_combination -h22p + 2 * ha22
        subst ha22 ha21'
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rintro (⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩ | h_mat)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rcases h_mat with h | h | h | h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h.symm <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^8` over `ℂ`. -/
theorem rotaBaxterOne_dend2_8 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_8 ℂ) 1 P ↔
      P = 0 ∨ P = linOpOfMat (-1) 0 0 (-1) ∨ P = linOpOfMat (-1) (-1) 0 0 ∨
      P = linOpOfMat (-1) (-1) 0 (-1) ∨ P = linOpOfMat 0 1 0 0 ∨
      P = linOpOfMat 0 1 0 (-1) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_8_prec, dend2_8_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, _, _, _, _, h12s1, _, _, _, _, _, _, h22s0, _⟩
    have ha21 : a₂₁ = 0 := mul_self_eq_zero.mp (by linear_combination -h22s0 : a₂₁ * a₂₁ = 0)
    subst ha21
    have ha11 := zero_or_neg_one_of_mul_add_one (by linear_combination -h11p0 : a₁₁ * (a₁₁ + 1) = 0)
    have ha22 := zero_or_neg_one_of_mul_add_one (by linear_combination -h12s1 : a₂₂ * (a₂₂ + 1) = 0)
    rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
    · have h12 : a₁₂ = 0 ∨ a₁₂ = 1 := by
        rcases mul_eq_zero.mp (by linear_combination h11p1 : a₁₂ * (a₁₂ - 1) = 0) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h12 with rfl | rfl
      · exact Or.inl linOpOfMat_zero
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have ha12 : a₁₂ = 1 := by
        have hsq : (a₁₂ - 1) ^ 2 = 0 := by linear_combination h11p1
        exact sub_eq_zero.mp (sq_eq_zero_of_complex hsq)
      subst ha12
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · have ha12 : a₁₂ = -1 := by
        have hsq : (a₁₂ + 1) ^ 2 = 0 := by linear_combination h11p1
        exact eq_neg_of_add_eq_zero_left (sq_eq_zero_of_complex hsq)
      subst ha12
      exact Or.inr (Or.inr (Or.inl rfl))
    · have h12 := zero_or_neg_one_of_mul_add_one
        (by linear_combination h11p1 : a₁₂ * (a₁₂ + 1) = 0)
      rcases h12 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rintro (h0 | h_mat)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rcases h_mat with h | h | h | h | h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h.symm <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^9` over `ℂ`. -/
theorem rotaBaxterOne_dend2_9 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_9 ℂ) 1 P ↔
      (∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
      P = linOpOfMat (-1) (-1) 0 0 ∨ P = linOpOfMat 0 1 0 (-1) ∨
      P = linOpOfMat (-1) 0 1 0 ∨ P = linOpOfMat 0 0 (-1) (-1) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_9_prec, dend2_9_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, h11s1, _, _, _, _, h21p0, h21p1, _, _, _, _, h22s0, h22s1⟩
    have ha22 := zero_or_neg_one_of_mul_add_one
      (by linear_combination -h22s1 : a₂₂ * (a₂₂ + 1) = 0)
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha11 := zero_or_neg_one_of_mul_add_one
        (by linear_combination -h11p0 : a₁₁ * (a₁₁ + 1) = 0)
      by_cases ha12 : a₁₂ = 0
      · exact Or.inl ⟨a₁₁, a₂₂, ha11, ha22, by simp [ha12]⟩
      · have hsum : a₁₁ + a₂₂ + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h11p1 : a₁₂ * (a₁₁ + a₂₂ + 1) = 0)).resolve_left
            ha12
        have hdiff : a₁₂ - a₁₁ + a₂₂ = 0 :=
          (mul_eq_zero.mp (by linear_combination h11s1 : a₁₂ * (a₁₂ - a₁₁ + a₂₂) = 0)).resolve_left
            ha12
        rcases ha11 with rfl | rfl
        · have ha22' : a₂₂ = -1 := by linear_combination hsum
          have ha12' : a₁₂ = 1 := by linear_combination hdiff - ha22'
          subst ha22' ha12'
          exact Or.inr (Or.inr (Or.inl rfl))
        · have ha22' : a₂₂ = 0 := by linear_combination hsum
          have ha12' : a₁₂ = -1 := by linear_combination hdiff - ha22'
          subst ha22' ha12'
          exact Or.inr (Or.inl rfl)
    · have hsum : a₁₁ + a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h21p0 : (a₁₁ + a₂₂ + 1) * a₂₁ = 0)).resolve_right
          ha21
      have h22s : -a₂₁ + 2 * a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp
          (by linear_combination -h22s0 : (-a₂₁ + 2 * a₂₂ + 1) * a₂₁ = 0)).resolve_right ha21
      have ha22_eq : a₂₂ * (a₂₂ + 1) = 0 := by rcases ha22 with rfl | rfl <;> ring
      have ha12 : a₁₂ = 0 := by
        have h1 : a₂₁ * a₁₂ = 0 := by linear_combination -h21p1 - ha22_eq
        exact (mul_eq_zero.mp h1).resolve_left ha21
      subst ha12
      rcases ha22 with rfl | rfl
      · have ha11 : a₁₁ = -1 := by linear_combination hsum
        have ha21' : a₂₁ = 1 := by linear_combination -h22s
        subst ha11 ha21'
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have ha11 : a₁₁ = 0 := by linear_combination hsum
        have ha21' : a₂₁ = -1 := by linear_combination -h22s
        subst ha11 ha21'
        exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩ | h_mat)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rcases h_mat with h | h | h | h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h.symm <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^{10}` over `ℂ`. -/
theorem rotaBaxterOne_dend2_10 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_10 ℂ) 1 P ↔
      P = 0 ∨ P = linOpOfMat (-1) 0 0 (-1) ∨ P = linOpOfMat (-1) (-1) 0 0 ∨
      P = linOpOfMat (-1) (-1) 0 (-1) ∨ P = linOpOfMat 0 1 0 0 ∨
      P = linOpOfMat 0 1 0 (-1) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_10_prec, dend2_10_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, h11s1, _, _, _, _, _, h21p1, _, _, h22p0, _, _, _⟩
    have ha21 : a₂₁ = 0 := mul_self_eq_zero.mp (by linear_combination -h22p0 : a₂₁ * a₂₁ = 0)
    subst ha21
    have ha11 := zero_or_neg_one_of_mul_add_one (by linear_combination -h11s0 : a₁₁ * (a₁₁ + 1) = 0)
    have ha22 := zero_or_neg_one_of_mul_add_one (by linear_combination -h21p1 : a₂₂ * (a₂₂ + 1) = 0)
    rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
    · have h12 : a₁₂ = 0 ∨ a₁₂ = 1 := by
        rcases mul_eq_zero.mp (by linear_combination h11s1 : a₁₂ * (a₁₂ - 1) = 0) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h12 with rfl | rfl
      · exact Or.inl linOpOfMat_zero
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have ha12 : a₁₂ = 1 := by
        have hsq : (a₁₂ - 1) ^ 2 = 0 := by linear_combination h11s1
        exact sub_eq_zero.mp (sq_eq_zero_of_complex hsq)
      subst ha12
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · have ha12 : a₁₂ = -1 := by
        have hsq : (a₁₂ + 1) ^ 2 = 0 := by linear_combination h11s1
        exact eq_neg_of_add_eq_zero_left (sq_eq_zero_of_complex hsq)
      subst ha12
      exact Or.inr (Or.inr (Or.inl rfl))
    · have h12 := zero_or_neg_one_of_mul_add_one
        (by linear_combination h11s1 : a₁₂ * (a₁₂ + 1) = 0)
      rcases h12 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rintro (h0 | h_mat)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · rcases h_mat with h | h | h | h | h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h.symm <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^{11}` over `ℂ`. -/
theorem rotaBaxterOne_dend2_11 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_11 ℂ) 1 P ↔
      ∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_11_prec, dend2_11_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, h11s0, h11s1, _, _, _, _, _, h21p1, _, _, h22p0, _, _, _⟩
    have ha21 : a₂₁ = 0 := mul_self_eq_zero.mp (by linear_combination -h22p0 : a₂₁ * a₂₁ = 0)
    subst ha21
    have ha11 := zero_or_neg_one_of_mul_add_one (by linear_combination -h11s0 : a₁₁ * (a₁₁ + 1) = 0)
    have ha22 := zero_or_neg_one_of_mul_add_one (by linear_combination -h21p1 : a₂₂ * (a₂₂ + 1) = 0)
    have ha12 : a₁₂ = 0 := by
      rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
      · linear_combination -h11s1
      · linear_combination h11p1
      · linear_combination -h11p1
      · linear_combination h11s1
    exact ⟨a₁₁, a₂₂, ha11, ha22, by simp [ha12]⟩
  · rintro ⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Rota–Baxter operators of weight `1` on `Dend_2^{12}` over `ℂ`. -/
theorem rotaBaxterOne_dend2_12 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_12 ℂ) 1 P ↔
      ∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = -1) ∧ (a₂₂ = 0 ∨ a₂₂ = -1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxterOne_linOpOfMat_iff]
  simp only [dend2_12_prec, dend2_12_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, h11s1, _, _, _, h12s1, _, _, _, _, _, _, h22s0, _⟩
    have ha21 : a₂₁ = 0 := mul_self_eq_zero.mp (by linear_combination -h22s0 : a₂₁ * a₂₁ = 0)
    subst ha21
    have ha11 := zero_or_neg_one_of_mul_add_one (by linear_combination -h11p0 : a₁₁ * (a₁₁ + 1) = 0)
    have ha22 := zero_or_neg_one_of_mul_add_one (by linear_combination -h12s1 : a₂₂ * (a₂₂ + 1) = 0)
    have ha12 : a₁₂ = 0 := by
      rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
      · linear_combination -h11p1
      · linear_combination h11s1
      · linear_combination -h11s1
      · linear_combination h11p1
    exact ⟨a₁₁, a₂₂, ha11, ha22, by simp [ha12]⟩
  · rintro ⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Classification

end

end Papers.arxiv_2411_15358
