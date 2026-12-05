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
# Averaging Operators on `Dend_2^2(\alpha)` through `Dend_2^{12}`

Complete classification of `ℂ`-linear averaging operators `P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ` on each of
the eleven remaining two-dimensional complex dendriform algebras `Dend_2^2(\alpha)` (`\alpha : ℂ`)
and `Dend_2^3, ..., Dend_2^{12}` (`main.tex`, Table 5). All proofs are verified under standard
Lean axioms.
-/

namespace Papers.arxiv_2411_15358

open DendriformAlgebra hiding Equiv

public section

section Helpers

private theorem sq_eq_zero_of_complex {x : ℂ} (h : x ^ 2 = 0) : x = 0 := by
  have h' : x * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').elim id id

private theorem eq_zero_or_eq_of_mul_sub_eq_zero {a b c : ℂ} (h : a * (b - c) = 0) :
    a = 0 ∨ b = c :=
  (mul_eq_zero.mp h).imp_right sub_eq_zero.mp

private def avgEq (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ)
    (u v : Vec2 ℂ) : Prop :=
  (A.prec (P u) (P v) 0 = P (A.prec u (P v)) 0) ∧
  (A.prec (P u) (P v) 1 = P (A.prec u (P v)) 1) ∧
  (A.prec (P u) (P v) 0 = P (A.prec (P u) v) 0) ∧
  (A.prec (P u) (P v) 1 = P (A.prec (P u) v) 1) ∧
  (A.succ (P u) (P v) 0 = P (A.succ u (P v)) 0) ∧
  (A.succ (P u) (P v) 1 = P (A.succ u (P v)) 1) ∧
  (A.succ (P u) (P v) 0 = P (A.succ (P u) v) 0) ∧
  (A.succ (P u) (P v) 1 = P (A.succ (P u) v) 1)

private theorem isDendriformAveraging_iff_avgEq
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging A P ↔
      avgEq A P (e₁ ℂ) (e₁ ℂ) ∧ avgEq A P (e₁ ℂ) (e₂ ℂ) ∧
      avgEq A P (e₂ ℂ) (e₁ ℂ) ∧ avgEq A P (e₂ ℂ) (e₂ ℂ) := by
  rw [isAveraging_iff_basis A (stdBasis2 ℂ) P,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [stdBasis2_zero, stdBasis2_one, funext_iff, Fin.forall_fin_two, avgEq]
  tauto

private theorem isDendriformAveraging_linOpOfMat_iff
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) :
    IsAveraging A (linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂) ↔
      let P := linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 = P (A.prec ![1, 0] ![a₁₁, a₁₂]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 = P (A.prec ![1, 0] ![a₁₁, a₁₂]) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 = P (A.prec ![a₁₁, a₁₂] ![1, 0]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 = P (A.prec ![a₁₁, a₁₂] ![1, 0]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 = P (A.succ ![1, 0] ![a₁₁, a₁₂]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 = P (A.succ ![1, 0] ![a₁₁, a₁₂]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 = P (A.succ ![a₁₁, a₁₂] ![1, 0]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 = P (A.succ ![a₁₁, a₁₂] ![1, 0]) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 = P (A.prec ![1, 0] ![a₂₁, a₂₂]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 = P (A.prec ![1, 0] ![a₂₁, a₂₂]) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 = P (A.prec ![a₁₁, a₁₂] ![0, 1]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 = P (A.prec ![a₁₁, a₁₂] ![0, 1]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 = P (A.succ ![1, 0] ![a₂₁, a₂₂]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 = P (A.succ ![1, 0] ![a₂₁, a₂₂]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 = P (A.succ ![a₁₁, a₁₂] ![0, 1]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 = P (A.succ ![a₁₁, a₁₂] ![0, 1]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 = P (A.prec ![0, 1] ![a₁₁, a₁₂]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 = P (A.prec ![0, 1] ![a₁₁, a₁₂]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 = P (A.prec ![a₂₁, a₂₂] ![1, 0]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 = P (A.prec ![a₂₁, a₂₂] ![1, 0]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 = P (A.succ ![0, 1] ![a₁₁, a₁₂]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 = P (A.succ ![0, 1] ![a₁₁, a₁₂]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 = P (A.succ ![a₂₁, a₂₂] ![1, 0]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 = P (A.succ ![a₂₁, a₂₂] ![1, 0]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 = P (A.prec ![0, 1] ![a₂₁, a₂₂]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 = P (A.prec ![0, 1] ![a₂₁, a₂₂]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 = P (A.prec ![a₂₁, a₂₂] ![0, 1]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 = P (A.prec ![a₂₁, a₂₂] ![0, 1]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 = P (A.succ ![0, 1] ![a₂₁, a₂₂]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 = P (A.succ ![0, 1] ![a₂₁, a₂₂]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 = P (A.succ ![a₂₁, a₂₂] ![0, 1]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 = P (A.succ ![a₂₁, a₂₂] ![0, 1]) 1) := by
  rw [isDendriformAveraging_iff_avgEq]
  simp only [avgEq, linOpOfMat_e₁, linOpOfMat_e₂]
  simp only [e₁_def, e₂_def]
  tauto

end Helpers

section Classification

/-- Exact characterization of averaging operators on `Dend_2^2(\alpha)` over `ℂ`. -/
theorem averaging_dend2_2 (α : ℂ) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_2 α) P ↔
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 a₂₂) ∨
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_2_prec, dend2_2_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, pr11_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, pr22_1, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination pr22_1)
    subst ha21
    have hfac : a₁₁ * (a₁₁ - a₂₂) = 0 := by linear_combination pr11_1
    rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
    · exact Or.inl ⟨a₁₂, a₂₂, rfl⟩
    · exact Or.inr ⟨a₁₂, a₂₂, by rw [h11]⟩
  · rintro (⟨b₁₂, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^3` over `ℂ`. -/
theorem averaging_dend2_3 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_3 ℂ) P ↔
      (∃ a₁₁ a₁₂ : ℂ, P = linOpOfMat a₁₁ a₁₂ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_3_prec, dend2_3_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, _, _, sr11_1, _, _, _, _, _, _, _, sr12_1, _, _,
      _, _, _, _, _, _, _, _, _, _, pl22_0, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination pl22_0)
    subst ha21
    have hprod : a₁₂ * a₂₂ = 0 := by linear_combination -sr11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination sr12_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inl ⟨a₁₁, 0, rfl⟩
      · exact Or.inr ⟨a₂₂, by rw [h11]⟩
    · exact Or.inl ⟨a₁₁, a₁₂, rfl⟩
  · rintro (⟨b₁₁, b₁₂, h_mat⟩ | ⟨b₂₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^4` over `ℂ`. -/
theorem averaging_dend2_4 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_4 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ 0 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_4_prec, dend2_4_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, pr11_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, pl21_1, _, _, _, _, pr22_0, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -pr22_0)
    subst ha21
    have hprod : a₁₁ * a₁₂ = 0 := by linear_combination pr11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -pl21_1)
      exact Or.inl ⟨a₁₂, by simp [ha22]⟩
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination pl21_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inl ⟨a₁₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₂₂, by rw [h11]⟩)
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₁₁, h_mat⟩ | ⟨b₂₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^5` over `ℂ`. -/
theorem averaging_dend2_5 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_5 ℂ) P ↔
      (∃ a₁₁ a₁₂ : ℂ, P = linOpOfMat a₁₁ a₁₂ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_5_prec, dend2_5_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, pr11_1, _, _, _, _, _, _, _, _, _, _, _, sr12_1, _, _,
      _, _, _, _, _, _, _, _, pr22_0, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -pr22_0)
    subst ha21
    have hprod : a₁₂ * a₂₂ = 0 := by linear_combination pr11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination sr12_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inl ⟨a₁₁, 0, rfl⟩
      · exact Or.inr ⟨a₂₂, by rw [h11]⟩
    · exact Or.inl ⟨a₁₁, a₁₂, rfl⟩
  · rintro (⟨b₁₁, b₁₂, h_mat⟩ | ⟨b₂₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^6` over `ℂ`. -/
theorem averaging_dend2_6 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_6 ℂ) P ↔
      ∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_6_prec, dend2_6_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, _, _, sr11_1, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, pr22_0, _, _, _, _, _, _, _⟩
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination sr11_1)
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination pr22_0)
    exact ⟨a₁₁, a₂₂, by simp [ha12, ha21]⟩
  · rintro ⟨b₁₁, b₂₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^7` over `ℂ`. -/
theorem averaging_dend2_7 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_7 ℂ) P ↔
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) ∨
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ 0 0 0) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat a₁₂ a₁₂ 0 0) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_7_prec, dend2_7_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, pl11_1, _, sr11_1, _, _, _, pr12_1, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, sr22_0, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination sr22_0)
    subst ha21
    have hprod : a₁₂ * a₂₂ = 0 := by linear_combination -sr11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination -pr12_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inl ⟨a₁₁, rfl⟩)
      · exact Or.inl ⟨a₂₂, by rw [h11]⟩
    · have hfac : a₁₂ * (a₁₁ - a₁₂) = 0 := by linear_combination -pl11_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inl ⟨a₁₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₁₂, by rw [h11]⟩)
  · rintro (⟨b₂₂, h_mat⟩ | ⟨b₁₁, h_mat⟩ | ⟨b₁₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^8` over `ℂ`. -/
theorem averaging_dend2_8 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_8 ℂ) P ↔
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ a₁₁ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_8_prec, dend2_8_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, pl11_1, _, sr11_1, _, sl11_1, _, _, _, _, _, sr12_1, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, sl22_0, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -sl22_0)
    subst ha21
    have hsplit : (a₁₁ - a₁₂) * (a₁₁ - a₂₂) = 0 := by linear_combination -sr11_1
    rcases mul_eq_zero.mp hsplit with h1 | h2
    · have ha12 : a₁₂ = a₁₁ := by linear_combination -h1
      have hprod : a₁₁ * a₂₂ = 0 := by linear_combination sl11_1 - a₁₁ * ha12
      rcases mul_eq_zero.mp hprod with rfl | rfl
      · have ha12_0 : a₁₂ = 0 := by simpa using ha12
        have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -sr12_1)
        exact Or.inl ⟨0, by simp [ha12_0, ha22]⟩
      · exact Or.inl ⟨a₁₁, by simp [ha12]⟩
    · have ha22 : a₂₂ = a₁₁ := by linear_combination -sub_eq_zero.mp h2
      have hprod : a₁₁ * a₁₂ = 0 := by linear_combination sl11_1 - a₁₁ * ha22
      rcases mul_eq_zero.mp hprod with rfl | rfl
      · have ha22_0 : a₂₂ = 0 := by simpa using ha22
        have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination pl11_1)
        exact Or.inr ⟨0, by simp [ha12, ha22_0]⟩
      · exact Or.inr ⟨a₁₁, by simp [ha22]⟩
  · rintro (⟨b₁₁, h_mat⟩ | ⟨b₂₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^9` over `ℂ`. -/
theorem averaging_dend2_9 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_9 ℂ) P ↔
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) ∨
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ 0 0 0) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat a₁₂ a₁₂ 0 0) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_9_prec, dend2_9_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, pl11_1, _, sr11_1, _, _, _, _, _, _, _, _, _, _,
      _, _, _, pl21_1, _, _, _, _, _, _, pl22_0, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination pl22_0)
    subst ha21
    have hprod : a₁₂ * a₂₂ = 0 := by linear_combination -pl11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination pl21_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inl ⟨a₁₁, rfl⟩)
      · exact Or.inl ⟨a₂₂, by rw [h11]⟩
    · have hfac : a₁₂ * (a₁₁ - a₁₂) = 0 := by linear_combination -sr11_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inl ⟨a₁₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₁₂, by rw [h11]⟩)
  · rintro (⟨b₂₂, h_mat⟩ | ⟨b₁₁, h_mat⟩ | ⟨b₁₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^{10}` over `ℂ`. -/
theorem averaging_dend2_10 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_10 ℂ) P ↔
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ a₁₁ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_10_prec, dend2_10_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, pr11_1, _, pl11_1, _, sr11_1, _, _, pr12_0, _, _, _, _, _, _, _,
      _, _, _, pl21_1, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination pr12_0)
    subst ha21
    have hsplit : (a₁₁ - a₁₂) * (a₁₁ - a₂₂) = 0 := by linear_combination -pl11_1
    rcases mul_eq_zero.mp hsplit with h1 | h2
    · have ha12 : a₁₂ = a₁₁ := by linear_combination -h1
      have hprod : a₁₁ * a₂₂ = 0 := by linear_combination pr11_1 - a₁₁ * ha12
      rcases mul_eq_zero.mp hprod with rfl | rfl
      · have ha12_0 : a₁₂ = 0 := by simpa using ha12
        have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -pl21_1)
        exact Or.inl ⟨0, by simp [ha12_0, ha22]⟩
      · exact Or.inl ⟨a₁₁, by simp [ha12]⟩
    · have ha22 : a₂₂ = a₁₁ := by linear_combination -sub_eq_zero.mp h2
      have hprod : a₁₁ * a₁₂ = 0 := by linear_combination pr11_1 - a₁₁ * ha22
      rcases mul_eq_zero.mp hprod with rfl | rfl
      · have ha22_0 : a₂₂ = 0 := by simpa using ha22
        have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination sr11_1)
        exact Or.inr ⟨0, by simp [ha12, ha22_0]⟩
      · exact Or.inr ⟨a₁₁, by simp [ha22]⟩
  · rintro (⟨b₁₁, h_mat⟩ | ⟨b₂₂, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^{11}` over `ℂ`. -/
theorem averaging_dend2_11 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_11 ℂ) P ↔
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ 0 0 0) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_11_prec, dend2_11_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, pr11_1, _, _, _, sr11_1, _, _, _, _, _, _, _, _, _, _,
      _, _, _, pl21_1, _, _, _, _, pr22_0, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -pr22_0)
    subst ha21
    have hprod : a₁₂ * a₂₂ = 0 := by linear_combination -sr11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination pl21_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inr ⟨a₁₁, rfl⟩)
      · exact Or.inl ⟨a₂₂, by rw [h11]⟩
    · have hprod₂ : a₁₁ * a₁₂ = 0 := by linear_combination pr11_1
      rcases mul_eq_zero.mp hprod₂ with rfl | rfl
      · exact Or.inr (Or.inl ⟨a₁₂, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₁₁, rfl⟩)
  · rintro (⟨b₂₂, h_mat⟩ | ⟨b₁₂, h_mat⟩ | ⟨b₁₁, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of averaging operators on `Dend_2^{12}` over `ℂ`. -/
theorem averaging_dend2_12 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsAveraging (dend2_12 ℂ) P ↔
      (∃ a₂₂ : ℂ, P = linOpOfMat a₂₂ 0 0 a₂₂) ∨
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₁ : ℂ, P = linOpOfMat a₁₁ 0 0 0) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformAveraging_linOpOfMat_iff]
  simp only [dend2_12_prec, dend2_12_succ, linOpOfMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, pl11_1, _, _, _, sl11_1, _, _, _, _, _, sr12_1, _, _,
      _, _, _, _, _, _, _, _, _, _, pl22_0, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination pl22_0)
    subst ha21
    have hprod : a₁₂ * a₂₂ = 0 := by linear_combination -pl11_1
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hfac : a₂₂ * (a₁₁ - a₂₂) = 0 := by linear_combination sr12_1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | h11
      · exact Or.inr (Or.inr ⟨a₁₁, rfl⟩)
      · exact Or.inl ⟨a₂₂, by rw [h11]⟩
    · have hprod₂ : a₁₁ * a₁₂ = 0 := by linear_combination sl11_1
      rcases mul_eq_zero.mp hprod₂ with rfl | rfl
      · exact Or.inr (Or.inl ⟨a₁₂, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₁₁, rfl⟩)
  · rintro (⟨b₂₂, h_mat⟩ | ⟨b₁₂, h_mat⟩ | ⟨b₁₁, h_mat⟩) <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Classification

end

end Papers.arxiv_2411_15358
