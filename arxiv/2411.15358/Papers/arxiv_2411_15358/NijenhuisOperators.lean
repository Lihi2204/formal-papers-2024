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
# Nijenhuis Operators on `Dend_2^2(\alpha)` through `Dend_2^{12}`

Complete classification of `ℂ`-linear Nijenhuis operators `P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ` on each of
the eleven remaining two-dimensional complex dendriform algebras `Dend_2^2(\alpha)` (`\alpha : ℂ`)
and `Dend_2^3, ..., Dend_2^{12}` (`main.tex`, Table 4). All proofs are verified under standard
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

private theorem exists_linOpOfMat (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    ∃ a₁₁ a₁₂ a₂₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
  ⟨_, _, _, _, eq_linOpOfMat P⟩

private def nijenhuisEq (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ)
    (u v : Vec2 ℂ) : Prop :=
  (A.prec (P u) (P v) 0 =
    P (A.prec (P u) v + A.prec u (P v) - P (A.prec u v)) 0) ∧
  (A.prec (P u) (P v) 1 =
    P (A.prec (P u) v + A.prec u (P v) - P (A.prec u v)) 1) ∧
  (A.succ (P u) (P v) 0 =
    P (A.succ (P u) v + A.succ u (P v) - P (A.succ u v)) 0) ∧
  (A.succ (P u) (P v) 1 =
    P (A.succ (P u) v + A.succ u (P v) - P (A.succ u v)) 1)

private theorem isDendriformNijenhuis_iff_nijenhuisEq
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis A P ↔
      nijenhuisEq A P (e₁ ℂ) (e₁ ℂ) ∧ nijenhuisEq A P (e₁ ℂ) (e₂ ℂ) ∧
      nijenhuisEq A P (e₂ ℂ) (e₁ ℂ) ∧ nijenhuisEq A P (e₂ ℂ) (e₂ ℂ) := by
  rw [isNijenhuis_iff_basis A (stdBasis2 ℂ) P,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [stdBasis2_zero, stdBasis2_one, funext_iff, Fin.forall_fin_two, nijenhuisEq]
  tauto

private theorem isDendriformNijenhuis_linOpOfMat_iff
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) :
    IsNijenhuis A (linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂) ↔
      let P := linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![a₁₁, a₁₂] ![1, 0] + A.prec ![1, 0] ![a₁₁, a₁₂] -
          P (A.prec ![1, 0] ![1, 0])) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![a₁₁, a₁₂] ![1, 0] + A.prec ![1, 0] ![a₁₁, a₁₂] -
          P (A.prec ![1, 0] ![1, 0])) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![a₁₁, a₁₂] ![1, 0] + A.succ ![1, 0] ![a₁₁, a₁₂] -
          P (A.succ ![1, 0] ![1, 0])) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![a₁₁, a₁₂] ![1, 0] + A.succ ![1, 0] ![a₁₁, a₁₂] -
          P (A.succ ![1, 0] ![1, 0])) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![a₁₁, a₁₂] ![0, 1] + A.prec ![1, 0] ![a₂₁, a₂₂] -
          P (A.prec ![1, 0] ![0, 1])) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![a₁₁, a₁₂] ![0, 1] + A.prec ![1, 0] ![a₂₁, a₂₂] -
          P (A.prec ![1, 0] ![0, 1])) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![a₁₁, a₁₂] ![0, 1] + A.succ ![1, 0] ![a₂₁, a₂₂] -
          P (A.succ ![1, 0] ![0, 1])) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![a₁₁, a₁₂] ![0, 1] + A.succ ![1, 0] ![a₂₁, a₂₂] -
          P (A.succ ![1, 0] ![0, 1])) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![a₂₁, a₂₂] ![1, 0] + A.prec ![0, 1] ![a₁₁, a₁₂] -
          P (A.prec ![0, 1] ![1, 0])) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![a₂₁, a₂₂] ![1, 0] + A.prec ![0, 1] ![a₁₁, a₁₂] -
          P (A.prec ![0, 1] ![1, 0])) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![a₂₁, a₂₂] ![1, 0] + A.succ ![0, 1] ![a₁₁, a₁₂] -
          P (A.succ ![0, 1] ![1, 0])) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![a₂₁, a₂₂] ![1, 0] + A.succ ![0, 1] ![a₁₁, a₁₂] -
          P (A.succ ![0, 1] ![1, 0])) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![a₂₁, a₂₂] ![0, 1] + A.prec ![0, 1] ![a₂₁, a₂₂] -
          P (A.prec ![0, 1] ![0, 1])) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![a₂₁, a₂₂] ![0, 1] + A.prec ![0, 1] ![a₂₁, a₂₂] -
          P (A.prec ![0, 1] ![0, 1])) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![a₂₁, a₂₂] ![0, 1] + A.succ ![0, 1] ![a₂₁, a₂₂] -
          P (A.succ ![0, 1] ![0, 1])) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![a₂₁, a₂₂] ![0, 1] + A.succ ![0, 1] ![a₂₁, a₂₂] -
          P (A.succ ![0, 1] ![0, 1])) 1) := by
  rw [isDendriformNijenhuis_iff_nijenhuisEq]
  simp only [nijenhuisEq, linOpOfMat_e₁, linOpOfMat_e₂]
  simp only [e₁_def, e₂_def]
  tauto

end Helpers

section Classification

/-- Exact characterization of Nijenhuis operators on `Dend_2^2(\alpha)` over `ℂ`. -/
theorem nijenhuis_dend2_2 (α : ℂ) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_2 α) P ↔
      ∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_2_prec, dend2_2_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, _, _, _, _, _, _, _, _, _, _, h22p1, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22p1)
    subst ha21
    have ha11 : a₁₁ = a₂₂ :=
      sub_eq_zero.mp (sq_eq_zero_of_complex (by linear_combination h11p1))
    exact ⟨a₁₂, a₂₂, by simp [ha11]⟩
  · rintro ⟨b₁₂, b₂₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Every `ℂ`-linear endomorphism of `Dend_2^3` is a Nijenhuis operator. -/
theorem nijenhuis_dend2_3 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_3 ℂ) P := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_3_prec, dend2_3_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^4` over `ℂ`. -/
theorem nijenhuis_dend2_4 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_4 ℂ) P ↔
      (∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_4_prec, dend2_4_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, h11s1, _, _, _, _, _, _, _, _, _, _, h22s0, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22s0)
    subst ha21
    have hfac : a₁₂ * (a₁₁ - a₂₂) = 0 := by linear_combination -h11s1
    rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha12 | ha11
    · exact Or.inl ⟨a₁₁, a₂₂, by simp [ha12]⟩
    · exact Or.inr ⟨a₁₂, a₂₂, by simp [ha11]⟩
  · rintro (⟨b₁₁, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Every `ℂ`-linear endomorphism of `Dend_2^5` is a Nijenhuis operator. -/
theorem nijenhuis_dend2_5 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_5 ℂ) P := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_5_prec, dend2_5_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^6` over `ℂ`. -/
theorem nijenhuis_dend2_6 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_6 ℂ) P ↔
      ∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_6_prec, dend2_6_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, h11s1, _, _, _, _, _, _, _, _, h22p0, _, _, _⟩
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22p0)
    exact ⟨a₁₁, a₂₂, by simp [ha12, ha21]⟩
  · rintro ⟨b₁₁, b₂₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^7` over `ℂ`. -/
theorem nijenhuis_dend2_7 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_7 ℂ) P ↔
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat (a₁₂ + a₂₂) a₁₂ 0 a₂₂) ∨
        (∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₂₁ a₂₂ : ℂ, P = linOpOfMat (-a₂₁ + a₂₂) 0 a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_7_prec, dend2_7_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, _, _, _, _, _, _, h21p1, _, _, h22p0, _, _, _⟩
    have hprod : a₂₁ * a₁₂ = 0 := by linear_combination -h21p1
    rcases mul_eq_zero.mp hprod with ha21 | ha12
    · have hfac : a₁₂ * (a₁₁ - (a₁₂ + a₂₂)) = 0 := by linear_combination -h11p1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha12 | ha11
      · exact Or.inr (Or.inl ⟨a₁₁, a₂₂, by simp [ha12, ha21]⟩)
      · exact Or.inl ⟨a₁₂, a₂₂, by simp [ha11, ha21]⟩
    · have hfac : a₂₁ * (a₁₁ - (-a₂₁ + a₂₂)) = 0 := by linear_combination h22p0
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha21 | ha11
      · exact Or.inr (Or.inl ⟨a₁₁, a₂₂, by simp [ha12, ha21]⟩)
      · exact Or.inr (Or.inr ⟨a₂₁, a₂₂, by simp [ha11, ha12]⟩)
  · rintro (⟨b₁₂, b₂₂, h_mat⟩ | ⟨b₁₁, b₂₂, h_mat⟩ | ⟨b₂₁, b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^8` over `ℂ`. -/
theorem nijenhuis_dend2_8 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_8 ℂ) P ↔
      ∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat (a₁₂ + a₂₂) a₁₂ 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_8_prec, dend2_8_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, h11s1, _, _, h12s0, _, _, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h12s0)
    subst ha21
    have hfac : a₁₂ * (a₁₁ - (a₁₂ + a₂₂)) = 0 := by linear_combination -(h11p1 + h11s1)
    rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with rfl | ha11
    · have ha11 : a₁₁ = a₂₂ :=
        sub_eq_zero.mp (sq_eq_zero_of_complex (by linear_combination h11p1))
      exact ⟨0, a₂₂, by simp [ha11]⟩
    · exact ⟨a₁₂, a₂₂, by simp [ha11]⟩
  · rintro ⟨b₁₂, b₂₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^9` over `ℂ`. -/
theorem nijenhuis_dend2_9 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_9 ℂ) P ↔
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat (a₁₂ + a₂₂) a₁₂ 0 a₂₂) ∨
        (∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₂₁ a₂₂ : ℂ, P = linOpOfMat (-a₂₁ + a₂₂) 0 a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_9_prec, dend2_9_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, h11s1, _, _, h12s0, _, _, _, _, _, _, _, h22s0, _⟩
    have hprod : a₂₁ * a₁₂ = 0 := by linear_combination -h12s0
    rcases mul_eq_zero.mp hprod with ha21 | ha12
    · have hfac : a₁₂ * (a₁₁ - (a₁₂ + a₂₂)) = 0 := by linear_combination -h11s1
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha12 | ha11
      · exact Or.inr (Or.inl ⟨a₁₁, a₂₂, by simp [ha12, ha21]⟩)
      · exact Or.inl ⟨a₁₂, a₂₂, by simp [ha11, ha21]⟩
    · have hfac : a₂₁ * (a₁₁ - (-a₂₁ + a₂₂)) = 0 := by linear_combination h22s0
      rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha21 | ha11
      · exact Or.inr (Or.inl ⟨a₁₁, a₂₂, by simp [ha12, ha21]⟩)
      · exact Or.inr (Or.inr ⟨a₂₁, a₂₂, by simp [ha11, ha12]⟩)
  · rintro (⟨b₁₂, b₂₂, h_mat⟩ | ⟨b₁₁, b₂₂, h_mat⟩ | ⟨b₂₁, b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^{10}` over `ℂ`. -/
theorem nijenhuis_dend2_10 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_10 ℂ) P ↔
      ∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat (a₁₂ + a₂₂) a₁₂ 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_10_prec, dend2_10_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, h11s1, _, _, _, _, h12p0, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h12p0)
    subst ha21
    have ha11 : a₁₁ = a₁₂ + a₂₂ :=
      sub_eq_zero.mp (sq_eq_zero_of_complex (by linear_combination h11s1))
    exact ⟨a₁₂, a₂₂, by simp [ha11]⟩
  · rintro ⟨b₁₂, b₂₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^{11}` over `ℂ`. -/
theorem nijenhuis_dend2_11 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_11 ℂ) P ↔
      (∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_11_prec, dend2_11_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, _, _, _, _, _, _, _, _, _, h22p0, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22p0)
    subst ha21
    have hfac : a₁₂ * (a₁₁ - a₂₂) = 0 := by linear_combination h11p1
    rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha12 | ha11
    · exact Or.inl ⟨a₁₁, a₂₂, by simp [ha12]⟩
    · exact Or.inr ⟨a₁₂, a₂₂, by simp [ha11]⟩
  · rintro (⟨b₁₁, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Nijenhuis operators on `Dend_2^{12}` over `ℂ`. -/
theorem nijenhuis_dend2_12 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsNijenhuis (dend2_12 ℂ) P ↔
      (∃ a₁₁ a₂₂ : ℂ, P = linOpOfMat a₁₁ 0 0 a₂₂) ∨
        (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat a₂₂ a₁₂ 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ := exists_linOpOfMat P
  rw [isDendriformNijenhuis_linOpOfMat_iff]
  simp only [dend2_12_prec, dend2_12_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, h11s1, _, _, _, _, _, _, _, _, _, _, h22s0, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22s0)
    subst ha21
    have hfac : a₁₂ * (a₁₁ - a₂₂) = 0 := by linear_combination h11s1
    rcases eq_zero_or_eq_of_mul_sub_eq_zero hfac with ha12 | ha11
    · exact Or.inl ⟨a₁₁, a₂₂, by simp [ha12]⟩
    · exact Or.inr ⟨a₁₂, a₂₂, by simp [ha11]⟩
  · rintro (⟨b₁₁, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Classification

end

end Papers.arxiv_2411_15358
