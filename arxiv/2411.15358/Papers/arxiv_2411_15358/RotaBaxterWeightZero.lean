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
# Weight-0 Rota–Baxter Operators on `Dend_2^2(\alpha)` through `Dend_2^{12}`

Complete classification of `ℂ`-linear Rota–Baxter operators `P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ` of weight
`0` on each of the eleven two-dimensional complex dendriform algebras `Dend_2^2(\alpha)`
(`\alpha : ℂ`) and `Dend_2^3, ..., Dend_2^{12}` (`main.tex`, Table 1). All proofs are verified
under standard Lean axioms.
-/

namespace Papers.arxiv_2411_15358

open DendriformAlgebra hiding Equiv

public section

section Helpers

private theorem sq_eq_zero_of_complex {x : ℂ} (h : x ^ 2 = 0) : x = 0 := by
  have h' : x * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').elim id id

private def rbZeroEq (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ)
    (u v : Vec2 ℂ) : Prop :=
  (A.prec (P u) (P v) 0 = P (A.prec (P u) v + A.prec u (P v)) 0) ∧
  (A.prec (P u) (P v) 1 = P (A.prec (P u) v + A.prec u (P v)) 1) ∧
  (A.succ (P u) (P v) 0 = P (A.succ (P u) v + A.succ u (P v)) 0) ∧
  (A.succ (P u) (P v) 1 = P (A.succ (P u) v + A.succ u (P v)) 1)

private theorem isDendriformRotaBaxter_zero_iff_rbZeroEq
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter A 0 P ↔
      rbZeroEq A P (e₁ ℂ) (e₁ ℂ) ∧ rbZeroEq A P (e₁ ℂ) (e₂ ℂ) ∧
      rbZeroEq A P (e₂ ℂ) (e₁ ℂ) ∧ rbZeroEq A P (e₂ ℂ) (e₂ ℂ) := by
  rw [isRotaBaxter_iff_basis A (stdBasis2 ℂ) 0 P,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [stdBasis2_zero, stdBasis2_one, zero_smul, add_zero, funext_iff, Fin.forall_fin_two,
    rbZeroEq]
  tauto

private theorem isDendriformRotaBaxter_zero_linOpOfMat_iff
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) :
    IsRotaBaxter A 0 (linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂) ↔
      let P := linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![a₁₁, a₁₂] ![1, 0] + A.prec ![1, 0] ![a₁₁, a₁₂]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![a₁₁, a₁₂] ![1, 0] + A.prec ![1, 0] ![a₁₁, a₁₂]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![a₁₁, a₁₂] ![1, 0] + A.succ ![1, 0] ![a₁₁, a₁₂]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![a₁₁, a₁₂] ![1, 0] + A.succ ![1, 0] ![a₁₁, a₁₂]) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![a₁₁, a₁₂] ![0, 1] + A.prec ![1, 0] ![a₂₁, a₂₂]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![a₁₁, a₁₂] ![0, 1] + A.prec ![1, 0] ![a₂₁, a₂₂]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![a₁₁, a₁₂] ![0, 1] + A.succ ![1, 0] ![a₂₁, a₂₂]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![a₁₁, a₁₂] ![0, 1] + A.succ ![1, 0] ![a₂₁, a₂₂]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![a₂₁, a₂₂] ![1, 0] + A.prec ![0, 1] ![a₁₁, a₁₂]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![a₂₁, a₂₂] ![1, 0] + A.prec ![0, 1] ![a₁₁, a₁₂]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![a₂₁, a₂₂] ![1, 0] + A.succ ![0, 1] ![a₁₁, a₁₂]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![a₂₁, a₂₂] ![1, 0] + A.succ ![0, 1] ![a₁₁, a₁₂]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![a₂₁, a₂₂] ![0, 1] + A.prec ![0, 1] ![a₂₁, a₂₂]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![a₂₁, a₂₂] ![0, 1] + A.prec ![0, 1] ![a₂₁, a₂₂]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![a₂₁, a₂₂] ![0, 1] + A.succ ![0, 1] ![a₂₁, a₂₂]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![a₂₁, a₂₂] ![0, 1] + A.succ ![0, 1] ![a₂₁, a₂₂]) 1) := by
  rw [isDendriformRotaBaxter_zero_iff_rbZeroEq]
  simp only [rbZeroEq, linOpOfMat_e₁, linOpOfMat_e₂]
  simp only [e₁_def, e₂_def]
  tauto

end Helpers

section Classification

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^2(\alpha)` over `ℂ`. -/
theorem rotaBaxterZero_dend2_2 (α : ℂ) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_2 α) 0 P ↔
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 a₂₂) ∨
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat (2 * a₂₂) a₁₂ 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_2_prec, dend2_2_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, _, h12p0, _, _, _, _, _, _, _, _, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h12p0)
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 2 * a₂₂ := by
      have h : a₁₁ * (a₁₁ - 2 * a₂₂) = 0 := by linear_combination h11p1
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · exact Or.inl ⟨a₁₂, a₂₂, rfl⟩
    · exact Or.inr ⟨a₁₂, a₂₂, rfl⟩
  · rintro (⟨b₁₂, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^3` over `ℂ`. -/
theorem rotaBaxterZero_dend2_3 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_3 ℂ) 0 P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₂ a₂₁ a₂₂ : ℂ, a₂₁ ≠ 0 ∧ a₂₁ * a₁₂ = -a₂₂ ^ 2 ∧
        P = linOpOfMat (-a₂₂) a₁₂ a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_3_prec, dend2_3_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, _, _, _, h12s0, h12s1, _, _, _, _, _, _, _, _⟩
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h12s1)
      subst ha22
      have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11p0)
      exact Or.inl ⟨a₁₂, by simp [ha11]⟩
    · refine Or.inr ⟨a₁₂, a₂₁, a₂₂, ha21, ?_, ?_⟩
      · linear_combination -h12s1
      · have h : (a₁₁ + a₂₂) * a₂₁ = 0 := by linear_combination -h12s0
        have ha11 : a₁₁ = -a₂₂ := by
          linear_combination (mul_eq_zero.mp h).resolve_right ha21
        rw [ha11]
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₁₂, b₂₁, b₂₂, hb21, h_rel, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      have hb12 : b₁₂ = -b₂₂ ^ 2 / b₂₁ := eq_div_of_mul_eq hb21 (by linear_combination h_rel)
      subst hb12
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^4` over `ℂ`. -/
theorem rotaBaxterZero_dend2_4 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_4 ℂ) 0 P ↔
      ∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_4_prec, dend2_4_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, _, _, _, _, _, _, h21p1, _, _, h22p0, _, _, _⟩
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11s0)
    subst ha11
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22p0)
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
    exact ⟨a₁₂, by simp [ha21, ha22]⟩
  · rintro ⟨b₁₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^5` over `ℂ`. -/
theorem rotaBaxterZero_dend2_5 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_5 ℂ) 0 P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₂ a₂₁ a₂₂ : ℂ, a₂₁ ≠ 0 ∧ a₂₁ * a₁₂ = -a₂₂ ^ 2 ∧
        P = linOpOfMat (-a₂₂) a₁₂ a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_5_prec, dend2_5_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, _, _, _, h12s0, h12s1, _, _, _, _, _, _, _, _⟩
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h12s1)
      subst ha22
      have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11s0)
      exact Or.inl ⟨a₁₂, by simp [ha11]⟩
    · refine Or.inr ⟨a₁₂, a₂₁, a₂₂, ha21, ?_, ?_⟩
      · linear_combination -h12s1
      · have h : (a₁₁ + a₂₂) * a₂₁ = 0 := by linear_combination -h12s0
        have ha11 : a₁₁ = -a₂₂ := by
          linear_combination (mul_eq_zero.mp h).resolve_right ha21
        rw [ha11]
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₁₂, b₂₁, b₂₂, hb21, h_rel, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      have hb12 : b₁₂ = -b₂₂ ^ 2 / b₂₁ := eq_div_of_mul_eq hb21 (by linear_combination h_rel)
      subst hb12
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^6` over `ℂ`. -/
theorem rotaBaxterZero_dend2_6 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_6 ℂ) 0 P ↔ P = 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_6_prec, dend2_6_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, h11s1, _, _, _, _, _, _, _, _, h22p0, _, _, h22s1⟩
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11p0)
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22p0)
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h22s1)
    simp [ha11, ha12, ha21, ha22, linOpOfMat_zero]
  · intro h_mat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h_mat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^7` over `ℂ`. -/
theorem rotaBaxterZero_dend2_7 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_7 ℂ) 0 P ↔ P = 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_7_prec, dend2_7_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, h11s0, _, _, h12p1, _, _, _, _, _, _, h22p0, _, _, _⟩
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination h12p1)
    subst ha22
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22p0)
    subst ha21
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11s0)
    subst ha11
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11p1)
    simp [ha12, linOpOfMat_zero]
  · intro h_mat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h_mat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^8` over `ℂ`. -/
theorem rotaBaxterZero_dend2_8 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_8 ℂ) 0 P ↔ P = 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_8_prec, dend2_8_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, _, _, _, _, _, _, _, _, _, _, h22p1, h22s0, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22s0)
    subst ha21
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h22p1)
    subst ha22
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11p0)
    subst ha11
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11p1)
    simp [ha12, linOpOfMat_zero]
  · intro h_mat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h_mat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^9` over `ℂ`. -/
theorem rotaBaxterZero_dend2_9 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_9 ℂ) 0 P ↔ P = 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_9_prec, dend2_9_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, h11s1, _, _, _, _, _, _, _, h21s1, _, _, h22s0, _⟩
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination h21s1)
    subst ha22
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22s0)
    subst ha21
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11p0)
    subst ha11
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
    simp [ha12, linOpOfMat_zero]
  · intro h_mat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h_mat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^{10}` over `ℂ`. -/
theorem rotaBaxterZero_dend2_10 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_10 ℂ) 0 P ↔ P = 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_10_prec, dend2_10_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, h11s1, _, _, _, _, _, _, _, _, h22p0, _, _, h22s1⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22p0)
    subst ha21
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h22s1)
    subst ha22
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11s0)
    subst ha11
    have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
    simp [ha12, linOpOfMat_zero]
  · intro h_mat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h_mat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^{11}` over `ℂ`. -/
theorem rotaBaxterZero_dend2_11 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_11 ℂ) 0 P ↔
      ∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_11_prec, dend2_11_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, _, _, _, _, _, _, h21p1, _, _, h22p0, _, _, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22p0)
    subst ha21
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11s0)
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
    exact ⟨a₁₂, by simp [ha11, ha22]⟩
  · rintro ⟨b₁₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of weight-`0` Rota–Baxter operators on `Dend_2^{12}` over `ℂ`. -/
theorem rotaBaxterZero_dend2_12 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsRotaBaxter (dend2_12 ℂ) 0 P ↔
      ∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformRotaBaxter_zero_linOpOfMat_iff]
  simp only [dend2_12_prec, dend2_12_succ, linOpOfMat_apply, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, _, _, _, _, _, _, h21p1, _, _, _, _, h22s0, _⟩
    have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h22s0)
    subst ha21
    have ha11 : a₁₁ = 0 := sq_eq_zero_of_complex (by linear_combination -h11p0)
    have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
    exact ⟨a₁₂, by simp [ha11, ha22]⟩
  · rintro ⟨b₁₂, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Classification

end

end Papers.arxiv_2411_15358
