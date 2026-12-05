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
# Reynolds Operators on `Dend_2^2(\alpha)` through `Dend_2^{12}`

Complete classification of `ℂ`-linear Reynolds operators `P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ` on each of
the eleven remaining two-dimensional complex dendriform algebras `Dend_2^2(\alpha)` (`\alpha : ℂ`)
and `Dend_2^3, ..., Dend_2^{12}` (`main.tex`, Table 3). All proofs are verified under standard
Lean axioms.
-/

namespace Papers.arxiv_2411_15358

open DendriformAlgebra hiding Equiv

public section

section Helpers

private theorem sq_eq_zero_of_complex {x : ℂ} (h : x ^ 2 = 0) : x = 0 := by
  have h' : x * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').elim id id

private theorem cube_eq_zero_of_complex {x : ℂ} (h : x ^ 3 = 0) : x = 0 := by
  have h' : x * (x * x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with hx | hx2
  · exact hx
  · exact (mul_eq_zero.mp hx2).elim id id

private def reynoldsEq (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ)
    (u v : Vec2 ℂ) : Prop :=
  (A.prec (P u) (P v) 0 =
    P (A.prec u (P v) + A.prec (P u) v - A.prec (P u) (P v)) 0) ∧
  (A.prec (P u) (P v) 1 =
    P (A.prec u (P v) + A.prec (P u) v - A.prec (P u) (P v)) 1) ∧
  (A.succ (P u) (P v) 0 =
    P (A.succ u (P v) + A.succ (P u) v - A.succ (P u) (P v)) 0) ∧
  (A.succ (P u) (P v) 1 =
    P (A.succ u (P v) + A.succ (P u) v - A.succ (P u) (P v)) 1)

private theorem isDendriformReynolds_iff_reynoldsEq
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds A P ↔
      reynoldsEq A P (e₁ ℂ) (e₁ ℂ) ∧ reynoldsEq A P (e₁ ℂ) (e₂ ℂ) ∧
      reynoldsEq A P (e₂ ℂ) (e₁ ℂ) ∧ reynoldsEq A P (e₂ ℂ) (e₂ ℂ) := by
  rw [isReynolds_iff_basis A (stdBasis2 ℂ) P,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [stdBasis2_zero, stdBasis2_one, funext_iff, Fin.forall_fin_two, reynoldsEq]
  tauto

private theorem isDendriformReynolds_linOpOfMat_iff
    (A : DendriformAlgebra ℂ (Vec2 ℂ)) (a₁₁ a₁₂ a₂₁ a₂₂ : ℂ) :
    IsReynolds A (linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂) ↔
      let P := linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![1, 0] ![a₁₁, a₁₂] + A.prec ![a₁₁, a₁₂] ![1, 0] -
          A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![1, 0] ![a₁₁, a₁₂] + A.prec ![a₁₁, a₁₂] ![1, 0] -
          A.prec ![a₁₁, a₁₂] ![a₁₁, a₁₂]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![1, 0] ![a₁₁, a₁₂] + A.succ ![a₁₁, a₁₂] ![1, 0] -
          A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![1, 0] ![a₁₁, a₁₂] + A.succ ![a₁₁, a₁₂] ![1, 0] -
          A.succ ![a₁₁, a₁₂] ![a₁₁, a₁₂]) 1) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![1, 0] ![a₂₁, a₂₂] + A.prec ![a₁₁, a₁₂] ![0, 1] -
          A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂]) 0) ∧
      (A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![1, 0] ![a₂₁, a₂₂] + A.prec ![a₁₁, a₁₂] ![0, 1] -
          A.prec ![a₁₁, a₁₂] ![a₂₁, a₂₂]) 1) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![1, 0] ![a₂₁, a₂₂] + A.succ ![a₁₁, a₁₂] ![0, 1] -
          A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂]) 0) ∧
      (A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![1, 0] ![a₂₁, a₂₂] + A.succ ![a₁₁, a₁₂] ![0, 1] -
          A.succ ![a₁₁, a₁₂] ![a₂₁, a₂₂]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.prec ![0, 1] ![a₁₁, a₁₂] + A.prec ![a₂₁, a₂₂] ![1, 0] -
          A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.prec ![0, 1] ![a₁₁, a₁₂] + A.prec ![a₂₁, a₂₂] ![1, 0] -
          A.prec ![a₂₁, a₂₂] ![a₁₁, a₁₂]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 0 =
        P (A.succ ![0, 1] ![a₁₁, a₁₂] + A.succ ![a₂₁, a₂₂] ![1, 0] -
          A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂] 1 =
        P (A.succ ![0, 1] ![a₁₁, a₁₂] + A.succ ![a₂₁, a₂₂] ![1, 0] -
          A.succ ![a₂₁, a₂₂] ![a₁₁, a₁₂]) 1) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.prec ![0, 1] ![a₂₁, a₂₂] + A.prec ![a₂₁, a₂₂] ![0, 1] -
          A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂]) 0) ∧
      (A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.prec ![0, 1] ![a₂₁, a₂₂] + A.prec ![a₂₁, a₂₂] ![0, 1] -
          A.prec ![a₂₁, a₂₂] ![a₂₁, a₂₂]) 1) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 0 =
        P (A.succ ![0, 1] ![a₂₁, a₂₂] + A.succ ![a₂₁, a₂₂] ![0, 1] -
          A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂]) 0) ∧
      (A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂] 1 =
        P (A.succ ![0, 1] ![a₂₁, a₂₂] + A.succ ![a₂₁, a₂₂] ![0, 1] -
          A.succ ![a₂₁, a₂₂] ![a₂₁, a₂₂]) 1) := by
  rw [isDendriformReynolds_iff_reynoldsEq]
  simp only [reynoldsEq, linOpOfMat_e₁, linOpOfMat_e₂]
  simp only [e₁_def, e₂_def]
  tauto

end Helpers

section Classification

/-- Exact characterization of Reynolds operators on `Dend_2^2(\alpha)` over `ℂ`. -/
theorem reynolds_dend2_2 (α : ℂ) (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_2 α) P ↔
      ∃ a₁₁ a₁₂ a₂₂ : ℂ, a₁₁ ^ 2 = (2 * a₁₁ - a₁₁ ^ 2) * a₂₂ ∧
        P = linOpOfMat a₁₁ a₁₂ 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_2_prec, dend2_2_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, _, _, _, _, _, _, _, _, _, _, h22p0, _, _, _⟩
    have ha21 : a₂₁ = 0 := cube_eq_zero_of_complex (by linear_combination h22p0)
    refine ⟨a₁₁, a₁₂, a₂₂, ?_, by simp [ha21]⟩
    linear_combination h11p1
  · rintro ⟨b₁₁, b₁₂, b₂₂, h_eq, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    refine ⟨by ring, ?_, by ring, ?_, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    · linear_combination h_eq
    · linear_combination α * h_eq

/-- Exact characterization of Reynolds operators on `Dend_2^3` over `ℂ`. -/
theorem reynolds_dend2_3 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_3 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat 1 a₁₂ 0 a₂₂) ∨
      (∃ a₁₂ a₂₁ a₂₂ : ℂ, a₂₁ ≠ 0 ∧ a₂₁ * a₁₂ = -a₂₂ ^ 2 ∧
        P = linOpOfMat (-a₂₂) a₁₂ a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_3_prec, dend2_3_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, _, _, _, _, h12s1, _, _, _, _, h22p0, h22p1, _, _⟩
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
        have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11p0
        rcases mul_eq_zero.mp h with h0 | h1
        · exact Or.inl (sq_eq_zero_of_complex h0)
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases ha11 with rfl | rfl
      · have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h12s1)
        exact Or.inl ⟨a₁₂, by simp [ha22]⟩
      · exact Or.inr (Or.inl ⟨a₁₂, a₂₂, rfl⟩)
    · refine Or.inr (Or.inr ⟨a₁₂, a₂₁, a₂₂, ha21, ?_, ?_⟩)
      · have h : a₂₁ * (a₂₁ * a₁₂ + a₂₂ ^ 2) = 0 := by linear_combination h22p1
        have h' : a₂₁ * a₁₂ + a₂₂ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left ha21
        linear_combination h'
      · have h : a₂₁ ^ 2 * (a₁₁ + a₂₂) = 0 := by linear_combination h22p0
        have h' : a₁₁ + a₂₂ = 0 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha21)
        have ha11 : a₁₁ = -a₂₂ := by linear_combination h'
        rw [ha11]
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₁, b₂₂, hb21, h_rel, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      have hb12 : b₁₂ = -b₂₂ ^ 2 / b₂₁ := eq_div_of_mul_eq hb21 (by linear_combination h_rel)
      subst hb12
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^4` over `ℂ`. -/
theorem reynolds_dend2_4 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_4 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat 1 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_4_prec, dend2_4_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, h11s1, _, _, _, _, h21p0, h21p1, _, _, _, _, h22s0, _⟩
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11s0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
      subst ha22
      have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22s0)
      exact Or.inl ⟨a₁₂, by simp [ha21]⟩
    · have ha21 : a₂₁ = 0 := by linear_combination -h21p0
      have ha12 : a₁₂ = 0 := by linear_combination -h11s1
      exact Or.inr ⟨a₂₂, by simp [ha12, ha21]⟩
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^5` over `ℂ`. -/
theorem reynolds_dend2_5 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_5 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₁₂ a₂₂ : ℂ, P = linOpOfMat 1 a₁₂ 0 a₂₂) ∨
      (∃ a₁₂ a₂₁ a₂₂ : ℂ, a₂₁ ≠ 0 ∧ a₂₁ * a₁₂ = -a₂₂ ^ 2 ∧
        P = linOpOfMat (-a₂₂) a₁₂ a₂₁ a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_5_prec, dend2_5_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, h11s0, _, _, _, _, h12s1, _, _, _, _, _, _, h22s0, h22s1⟩
    by_cases ha21 : a₂₁ = 0
    · subst ha21
      have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
        have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11s0
        rcases mul_eq_zero.mp h with h0 | h1
        · exact Or.inl (sq_eq_zero_of_complex h0)
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases ha11 with rfl | rfl
      · have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h12s1)
        exact Or.inl ⟨a₁₂, by simp [ha22]⟩
      · exact Or.inr (Or.inl ⟨a₁₂, a₂₂, rfl⟩)
    · refine Or.inr (Or.inr ⟨a₁₂, a₂₁, a₂₂, ha21, ?_, ?_⟩)
      · have h : a₂₁ * (a₂₁ * a₁₂ + a₂₂ ^ 2) = 0 := by linear_combination h22s1
        have h' : a₂₁ * a₁₂ + a₂₂ ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left ha21
        linear_combination h'
      · have h : a₂₁ ^ 2 * (a₁₁ + a₂₂) = 0 := by linear_combination h22s0
        have h' : a₁₁ + a₂₂ = 0 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha21)
        have ha11 : a₁₁ = -a₂₂ := by linear_combination h'
        rw [ha11]
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₁₂, b₂₂, h_mat⟩ | ⟨b₁₂, b₂₁, b₂₂, hb21, h_rel, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      have hb12 : b₁₂ = -b₂₂ ^ 2 / b₂₁ := eq_div_of_mul_eq hb21 (by linear_combination h_rel)
      subst hb12
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        field_simp <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^6` over `ℂ`. -/
theorem reynolds_dend2_6 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_6 ℂ) P ↔
      ∃ a₁₁ a₂₂ : ℂ, (a₁₁ = 0 ∨ a₁₁ = 1) ∧ (a₂₂ = 0 ∨ a₂₂ = 1) ∧
        P = linOpOfMat a₁₁ 0 0 a₂₂ := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_6_prec, dend2_6_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, h11s1, _, _, _, _, _, _, _, _, h22p0, _, h22s0, h22s1⟩
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11p0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    have ha22 : a₂₂ = 0 ∨ a₂₂ = 1 := by
      have h : a₂₂ ^ 2 * (a₂₂ - 1) = 0 := by linear_combination h22s1
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl <;> rcases ha22 with rfl | rfl
    · have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
      have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination h22p0)
      exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simp [ha12, ha21]⟩
    · have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination (1 / 2 : ℂ) * h11s1)
      have ha21 : a₂₁ = 0 := by linear_combination -h22s0
      exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simp [ha12, ha21]⟩
    · have ha12 : a₁₂ = 0 := by linear_combination -h11p1
      have ha21 : a₂₁ = 0 := sq_eq_zero_of_complex (by linear_combination (1 / 2 : ℂ) * h22p0)
      exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simp [ha12, ha21]⟩
    · have ha12 : a₁₂ = 0 := by linear_combination -h11p1
      have ha21 : a₂₁ = 0 := by linear_combination -h22s0
      exact ⟨1, 1, Or.inr rfl, Or.inr rfl, by simp [ha12, ha21]⟩
  · rintro ⟨b₁₁, b₂₂, hb11, hb22, h_mat⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
    rcases hb11 with rfl | rfl <;> rcases hb22 with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^7` over `ℂ`. -/
theorem reynolds_dend2_7 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_7 ℂ) P ↔
      P = 0 ∨ P = linOpOfMat 1 0 0 0 ∨ P = linOpOfMat 1 0 0 1 ∨ P = linOpOfMat 1 1 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_7_prec, dend2_7_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, h11s0, _, _, h12p1, h12s0, _, _, h21p1, _, _, h22p0, h22p1, _, _⟩
    have ha21 : a₂₁ = 0 := by
      by_contra ha21
      by_cases ha22 : a₂₂ = 0
      · subst ha22
        have hsq : a₂₁ ^ 2 = 0 := by linear_combination h22p0
        exact ha21 (sq_eq_zero_of_complex hsq)
      · have hlin : a₂₁ - a₂₂ + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h22p1 :
            a₂₂ ^ 2 * (a₂₁ - a₂₂ + 1) = 0)).resolve_left (pow_ne_zero 2 ha22)
        have hbad : (1 : ℂ) = 0 := by
          linear_combination (mul_eq_zero.mp
            (by linear_combination -h22p0 :
              a₂₁ * (a₂₁ * a₂₂ - a₂₁ - a₂₂ ^ 2 + 2 * a₂₂) = 0)).resolve_left ha21 -
            (a₂₂ - 1) * hlin
        exact one_ne_zero hbad
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11s0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    have ha22 : a₂₂ = 0 ∨ a₂₂ = 1 := by
      have h : a₂₂ ^ 2 * (a₂₂ - 1) = 0 := by linear_combination h22p1
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11p1)
        subst ha12
        exact Or.inl linOpOfMat_zero
      · exact absurd (by linear_combination h12p1 - h21p1 : (1 : ℂ) = 0) one_ne_zero
    · rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 0 ∨ a₁₂ = 1 := by
          have h : a₁₂ * (a₁₂ - 1) = 0 := by linear_combination h11p1
          rcases mul_eq_zero.mp h with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        rcases ha12 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · have ha12 : a₁₂ = 0 := by linear_combination h12p1
        subst ha12
        exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (h0 | h1000 | h1001 | h1100)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1000.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1001.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1100.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^8` over `ℂ`. -/
theorem reynolds_dend2_8 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_8 ℂ) P ↔
      P = 0 ∨ P = linOpOfMat 1 0 0 1 ∨ P = linOpOfMat 1 1 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_8_prec, dend2_8_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, h11p1, _, h11s1, _, _, _, h12s1, _, _, _, _, _, h22p1, h22s0, h22s1⟩
    have ha21 : a₂₁ = 0 := by
      by_contra ha21
      have h1 : a₂₁ - a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h22s0 :
          a₂₁ ^ 2 * (a₂₁ - a₂₂ + 1) = 0)).resolve_left (pow_ne_zero 2 ha21)
      have h2 : a₂₂ ^ 2 - a₂₁ * (a₂₂ + 1) = 0 :=
        (mul_eq_zero.mp (by linear_combination h22s1 :
          a₂₁ * (a₂₂ ^ 2 - a₂₁ * (a₂₂ + 1)) = 0)).resolve_left ha21
      have h3 : (1 : ℂ) = 0 := by linear_combination h2 + (a₂₂ + 1) * h1
      exact one_ne_zero h3
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11p0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    have ha22 : a₂₂ = 0 ∨ a₂₂ = 1 := by
      have h : a₂₂ ^ 2 * (a₂₂ - 1) = 0 := by linear_combination h22p1
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · have ha22_0 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h12s1)
      subst ha22_0
      have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11p1)
      subst ha12
      exact Or.inl linOpOfMat_zero
    · have hsum : a₁₂ + a₂₂ = 1 := by linear_combination h11s1
      rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 1 := by linear_combination hsum
        subst ha12
        exact Or.inr (Or.inr rfl)
      · have ha12 : a₁₂ = 0 := by linear_combination hsum
        subst ha12
        exact Or.inr (Or.inl rfl)
  · rintro (h0 | h1001 | h1100)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1001.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1100.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^9` over `ℂ`. -/
theorem reynolds_dend2_9 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_9 ℂ) P ↔
      P = 0 ∨ P = linOpOfMat 1 0 0 0 ∨ P = linOpOfMat 1 0 0 1 ∨ P = linOpOfMat 1 1 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_9_prec, dend2_9_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, h11s1, _, _, _, _, _, h21p1, _, h21s1, _, _, h22s0, h22s1⟩
    have ha21 : a₂₁ = 0 := by
      by_contra ha21
      by_cases ha22 : a₂₂ = 0
      · subst ha22
        have hsq : a₂₁ ^ 2 = 0 := by linear_combination h22s0
        exact ha21 (sq_eq_zero_of_complex hsq)
      · have hlin : a₂₁ - a₂₂ + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h22s1 :
            a₂₂ ^ 2 * (a₂₁ - a₂₂ + 1) = 0)).resolve_left (pow_ne_zero 2 ha22)
        have hbad : (1 : ℂ) = 0 := by
          linear_combination (mul_eq_zero.mp
            (by linear_combination -h22s0 :
              a₂₁ * (a₂₁ * a₂₂ - a₂₁ - a₂₂ ^ 2 + 2 * a₂₂) = 0)).resolve_left ha21 -
            (a₂₂ - 1) * hlin
        exact one_ne_zero hbad
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11p0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    have ha22 : a₂₂ = 0 ∨ a₂₂ = 1 := by
      have h : a₂₂ ^ 2 * (a₂₂ - 1) = 0 := by linear_combination h22s1
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · have ha22_0 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
      subst ha22_0
      have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
      subst ha12
      exact Or.inl linOpOfMat_zero
    · rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 0 ∨ a₁₂ = 1 := by
          have h : a₁₂ * (a₁₂ - 1) = 0 := by linear_combination h11s1
          rcases mul_eq_zero.mp h with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        rcases ha12 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · have ha12 : a₁₂ = 0 := by linear_combination h21s1
        subst ha12
        exact Or.inr (Or.inr (Or.inl rfl))
  · rintro (h0 | h1000 | h1001 | h1100)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1000.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1001.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1100.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^{10}` over `ℂ`. -/
theorem reynolds_dend2_10 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_10 ℂ) P ↔
      P = 0 ∨ P = linOpOfMat 1 0 0 1 ∨ P = linOpOfMat 1 1 0 0 := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_10_prec, dend2_10_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, h11s0, h11s1, _, _, _, h12s1, _, h21p1, _, h21s1, h22p0, h22p1, _, h22s1⟩
    have ha21 : a₂₁ = 0 := by
      by_contra ha21
      have h1 : a₂₁ - a₂₂ + 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h22p0 : a₂₁ ^ 2 * (a₂₁ - a₂₂ + 1) = 0)).resolve_left
          (pow_ne_zero 2 ha21)
      have h2 : a₂₂ ^ 2 - a₂₁ * (a₂₂ + 1) = 0 :=
        (mul_eq_zero.mp
          (by linear_combination h22p1 : a₂₁ * (a₂₂ ^ 2 - a₂₁ * (a₂₂ + 1)) = 0)).resolve_left ha21
      have h3 : (1 : ℂ) = 0 := by linear_combination h2 + (a₂₂ + 1) * h1
      exact one_ne_zero h3
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11s0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    have ha22 : a₂₂ = 0 ∨ a₂₂ = 1 := by
      have h : a₂₂ ^ 2 * (a₂₂ - 1) = 0 := by linear_combination h22s1
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · have ha22_0 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
      subst ha22_0
      have ha12 : a₁₂ = 0 := sq_eq_zero_of_complex (by linear_combination h11s1)
      subst ha12
      exact Or.inl linOpOfMat_zero
    · rcases ha22 with rfl | rfl
      · have ha12 : a₁₂ = 1 := by linear_combination h11p1
        subst ha12
        exact Or.inr (Or.inr rfl)
      · have ha12 : a₁₂ = 0 := by linear_combination h12s1
        subst ha12
        exact Or.inr (Or.inl rfl)
  · rintro (h0 | h1001 | h1100)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_eq_zero_iff.mp h0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1001.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h1100.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^{11}` over `ℂ`. -/
theorem reynolds_dend2_11 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_11 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat 1 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_11_prec, dend2_11_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, h11p1, h11s0, _, _, _, _, _, _, h21p1, _, _, h22p0, h22p1, _, _⟩
    have ha21 : a₂₁ = 0 := by
      by_contra ha21
      have ha22 : a₂₂ = 0 :=
        sq_eq_zero_of_complex
          ((mul_eq_zero.mp (by linear_combination h22p1 : a₂₁ * a₂₂ ^ 2 = 0)).resolve_left ha21)
      have h : a₂₁ ^ 2 = 0 := by linear_combination -h22p0 + a₂₁ ^ 2 * ha22
      exact ha21 (sq_eq_zero_of_complex h)
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11s0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
      exact Or.inl ⟨a₁₂, by simp [ha22]⟩
    · have ha12 : a₁₂ = 0 := by linear_combination h11p1
      exact Or.inr ⟨a₂₂, by simp [ha12]⟩
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact characterization of Reynolds operators on `Dend_2^{12}` over `ℂ`. -/
theorem reynolds_dend2_12 (P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) :
    IsReynolds (dend2_12 ℂ) P ↔
      (∃ a₁₂ : ℂ, P = linOpOfMat 0 a₁₂ 0 0) ∨
      (∃ a₂₂ : ℂ, P = linOpOfMat 1 0 0 a₂₂) := by
  obtain ⟨a₁₁, a₁₂, a₂₁, a₂₂, rfl⟩ :
      ∃ a₁₁ a₁₂ a₂₁ a₂₂, P = linOpOfMat a₁₁ a₁₂ a₂₁ a₂₂ :=
    ⟨_, _, _, _, eq_linOpOfMat P⟩
  rw [isDendriformReynolds_linOpOfMat_iff]
  simp only [dend2_12_prec, dend2_12_succ, linOpOfMat_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h11p0, _, _, h11s1, _, _, _, _, _, h21p1, _, _, _, _, h22s0, h22s1⟩
    have ha21 : a₂₁ = 0 := by
      by_contra ha21
      have ha22 : a₂₂ = 0 :=
        sq_eq_zero_of_complex
          ((mul_eq_zero.mp (by linear_combination h22s1 : a₂₁ * a₂₂ ^ 2 = 0)).resolve_left ha21)
      have h : a₂₁ ^ 2 = 0 := by linear_combination -h22s0 + a₂₁ ^ 2 * ha22
      exact ha21 (sq_eq_zero_of_complex h)
    subst ha21
    have ha11 : a₁₁ = 0 ∨ a₁₁ = 1 := by
      have h : a₁₁ ^ 2 * (a₁₁ - 1) = 0 := by linear_combination h11p0
      rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl (sq_eq_zero_of_complex h0)
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ha11 with rfl | rfl
    · have ha22 : a₂₂ = 0 := sq_eq_zero_of_complex (by linear_combination -h21p1)
      exact Or.inl ⟨a₁₂, by simp [ha22]⟩
    · have ha12 : a₁₂ = 0 := by linear_combination h11s1
      exact Or.inr ⟨a₂₂, by simp [ha12]⟩
  · rintro (⟨b₁₂, h_mat⟩ | ⟨b₂₂, h_mat⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := linOpOfMat_inj.mp h_mat.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end Classification

end

end Papers.arxiv_2411_15358
