module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v3), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20059.CodimThree
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Codimension-Three Six-Bit Examples (`ex:n6_d3_u3` and `ex:n6_d3_u2`)

This module formalizes the explicit 6-bit (`s = 6, d = 3`) codimension-three examples from
Calderini, Civino, and Invernizzi (*Optimal s-boxes against alternative operations and linear
propagation*, `arXiv:2403.20059v3`, Section 5 / Appendix `sec:n3`), together with the `3 × 3`
determinant `det3` and exterior square `exteriorSquare3` helpers over $\mathbb{F}_2$:

1. **Full error-space example (`ex:n6_d3_u3`, $\dim(U_\circ) = 3$)**: `exN6D3U3Theta`,
   `exN6D3U3Subgroup`, `exN6D3U3_finrank_errorSubspace`, and `ex_n6_d3_u3_std_card`
   ($|H_\circ| = 168 \cdot 512 = 86016$).
2. **Two-dimensional error-space example (`ex:n6_d3_u2`, $\dim(U_\circ) = 2$)**:
   `exN6D3U2Theta`, `exN6D3U2Subgroup`, `exN6D3U2_finrank_errorSubspace`, `exN6D3U2BadA`,
   `ex_n6_d3_u2_badA_isUnit`, `ex_n6_d3_u2_badA_inconsistent`, and `ex_n6_d3_u2`
   ($|H_\circ| = 24 \cdot 4 \cdot 512 = 49152$).

All results are proved under standard Lean axioms.
-/

public section

open scoped Affine Matrix

namespace Papers.arxiv_2403_20059

section SixBitExamples

private lemma zmod2_add_self_ex {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_cases_ex (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_two_ex : (2 : ZMod 2) = 0 := rfl
private lemma zmod2_four_ex : (4 : ZMod 2) = 0 := rfl
private lemma zmod2_six_ex : (6 : ZMod 2) = 0 := rfl

/-- Standard `3 × 3` defining matrix over `Vec 3` with `dim(U_∘) = 3` (`b_{0,1} = e_0`,
`b_{0,2} = e_1`, `b_{1,2} = e_2`). -/
def exN6D3U3Theta : Matrix (Fin 3) (Fin 3) (Vec 3) := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ![1, 0, 0]
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ![0, 1, 0]
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![0, 0, 1]
  else 0

theorem exN6D3U3Theta_def : exN6D3U3Theta = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ![1, 0, 0]
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ![0, 1, 0]
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![0, 0, 1]
    else 0 := by rw [exN6D3U3Theta]

@[simp]
theorem exN6D3U3Theta_apply (i j : Fin 3) : exN6D3U3Theta i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ![1, 0, 0]
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ![0, 1, 0]
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![0, 0, 1]
    else 0 := by rw [exN6D3U3Theta_def, Matrix.of_apply]

/-- Diagonal entries of `exN6D3U3Theta` vanish. -/
theorem exN6D3U3Theta_diag (i : Fin 3) : exN6D3U3Theta i i = 0 := by fin_cases i <;> decide

/-- `exN6D3U3Theta` is symmetric. -/
theorem exN6D3U3Theta_symm (i j : Fin 3) : exN6D3U3Theta i j = exN6D3U3Theta j i := by
  fin_cases i <;> fin_cases j <;> decide

/-- The columns of `exN6D3U3Theta` are linearly independent over `ZMod 2`. -/
theorem exN6D3U3Theta_indep :
    LinearIndependent (ZMod 2) (fun j i : Fin 3 ↦ exN6D3U3Theta i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h10 := congrFun (congrFun hc 1) 0
  have h22 := congrFun (congrFun hc 2) 2
  have h01 := congrFun (congrFun hc 0) 1
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h10 h22 h01
  intro j; fin_cases j
  · simpa [exN6D3U3Theta] using h10
  · simpa [exN6D3U3Theta] using h22
  · simpa [exN6D3U3Theta] using h01

/-- Canonical translation subgroup on `Vec 6` defined by `exN6D3U3Theta`. -/
def exN6D3U3Subgroup : Subgroup (Vec 6 ≃ᵃ[ZMod 2] Vec 6) :=
  subgroupOfDefiningMatrix (by omega : 3 ≤ 6) exN6D3U3Theta_diag exN6D3U3Theta_symm
    exN6D3U3Theta_indep

theorem exN6D3U3Subgroup_def :
    exN6D3U3Subgroup = subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
      exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep := by
  rw [exN6D3U3Subgroup]

/-- Explicit expansion of the determinant of a `3 × 3` matrix over `ZMod 2`. -/
def det3 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : ZMod 2 :=
  A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 +
  A 0 2 * A 1 1 * A 2 0 + A 0 1 * A 1 0 * A 2 2 + A 0 0 * A 1 2 * A 2 1

theorem det3_def (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    det3 A = A 0 0 * A 1 1 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 +
      A 0 2 * A 1 1 * A 2 0 + A 0 1 * A 1 0 * A 2 2 + A 0 0 * A 1 2 * A 2 1 := by
  rw [det3]

lemma det_fin_three_eq_det3 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : A.det = det3 A := by
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  simp [Matrix.det_fin_three, det3, sub_eq_add_neg, hneg]; ring

lemma isUnit_iff_det_eq_one_zmod2 {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsUnit M ↔ M.det = 1 := by
  rw [Matrix.isUnit_iff_isUnit_det]; constructor
  · rintro ⟨u, hu⟩; rcases zmod2_cases_ex u.val with h | h
    · exact absurd h u.ne_zero
    · rw [← hu, h]
  · intro h; rw [h]; exact isUnit_one

private noncomputable def gl3OfDetOne (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : det3 A = 1) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
  unitOfIsUnit A ((isUnit_iff_det_eq_one_zmod2 A).mpr ((det_fin_three_eq_det3 A).trans h))

private lemma gl3OfDetOne_val (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h : det3 A = 1) :
    (gl3OfDetOne A h).val = A := unitOfIsUnit_val _ _

private def vec3OfFin8 (k : Fin 8) : Vec 3 :=
  ![if k.val.testBit 0 then 1 else 0, if k.val.testBit 1 then 1 else 0,
    if k.val.testBit 2 then 1 else 0]

private def fin8OfVec3 (v : Vec 3) : Fin 8 :=
  ⟨(if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) + (if v 2 = 1 then 4 else 0),
    by split_ifs <;> omega⟩

private def vec3EquivFin8 : Vec 3 ≃ Fin 8 where
  toFun := fin8OfVec3
  invFun := vec3OfFin8
  left_inv v := by revert v; decide
  right_inv k := by revert k; decide

private def mat3OfFin8Triple (t : Fin 8 × Fin 8 × Fin 8) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  ![vec3OfFin8 t.1, vec3OfFin8 t.2.1, vec3OfFin8 t.2.2]

private def mat3EquivFin8Triple : Matrix (Fin 3) (Fin 3) (ZMod 2) ≃ Fin 8 × Fin 8 × Fin 8 where
  toFun A := (fin8OfVec3 (A 0), fin8OfVec3 (A 1), fin8OfVec3 (A 2))
  invFun := mat3OfFin8Triple
  left_inv A := by
    ext i j; fin_cases i
    · exact congrFun (vec3EquivFin8.left_inv (A 0)) j
    · exact congrFun (vec3EquivFin8.left_inv (A 1)) j
    · exact congrFun (vec3EquivFin8.left_inv (A 2)) j
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    exact Prod.ext (vec3EquivFin8.right_inv a)
      (Prod.ext (vec3EquivFin8.right_inv b) (vec3EquivFin8.right_inv c))

private lemma zmod2_ite_add (x y : Bool) :
    (if x then (1 : ZMod 2) else 0) + (if y then 1 else 0) = if xor x y then 1 else 0 := by
  cases x <;> cases y <;> decide

private lemma zmod2_ite_mul (x y : Bool) :
    (if x then (1 : ZMod 2) else 0) * (if y then 1 else 0) = if x && y then 1 else 0 := by
  cases x <;> cases y <;> decide

private lemma zmod2_ite_eq_one_iff (b : Bool) :
    (if b then (1 : ZMod 2) else 0) = 1 ↔ b = true := by
  cases b <;> decide

private def det3Bool (a b c : Fin 8) : Bool :=
  let b00 := a.val.testBit 0; let b01 := a.val.testBit 1; let b02 := a.val.testBit 2
  let b10 := b.val.testBit 0; let b11 := b.val.testBit 1; let b12 := b.val.testBit 2
  let b20 := c.val.testBit 0; let b21 := c.val.testBit 1; let b22 := c.val.testBit 2
  xor (xor (xor (b00 && b11 && b22) (b01 && b12 && b20))
    (xor (b02 && b10 && b21) (b02 && b11 && b20)))
    (xor (b01 && b10 && b22) (b00 && b12 && b21))

private lemma det3_mat3OfFin8Triple_eq_one_iff (a b c : Fin 8) :
    det3 (mat3OfFin8Triple (a, b, c)) = 1 ↔ det3Bool a b c = true := by
  simp only [det3, mat3OfFin8Triple, vec3OfFin8, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zmod2_ite_mul, zmod2_ite_add,
    zmod2_ite_eq_one_iff]
  dsimp [det3Bool]; cases a.val.testBit 0 <;> cases a.val.testBit 1 <;> cases a.val.testBit 2 <;>
    simp

private lemma card_gl3_zmod2 :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 := by
  let e : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ≃
      { t : Fin 8 × Fin 8 × Fin 8 // det3 (mat3OfFin8Triple t) = 1 } :=
    { toFun := fun u ↦ ⟨mat3EquivFin8Triple u.val, by
        change det3 (mat3EquivFin8Triple.symm (mat3EquivFin8Triple u.val)) = 1
        rw [mat3EquivFin8Triple.symm_apply_apply]
        exact (det_fin_three_eq_det3 u.val).symm.trans
          ((isUnit_iff_det_eq_one_zmod2 u.val).mp u.isUnit)⟩
      invFun := fun t ↦ gl3OfDetOne (mat3OfFin8Triple t.1) t.2
      left_inv := fun u ↦ Units.ext ((gl3OfDetOne_val _ _).trans
        (mat3EquivFin8Triple.symm_apply_apply u.val))
      right_inv := fun t ↦ Subtype.ext ((congrArg mat3EquivFin8Triple (gl3OfDetOne_val _ _)).trans
        (mat3EquivFin8Triple.apply_symm_apply t.1)) }
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, det3_mat3OfFin8Triple_eq_one_iff]
  have hrow : ∀ a : Fin 8, (∑ b : Fin 8, ∑ c : Fin 8, if det3Bool a b c then 1 else 0) =
      if a = 0 then 0 else 24 := by
    intro a; fin_cases a <;> decide
  simp_rw [hrow]; decide

private lemma card_mat3_zmod2 :
    Fintype.card (Matrix (Fin 3) (Fin 3) (ZMod 2)) = 512 := by
  let e : Matrix (Fin 3) (Fin 3) (ZMod 2) ≃ (Fin 3 → Fin 3 → ZMod 2) :=
    { toFun := fun M i j ↦ M i j, invFun := Matrix.of,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

/-- Induced exterior square `Λ^2 A ∈ M_3(𝔽_2)` of a `3 × 3` binary matrix `A`. -/
def exteriorSquare3 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c ↦
    let i : Fin 3 := if r = 0 then 0 else if r = 1 then 0 else 1
    let j : Fin 3 := if r = 0 then 1 else 2
    A i 0 * A j 1 * (if c = 0 then 1 else 0) + A i 1 * A j 0 * (if c = 0 then 1 else 0) +
    A i 0 * A j 2 * (if c = 1 then 1 else 0) + A i 2 * A j 0 * (if c = 1 then 1 else 0) +
    A i 1 * A j 2 * (if c = 2 then 1 else 0) + A i 2 * A j 1 * (if c = 2 then 1 else 0)

theorem exteriorSquare3_def (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    exteriorSquare3 A = Matrix.of fun r c ↦
      let i : Fin 3 := if r = 0 then 0 else if r = 1 then 0 else 1
      let j : Fin 3 := if r = 0 then 1 else 2
      A i 0 * A j 1 * (if c = 0 then 1 else 0) + A i 1 * A j 0 * (if c = 0 then 1 else 0) +
      A i 0 * A j 2 * (if c = 1 then 1 else 0) + A i 2 * A j 0 * (if c = 1 then 1 else 0) +
      A i 1 * A j 2 * (if c = 2 then 1 else 0) + A i 2 * A j 1 * (if c = 2 then 1 else 0) := by
  rw [exteriorSquare3]

@[simp]
theorem exteriorSquare3_apply (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (r c : Fin 3) :
    exteriorSquare3 A r c =
      let i : Fin 3 := if r = 0 then 0 else if r = 1 then 0 else 1
      let j : Fin 3 := if r = 0 then 1 else 2
      A i 0 * A j 1 * (if c = 0 then 1 else 0) + A i 1 * A j 0 * (if c = 0 then 1 else 0) +
      A i 0 * A j 2 * (if c = 1 then 1 else 0) + A i 2 * A j 0 * (if c = 1 then 1 else 0) +
      A i 1 * A j 2 * (if c = 2 then 1 else 0) + A i 2 * A j 1 * (if c = 2 then 1 else 0) := by
  rw [exteriorSquare3_def, Matrix.of_apply]

lemma exteriorSquare3_one :
    exteriorSquare3 (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := by decide

lemma exteriorSquare3_mul (A₁ A₂ : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    exteriorSquare3 (A₁ * A₂) = exteriorSquare3 A₁ * exteriorSquare3 A₂ := by
  have h00 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 0 0 = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by simp [exteriorSquare3_apply]
  have h01 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 0 1 = M 0 0 * M 1 2 + M 0 2 * M 1 0 := by simp [exteriorSquare3_apply]
  have h02 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 0 2 = M 0 1 * M 1 2 + M 0 2 * M 1 1 := by simp [exteriorSquare3_apply]
  have h10 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 1 0 = M 0 0 * M 2 1 + M 0 1 * M 2 0 := by simp [exteriorSquare3_apply]
  have h11 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 1 1 = M 0 0 * M 2 2 + M 0 2 * M 2 0 := by simp [exteriorSquare3_apply]
  have h12 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 1 2 = M 0 1 * M 2 2 + M 0 2 * M 2 1 := by simp [exteriorSquare3_apply]
  have h20 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 2 0 = M 1 0 * M 2 1 + M 1 1 * M 2 0 := by simp [exteriorSquare3_apply]
  have h21 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 2 1 = M 1 0 * M 2 2 + M 1 2 * M 2 0 := by simp [exteriorSquare3_apply]
  have h22 (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
      exteriorSquare3 M 2 2 = M 1 1 * M 2 2 + M 1 2 * M 2 1 := by simp [exteriorSquare3_apply]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
    (repeat
      first
      | rw [h00] | rw [h01] | rw [h02]
      | rw [h10] | rw [h11] | rw [h12]
      | rw [h20] | rw [h21] | rw [h22]
      | rw [Matrix.mul_apply, Fin.sum_univ_three]
     ring_nf
     repeat rw [zmod2_two_ex]
     ring)

lemma isUnit_exteriorSquare3 {A : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hA : IsUnit A) :
    IsUnit (exteriorSquare3 A) := by
  rcases hA with ⟨u, rfl⟩
  refine ⟨⟨exteriorSquare3 u.val, exteriorSquare3 u⁻¹.val, ?_, ?_⟩, rfl⟩
  · rw [← exteriorSquare3_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, exteriorSquare3_one]
  · rw [← exteriorSquare3_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, exteriorSquare3_one]

/-- Dimension of the error subspace for `exN6D3U3Subgroup` (`dim(U_∘) = 3`). -/
theorem exN6D3U3_finrank_errorSubspace :
    Module.finrank (ZMod 2)
      (errorSubspace (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep)) = 3 := by
  let hT := isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep
  rw [finrank_errorSubspace_eq_finrank_definingSpan (by omega : 5 ≤ 6) hT
    (isDualTranslationSubgroup_subgroupOfDefiningMatrix _ _ _ _)
    (weakKeySubspace_subgroupOfDefiningMatrix _ _ _ _), definingMatrix_subgroupOfDefiningMatrix]
  have htop : definingSpan (n := 6) (d := 3) exN6D3U3Theta = ⊤ := by
    rw [definingSpan_def, Submodule.eq_top_iff']; intro v; rw [vec_eq_sum_stdBasis v]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    fin_cases k
    · exact ⟨(0, 1), by ext c; fin_cases c <;> simp [exN6D3U3Theta]⟩
    · exact ⟨(0, 2), by ext c; fin_cases c <;> simp [exN6D3U3Theta]⟩
    · exact ⟨(1, 2), by ext c; fin_cases c <;> simp [exN6D3U3Theta]⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Example `ex:n6_d3_u3` (`sec5_n3.tex` L104–107, standard representative): `|H_∘| = 86016`. -/
theorem ex_n6_d3_u3_std_card :
    Nat.card
      (altAutGroup (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep)) = 86016 := by
  let hT := isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep
  have hDual := isDualTranslationSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep
  have hW := weakKeySubspace_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U3Theta_diag exN6D3U3Theta_symm exN6D3U3Theta_indep
  have hcompat_iff : ∀ (A D : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      codimThreeCompat (by omega : 5 ≤ 6) (definingMatrix hT (by omega : 3 ≤ 6)) A D ↔
        D = exteriorSquare3 A := by
    intro A D; rw [codimThreeCompat_def, definingMatrix_subgroupOfDefiningMatrix]
    have he01 : exN6D3U3Theta ⟨(0 : Fin 3).val, by omega⟩ ⟨(1 : Fin 3).val, by omega⟩ =
        ![1, 0, 0] := by decide
    have he02 : exN6D3U3Theta ⟨(0 : Fin 3).val, by omega⟩ ⟨(2 : Fin 3).val, by omega⟩ =
        ![0, 1, 0] := by decide
    have he12 : exN6D3U3Theta ⟨(1 : Fin 3).val, by omega⟩ ⟨(2 : Fin 3).val, by omega⟩ =
        ![0, 0, 1] := by decide
    have hlhs : ∀ (i j : Fin 3), i ≠ j →
        Matrix.vecMul (exN6D3U3Theta ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) D =
          D (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
             else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2) := by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij |
          (ext c; fin_cases c <;>
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    have hrhs : ∀ (i j : Fin 3), i ≠ j →
        (∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁,
          (A i k₁ * A j k₂ + A i k₂ * A j k₁) •
            exN6D3U3Theta ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩) =
          exteriorSquare3 A (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0
             else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 2) := by
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      have hadd (a b c : ZMod 2) :
          a • (![1, 0, 0] : Vec 3) + b • ![0, 1, 0] + c • ![0, 0, 1] = ![a, b, c] := by
        ext k; rcases hfin3 k with rfl | rfl | rfl <;> simp
      have hvec (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2)
          (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
          (![a₀, a₁, a₂] : Vec 3) = ![b₀, b₁, b₂] := by subst h₀ h₁ h₂; rfl
      have hr0 : exteriorSquare3 A 0 =
          ![A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 0 * A 1 2 + A 0 2 * A 1 0,
            A 0 1 * A 1 2 + A 0 2 * A 1 1] := by
        ext c; rcases hfin3 c with rfl | rfl | rfl <;> simp [exteriorSquare3_apply]
      have hr1 : exteriorSquare3 A 1 =
          ![A 0 0 * A 2 1 + A 0 1 * A 2 0, A 0 0 * A 2 2 + A 0 2 * A 2 0,
            A 0 1 * A 2 2 + A 0 2 * A 2 1] := by
        ext c; rcases hfin3 c with rfl | rfl | rfl <;> simp [exteriorSquare3_apply]
      have hr2 : exteriorSquare3 A 2 =
          ![A 1 0 * A 2 1 + A 1 1 * A 2 0, A 1 0 * A 2 2 + A 1 2 * A 2 0,
            A 1 1 * A 2 2 + A 1 2 * A 2 1] := by
        ext c; rcases hfin3 c with rfl | rfl | rfl <;> simp [exteriorSquare3_apply]
      intro i j hij; rw [sum_Ioi_fin3, he01, he02, he12, hadd]
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · exact absurd rfl hij
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hr0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hr1]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hr0]; apply hvec <;> ring
      · exact absurd rfl hij
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hr2]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), hr1]
        apply hvec <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hr2]
        apply hvec <;> ring
      · exact absurd rfl hij
    constructor
    · intro hc; ext r c; fin_cases r
      · exact congrFun ((hlhs 0 1 (by decide)).symm.trans
          ((hc 0 1 (by decide)).trans (hrhs 0 1 (by decide)))) c
      · exact congrFun ((hlhs 0 2 (by decide)).symm.trans
          ((hc 0 2 (by decide)).trans (hrhs 0 2 (by decide)))) c
      · exact congrFun ((hlhs 1 2 (by decide)).symm.trans
          ((hc 1 2 (by decide)).trans (hrhs 1 2 (by decide)))) c
    · rintro rfl i j hij; rw [hlhs i j hij, hrhs i j hij]
  let ePairs : { p : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ×
        Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) //
      codimThreeCompat (by omega : 5 ≤ 6)
        (definingMatrix hT (by omega : 3 ≤ 6)) p.1.val p.2.val } ≃
      Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
    { toFun := fun p ↦ p.1.1
      invFun := fun uA ↦
        let hD := isUnit_exteriorSquare3 uA.isUnit
        ⟨(uA, unitOfIsUnit _ hD), (hcompat_iff uA.val (unitOfIsUnit _ hD).val).mpr
          (unitOfIsUnit_val _ hD)⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (Units.ext
        ((unitOfIsUnit_val _ _).trans ((hcompat_iff p.1.1.val p.1.2.val).mp p.2).symm)))
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (altAutGroupCodimThreeEquiv (by omega : 5 ≤ 6) hT hDual hW),
    Nat.card_prod, Nat.card_congr ePairs, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_gl3_zmod2, card_mat3_zmod2]

/-- `3 × 3` defining matrix over `Vec 3` of Example `ex:n6_d3_u2` (`sec5_n3.tex` L115–120):
`b_{0,1} = b_{1,2} = (1, 0, 1)` and `b_{0,2} = (1, 1, 0)`. -/
def exN6D3U2Theta : Matrix (Fin 3) (Fin 3) (Vec 3) := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![1, 0, 1]
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ![1, 1, 0]
  else 0

theorem exN6D3U2Theta_def : exN6D3U2Theta = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![1, 0, 1]
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ![1, 1, 0]
    else 0 := by rw [exN6D3U2Theta]

@[simp]
theorem exN6D3U2Theta_apply (i j : Fin 3) : exN6D3U2Theta i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ![1, 0, 1]
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ![1, 1, 0]
    else 0 := by rw [exN6D3U2Theta_def, Matrix.of_apply]

theorem exN6D3U2Theta_diag (i : Fin 3) : exN6D3U2Theta i i = 0 := by fin_cases i <;> decide

theorem exN6D3U2Theta_symm (i j : Fin 3) : exN6D3U2Theta i j = exN6D3U2Theta j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem exN6D3U2Theta_indep :
    LinearIndependent (ZMod 2) (fun j i : Fin 3 ↦ exN6D3U2Theta i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h00 := congrFun (congrFun hc 0) 0
  have h12 := congrFun (congrFun hc 1) 2
  have h21 := congrFun (congrFun hc 2) 1
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h00 h12 h21
  have hc12 : c 1 + c 2 = 0 := by simpa [exN6D3U2Theta] using h00
  have hc02 : c 0 + c 2 = 0 := by simpa [exN6D3U2Theta] using h12
  have hc0 : c 0 = 0 := by simpa [exN6D3U2Theta] using h21
  have hc2 : c 2 = 0 := by rw [hc0, zero_add] at hc02; exact hc02
  have hc1 : c 1 = 0 := by rw [hc2, add_zero] at hc12; exact hc12
  intro j; fin_cases j <;> assumption

/-- Canonical translation subgroup on `Vec 6` defined by `exN6D3U2Theta`. -/
def exN6D3U2Subgroup : Subgroup (Vec 6 ≃ᵃ[ZMod 2] Vec 6) :=
  subgroupOfDefiningMatrix (by omega : 3 ≤ 6) exN6D3U2Theta_diag exN6D3U2Theta_symm
    exN6D3U2Theta_indep

theorem exN6D3U2Subgroup_def :
    exN6D3U2Subgroup = subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
      exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep := by
  rw [exN6D3U2Subgroup]

/-- Dimension of the error subspace for `exN6D3U2Subgroup` (`dim(U_∘) = 2`). -/
theorem exN6D3U2_finrank_errorSubspace :
    Module.finrank (ZMod 2)
      (errorSubspace (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep)) = 2 := by
  let hT := isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep
  rw [finrank_errorSubspace_eq_finrank_definingSpan (by omega : 5 ≤ 6) hT
    (isDualTranslationSubgroup_subgroupOfDefiningMatrix _ _ _ _)
    (weakKeySubspace_subgroupOfDefiningMatrix _ _ _ _), definingMatrix_subgroupOfDefiningMatrix]
  let b : Fin 2 → Vec 3 := ![ (![1, 0, 1] : Vec 3), (![1, 1, 0] : Vec 3) ]
  have hspan : definingSpan (n := 6) (d := 3) exN6D3U2Theta =
      Submodule.span (ZMod 2) (Set.range b) := by
    rw [definingSpan_def]; apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨⟨i, j⟩, rfl⟩; fin_cases i <;> fin_cases j
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨0, by decide⟩
      · exact Submodule.subset_span ⟨1, by decide⟩
      · exact Submodule.subset_span ⟨0, by decide⟩
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨0, by decide⟩
      · exact Submodule.subset_span ⟨1, by decide⟩
      · exact Submodule.subset_span ⟨0, by decide⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · exact Submodule.subset_span ⟨(0, 1), by decide⟩
      · exact Submodule.subset_span ⟨(0, 2), by decide⟩
  have hli : LinearIndependent (ZMod 2) b := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h1 h2
    intro k; fin_cases k
    · simpa [b] using h2
    · simpa [b] using h1
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- The invertible `3 × 3` matrix `A` from Example `ex:n6_d3_u2` (`sec5_n3.tex` L124–130) that
satisfies `IsUnit A` yet admits no compatible `D`. -/
def exN6D3U2BadA : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 1, 1, 1; 0, 1, 0]

theorem exN6D3U2BadA_def : exN6D3U2BadA = !![1, 1, 0; 1, 1, 1; 0, 1, 0] := by rw [exN6D3U2BadA]

/-- `exN6D3U2BadA` is invertible in `GL(3, 𝔽_2)` (`sec5_n3.tex` L131). -/
theorem ex_n6_d3_u2_badA_isUnit : IsUnit exN6D3U2BadA :=
  ⟨⟨exN6D3U2BadA, !![1, 0, 1; 0, 0, 1; 1, 1, 0], by decide, by decide⟩, rfl⟩

/-- `exN6D3U2BadA` admits no `D` satisfying the compatibility equations of Theorem
`thm:caratt_ho_n3` for `exN6D3U2Theta`: `b_{0,1} = b_{1,2} = (1, 0, 1)`, yet the compatibility
equations require `b_{0,1} D = (0, 1, 1)` and `b_{1,2} D = (0, 0, 0)` (`sec5_n3.tex` L136–142). -/
theorem ex_n6_d3_u2_badA_inconsistent :
    ¬ ∃ D : Matrix (Fin 3) (Fin 3) (ZMod 2),
      codimThreeCompat (by omega : 5 ≤ 6)
        (definingMatrix (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
          exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep) (by omega : 3 ≤ 6))
        exN6D3U2BadA D := by
  rintro ⟨D, hCompat⟩
  rw [codimThreeCompat_def, definingMatrix_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)] at hCompat
  have h01 := hCompat 0 1 (by decide)
  have h12 := hCompat 1 2 (by decide)
  have hb_eq : exN6D3U2Theta ⟨(0 : Fin 3).val, by omega⟩ ⟨(1 : Fin 3).val, by omega⟩ =
      exN6D3U2Theta ⟨(1 : Fin 3).val, by omega⟩ ⟨(2 : Fin 3).val, by omega⟩ := by decide
  rw [hb_eq, h12] at h01
  exact absurd (congrFun h01 1) (by decide)

private def u2Rhs01 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Vec 3 :=
  (A 0 0 * A 1 1 + A 0 1 * A 1 0 + A 0 1 * A 1 2 + A 0 2 * A 1 1) • ![1, 0, 1] +
  (A 0 0 * A 1 2 + A 0 2 * A 1 0) • ![1, 1, 0]

private def u2Rhs02 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Vec 3 :=
  (A 0 0 * A 2 1 + A 0 1 * A 2 0 + A 0 1 * A 2 2 + A 0 2 * A 2 1) • ![1, 0, 1] +
  (A 0 0 * A 2 2 + A 0 2 * A 2 0) • ![1, 1, 0]

private def u2Rhs12 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Vec 3 :=
  (A 1 0 * A 2 1 + A 1 1 * A 2 0 + A 1 1 * A 2 2 + A 1 2 * A 2 1) • ![1, 0, 1] +
  (A 1 0 * A 2 2 + A 1 2 * A 2 0) • ![1, 1, 0]

private def validAU2 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Bool :=
  decide (det3 A = 1 ∧ u2Rhs12 A = u2Rhs01 A ∧
    u2Rhs01 A ≠ 0 ∧ u2Rhs02 A ≠ 0 ∧ u2Rhs01 A ≠ u2Rhs02 A)

private def makeDU2 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (d0 : Vec 3) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r ↦ if r = 0 then d0 else if r = 1 then d0 + u2Rhs02 A else d0 + u2Rhs01 A

private def validAU2Bool (a b c : Fin 8) : Bool :=
  let a0 := a.val.testBit 0; let a1 := a.val.testBit 1; let a2 := a.val.testBit 2
  let b0 := b.val.testBit 0; let b1 := b.val.testBit 1; let b2 := b.val.testBit 2
  let c0 := c.val.testBit 0; let c1 := c.val.testBit 1; let c2 := c.val.testBit 2
  let p01 := xor (xor (a0 && b1) (a1 && b0)) (xor (a1 && b2) (a2 && b1))
  let q01 := xor (a0 && b2) (a2 && b0)
  let p02 := xor (xor (a0 && c1) (a1 && c0)) (xor (a1 && c2) (a2 && c1))
  let q02 := xor (a0 && c2) (a2 && c0)
  let p12 := xor (xor (b0 && c1) (b1 && c0)) (xor (b1 && c2) (b2 && c1))
  let q12 := xor (b0 && c2) (b2 && c0)
  det3Bool a b c && (p12 == p01) && (q12 == q01) &&
    (p01 || q01) && (p02 || q02) && ((p01 != p02) || (q01 != q02))

private lemma validAU2_mat3OfFin8Triple (a b c : Fin 8) :
    validAU2 (mat3OfFin8Triple (a, b, c)) = validAU2Bool a b c := by
  have hvec3_eq : ∀ x0 x1 x2 y0 y1 y2 : Bool,
      (![if x0 then (1 : ZMod 2) else 0, if x1 then 1 else 0, if x2 then 1 else 0] =
        ![if y0 then (1 : ZMod 2) else 0, if y1 then 1 else 0, if y2 then 1 else 0]) ↔
      (x0 = y0 ∧ x1 = y1 ∧ x2 = y2) := by
    intro x0 x1 x2 y0 y1 y2
    cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;> decide
  have hvec3_ne0 : ∀ x0 x1 x2 : Bool,
      (![if x0 then (1 : ZMod 2) else 0, if x1 then 1 else 0, if x2 then 1 else 0] ≠ 0) ↔
      (x0 = true ∨ x1 = true ∨ x2 = true) := by
    intro x0 x1 x2; cases x0 <;> cases x1 <;> cases x2 <;> decide
  have h01 : ∀ x y : Fin 8, u2Rhs01 (mat3OfFin8Triple (x, y, 0)) =
      ![if xor (xor (xor (x.val.testBit 0 && y.val.testBit 1) (x.val.testBit 1 && y.val.testBit 0))
          (xor (x.val.testBit 1 && y.val.testBit 2) (x.val.testBit 2 && y.val.testBit 1)))
          (xor (x.val.testBit 0 && y.val.testBit 2) (x.val.testBit 2 && y.val.testBit 0))
        then 1 else 0,
        if xor (x.val.testBit 0 && y.val.testBit 2) (x.val.testBit 2 && y.val.testBit 0)
        then 1 else 0,
        if xor (xor (x.val.testBit 0 && y.val.testBit 1) (x.val.testBit 1 && y.val.testBit 0))
          (xor (x.val.testBit 1 && y.val.testBit 2) (x.val.testBit 2 && y.val.testBit 1))
        then 1 else 0] := by
    intro x; fin_cases x <;> decide
  have h02 : ∀ x z : Fin 8, u2Rhs02 (mat3OfFin8Triple (x, 0, z)) =
      ![if xor (xor (xor (x.val.testBit 0 && z.val.testBit 1) (x.val.testBit 1 && z.val.testBit 0))
          (xor (x.val.testBit 1 && z.val.testBit 2) (x.val.testBit 2 && z.val.testBit 1)))
          (xor (x.val.testBit 0 && z.val.testBit 2) (x.val.testBit 2 && z.val.testBit 0))
        then 1 else 0,
        if xor (x.val.testBit 0 && z.val.testBit 2) (x.val.testBit 2 && z.val.testBit 0)
        then 1 else 0,
        if xor (xor (x.val.testBit 0 && z.val.testBit 1) (x.val.testBit 1 && z.val.testBit 0))
          (xor (x.val.testBit 1 && z.val.testBit 2) (x.val.testBit 2 && z.val.testBit 1))
        then 1 else 0] := by
    intro x; fin_cases x <;> decide
  have h12 : ∀ y z : Fin 8, u2Rhs12 (mat3OfFin8Triple (0, y, z)) =
      ![if xor (xor (xor (y.val.testBit 0 && z.val.testBit 1) (y.val.testBit 1 && z.val.testBit 0))
          (xor (y.val.testBit 1 && z.val.testBit 2) (y.val.testBit 2 && z.val.testBit 1)))
          (xor (y.val.testBit 0 && z.val.testBit 2) (y.val.testBit 2 && z.val.testBit 0))
        then 1 else 0,
        if xor (y.val.testBit 0 && z.val.testBit 2) (y.val.testBit 2 && z.val.testBit 0)
        then 1 else 0,
        if xor (xor (y.val.testBit 0 && z.val.testBit 1) (y.val.testBit 1 && z.val.testBit 0))
          (xor (y.val.testBit 1 && z.val.testBit 2) (y.val.testBit 2 && z.val.testBit 1))
        then 1 else 0] := by
    intro y; fin_cases y <;> decide
  have hrhs01 : u2Rhs01 (mat3OfFin8Triple (a, b, c)) =
      ![if xor (xor (xor (a.val.testBit 0 && b.val.testBit 1) (a.val.testBit 1 && b.val.testBit 0))
          (xor (a.val.testBit 1 && b.val.testBit 2) (a.val.testBit 2 && b.val.testBit 1)))
          (xor (a.val.testBit 0 && b.val.testBit 2) (a.val.testBit 2 && b.val.testBit 0))
        then 1 else 0,
        if xor (a.val.testBit 0 && b.val.testBit 2) (a.val.testBit 2 && b.val.testBit 0)
        then 1 else 0,
        if xor (xor (a.val.testBit 0 && b.val.testBit 1) (a.val.testBit 1 && b.val.testBit 0))
          (xor (a.val.testBit 1 && b.val.testBit 2) (a.val.testBit 2 && b.val.testBit 1))
        then 1 else 0] := h01 a b
  have hrhs02 : u2Rhs02 (mat3OfFin8Triple (a, b, c)) =
      ![if xor (xor (xor (a.val.testBit 0 && c.val.testBit 1) (a.val.testBit 1 && c.val.testBit 0))
          (xor (a.val.testBit 1 && c.val.testBit 2) (a.val.testBit 2 && c.val.testBit 1)))
          (xor (a.val.testBit 0 && c.val.testBit 2) (a.val.testBit 2 && c.val.testBit 0))
        then 1 else 0,
        if xor (a.val.testBit 0 && c.val.testBit 2) (a.val.testBit 2 && c.val.testBit 0)
        then 1 else 0,
        if xor (xor (a.val.testBit 0 && c.val.testBit 1) (a.val.testBit 1 && c.val.testBit 0))
          (xor (a.val.testBit 1 && c.val.testBit 2) (a.val.testBit 2 && c.val.testBit 1))
        then 1 else 0] := h02 a c
  have hrhs12 : u2Rhs12 (mat3OfFin8Triple (a, b, c)) =
      ![if xor (xor (xor (b.val.testBit 0 && c.val.testBit 1) (b.val.testBit 1 && c.val.testBit 0))
          (xor (b.val.testBit 1 && c.val.testBit 2) (b.val.testBit 2 && c.val.testBit 1)))
          (xor (b.val.testBit 0 && c.val.testBit 2) (b.val.testBit 2 && c.val.testBit 0))
        then 1 else 0,
        if xor (b.val.testBit 0 && c.val.testBit 2) (b.val.testBit 2 && c.val.testBit 0)
        then 1 else 0,
        if xor (xor (b.val.testBit 0 && c.val.testBit 1) (b.val.testBit 1 && c.val.testBit 0))
          (xor (b.val.testBit 1 && c.val.testBit 2) (b.val.testBit 2 && c.val.testBit 1))
        then 1 else 0] := h12 b c
  apply Bool.eq_iff_iff.mpr
  simp only [validAU2, decide_eq_true_eq, det3_mat3OfFin8Triple_eq_one_iff, hrhs01, hrhs02, hrhs12,
    hvec3_eq, ne_eq, hvec3_ne0, validAU2Bool]
  set p01 := xor (xor (a.val.testBit 0 && b.val.testBit 1) (a.val.testBit 1 && b.val.testBit 0))
    (xor (a.val.testBit 1 && b.val.testBit 2) (a.val.testBit 2 && b.val.testBit 1))
  set q01 := xor (a.val.testBit 0 && b.val.testBit 2) (a.val.testBit 2 && b.val.testBit 0)
  set p02 := xor (xor (a.val.testBit 0 && c.val.testBit 1) (a.val.testBit 1 && c.val.testBit 0))
    (xor (a.val.testBit 1 && c.val.testBit 2) (a.val.testBit 2 && c.val.testBit 1))
  set q02 := xor (a.val.testBit 0 && c.val.testBit 2) (a.val.testBit 2 && c.val.testBit 0)
  set p12 := xor (xor (b.val.testBit 0 && c.val.testBit 1) (b.val.testBit 1 && c.val.testBit 0))
    (xor (b.val.testBit 1 && c.val.testBit 2) (b.val.testBit 2 && c.val.testBit 1))
  set q12 := xor (b.val.testBit 0 && c.val.testBit 2) (b.val.testBit 2 && c.val.testBit 0)
  cases det3Bool a b c <;> cases p01 <;> cases q01 <;> cases p02 <;> cases q02 <;>
    cases p12 <;> cases q12 <;> decide

/-- Example `ex:n6_d3_u2` (`sec5_n3.tex` L111–181): for `s = 6, d = 3` and `exN6D3U2Theta`
(`dim(U_∘) = 2`), `|H_∘| = 24 * 4 * 512 = 49152`. -/
theorem ex_n6_d3_u2 :
    Nat.card
      (altAutGroup (isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
        exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep)) = 49152 := by
  let hT := isRegularElemAbelianTwoSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep
  have hDual := isDualTranslationSubgroup_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep
  have hW := weakKeySubspace_subgroupOfDefiningMatrix (by omega : 3 ≤ 6)
    exN6D3U2Theta_diag exN6D3U2Theta_symm exN6D3U2Theta_indep
  have hdet_unit : ∀ u : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2), det3 u.val = 1 := fun u ↦
    (det_fin_three_eq_det3 u.val).symm.trans ((isUnit_iff_det_eq_one_zmod2 u.val).mp u.isUnit)
  have he01 : exN6D3U2Theta ⟨(0 : Fin 3).val, by omega⟩ ⟨(1 : Fin 3).val, by omega⟩ =
      ![1, 0, 1] := by decide
  have he02 : exN6D3U2Theta ⟨(0 : Fin 3).val, by omega⟩ ⟨(2 : Fin 3).val, by omega⟩ =
      ![1, 1, 0] := by decide
  have he12 : exN6D3U2Theta ⟨(1 : Fin 3).val, by omega⟩ ⟨(2 : Fin 3).val, by omega⟩ =
      ![1, 0, 1] := by decide
  have hm0 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (d0 : Vec 3) : makeDU2 A d0 0 = d0 := rfl
  have hm1 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (d0 : Vec 3) :
      makeDU2 A d0 1 = d0 + u2Rhs02 A := by ext c; simp [makeDU2]
  have hm2 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (d0 : Vec 3) :
      makeDU2 A d0 2 = d0 + u2Rhs01 A := by ext c; simp [makeDU2]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hcompat_iff : ∀ (A D : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (det3 A = 1 ∧ det3 D = 1 ∧
        codimThreeCompat (by omega : 5 ≤ 6) (definingMatrix hT (by omega : 3 ≤ 6)) A D) ↔
        (validAU2 A = true ∧ det3 (makeDU2 A (D 0)) = 1 ∧ D = makeDU2 A (D 0)) := by
    intro A D; rw [codimThreeCompat_def, definingMatrix_subgroupOfDefiningMatrix]
    have hsum_eq : ∀ i j : Fin 3,
        (∑ k₁ : Fin 3, ∑ k₂ ∈ Finset.Ioi k₁,
          (A i k₁ * A j k₂ + A i k₂ * A j k₁) •
            exN6D3U2Theta ⟨k₁.val, by omega⟩ ⟨k₂.val, by omega⟩) =
        (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then u2Rhs01 A
         else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then u2Rhs02 A
         else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then u2Rhs12 A else 0) := by
      have hadd2 (x y : ZMod 2) :
          x • (![1, 0, 1] : Vec 3) + y • ![1, 1, 0] = ![x + y, y, x] := by
        ext k; fin_cases k <;> simp
      have hadd_u2 (a b c : ZMod 2) :
          a • (![1, 0, 1] : Vec 3) + b • ![1, 1, 0] + c • ![1, 0, 1] =
            ![a + b + c, b, a + c] := by
        ext k; fin_cases k
        · simp [add_assoc]
        · simp
        · simp
      have hvec_ext (a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2)
          (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
          (![a₀, a₁, a₂] : Vec 3) = ![b₀, b₁, b₂] := by subst h₀ h₁ h₂; rfl
      have hself (x y : ZMod 2) : x * y + y * x = 0 := by rw [mul_comm y x, zmod2_add_self_ex]
      intro i j; rw [sum_Ioi_fin3, he01, he02, he12, hadd_u2]
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
        ext c; rcases hfin3 c with rfl | rfl | rfl <;> simp [hself]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), u2Rhs01, hadd2]
        apply hvec_ext <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), u2Rhs02, hadd2]
        apply hvec_ext <;> ring
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), u2Rhs01, hadd2]
        apply hvec_ext <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
        ext c; rcases hfin3 c with rfl | rfl | rfl <;> simp [hself]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), u2Rhs12, hadd2]
        apply hvec_ext <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), u2Rhs02, hadd2]
        apply hvec_ext <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), u2Rhs12, hadd2]
        apply hvec_ext <;> ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
        ext c; rcases hfin3 c with rfl | rfl | rfl <;> simp [hself]
    simp_rw [hsum_eq]
    have hvm_101 : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), Matrix.vecMul ![1, 0, 1] M = M 0 + M 2 :=
      fun M ↦ by ext c; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have hvm_110 : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), Matrix.vecMul ![1, 1, 0] M = M 0 + M 1 :=
      fun M ↦ by ext c; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have h1 : (∀ i j : Fin 3, i ≠ j →
          Matrix.vecMul (exN6D3U2Theta ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) D =
            if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then u2Rhs01 A
            else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then u2Rhs02 A
            else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then u2Rhs12 A else 0) ↔
        (D = makeDU2 A (D 0) ∧ u2Rhs12 A = u2Rhs01 A) := by
      constructor
      · intro hc
        have hc01 : Matrix.vecMul ![1, 0, 1] D = u2Rhs01 A := by
          simpa [he01] using hc 0 1 (by decide)
        have hc02 : Matrix.vecMul ![1, 1, 0] D = u2Rhs02 A := by
          simpa [he02] using hc 0 2 (by decide)
        have hc12 : Matrix.vecMul ![1, 0, 1] D = u2Rhs12 A := by
          simpa [he12] using hc 1 2 (by decide)
        have hD1 : D 1 = D 0 + u2Rhs02 A := by
          rw [hvm_110] at hc02
          rw [← hc02, ← add_assoc, zmod2_add_self_ex, zero_add]
        have hD2 : D 2 = D 0 + u2Rhs01 A := by
          rw [hvm_101] at hc01
          rw [← hc01, ← add_assoc, zmod2_add_self_ex, zero_add]
        refine ⟨?_, hc12.symm.trans hc01⟩
        ext r c; fin_cases r
        · rfl
        · exact congrFun hD1 c
        · exact congrFun hD2 c
      · rintro ⟨hD_eq, hr12⟩ i j hij; rw [hD_eq]
        have he10 : exN6D3U2Theta ⟨(1 : Fin 3).val, by omega⟩ ⟨(0 : Fin 3).val, by omega⟩ =
            ![1, 0, 1] := by decide
        have he20 : exN6D3U2Theta ⟨(2 : Fin 3).val, by omega⟩ ⟨(0 : Fin 3).val, by omega⟩ =
            ![1, 1, 0] := by decide
        have he21 : exN6D3U2Theta ⟨(2 : Fin 3).val, by omega⟩ ⟨(1 : Fin 3).val, by omega⟩ =
            ![1, 0, 1] := by decide
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        · exact absurd rfl hij
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), he01, hvm_101, hm0, hm2,
            ← add_assoc, zmod2_add_self_ex, zero_add]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), he02, hvm_110,
            hm0, hm1, ← add_assoc, zmod2_add_self_ex, zero_add]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), he10, hvm_101, hm0, hm2,
            ← add_assoc, zmod2_add_self_ex, zero_add]
        · exact absurd rfl hij
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), he12, hvm_101, hm0, hm2,
            ← add_assoc, zmod2_add_self_ex, zero_add, hr12]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), he20, hvm_110,
            hm0, hm1, ← add_assoc, zmod2_add_self_ex, zero_add]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h), he21, hvm_101, hm0, hm2,
            ← add_assoc, zmod2_add_self_ex, zero_add, hr12]
        · exact absurd rfl hij
    have hli_of_det : ∀ (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) (d0 : Vec 3),
        det3 (makeDU2 A d0) = 1 →
        u2Rhs01 A ≠ 0 ∧ u2Rhs02 A ≠ 0 ∧ u2Rhs01 A ≠ u2Rhs02 A := by
      intro A d0 hd
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun heq ↦ ?_⟩
      · have : det3 (makeDU2 A d0) = 0 := by
          rw [det3_def, hm0, hm1, hm2, h0, add_zero]
          simp only [Pi.add_apply]
          ring_nf
          repeat (first | rw [zmod2_two_ex] | rw [zmod2_six_ex])
          ring
        rw [this] at hd; exact absurd hd (by decide)
      · have : det3 (makeDU2 A d0) = 0 := by
          rw [det3_def, hm0, hm1, hm2, h0, add_zero]
          simp only [Pi.add_apply]
          ring_nf
          repeat (first | rw [zmod2_two_ex] | rw [zmod2_six_ex])
          ring
        rw [this] at hd; exact absurd hd (by decide)
      · have : det3 (makeDU2 A d0) = 0 := by
          rw [det3_def, hm0, hm1, hm2, heq]
          simp only [Pi.add_apply]
          ring_nf
          repeat (first | rw [zmod2_two_ex] | rw [zmod2_four_ex] | rw [zmod2_six_ex])
          ring
        rw [this] at hd; exact absurd hd (by decide)
    rw [h1]; constructor
    · rintro ⟨hA, hD, hDeq, hr12⟩; rw [hDeq] at hD
      obtain ⟨h1', h2', h3'⟩ := hli_of_det A (D 0) hD
      exact ⟨by simp [validAU2, hA, hr12, h1', h2', h3'], hD, hDeq⟩
    · rintro ⟨hvA, hD, hDeq⟩; simp only [validAU2, decide_eq_true_eq] at hvA
      exact ⟨hvA.1, hDeq ▸ hD, hDeq, hvA.2.1⟩
  let ValidPairType :=
    { q : (Fin 8 × Fin 8 × Fin 8) × Fin 8 //
      validAU2 (mat3OfFin8Triple q.1) = true ∧
      det3 (makeDU2 (mat3OfFin8Triple q.1) (vec3OfFin8 q.2)) = 1 }
  let ePairs : { p : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ×
        Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) //
      codimThreeCompat (by omega : 5 ≤ 6)
        (definingMatrix hT (by omega : 3 ≤ 6)) p.1.val p.2.val } ≃ ValidPairType :=
    { toFun := fun p ↦
        have h := (hcompat_iff p.1.1.val p.1.2.val).mp ⟨hdet_unit p.1.1, hdet_unit p.1.2, p.2⟩
        ⟨(mat3EquivFin8Triple p.1.1.val, vec3EquivFin8 (p.1.2.val 0)),
          by change validAU2 (mat3EquivFin8Triple.symm (mat3EquivFin8Triple p.1.1.val)) = true
             rw [mat3EquivFin8Triple.symm_apply_apply]; exact h.1,
          by change det3 (makeDU2 (mat3EquivFin8Triple.symm (mat3EquivFin8Triple p.1.1.val))
               (vec3EquivFin8.symm (vec3EquivFin8 (p.1.2.val 0)))) = 1
             rw [mat3EquivFin8Triple.symm_apply_apply, vec3EquivFin8.symm_apply_apply]; exact h.2.1⟩
      invFun := fun q ↦
        have h := (hcompat_iff (mat3OfFin8Triple q.1.1)
          (makeDU2 (mat3OfFin8Triple q.1.1) (vec3OfFin8 q.1.2))).mpr ⟨q.2.1, q.2.2, rfl⟩
        ⟨(gl3OfDetOne _ h.1, gl3OfDetOne _ h.2.1), by
          rw [gl3OfDetOne_val, gl3OfDetOne_val]; exact h.2.2⟩
      left_inv := fun p ↦ by
        have h := (hcompat_iff p.1.1.val p.1.2.val).mp ⟨hdet_unit p.1.1, hdet_unit p.1.2, p.2⟩
        refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
        · rw [gl3OfDetOne_val]
          change mat3EquivFin8Triple.symm (mat3EquivFin8Triple p.1.1.val) = p.1.1.val
          exact mat3EquivFin8Triple.symm_apply_apply _
        · rw [gl3OfDetOne_val]
          change makeDU2 (mat3EquivFin8Triple.symm (mat3EquivFin8Triple p.1.1.val))
            (vec3EquivFin8.symm (vec3EquivFin8 (p.1.2.val 0))) = p.1.2.val
          rw [mat3EquivFin8Triple.symm_apply_apply, vec3EquivFin8.symm_apply_apply]
          exact h.2.2.symm
      right_inv := fun q ↦ by
        rcases q with ⟨⟨t, k⟩, hq1, hq2⟩
        refine Subtype.ext (Prod.ext ?_ ?_)
        · dsimp only; rw [gl3OfDetOne_val]; exact mat3EquivFin8Triple.apply_symm_apply t
        · dsimp only; rw [gl3OfDetOne_val, hm0]; exact vec3EquivFin8.apply_symm_apply k }
  have hcardA : (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
      if validAU2Bool a b c then 1 else 0) = 24 := by
    have hrow : ∀ a : Fin 8, (∑ b : Fin 8, ∑ c : Fin 8, if validAU2Bool a b c then 1 else 0) =
        if a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 6 then 6 else 0 := by
      intro a; fin_cases a <;> decide
    simp_rw [hrow]; decide
  have hcount : ∀ u v : Fin 8, u ≠ 0 → v ≠ 0 → u ≠ v →
      (∑ k : Fin 8, if det3Bool k v u then 1 else 0) = 4 := by
    intro u v hu hv huv; revert hu hv huv; fin_cases u <;> fin_cases v <;> decide
  have hdet_eq : ∀ (t : Fin 8 × Fin 8 × Fin 8) (k : Fin 8),
      det3 (makeDU2 (mat3OfFin8Triple t) (vec3OfFin8 k)) =
        det3 (mat3OfFin8Triple (k, vec3EquivFin8 (u2Rhs02 (mat3OfFin8Triple t)),
          vec3EquivFin8 (u2Rhs01 (mat3OfFin8Triple t)))) := by
    intro t k
    change det3 (makeDU2 (mat3OfFin8Triple t) (vec3OfFin8 k)) =
      det3 (Matrix.of ![vec3OfFin8 k, vec3EquivFin8.symm (vec3EquivFin8 _),
        vec3EquivFin8.symm (vec3EquivFin8 _)])
    have hcons0 (x y z : Vec 3) :
        (Matrix.of ![x, y, z] : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 = x := rfl
    have hcons1 (x y z : Vec 3) :
        (Matrix.of ![x, y, z] : Matrix (Fin 3) (Fin 3) (ZMod 2)) 1 = y := rfl
    have hcons2 (x y z : Vec 3) :
        (Matrix.of ![x, y, z] : Matrix (Fin 3) (Fin 3) (ZMod 2)) 2 = z := rfl
    rw [vec3EquivFin8.symm_apply_apply, vec3EquivFin8.symm_apply_apply]
    simp only [det3_def]
    rw [hm0, hm1, hm2, hcons0, hcons1, hcons2]
    simp only [Pi.add_apply]
    ring_nf
    repeat (first | rw [zmod2_two_ex] | rw [zmod2_six_ex])
    ring
  have hvec_ne0 : ∀ v : Vec 3, v ≠ 0 → vec3EquivFin8 v ≠ 0 := by
    intro v hv h0; apply hv
    calc v = vec3OfFin8 (vec3EquivFin8 v) := (vec3EquivFin8.left_inv v).symm
      _ = vec3OfFin8 0 := by rw [h0]
      _ = 0 := by decide
  have hcardPairs : Fintype.card ValidPairType = 96 := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    have hinner : ∀ t : Fin 8 × Fin 8 × Fin 8,
        (∑ k : Fin 8,
          if validAU2 (mat3OfFin8Triple t) = true ∧
            det3 (makeDU2 (mat3OfFin8Triple t) (vec3OfFin8 k)) = 1
          then 1 else 0) =
        if validAU2 (mat3OfFin8Triple t) = true then 4 else 0 := by
      intro t
      by_cases ht : validAU2 (mat3OfFin8Triple t) = true
      · simp only [ht, true_and, ↓reduceIte]
        have ht' := ht
        simp only [validAU2, decide_eq_true_eq] at ht'
        simp_rw [hdet_eq, det3_mat3OfFin8Triple_eq_one_iff]
        exact hcount _ _ (hvec_ne0 _ ht'.2.2.1) (hvec_ne0 _ ht'.2.2.2.1)
          (fun heq ↦ ht'.2.2.2.2 (vec3EquivFin8.injective heq))
      · have htf : validAU2 (mat3OfFin8Triple t) = false := Bool.eq_false_iff.mpr ht
        simp [htf]
    simp_rw [hinner]
    have hmul4 : ∀ t : Fin 8 × Fin 8 × Fin 8,
        (if validAU2 (mat3OfFin8Triple t) = true then 4 else 0) =
          (if validAU2 (mat3OfFin8Triple t) = true then 1 else 0) * 4 := by
      intro t; split_ifs <;> rfl
    simp_rw [hmul4, ← Finset.sum_mul, Fintype.sum_prod_type, validAU2_mat3OfFin8Triple]
    rw [hcardA]; norm_num
  rw [Nat.card_congr (altAutGroupCodimThreeEquiv (by omega : 5 ≤ 6) hT hDual hW),
    Nat.card_prod, Nat.card_congr ePairs, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    hcardPairs, card_mat3_zmod2]

end SixBitExamples

end Papers.arxiv_2403_20059
