module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10372.Section5Cond

import Papers.arxiv_2403_10372.FiniteFieldTables
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Normalized `4 × 4` Involutory MDS Parameterization and Table 2 for $\mathbb{F}_{2^3}$

This module establishes the general characteristic-`2` normalized parameterization of `4 × 4`
involutory MDS matrices (`normInvMat`, `IsNormInvMDS4`), proves the `(q - 1)^3` diagonal-similarity
bijection (`card_involutoryMDS_four_eq_pow_mul_card_normInv`,
`card_repInvolutoryMDS_four_eq_card_normInv`), establishes the `b3 ↔ b4`, `a1 ↔ a4`, and
Frobenius symmetries, and proves the Table 2 counts (`48` and `7^3 × 48`) for $\mathbb{F}_{2^3}$.
-/

namespace Papers.arxiv_2403_10372

public section

/-! ### Normalized `4 × 4` Involutory MDS Characterization -/

section NormalizedInvolutory4

/-- Explicit `4 × 4` involutory matrix `M` over a field of characteristic `2` determined by its
first row `(a1, 1, 1, 1)` and second row `(a3, a4, b3, b4)` (with `b3 ≠ b4`), via
`M₂₁ = M₁₂⁻¹ (I + M₁₁²)` and `M₂₂ = M₁₂⁻¹ M₁₁ M₁₂`. -/
@[expose] def normInvMat {F : Type*} [Field F] (a1 a3 a4 b3 b4 : F) : Matrix (Fin 4) (Fin 4) F :=
  let id := (b3 + b4)⁻¹
  let p := 1 + a1 ^ 2 + a3
  let q := a1 + a4
  let r := a3 * q
  let s := 1 + a3 + a4 ^ 2
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => a1 | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1
    | 1, 0 => a3 | 1, 1 => a4 | 1, 2 => b3 | 1, 3 => b4
    | 2, 0 => id * (b4 * p + r)
    | 2, 1 => id * (b4 * q + s)
    | 2, 2 => id * (b4 * (a1 + b3) + a3 + a4 * b3)
    | 2, 3 => id * (b4 * (a1 + b4) + a3 + a4 * b4)
    | _, 0 => id * (b3 * p + r)
    | _, 1 => id * (b3 * q + s)
    | _, 2 => id * (b3 * (a1 + b3) + a3 + a4 * b3)
    | _, _ => id * (b3 * (a1 + b4) + a3 + a4 * b4)

private def splitFin4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun i := match i.1 with
    | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | _ => Sum.inr 1
  invFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨i.1 + 2, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private lemma normInvMat_eq_fromBlocks {F : Type*} [Field F]
    (a1 a3 a4 b3 b4 : F) :
    let M11 := mat2 a1 1 a3 a4
    let M12 := mat2 1 1 b3 b4
    let M12i := (b3 + b4)⁻¹ • mat2 b4 1 b3 1
    normInvMat a1 a3 a4 b3 b4 =
      (Matrix.fromBlocks M11 M12 (M12i * (1 + M11 * M11)) (M12i * M11 * M12)).submatrix
        splitFin4 splitFin4 := by
  intro M11 M12 M12i
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp only [normInvMat, splitFin4, Equiv.coe_fn_mk, Matrix.submatrix_apply, Matrix.of_apply];
     simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
       Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
       Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, M11, M12, M12i, mat2_00, mat2_01,
       mat2_10, mat2_11, ↓reduceIte, zero_ne_one, one_ne_zero]) <;>
    ring

/-- Over any field of characteristic `2`, `normInvMat a1 a3 a4 b3 b4` is involutory whenever
`b3 ≠ b4`. -/
theorem normInvMat_isInvolutory {F : Type*} [Field F] [CharP F 2]
    {a1 a3 a4 b3 b4 : F} (hb : b3 ≠ b4) :
    IsInvolutory (normInvMat a1 a3 a4 b3 b4) := by
  have hd : b3 + b4 ≠ 0 := fun h ↦ hb (CharTwo.add_eq_zero.mp h)
  let M11 := mat2 a1 1 a3 a4
  let M12 := mat2 1 1 b3 b4
  let M12i := (b3 + b4)⁻¹ • mat2 b4 1 b3 1
  have h12 : M12 * M12i = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [M12, M12i, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        mat2_00, mat2_01, mat2_10, mat2_11, Matrix.one_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero, one_mul, mul_one]
    · calc
        (b3 + b4)⁻¹ * b4 + (b3 + b4)⁻¹ * b3 = (b3 + b4)⁻¹ * (b3 + b4) := by ring
        _ = 1 := inv_mul_cancel₀ hd
    · exact CharTwo.add_self_eq_zero _
    · calc
        b3 * ((b3 + b4)⁻¹ * b4) + b4 * ((b3 + b4)⁻¹ * b3) =
          (b3 + b4)⁻¹ * (b3 * b4) + (b3 + b4)⁻¹ * (b3 * b4) := by ring
        _ = 0 := CharTwo.add_self_eq_zero _
    · calc
        b3 * (b3 + b4)⁻¹ + b4 * (b3 + b4)⁻¹ = (b3 + b4) * (b3 + b4)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hd
  have h21 : M12i * M12 = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [M12, M12i, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        mat2_00, mat2_01, mat2_10, mat2_11, Matrix.one_apply, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_one]
    · calc
        (b3 + b4)⁻¹ * b4 + (b3 + b4)⁻¹ * b3 = (b3 + b4)⁻¹ * (b3 + b4) := by ring
        _ = 1 := inv_mul_cancel₀ hd
    · exact CharTwo.add_self_eq_zero _
    · exact CharTwo.add_self_eq_zero _
    · calc
        (b3 + b4)⁻¹ * b3 + (b3 + b4)⁻¹ * b4 = (b3 + b4)⁻¹ * (b3 + b4) := by ring
        _ = 1 := inv_mul_cancel₀ hd
  have hadd_self : ∀ X : Matrix (Fin 2) (Fin 2) F, X + X = 0 := fun X ↦ by
    ext i j; exact CharTwo.add_self_eq_zero (X i j)
  let B := Matrix.fromBlocks M11 M12 (M12i * (1 + M11 * M11)) (M12i * M11 * M12)
  have hB2 : B * B = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc
        M11 * M11 + M12 * (M12i * (1 + M11 * M11))
          = M11 * M11 + (M12 * M12i) * (1 + M11 * M11) := by rw [Matrix.mul_assoc]
        _ = (M11 * M11 + M11 * M11) + 1 := by rw [h12, Matrix.one_mul]; abel
        _ = 1 := by rw [hadd_self, zero_add]
    · calc
        M11 * M12 + M12 * (M12i * M11 * M12)
          = M11 * M12 + (M12 * M12i) * (M11 * M12) := by simp only [Matrix.mul_assoc]
        _ = M11 * M12 + M11 * M12 := by rw [h12, Matrix.one_mul]
        _ = 0 := hadd_self _
    · calc
        M12i * (1 + M11 * M11) * M11 + M12i * M11 * M12 * (M12i * (1 + M11 * M11))
          = M12i * (1 + M11 * M11) * M11 +
              M12i * M11 * (M12 * M12i) * (1 + M11 * M11) := by simp only [Matrix.mul_assoc]
        _ = M12i * ((1 + M11 * M11) * M11 + M11 * (1 + M11 * M11)) := by
            rw [h12, Matrix.mul_one]
            simp only [Matrix.mul_assoc, ← Matrix.mul_add]
        _ = M12i * ((M11 + M11) + (M11 * (M11 * M11) + M11 * (M11 * M11))) := by
            congr 1
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
        _ = 0 := by rw [hadd_self, hadd_self, add_zero, Matrix.mul_zero]
    · calc
        M12i * (1 + M11 * M11) * M12 + M12i * M11 * M12 * (M12i * M11 * M12)
          = M12i * (1 + M11 * M11) * M12 +
              M12i * M11 * (M12 * M12i) * M11 * M12 := by simp only [Matrix.mul_assoc]
        _ = M12i * (1 + (M11 * M11 + M11 * M11)) * M12 := by
            rw [h12, Matrix.mul_one]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
              Matrix.mul_assoc, add_assoc]
        _ = 1 := by rw [hadd_self, add_zero, Matrix.mul_one, h21]
  rw [isInvolutory_iff_mul_self, normInvMat_eq_fromBlocks]
  ext i j
  rw [Matrix.mul_apply]
  calc
    ∑ k, B (splitFin4 i) (splitFin4 k) * B (splitFin4 k) (splitFin4 j)
      = ∑ x, B (splitFin4 i) x * B x (splitFin4 j) :=
        Equiv.sum_comp splitFin4 (fun x ↦ B (splitFin4 i) x * B x (splitFin4 j))
    _ = (B * B) (splitFin4 i) (splitFin4 j) := by rw [Matrix.mul_apply]
    _ = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) (splitFin4 i) (splitFin4 j) := by rw [hB2]
    _ = (1 : Matrix (Fin 4) (Fin 4) F) i j := by
        simp only [Matrix.one_apply, splitFin4.injective.eq_iff]

/-- Any `4 × 4` involutory matrix `M` over a field of characteristic `2` with first row
`(a1, 1, 1, 1)` and `M 1 2 ≠ M 1 3` equals `normInvMat (M 0 0) (M 1 0) (M 1 1) (M 1 2) (M 1 3)`. -/
theorem eq_normInvMat_of_isInvolutory {F : Type*} [Field F] [CharP F 2]
    {M : Matrix (Fin 4) (Fin 4) F} (hinv : IsInvolutory M)
    (h01 : M 0 1 = 1) (h02 : M 0 2 = 1) (h03 : M 0 3 = 1) (hb : M 1 2 ≠ M 1 3) :
    M = normInvMat (M 0 0) (M 1 0) (M 1 1) (M 1 2) (M 1 3) := by
  have hd : M 1 2 + M 1 3 ≠ 0 := fun h ↦ hb (CharTwo.add_eq_zero.mp h)
  have hmul : M * M = 1 := hinv.mul_self
  have hrow : ∀ i j : Fin 4,
      M i 0 * M 0 j + M i 1 * M 1 j + M i 2 * M 2 j + M i 3 * M 3 j =
        (1 : Matrix (Fin 4) (Fin 4) F) i j := fun i j ↦ by
    have := congrFun (congrFun hmul i) j
    rwa [Matrix.mul_apply, Fin.sum_univ_four] at this
  have hsolve : ∀ x y u v : F,
      x + y = u → M 1 2 * x + M 1 3 * y = v →
      x = (M 1 2 + M 1 3)⁻¹ * (M 1 3 * u + v) ∧ y = (M 1 2 + M 1 3)⁻¹ * (M 1 2 * u + v) := by
    intro x y u v h1 h2
    have h2z : (2 : F) = 0 := CharTwo.two_eq_zero
    constructor
    · have hlin : (M 1 2 + M 1 3) * x = M 1 3 * u + v := by
        rw [← h1, ← h2]
        have : M 1 3 * (x + y) + (M 1 2 * x + M 1 3 * y) =
            (M 1 2 + M 1 3) * x + 2 * (M 1 3 * y) := by ring
        rw [this, h2z, zero_mul, add_zero]
      rw [← hlin, inv_mul_cancel_left₀ hd]
    · have hlin : (M 1 2 + M 1 3) * y = M 1 2 * u + v := by
        rw [← h1, ← h2]
        have : M 1 2 * (x + y) + (M 1 2 * x + M 1 3 * y) =
            (M 1 2 + M 1 3) * y + 2 * (M 1 2 * x) := by ring
        rw [this, h2z, zero_mul, add_zero]
      rw [← hlin, inv_mul_cancel_left₀ hd]
  have hcol0 := hsolve (M 2 0) (M 3 0) (1 + M 0 0 ^ 2 + M 1 0) (M 1 0 * (M 0 0 + M 1 1))
    (by
      have h := hrow 0 0
      simp only [h01, h02, h03, one_mul, Matrix.one_apply_eq] at h
      have hz := CharTwo.add_eq_zero.mpr h
      have : M 2 0 + M 3 0 + (1 + M 0 0 ^ 2 + M 1 0) =
          M 0 0 * M 0 0 + M 1 0 + M 2 0 + M 3 0 + 1 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ hz))
    (by
      have h := hrow 1 0
      simp only [Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 0)] at h
      have : M 1 2 * M 2 0 + M 1 3 * M 3 0 + M 1 0 * (M 0 0 + M 1 1) =
          M 1 0 * M 0 0 + M 1 1 * M 1 0 + M 1 2 * M 2 0 + M 1 3 * M 3 0 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ h))
  have hcol1 := hsolve (M 2 1) (M 3 1) (M 0 0 + M 1 1) (1 + M 1 0 + M 1 1 ^ 2)
    (by
      have h := hrow 0 1
      simp only [h01, h02, h03, one_mul, mul_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1)] at h
      have : M 2 1 + M 3 1 + (M 0 0 + M 1 1) = M 0 0 + M 1 1 + M 2 1 + M 3 1 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ h))
    (by
      have h := hrow 1 1
      simp only [h01, mul_one, Matrix.one_apply_eq] at h
      have hz := CharTwo.add_eq_zero.mpr h
      have : M 1 2 * M 2 1 + M 1 3 * M 3 1 + (1 + M 1 0 + M 1 1 ^ 2) =
          M 1 0 + M 1 1 * M 1 1 + M 1 2 * M 2 1 + M 1 3 * M 3 1 + 1 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ hz))
  have hcol2 := hsolve (M 2 2) (M 3 2) (M 0 0 + M 1 2) (M 1 0 + M 1 1 * M 1 2)
    (by
      have h := hrow 0 2
      simp only [h01, h02, h03, one_mul, mul_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 2)] at h
      have : M 2 2 + M 3 2 + (M 0 0 + M 1 2) = M 0 0 + M 1 2 + M 2 2 + M 3 2 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ h))
    (by
      have h := hrow 1 2
      simp only [h02, mul_one, Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 2)] at h
      have : M 1 2 * M 2 2 + M 1 3 * M 3 2 + (M 1 0 + M 1 1 * M 1 2) =
          M 1 0 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ h))
  have hcol3 := hsolve (M 2 3) (M 3 3) (M 0 0 + M 1 3) (M 1 0 + M 1 1 * M 1 3)
    (by
      have h := hrow 0 3
      simp only [h01, h02, h03, one_mul, mul_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 3)] at h
      have : M 2 3 + M 3 3 + (M 0 0 + M 1 3) = M 0 0 + M 1 3 + M 2 3 + M 3 3 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ h))
    (by
      have h := hrow 1 3
      simp only [h03, mul_one, Matrix.one_apply_ne (by decide : (1 : Fin 4) ≠ 3)] at h
      have : M 1 2 * M 2 3 + M 1 3 * M 3 3 + (M 1 0 + M 1 1 * M 1 3) =
          M 1 0 + M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 := by ring
      exact CharTwo.add_eq_zero.mp (this ▸ h))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normInvMat, h01, h02, h03, hcol0.1, hcol0.2, hcol1.1, hcol1.2, hcol2.1, hcol2.2,
      hcol3.1, hcol3.2, add_assoc]

/-- Predicate characterizing the normalized `5`-tuple `(a1, a3, a4, b3, b4)` generating a
normalized `4 × 4` involutory MDS matrix over a field of characteristic `2`. -/
def IsNormInvMDS4 {F : Type*} [Field F] (a1 a3 a4 b3 b4 : F) : Prop :=
  b3 ≠ b4 ∧ IsMDSMatrix (normInvMat a1 a3 a4 b3 b4)

/-- Bijection between `4 × 4` involutory MDS matrices and `(Fˣ)^3 × NormInvMDS4`: the total count
of `4 × 4` involutory MDS matrices is `(q - 1)^3` times the count of normalized tuples. -/
theorem card_involutoryMDS_four_eq_pow_mul_card_normInv {F : Type*} [Field F] [Fintype F]
    [CharP F 2] :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M } =
      (Fintype.card F - 1) ^ 3 *
        Nat.card { t : (F × F × F) × (F × F) //
          IsNormInvMDS4 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 } := by
  classical
  let U := { x : F // x ≠ 0 }
  let T := { t : (F × F × F) × (F × F) // IsNormInvMDS4 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 }
  have hconj_inv : ∀ (M : Matrix (Fin 4) (Fin 4) F) (d di : Fin 4 → F),
      IsInvolutory M → (∀ i, d i * di i = 1) →
      IsInvolutory (Matrix.diagonal d * M * Matrix.diagonal di) := by
    intro M d di hinv hddi
    have h1 : Matrix.diagonal di * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_comm, hddi]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have h2 : Matrix.diagonal d * Matrix.diagonal di = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [hddi]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [isInvolutory_iff_mul_self]
    calc
      Matrix.diagonal d * M * Matrix.diagonal di *
          (Matrix.diagonal d * M * Matrix.diagonal di)
        = Matrix.diagonal d * M * (Matrix.diagonal di * Matrix.diagonal d) *
          M * Matrix.diagonal di := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * (M * M) * Matrix.diagonal di := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * Matrix.diagonal di := by rw [hinv.mul_self, Matrix.mul_one]
      _ = 1 := h2
  have h12_13 : ∀ {N : Matrix (Fin 4) (Fin 4) F}, IsMDSMatrix N →
      N 0 2 = 1 → N 0 3 = 1 → N 1 2 ≠ N 1 3 := by
    intro N hNmds h02 h03 heq
    have h2 := hNmds 2 ![0, 1] ![2, 3]
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    rw [Matrix.det_fin_two] at h2
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h02, h03, one_mul, one_mul, heq, sub_self] at h2
    exact h2 rfl
  let e : { M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M } ≃
      (Fin 3 → U) × T :=
    { toFun := fun ⟨M, hinv, hmds⟩ ↦
        let l : Fin 3 → U := fun j ↦ ⟨(M 0 j.succ)⁻¹, inv_ne_zero (hmds.entry_ne_zero 0 j.succ)⟩
        let d : Fin 4 → F := Fin.cases 1 (fun j ↦ (l j).1)
        let di : Fin 4 → F := Fin.cases 1 (fun j ↦ ((l j).1)⁻¹)
        have hd : ∀ i, d i ≠ 0 := fun i ↦ by
          cases i using Fin.cases with | zero => simp [d] | succ j => exact (l j).2
        have hdi : ∀ i, di i ≠ 0 := fun i ↦ by
          cases i using Fin.cases with | zero => simp [di] | succ j => exact inv_ne_zero (l j).2
        let N : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal di * M * Matrix.diagonal d
        have hNinv : IsInvolutory N := hconj_inv M di d hinv fun i ↦ by
          cases i using Fin.cases with
          | zero => simp [d, di]
          | succ j => exact inv_mul_cancel₀ (l j).2
        have hNmds : IsMDSMatrix N :=
          (isMDSMatrix_diagonal_mul_mul_diagonal_iff M hdi hd).mpr hmds
        have hN0 : ∀ j : Fin 3, N 0 j.succ = 1 := fun j ↦ by
          simp only [N, Matrix.mul_diagonal, Matrix.diagonal_mul, d, di, l, Fin.cases_zero,
            Fin.cases_succ, one_mul, mul_inv_cancel₀ (hmds.entry_ne_zero 0 j.succ)]
        have hN12_13 : N 1 2 ≠ N 1 3 := h12_13 hNmds (hN0 1) (hN0 2)
        have hNeq : N = normInvMat (N 0 0) (N 1 0) (N 1 1) (N 1 2) (N 1 3) :=
          eq_normInvMat_of_isInvolutory hNinv (hN0 0) (hN0 1) (hN0 2) hN12_13
        (l, ⟨((N 0 0, N 1 0, N 1 1), (N 1 2, N 1 3)), ⟨hN12_13, hNeq ▸ hNmds⟩⟩)
      invFun := fun (l, ⟨((a1, a3, a4), (b3, b4)), hb, hNmds⟩) ↦
        let d : Fin 4 → F := Fin.cases 1 (fun j ↦ (l j).1)
        let di : Fin 4 → F := Fin.cases 1 (fun j ↦ ((l j).1)⁻¹)
        have hd : ∀ i, d i ≠ 0 := fun i ↦ by
          cases i using Fin.cases with | zero => simp [d] | succ j => exact (l j).2
        have hdi : ∀ i, di i ≠ 0 := fun i ↦ by
          cases i using Fin.cases with | zero => simp [di] | succ j => exact inv_ne_zero (l j).2
        let N := normInvMat a1 a3 a4 b3 b4
        have hMinv : IsInvolutory (Matrix.diagonal d * N * Matrix.diagonal di) :=
          hconj_inv N d di (normInvMat_isInvolutory hb) fun i ↦ by
            cases i using Fin.cases with
            | zero => simp [d, di]
            | succ j => exact mul_inv_cancel₀ (l j).2
        ⟨Matrix.diagonal d * N * Matrix.diagonal di, hMinv,
          (isMDSMatrix_diagonal_mul_mul_diagonal_iff N hd hdi).mpr hNmds⟩
      left_inv := fun ⟨M, hinv, hmds⟩ ↦ by
        apply Subtype.ext
        dsimp only
        set l : Fin 3 → U := fun j ↦ ⟨(M 0 j.succ)⁻¹, inv_ne_zero (hmds.entry_ne_zero 0 j.succ)⟩
        set d : Fin 4 → F := Fin.cases 1 (fun j ↦ (l j).1)
        set di : Fin 4 → F := Fin.cases 1 (fun j ↦ ((l j).1)⁻¹)
        set N : Matrix (Fin 4) (Fin 4) F := Matrix.diagonal di * M * Matrix.diagonal d
        have hN0 : ∀ j : Fin 3, N 0 j.succ = 1 := fun j ↦ by
          simp only [N, Matrix.mul_diagonal, Matrix.diagonal_mul, d, di, l, Fin.cases_zero,
            Fin.cases_succ, one_mul, mul_inv_cancel₀ (hmds.entry_ne_zero 0 j.succ)]
        have hNinv : IsInvolutory N := hconj_inv M di d hinv fun i ↦ by
          cases i using Fin.cases with
          | zero => simp [d, di]
          | succ j => exact inv_mul_cancel₀ (l j).2
        have hNmds : IsMDSMatrix N := (isMDSMatrix_diagonal_mul_mul_diagonal_iff M
          (fun i ↦ by
            cases i using Fin.cases with
            | zero => simp [di]
            | succ j => exact inv_ne_zero (l j).2)
          (fun i ↦ by
            cases i using Fin.cases with
            | zero => simp [d]
            | succ j => exact (l j).2)).mpr hmds
        have hN12_13 : N 1 2 ≠ N 1 3 := h12_13 hNmds (hN0 1) (hN0 2)
        rw [← eq_normInvMat_of_isInvolutory hNinv (hN0 0) (hN0 1) (hN0 2) hN12_13]
        ext i j
        simp only [N, Matrix.mul_diagonal, Matrix.diagonal_mul]
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp [d, di]
          | succ j' => simp [d, di, mul_inv_cancel_right₀ (l j').2]
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp [d, di, mul_inv_cancel_left₀ (l i').2]
          | succ j' =>
            have hi' := (l i').2; have hj' := (l j').2
            simp only [d, di, Fin.cases_succ]
            field_simp [hi', hj']
      right_inv := fun (l, ⟨((a1, a3, a4), (b3, b4)), hb, hNmds⟩) ↦ by
        apply Prod.ext
        · funext j
          apply Subtype.ext
          have hj : normInvMat a1 a3 a4 b3 b4 0 j.succ = 1 := by
            fin_cases j <;> simp [normInvMat]
          simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hj]
        · apply Subtype.ext
          dsimp only
          let d : Fin 4 → F := Fin.cases 1 (fun k ↦ (l k).1)
          let di : Fin 4 → F := Fin.cases 1 (fun k ↦ (l k).1⁻¹)
          let M := Matrix.diagonal d * normInvMat a1 a3 a4 b3 b4 * Matrix.diagonal di
          have h0 : ∀ j : Fin 3, M 0 j.succ = (l j).1⁻¹ := fun j ↦ by
            have hj : normInvMat a1 a3 a4 b3 b4 0 j.succ = 1 := by
              fin_cases j <;> simp [normInvMat]
            simp [M, d, di, Matrix.mul_diagonal, Matrix.diagonal_mul, hj]
          let N' := Matrix.diagonal (Fin.cases 1 fun k ↦ (M 0 k.succ)⁻¹⁻¹) * M *
              Matrix.diagonal (Fin.cases 1 fun k ↦ (M 0 k.succ)⁻¹)
          have hrec : N' = normInvMat a1 a3 a4 b3 b4 := by
            ext i j
            simp only [N', h0, inv_inv, M, d, di, Matrix.mul_diagonal, Matrix.diagonal_mul]
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => simp
              | succ j' => simp [inv_mul_cancel_right₀ (l j').2]
            | succ i' =>
              cases j using Fin.cases with
              | zero => simp [inv_mul_cancel_left₀ (l i').2]
              | succ j' =>
                have hi' := (l i').2; have hj' := (l j').2
                simp only [Fin.cases_succ]
                field_simp [hi', hj']
          change ((N' 0 0, N' 1 0, N' 1 1), (N' 1 2, N' 1 3)) = _
          rw [hrec]
          simp [normInvMat] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi]
  have hU : Nat.card U = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hset : (Finset.univ.filter fun x : F ↦ x ≠ 0) = Finset.univ \ {0} := by
      ext x; simp
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
  simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Over any finite field of characteristic `2`, the number of `4 × 4` involutory-liftable
representative MDS matrices equals the number of normalized `4 × 4` involutory MDS tuples. -/
theorem card_repInvolutoryMDS_four_eq_card_normInv {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } =
      Nat.card { t : (F × F × F) × (F × F) //
        IsNormInvMDS4 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 } := by
  cases nonempty_fintype F
  have h1 := card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two (n := 4) (F := F)
  have h2 := card_involutoryMDS_four_eq_pow_mul_card_normInv (F := F)
  have hpos : 0 < (Fintype.card F - 1) ^ 3 :=
    pow_pos (Nat.sub_pos_of_lt Fintype.one_lt_card) 3
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)

/-- Swapping `b3 ↔ b4` preserves `IsNormInvMDS4` (conjugating by swapping indices `2 ↔ 3`). -/
theorem isNormInvMDS4_swap_b {F : Type*} [Field F] (a1 a3 a4 b3 b4 : F) :
    IsNormInvMDS4 a1 a3 a4 b4 b3 ↔ IsNormInvMDS4 a1 a3 a4 b3 b4 := by
  have hmat : normInvMat a1 a3 a4 b4 b3 =
      (normInvMat a1 a3 a4 b3 b4).submatrix (Equiv.swap 2 3) (Equiv.swap 2 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normInvMat, Equiv.swap_apply_def, add_comm]
  constructor
  · rintro ⟨hb, hmds⟩
    refine ⟨hb.symm, ?_⟩
    rw [hmat] at hmds
    have hback := hmds.submatrix (Equiv.swap (2 : Fin 4) 3).injective
      (Equiv.swap (2 : Fin 4) 3).injective
    have heq : ((normInvMat a1 a3 a4 b3 b4).submatrix (Equiv.swap 2 3) (Equiv.swap 2 3)).submatrix
        (Equiv.swap 2 3) (Equiv.swap 2 3) = normInvMat a1 a3 a4 b3 b4 := by
      ext i j; simp
    rwa [heq] at hback
  · rintro ⟨hb, hmds⟩
    refine ⟨hb.symm, ?_⟩
    rw [hmat]
    exact hmds.submatrix (Equiv.swap (2 : Fin 4) 3).injective
      (Equiv.swap (2 : Fin 4) 3).injective

/-- Swapping `a1 ↔ a4` induces a bijection on valid `(b3, b4)` pairs via
`(b3, b4) ↦ (a3 * b3⁻¹, a3 * b4⁻¹)`. -/
theorem isNormInvMDS4_swap_a_iff {F : Type*} [Field F] [CharP F 2]
    {a1 a3 a4 b3 b4 : F} (ha3 : a3 ≠ 0) (hb3 : b3 ≠ 0) (hb4 : b4 ≠ 0) :
    IsNormInvMDS4 a4 a3 a1 (a3 * b3⁻¹) (a3 * b4⁻¹) ↔ IsNormInvMDS4 a1 a3 a4 b3 b4 := by
  have hfwd : ∀ {x1 x3 x4 y3 y4 : F}, x3 ≠ 0 → y3 ≠ 0 → y4 ≠ 0 →
      IsNormInvMDS4 x1 x3 x4 y3 y4 → IsNormInvMDS4 x4 x3 x1 (x3 * y3⁻¹) (x3 * y4⁻¹) := by
    rintro x1 x3 x4 y3 y4 hx3 hy3 hy4 ⟨hy, hmds⟩
    have hy' : x3 * y3⁻¹ ≠ x3 * y4⁻¹ := fun h ↦
      hy (inv_injective (mul_left_cancel₀ hx3 h))
    let M := normInvMat x1 x3 x4 y3 y4
    let M' := M.submatrix (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1)
    let d : Fin 4 → F := ![1, x3, y3, y4]
    let di : Fin 4 → F := ![1, x3⁻¹, y3⁻¹, y4⁻¹]
    have hd : ∀ i, d i ≠ 0 := fun i ↦ by fin_cases i <;> simp [d, hx3, hy3, hy4]
    have hdi : ∀ i, di i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp [di, inv_ne_zero hx3, inv_ne_zero hy3, inv_ne_zero hy4]
    let N := Matrix.diagonal d * M' * Matrix.diagonal di
    have hM'inv : IsInvolutory M' := by
      rw [isInvolutory_iff_mul_self]
      ext i j
      rw [Matrix.mul_apply]
      calc
        ∑ k, M (Equiv.swap (0 : Fin 4) 1 i) (Equiv.swap (0 : Fin 4) 1 k) *
              M (Equiv.swap (0 : Fin 4) 1 k) (Equiv.swap (0 : Fin 4) 1 j)
          = ∑ k, M (Equiv.swap (0 : Fin 4) 1 i) k * M k (Equiv.swap (0 : Fin 4) 1 j) :=
            Equiv.sum_comp (Equiv.swap (0 : Fin 4) 1)
              (fun k ↦ M (Equiv.swap (0 : Fin 4) 1 i) k * M k (Equiv.swap (0 : Fin 4) 1 j))
        _ = (M * M) (Equiv.swap (0 : Fin 4) 1 i) (Equiv.swap (0 : Fin 4) 1 j) := by
            rw [Matrix.mul_apply]
        _ = (1 : Matrix (Fin 4) (Fin 4) F) (Equiv.swap (0 : Fin 4) 1 i)
              (Equiv.swap (0 : Fin 4) 1 j) := by
            rw [(normInvMat_isInvolutory hy).mul_self]
        _ = (1 : Matrix (Fin 4) (Fin 4) F) i j := by
            simp only [Matrix.one_apply, (Equiv.swap (0 : Fin 4) 1).injective.eq_iff]
    have hdid : Matrix.diagonal di * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [d, di, inv_mul_cancel₀ hx3,
        inv_mul_cancel₀ hy3, inv_mul_cancel₀ hy4]
    have hNinv : IsInvolutory N := by
      rw [isInvolutory_iff_mul_self]
      calc
        N * N = Matrix.diagonal d * M' * (Matrix.diagonal di * Matrix.diagonal d) *
            M' * Matrix.diagonal di := by simp only [N, Matrix.mul_assoc]
        _ = Matrix.diagonal d * (M' * M') * Matrix.diagonal di := by
            rw [hdid, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d * Matrix.diagonal di := by rw [hM'inv.mul_self, Matrix.mul_one]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; fin_cases i <;> fin_cases j <;> simp [d, di, mul_inv_cancel₀ hx3,
              mul_inv_cancel₀ hy3, mul_inv_cancel₀ hy4]
    have hNmds : IsMDSMatrix N :=
      (isMDSMatrix_diagonal_mul_mul_diagonal_iff M' hd hdi).mpr
        (hmds.submatrix (Equiv.swap (0 : Fin 4) 1).injective (Equiv.swap (0 : Fin 4) 1).injective)
    have hN00 : N 0 0 = x4 := by simp [N, M', M, d, di, normInvMat]
    have hN01 : N 0 1 = 1 := by
      simp [N, M', M, d, di, normInvMat, mul_inv_cancel₀ hx3]
    have hN02 : N 0 2 = 1 := by
      simp [N, M', M, d, di, normInvMat, Equiv.swap_apply_def, mul_inv_cancel₀ hy3]
    have hN03 : N 0 3 = 1 := by
      simp [N, M', M, d, di, normInvMat, Equiv.swap_apply_def, mul_inv_cancel₀ hy4]
    have hN10 : N 1 0 = x3 := by simp [N, M', M, d, di, normInvMat]
    have hN11 : N 1 1 = x1 := by
      simp [N, M', M, d, di, normInvMat, mul_assoc, mul_comm x1 x3⁻¹,
        mul_inv_cancel_left₀ hx3]
    have hN12 : N 1 2 = x3 * y3⁻¹ := by simp [N, M', M, d, di, normInvMat, Equiv.swap_apply_def]
    have hN13 : N 1 3 = x3 * y4⁻¹ := by simp [N, M', M, d, di, normInvMat, Equiv.swap_apply_def]
    have hNeq : N = normInvMat x4 x3 x1 (x3 * y3⁻¹) (x3 * y4⁻¹) := by
      have h := eq_normInvMat_of_isInvolutory hNinv hN01 hN02 hN03 (by rw [hN12, hN13]; exact hy')
      rwa [hN00, hN10, hN11, hN12, hN13] at h
    exact ⟨hy', hNeq ▸ hNmds⟩
  constructor
  · intro h
    have h' := hfwd ha3 (mul_ne_zero ha3 (inv_ne_zero hb3))
      (mul_ne_zero ha3 (inv_ne_zero hb4)) h
    have h3 : a3 * (a3 * b3⁻¹)⁻¹ = b3 := by field_simp [ha3, hb3]
    have h4 : a3 * (a3 * b4⁻¹)⁻¹ = b4 := by field_simp [ha3, hb4]
    rwa [h3, h4] at h'
  · exact hfwd ha3 hb3 hb4

/-- Frobenius `x ↦ x^2` preserves `IsNormInvMDS4`. -/
theorem isNormInvMDS4_frob_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    (a1 a3 a4 b3 b4 : F) :
    IsNormInvMDS4 (a1 ^ 2) (a3 ^ 2) (a4 ^ 2) (b3 ^ 2) (b4 ^ 2) ↔
      IsNormInvMDS4 a1 a3 a4 b3 b4 := by
  have hb_iff : b3 ^ 2 ≠ b4 ^ 2 ↔ b3 ≠ b4 := by
    simpa only [frobEquiv_apply] using not_congr (frobEquiv (F := F)).injective.eq_iff
  have hmap_of : b3 ≠ b4 → (normInvMat a1 a3 a4 b3 b4).map frobEquiv =
      normInvMat (a1 ^ 2) (a3 ^ 2) (a4 ^ 2) (b3 ^ 2) (b4 ^ 2) := fun hb ↦ by
    have hinv := (isInvolutory_map_ringEquiv_iff (frobEquiv (F := F))
      (normInvMat a1 a3 a4 b3 b4)).mpr (normInvMat_isInvolutory hb)
    have h := eq_normInvMat_of_isInvolutory hinv
      (by simp [normInvMat, frobEquiv_apply])
      (by simp [normInvMat, frobEquiv_apply])
      (by simp [normInvMat, frobEquiv_apply])
      (by simp [normInvMat, frobEquiv_apply, hb_iff.mpr hb])
    simpa [normInvMat, frobEquiv_apply] using h
  constructor
  · rintro ⟨hb2, hmds2⟩
    have hb : b3 ≠ b4 := hb_iff.mp hb2
    exact ⟨hb, (isMDSMatrix_map_ringEquiv_iff (frobEquiv (F := F)) _).mp
      ((hmap_of hb).symm ▸ hmds2)⟩
  · rintro ⟨hb, hmds⟩
    exact ⟨hb_iff.mpr hb,
      (hmap_of hb) ▸ (isMDSMatrix_map_ringEquiv_iff (frobEquiv (F := F)) _).mpr hmds⟩

/-- Exact `2 × 2` criterion for `IsNormInvMDS4`: since `normInvMat` is involutory, by Jacobi's
complementary-minor theorem it is MDS if and only if all `16` entries and all `36` ordered `2 × 2`
minors are nonzero. -/
theorem isNormInvMDS4_iff_le_two {F : Type*} [Field F] [CharP F 2] (a1 a3 a4 b3 b4 : F) :
    IsNormInvMDS4 a1 a3 a4 b3 b4 ↔
      b3 ≠ b4 ∧
      (∀ i j : Fin 4, normInvMat a1 a3 a4 b3 b4 i j ≠ 0) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ < i₂ → j₁ < j₂ →
        normInvMat a1 a3 a4 b3 b4 i₁ j₁ * normInvMat a1 a3 a4 b3 b4 i₂ j₂ ≠
        normInvMat a1 a3 a4 b3 b4 i₁ j₂ * normInvMat a1 a3 a4 b3 b4 i₂ j₁) := by
  constructor
  · rintro ⟨hb, hmds⟩
    refine ⟨hb, fun i j ↦ hmds.entry_ne_zero i j, fun i₁ i₂ j₁ j₂ hi hj ↦ ?_⟩
    have hdet := hmds 2 ![i₁, i₂] ![j₁, j₂]
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [ne_of_lt hi, ne_of_gt hi])
      (fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [ne_of_lt hj, ne_of_gt hj])
    rw [Matrix.det_fin_two] at hdet
    exact sub_ne_zero.mp hdet
  · rintro ⟨hb, h1, h2⟩
    exact ⟨hb, isMDSMatrix_of_isInvolutory_le_five (by decide) (normInvMat_isInvolutory hb) h1 h2⟩

/-- Necessary conditions on the `2 × 2` top-left block `(a1, a3, a4)` of a normalized involutory
MDS matrix: `a1, a3, a4 ≠ 0`, `a1 * a4 ≠ a3`, and `(a1 + 1) * (a4 + 1) ≠ a3`. -/
theorem IsNormInvMDS4.block11_cond {F : Type*} [Field F] [CharP F 2]
    {a1 a3 a4 b3 b4 : F} (h : IsNormInvMDS4 a1 a3 a4 b3 b4) :
    a1 ≠ 0 ∧ a3 ≠ 0 ∧ a4 ≠ 0 ∧ a1 * a4 ≠ a3 ∧ (a1 + 1) * (a4 + 1) ≠ a3 := by
  have hle := (isNormInvMDS4_iff_le_two a1 a3 a4 b3 b4).mp h
  have ha1 : a1 ≠ 0 := by simpa [normInvMat] using hle.2.1 0 0
  have ha3 : a3 ≠ 0 := by simpa [normInvMat] using hle.2.1 1 0
  have ha4 : a4 ≠ 0 := by simpa [normInvMat] using hle.2.1 1 1
  have hdet11 : a1 * a4 ≠ a3 := by
    have h2 := hle.2.2 0 1 0 1 (by decide) (by decide)
    simpa [normInvMat] using h2
  have hdet21 : (a1 + 1) * (a4 + 1) ≠ a3 := by
    intro heq
    have hsub := h.2 2 ![2, 3] ![0, 1]
      (by intro x y h'; fin_cases x <;> fin_cases y <;> simp_all)
      (by intro x y h'; fin_cases x <;> fin_cases y <;> simp_all)
    let M11 := mat2 a1 1 a3 a4
    let M12i := (b3 + b4)⁻¹ • mat2 b4 1 b3 1
    have hblock : (normInvMat a1 a3 a4 b3 b4).submatrix ![2, 3] ![0, 1] =
        M12i * (1 + M11 * M11) := by
      rw [normInvMat_eq_fromBlocks]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hblock, Matrix.det_mul] at hsub
    have hsq : (1 + M11 * M11) = (1 + M11) * (1 + M11) := by
      have hadd : M11 + M11 = 0 := by ext i j; exact CharTwo.add_self_eq_zero _
      calc
        1 + M11 * M11 = 1 + (M11 + M11) + M11 * M11 := by rw [hadd, add_zero]
        _ = (1 + M11) * (1 + M11) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_assoc]
    have hdet1 : (1 + M11).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [M11, Matrix.add_apply, Matrix.one_apply, mat2_00, mat2_01, mat2_10, mat2_11,
        ↓reduceIte, zero_ne_one, one_ne_zero, zero_add, CharTwo.sub_eq_add, one_mul]
      have : (1 + a1) * (1 + a4) + a3 = (a1 + 1) * (a4 + 1) + a3 := by ring
      rw [this, heq, CharTwo.add_self_eq_zero]
    rw [hsq, Matrix.det_mul, hdet1, mul_zero, mul_zero] at hsub
    exact hsub rfl
  exact ⟨ha1, ha3, ha4, hdet11, hdet21⟩

/-- Fiber count of normalized involutory MDS pairs `(b3, b4)` over a fixed `(a1, a3, a4)`. -/
noncomputable def normInvFiberCard {F : Type*} [Field F] (a1 a3 a4 : F) : ℕ :=
  Nat.card { p : F × F // IsNormInvMDS4 a1 a3 a4 p.1 p.2 }

/-- Cardinality unfolding of `normInvFiberCard`. -/
theorem normInvFiberCard_eq_card {F : Type*} [Field F] (a1 a3 a4 : F) :
    normInvFiberCard a1 a3 a4 = Nat.card { p : F × F // IsNormInvMDS4 a1 a3 a4 p.1 p.2 } := by
  rw [normInvFiberCard]

/-- Swapping `a1 ↔ a4` preserves `normInvFiberCard` whenever `a3 ≠ 0`. -/
theorem normInvFiberCard_swap {F : Type*} [Field F] [CharP F 2]
    {a1 a3 a4 : F} (ha3 : a3 ≠ 0) :
    normInvFiberCard a4 a3 a1 = normInvFiberCard a1 a3 a4 := by
  classical
  let e : { p : F × F // IsNormInvMDS4 a1 a3 a4 p.1 p.2 } ≃
      { p : F × F // IsNormInvMDS4 a4 a3 a1 p.1 p.2 } :=
    { toFun := fun ⟨⟨b3, b4⟩, h⟩ ↦
        have hb3 : b3 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 2
        have hb4 : b4 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 3
        ⟨(a3 * b3⁻¹, a3 * b4⁻¹), (isNormInvMDS4_swap_a_iff ha3 hb3 hb4).mpr h⟩
      invFun := fun ⟨⟨b3, b4⟩, h⟩ ↦
        have hb3 : b3 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 2
        have hb4 : b4 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 3
        ⟨(a3 * b3⁻¹, a3 * b4⁻¹), (isNormInvMDS4_swap_a_iff ha3 hb3 hb4).mpr h⟩
      left_inv := fun ⟨⟨b3, b4⟩, h⟩ ↦ by
        have hb3 : b3 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 2
        have hb4 : b4 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 3
        apply Subtype.ext; apply Prod.ext <;> field_simp [ha3, hb3, hb4]
      right_inv := fun ⟨⟨b3, b4⟩, h⟩ ↦ by
        have hb3 : b3 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 2
        have hb4 : b4 ≠ 0 := by simpa [normInvMat] using h.2.entry_ne_zero 1 3
        apply Subtype.ext; apply Prod.ext <;> field_simp [ha3, hb3, hb4] }
  exact (Nat.card_congr e).symm

/-- Frobenius `x ↦ x^2` preserves `normInvFiberCard`. -/
theorem normInvFiberCard_frob {F : Type*} [Field F] [Finite F] [CharP F 2]
    (a1 a3 a4 : F) :
    normInvFiberCard (a1 ^ 2) (a3 ^ 2) (a4 ^ 2) = normInvFiberCard a1 a3 a4 := by
  let f := frobEquiv (F := F)
  let e : { p : F × F // IsNormInvMDS4 a1 a3 a4 p.1 p.2 } ≃
      { p : F × F // IsNormInvMDS4 (a1 ^ 2) (a3 ^ 2) (a4 ^ 2) p.1 p.2 } :=
    (Equiv.prodCongr f.toEquiv f.toEquiv).subtypeEquiv fun p ↦ by
      change IsNormInvMDS4 a1 a3 a4 p.1 p.2 ↔
        IsNormInvMDS4 (a1 ^ 2) (a3 ^ 2) (a4 ^ 2) (f p.1) (f p.2)
      simp only [f, frobEquiv_apply]
      exact (isNormInvMDS4_frob_iff a1 a3 a4 p.1 p.2).symm
  exact (Nat.card_congr e).symm

/-- Splitting total normalized involutory MDS count as a sum of `normInvFiberCard` over all
`(a1, a3, a4)` triples. -/
theorem card_normInv_eq_sum_fiber {F : Type*} [Field F] [Fintype F] :
    Nat.card { t : (F × F × F) × (F × F) //
        IsNormInvMDS4 t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 } =
      ∑ t : F × F × F, normInvFiberCard t.1 t.2.1 t.2.2 := by
  classical
  simp only [normInvFiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
  · intro ⟨t, p⟩ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  · intro ⟨t1, p1⟩ _ ⟨t2, p2⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨t, p⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
    exact ⟨(t, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩

end NormalizedInvolutory4

/-! ### Table 2 for $\mathbb{F}_{2^3}$ (`card = 8`: `48` and `7^3 × 48`) -/

section Table2GF8

private def e8Ne (a b : E8) : Bool := !E8.beq a b

private lemma e8Ne_eq_true_iff (a b : E8) : e8Ne a b = true ↔ a ≠ b := by
  rw [e8Ne, Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (E8.beq_eq_true_iff a b)

private def e8NormInvCheck (a1 a3 a4 b3 b4 : E8) : Bool :=
  if E8.beq b3 b4 then false
  else
    let id := E8.inv (E8.add b3 b4)
    let p := E8.add (E8.add .e1 (E8.sq a1)) a3
    let q := E8.add a1 a4
    let r := E8.mul a3 q
    let s := E8.add (E8.add .e1 a3) (E8.sq a4)
    let m00 := a1; let m01 := E8.e1; let m02 := E8.e1; let m03 := E8.e1
    let m10 := a3; let m11 := a4;    let m12 := b3;    let m13 := b4
    let m20 := E8.mul id (E8.add (E8.mul b4 p) r)
    let m21 := E8.mul id (E8.add (E8.mul b4 q) s)
    let m22 := E8.mul id (E8.add (E8.add (E8.mul b4 (E8.add a1 b3)) a3) (E8.mul a4 b3))
    let m23 := E8.mul id (E8.add (E8.add (E8.mul b4 (E8.add a1 b4)) a3) (E8.mul a4 b4))
    let m30 := E8.mul id (E8.add (E8.mul b3 p) r)
    let m31 := E8.mul id (E8.add (E8.mul b3 q) s)
    let m32 := E8.mul id (E8.add (E8.add (E8.mul b3 (E8.add a1 b3)) a3) (E8.mul a4 b3))
    let m33 := E8.mul id (E8.add (E8.add (E8.mul b3 (E8.add a1 b4)) a3) (E8.mul a4 b4))
    let nz (x : E8) := e8Ne x .e0
    let d2 (u v w z : E8) := e8Ne (E8.mul u z) (E8.mul v w)
    nz m00 && nz m01 && nz m02 && nz m03 &&
    nz m10 && nz m11 && nz m12 && nz m13 &&
    nz m20 && nz m21 && nz m22 && nz m23 &&
    nz m30 && nz m31 && nz m32 && nz m33 &&
    d2 m00 m01 m10 m11 && d2 m00 m02 m10 m12 && d2 m00 m03 m10 m13 &&
    d2 m01 m02 m11 m12 && d2 m01 m03 m11 m13 && d2 m02 m03 m12 m13 &&
    d2 m00 m01 m20 m21 && d2 m00 m02 m20 m22 && d2 m00 m03 m20 m23 &&
    d2 m01 m02 m21 m22 && d2 m01 m03 m21 m23 && d2 m02 m03 m22 m23 &&
    d2 m00 m01 m30 m31 && d2 m00 m02 m30 m32 && d2 m00 m03 m30 m33 &&
    d2 m01 m02 m31 m32 && d2 m01 m03 m31 m33 && d2 m02 m03 m32 m33 &&
    d2 m10 m11 m20 m21 && d2 m10 m12 m20 m22 && d2 m10 m13 m20 m23 &&
    d2 m11 m12 m21 m22 && d2 m11 m13 m21 m23 && d2 m12 m13 m22 m23 &&
    d2 m10 m11 m30 m31 && d2 m10 m12 m30 m32 && d2 m10 m13 m30 m33 &&
    d2 m11 m12 m31 m32 && d2 m11 m13 m31 m33 && d2 m12 m13 m32 m33 &&
    d2 m20 m21 m30 m31 && d2 m20 m22 m30 m32 && d2 m20 m23 m30 m33 &&
    d2 m21 m22 m31 m32 && d2 m21 m23 m31 m33 && d2 m22 m23 m32 m33

private lemma e8NormInvCheck_eq_true_iff (a1 a3 a4 b3 b4 : E8) :
    e8NormInvCheck a1 a3 a4 b3 b4 = true ↔
      IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8 := by
  rw [isNormInvMDS4_iff_le_two, e8NormInvCheck]
  by_cases hb : b3 = b4
  · subst hb
    have hbeq : E8.beq b3 b3 = true := (E8.beq_eq_true_iff b3 b3).mpr rfl
    simp [hbeq]
  · have hbeq : E8.beq b3 b4 = false := Bool.eq_false_iff.mpr fun h ↦
      hb ((E8.beq_eq_true_iff b3 b4).mp h)
    have hbgf : b3.toGF8 ≠ b4.toGF8 := fun h ↦ hb (E8.toGF8_injective h)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, e8Ne_eq_true_iff]
    rw [and_iff_right hbgf]
    let M := normInvMat a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8
    have hnz : ∀ x : E8, x ≠ .e0 ↔ x.toGF8 ≠ 0 := fun x ↦ by
      rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne_iff.symm
    have hd2 : ∀ u v w z : E8, E8.mul u z ≠ E8.mul v w ↔
        u.toGF8 * z.toGF8 ≠ v.toGF8 * w.toGF8 := fun u v w z ↦ by
      rw [← E8.toGF8_mul, ← E8.toGF8_mul]; exact E8.toGF8_injective.ne_iff.symm
    simp only [hnz, hd2, E8.toGF8_add, E8.toGF8_mul, E8.toGF8_inv, E8.toGF8_sq, E8.toGF8_e1]
    have hfor1 : (∀ i j : Fin 4, M i j ≠ 0) ↔
        M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 0 2 ≠ 0 ∧ M 0 3 ≠ 0 ∧
        M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 1 3 ≠ 0 ∧
        M 2 0 ≠ 0 ∧ M 2 1 ≠ 0 ∧ M 2 2 ≠ 0 ∧ M 2 3 ≠ 0 ∧
        M 3 0 ≠ 0 ∧ M 3 1 ≠ 0 ∧ M 3 2 ≠ 0 ∧ M 3 3 ≠ 0 := by
      constructor
      · intro h; exact ⟨h 0 0, h 0 1, h 0 2, h 0 3, h 1 0, h 1 1, h 1 2, h 1 3,
          h 2 0, h 2 1, h 2 2, h 2 3, h 3 0, h 3 1, h 3 2, h 3 3⟩
      · rintro ⟨h00, h01, h02, h03, h10, h11, h12, h13,
          h20, h21, h22, h23, h30, h31, h32, h33⟩ i j
        fin_cases i <;> fin_cases j <;> assumption
    have hfor2 : (∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ < i₂ → j₁ < j₂ →
        M i₁ j₁ * M i₂ j₂ ≠ M i₁ j₂ * M i₂ j₁) ↔
        (M 0 0 * M 1 1 ≠ M 0 1 * M 1 0 ∧ M 0 0 * M 1 2 ≠ M 0 2 * M 1 0 ∧
         M 0 0 * M 1 3 ≠ M 0 3 * M 1 0 ∧ M 0 1 * M 1 2 ≠ M 0 2 * M 1 1 ∧
         M 0 1 * M 1 3 ≠ M 0 3 * M 1 1 ∧ M 0 2 * M 1 3 ≠ M 0 3 * M 1 2) ∧
        (M 0 0 * M 2 1 ≠ M 0 1 * M 2 0 ∧ M 0 0 * M 2 2 ≠ M 0 2 * M 2 0 ∧
         M 0 0 * M 2 3 ≠ M 0 3 * M 2 0 ∧ M 0 1 * M 2 2 ≠ M 0 2 * M 2 1 ∧
         M 0 1 * M 2 3 ≠ M 0 3 * M 2 1 ∧ M 0 2 * M 2 3 ≠ M 0 3 * M 2 2) ∧
        (M 0 0 * M 3 1 ≠ M 0 1 * M 3 0 ∧ M 0 0 * M 3 2 ≠ M 0 2 * M 3 0 ∧
         M 0 0 * M 3 3 ≠ M 0 3 * M 3 0 ∧ M 0 1 * M 3 2 ≠ M 0 2 * M 3 1 ∧
         M 0 1 * M 3 3 ≠ M 0 3 * M 3 1 ∧ M 0 2 * M 3 3 ≠ M 0 3 * M 3 2) ∧
        (M 1 0 * M 2 1 ≠ M 1 1 * M 2 0 ∧ M 1 0 * M 2 2 ≠ M 1 2 * M 2 0 ∧
         M 1 0 * M 2 3 ≠ M 1 3 * M 2 0 ∧ M 1 1 * M 2 2 ≠ M 1 2 * M 2 1 ∧
         M 1 1 * M 2 3 ≠ M 1 3 * M 2 1 ∧ M 1 2 * M 2 3 ≠ M 1 3 * M 2 2) ∧
        (M 1 0 * M 3 1 ≠ M 1 1 * M 3 0 ∧ M 1 0 * M 3 2 ≠ M 1 2 * M 3 0 ∧
         M 1 0 * M 3 3 ≠ M 1 3 * M 3 0 ∧ M 1 1 * M 3 2 ≠ M 1 2 * M 3 1 ∧
         M 1 1 * M 3 3 ≠ M 1 3 * M 3 1 ∧ M 1 2 * M 3 3 ≠ M 1 3 * M 3 2) ∧
        (M 2 0 * M 3 1 ≠ M 2 1 * M 3 0 ∧ M 2 0 * M 3 2 ≠ M 2 2 * M 3 0 ∧
         M 2 0 * M 3 3 ≠ M 2 3 * M 3 0 ∧ M 2 1 * M 3 2 ≠ M 2 2 * M 3 1 ∧
         M 2 1 * M 3 3 ≠ M 2 3 * M 3 1 ∧ M 2 2 * M 3 3 ≠ M 2 3 * M 3 2) := by
      constructor
      · intro h
        refine ⟨⟨h 0 1 0 1 (by decide) (by decide), h 0 1 0 2 (by decide) (by decide),
            h 0 1 0 3 (by decide) (by decide), h 0 1 1 2 (by decide) (by decide),
            h 0 1 1 3 (by decide) (by decide), h 0 1 2 3 (by decide) (by decide)⟩,
          ⟨h 0 2 0 1 (by decide) (by decide), h 0 2 0 2 (by decide) (by decide),
            h 0 2 0 3 (by decide) (by decide), h 0 2 1 2 (by decide) (by decide),
            h 0 2 1 3 (by decide) (by decide), h 0 2 2 3 (by decide) (by decide)⟩,
          ⟨h 0 3 0 1 (by decide) (by decide), h 0 3 0 2 (by decide) (by decide),
            h 0 3 0 3 (by decide) (by decide), h 0 3 1 2 (by decide) (by decide),
            h 0 3 1 3 (by decide) (by decide), h 0 3 2 3 (by decide) (by decide)⟩,
          ⟨h 1 2 0 1 (by decide) (by decide), h 1 2 0 2 (by decide) (by decide),
            h 1 2 0 3 (by decide) (by decide), h 1 2 1 2 (by decide) (by decide),
            h 1 2 1 3 (by decide) (by decide), h 1 2 2 3 (by decide) (by decide)⟩,
          ⟨h 1 3 0 1 (by decide) (by decide), h 1 3 0 2 (by decide) (by decide),
            h 1 3 0 3 (by decide) (by decide), h 1 3 1 2 (by decide) (by decide),
            h 1 3 1 3 (by decide) (by decide), h 1 3 2 3 (by decide) (by decide)⟩,
          ⟨h 2 3 0 1 (by decide) (by decide), h 2 3 0 2 (by decide) (by decide),
            h 2 3 0 3 (by decide) (by decide), h 2 3 1 2 (by decide) (by decide),
            h 2 3 1 3 (by decide) (by decide), h 2 3 2 3 (by decide) (by decide)⟩⟩
      · rintro ⟨⟨a01, a02, a03, a12, a13, a23⟩, ⟨b01, b02, b03, b12, b13, b23⟩,
          ⟨c01, c02, c03, c12, c13, c23⟩, ⟨d01, d02, d03, d12, d13, d23⟩,
          ⟨e01, e02, e03, e12, e13, e23⟩, ⟨f01, f02, f03, f12, f13, f23⟩⟩ i₁ i₂ j₁ j₂ hi hj
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd hi (by decide) |
          (fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd hj (by decide) | assumption)
    rw [show (∀ i j : Fin 4, normInvMat a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8 i j ≠ 0) ↔
        _ from hfor1,
      show (∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ < i₂ → j₁ < j₂ →
        normInvMat a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8 i₁ j₁ *
          normInvMat a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8 i₂ j₂ ≠
        normInvMat a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8 i₁ j₂ *
          normInvMat a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8 i₂ j₁) ↔ _ from hfor2]
    have hM : M 0 0 = a1.toGF8 ∧ M 0 1 = 1 ∧ M 0 2 = 1 ∧ M 0 3 = 1 ∧
        M 1 0 = a3.toGF8 ∧ M 1 1 = a4.toGF8 ∧ M 1 2 = b3.toGF8 ∧ M 1 3 = b4.toGF8 ∧
        M 2 0 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b4.toGF8 * (1 + a1.toGF8 ^ 2 + a3.toGF8) + a3.toGF8 * (a1.toGF8 + a4.toGF8)) ∧
        M 2 1 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b4.toGF8 * (a1.toGF8 + a4.toGF8) + (1 + a3.toGF8 + a4.toGF8 ^ 2)) ∧
        M 2 2 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b4.toGF8 * (a1.toGF8 + b3.toGF8) + a3.toGF8 + a4.toGF8 * b3.toGF8) ∧
        M 2 3 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b4.toGF8 * (a1.toGF8 + b4.toGF8) + a3.toGF8 + a4.toGF8 * b4.toGF8) ∧
        M 3 0 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b3.toGF8 * (1 + a1.toGF8 ^ 2 + a3.toGF8) + a3.toGF8 * (a1.toGF8 + a4.toGF8)) ∧
        M 3 1 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b3.toGF8 * (a1.toGF8 + a4.toGF8) + (1 + a3.toGF8 + a4.toGF8 ^ 2)) ∧
        M 3 2 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b3.toGF8 * (a1.toGF8 + b3.toGF8) + a3.toGF8 + a4.toGF8 * b3.toGF8) ∧
        M 3 3 = (b3.toGF8 + b4.toGF8)⁻¹ *
          (b3.toGF8 * (a1.toGF8 + b4.toGF8) + a3.toGF8 + a4.toGF8 * b4.toGF8) := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [hM, and_assoc]

private def e8FiberFast (a1 a3 a4 : E8) : ℕ :=
  if E8.beq a1 .e0 || E8.beq a3 .e0 || E8.beq a4 .e0 ||
      E8.beq (E8.mul a1 a4) a3 ||
      E8.beq (E8.mul (E8.add a1 .e1) (E8.add a4 .e1)) a3 then 0
  else
    let bs := E8.all.filter fun b ↦
      e8Ne b .e0 && e8Ne (E8.mul a1 b) a3 && e8Ne b a4
    2 * bs.foldl (fun acc b3 ↦
      acc + bs.foldl (fun acc2 b4 ↦
        if E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4 then acc2 + 1 else acc2) 0) 0

private lemma e8FiberFast_eq (a1 a3 a4 : E8) :
    normInvFiberCard a1.toGF8 a3.toGF8 a4.toGF8 = e8FiberFast a1 a3 a4 := by
  classical
  rw [normInvFiberCard]
  let eqv : { p : E8 × E8 // IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1.toGF8 p.2.toGF8 } ≃
      { p : GF8 × GF8 // IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1 p.2 } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(x.toGF8, y.toGF8), h⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(E8.ofGF8 x, E8.ofGF8 y), by
        simpa only [E8.toGF8_ofGF8] using h⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        apply Subtype.ext; exact Prod.ext (E8.ofGF8_toGF8 x) (E8.ofGF8_toGF8 y)
      right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        apply Subtype.ext; exact Prod.ext (E8.toGF8_ofGF8 x) (E8.toGF8_ofGF8 y) }
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hbad : a1 = .e0 ∨ a3 = .e0 ∨ a4 = .e0 ∨ E8.mul a1 a4 = a3 ∨
      E8.mul (E8.add a1 .e1) (E8.add a4 .e1) = a3
  · have hzero : (Finset.univ.filter fun p : E8 × E8 ↦
        IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1.toGF8 p.2.toGF8).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have hc := hp.block11_cond
      rcases hbad with rfl | rfl | rfl | h | h
      · exact hc.1 E8.toGF8_e0
      · exact hc.2.1 E8.toGF8_e0
      · exact hc.2.2.1 E8.toGF8_e0
      · exact hc.2.2.2.1 (by rw [← E8.toGF8_mul, h])
      · exact hc.2.2.2.2 (by rw [← E8.toGF8_e1, ← E8.toGF8_add, ← E8.toGF8_add, ← E8.toGF8_mul, h])
    rw [hzero, e8FiberFast]
    have hcond : (E8.beq a1 .e0 || E8.beq a3 .e0 || E8.beq a4 .e0 ||
        E8.beq (E8.mul a1 a4) a3 ||
        E8.beq (E8.mul (E8.add a1 .e1) (E8.add a4 .e1)) a3) = true := by
      simp only [Bool.or_eq_true, E8.beq_eq_true_iff]
      rcases hbad with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp [hcond]
  · push Not at hbad
    rcases hbad with ⟨ha1, ha3, ha4, hd1, hd2⟩
    let bs : List E8 := E8.all.filter fun b ↦
      e8Ne b .e0 && e8Ne (E8.mul a1 b) a3 && e8Ne b a4
    have hfold_eq : ∀ (f : E8 → ℕ), bs.foldl (fun acc x ↦ acc + f x) 0 = (bs.map f).sum := by
      intro f
      have hgen : ∀ (l : List E8) (init : ℕ),
          l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ih => intro init; simp [ih, add_assoc]
      simpa using hgen bs 0
    have hinner : ∀ b3 : E8,
        bs.foldl (fun acc2 b4 ↦
          if E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4 then acc2 + 1 else acc2) 0 =
        (bs.filter fun b4 ↦ E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4).length := by
      intro b3
      have hgen : ∀ (l : List E8) (init : ℕ),
          l.foldl (fun acc2 b4 ↦
            if E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4 then acc2 + 1 else acc2) init =
          init + (l.filter fun b4 ↦ E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4).length := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ih =>
          intro init
          simp only [List.foldl_cons, List.filter_cons]
          by_cases hx : (E8.blt b3 x && e8NormInvCheck a1 a3 a4 b3 x) = true
          · simp only [hx, ↓reduceIte, List.length_cons, ih]; omega
          · simp only [hx, Bool.false_eq_true, ↓reduceIte, ih]
      simpa using hgen bs 0
    have hfast_val : e8FiberFast a1 a3 a4 =
        2 * (Finset.univ.filter fun p : E8 × E8 ↦
          p.1.toNat < p.2.toNat ∧
            IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1.toGF8 p.2.toGF8).card := by
      rw [e8FiberFast]
      have hcond_false : (E8.beq a1 .e0 || E8.beq a3 .e0 || E8.beq a4 .e0 ||
          E8.beq (E8.mul a1 a4) a3 ||
          E8.beq (E8.mul (E8.add a1 .e1) (E8.add a4 .e1)) a3) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.or_eq_true, E8.beq_eq_true_iff] at h
        rcases h with ((((h | h) | h) | h) | h) <;> contradiction
      simp only [hcond_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      change bs.foldl (fun acc b3 ↦ acc + bs.foldl (fun acc2 b4 ↦
        if E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4 then acc2 + 1 else acc2) 0) 0 = _
      simp only [hinner]
      rw [hfold_eq]
      let S_bs : Finset E8 := bs.toFinset
      have hnodup_bs : bs.Nodup := E8.nodup_all.filter _
      have hsum_eq : (bs.map fun b3 ↦
          (bs.filter fun b4 ↦ E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4).length).sum =
          ∑ b3 ∈ S_bs, (S_bs.filter fun b4 ↦
            b3.toNat < b4.toNat ∧
              IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8).card := by
        rw [← List.sum_toFinset _ hnodup_bs]
        refine Finset.sum_congr rfl fun b3 _ ↦ ?_
        have hnodup_f : (bs.filter fun b4 ↦
            E8.blt b3 b4 && e8NormInvCheck a1 a3 a4 b3 b4).Nodup := hnodup_bs.filter _
        rw [← List.toFinset_card_of_nodup hnodup_f]
        congr 1
        ext b4
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, S_bs,
          Bool.and_eq_true, E8.blt_eq_true_iff, e8NormInvCheck_eq_true_iff]
      rw [hsum_eq, ← Finset.card_sigma]
      refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_
      · intro ⟨b3, b4⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨_, hb4⟩
        rcases Finset.mem_filter.mp hb4 with ⟨_, hlt, hmds⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hmds⟩
      · intro ⟨x1, x2⟩ _ ⟨y1, y2⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · intro ⟨b3, b4⟩ hx
        rcases Finset.mem_filter.mp hx with ⟨_, hlt, hmds⟩
        have hmem_bs : ∀ b : E8, b.toGF8 ≠ 0 → a1.toGF8 * b.toGF8 ≠ a3.toGF8 →
            b.toGF8 ≠ a4.toGF8 → b ∈ S_bs := fun b h1 h2 h3 ↦ by
          simp only [S_bs, List.mem_toFinset, bs, List.mem_filter, Bool.and_eq_true,
            e8Ne_eq_true_iff]
          refine ⟨E8.mem_all b, ⟨⟨fun he ↦ h1 (he ▸ E8.toGF8_e0),
            fun he ↦ h2 (by rw [← E8.toGF8_mul, he])⟩, fun he ↦ h3 (he ▸ rfl)⟩⟩
        have hle := (isNormInvMDS4_iff_le_two a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8).mp hmds
        have hb3_mem : b3 ∈ S_bs := hmem_bs b3
          (by simpa [normInvMat] using hle.2.1 1 2)
          (by simpa [normInvMat] using hle.2.2 0 1 0 2 (by decide) (by decide))
          (by simpa [normInvMat, ne_comm] using hle.2.2 0 1 1 2 (by decide) (by decide))
        have hb4_mem : b4 ∈ S_bs := hmem_bs b4
          (by simpa [normInvMat] using hle.2.1 1 3)
          (by simpa [normInvMat] using hle.2.2 0 1 0 3 (by decide) (by decide))
          (by simpa [normInvMat, ne_comm] using hle.2.2 0 1 1 3 (by decide) (by decide))
        exact ⟨⟨b3, b4⟩, Finset.mem_sigma.mpr ⟨hb3_mem,
          Finset.mem_filter.mpr ⟨hb4_mem, hlt, hmds⟩⟩, rfl⟩
    rw [hfast_val]
    let Slt := Finset.univ.filter fun p : E8 × E8 ↦
      p.1.toNat < p.2.toNat ∧ IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1.toGF8 p.2.toGF8
    let Sgt := Finset.univ.filter fun p : E8 × E8 ↦
      p.2.toNat < p.1.toNat ∧ IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1.toGF8 p.2.toGF8
    have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
    have htoNat_inj : Function.Injective E8.toNat := fun x y h ↦ by
      cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
    have hunion : (Finset.univ.filter fun p : E8 × E8 ↦
        IsNormInvMDS4 a1.toGF8 a3.toGF8 a4.toGF8 p.1.toGF8 p.2.toGF8) = Slt ∪ Sgt := by
      ext ⟨b3, b4⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt]
      constructor
      · intro h
        have hne : b3.toNat ≠ b4.toNat := fun heq ↦
          h.1 (congrArg E8.toGF8 (htoNat_inj heq))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hgt, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hcard_eq : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨b3, b4⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨_, hgt, hmds⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt,
          (isNormInvMDS4_swap_b a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8).mpr hmds⟩
      · intro ⟨x1, x2⟩ _ ⟨y1, y2⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · intro ⟨b3, b4⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hmds⟩
        exact ⟨(b4, b3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
          (isNormInvMDS4_swap_b a1.toGF8 a3.toGF8 a4.toGF8 b3.toGF8 b4.toGF8).mpr hmds⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, two_mul]

private def e8TripleBeq (u v : E8 × E8 × E8) : Bool :=
  E8.beq u.1 v.1 && E8.beq u.2.1 v.2.1 && E8.beq u.2.2 v.2.2

private lemma e8TripleBeq_eq_true_iff (u v : E8 × E8 × E8) :
    e8TripleBeq u v = true ↔ u = v := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp [e8TripleBeq, E8.beq_eq_true_iff, and_assoc]

private def e8TripleKey (u : E8 × E8 × E8) : ℕ :=
  u.1.toNat * 64 + u.2.1.toNat * 8 + u.2.2.toNat

private lemma e8TripleKey_injective : Function.Injective e8TripleKey := by
  have hlt : ∀ x : E8, x.toNat < 8 := fun x ↦ by cases x <;> decide
  have hinj : Function.Injective E8.toNat := fun x y h ↦ by
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  change a1.toNat * 64 + a2.toNat * 8 + a3.toNat =
    b1.toNat * 64 + b2.toNat * 8 + b3.toNat at h
  have ha1 := hlt a1; have ha2 := hlt a2; have ha3 := hlt a3
  have hb1 := hlt b1; have hb2 := hlt b2; have hb3 := hlt b3
  exact Prod.ext (hinj (show a1.toNat = b1.toNat by omega))
    (Prod.ext (hinj (show a2.toNat = b2.toNat by omega))
      (hinj (show a3.toNat = b3.toNat by omega)))

private def e8Frob (u : E8 × E8 × E8) : E8 × E8 × E8 := (E8.sq u.1, E8.sq u.2.1, E8.sq u.2.2)

private def e8Swap (u : E8 × E8 × E8) : E8 × E8 × E8 := (u.2.2, u.2.1, u.1)

private def e8Orbit (t : E8 × E8 × E8) : List (E8 × E8 × E8) :=
  [t, e8Swap t, e8Frob t, e8Swap (e8Frob t), e8Frob (e8Frob t), e8Swap (e8Frob (e8Frob t))]

private def e8TripleCanon (t : E8 × E8 × E8) : E8 × E8 × E8 :=
  (e8Orbit t).foldl (fun best u ↦ if e8TripleKey u < e8TripleKey best then u else best) t

private def e8Dedup : List (E8 × E8 × E8) → List (E8 × E8 × E8)
  | [] => []
  | x :: xs =>
    let rest := e8Dedup xs
    if rest.any (e8TripleBeq x) then rest else x :: rest

private lemma mem_e8Dedup {l : List (E8 × E8 × E8)} {x : E8 × E8 × E8} :
    x ∈ e8Dedup l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => simp [e8Dedup]
  | cons y ys ih =>
    simp only [e8Dedup]
    split_ifs with h
    · rw [ih]
      simp only [List.any_eq_true, e8TripleBeq_eq_true_iff] at h
      rcases h with ⟨z, hz, rfl⟩
      have hy : y ∈ ys := ih.mp hz
      exact ⟨fun hx ↦ List.mem_cons_of_mem _ hx, fun hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact hx⟩
    · simp only [List.mem_cons, ih]

private lemma nodup_e8Dedup (l : List (E8 × E8 × E8)) : (e8Dedup l).Nodup := by
  induction l with
  | nil => simp [e8Dedup]
  | cons y ys ih =>
    simp only [e8Dedup]
    split_ifs with h
    · exact ih
    · refine List.nodup_cons.mpr ⟨fun hy ↦ h ?_, ih⟩
      exact List.any_eq_true.mpr ⟨y, hy, (e8TripleBeq_eq_true_iff y y).mpr rfl⟩

private lemma e8Orbit_mem_iff (t u : E8 × E8 × E8) :
    u ∈ e8Orbit t ↔ e8Orbit u ⊆ e8Orbit t := by
  have hf3 : ∀ x : E8, E8.sq (E8.sq (E8.sq x)) = x := fun x ↦ by cases x <;> rfl
  have hf3t : ∀ v : E8 × E8 × E8, e8Frob (e8Frob (e8Frob v)) = v := fun ⟨a, b, c⟩ ↦ by
    simp [e8Frob, hf3]
  have hs2 : ∀ v : E8 × E8 × E8, e8Swap (e8Swap v) = v := fun ⟨_, _, _⟩ ↦ rfl
  have hsf : ∀ v : E8 × E8 × E8, e8Frob (e8Swap v) = e8Swap (e8Frob v) := fun ⟨_, _, _⟩ ↦ rfl
  constructor
  · intro hu v hv
    simp only [e8Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu hv ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hs2, hsf, hf3t]
  · intro hsub; exact hsub List.mem_cons_self

private lemma e8TripleCanon_mem_orbit (t : E8 × E8 × E8) : e8TripleCanon t ∈ e8Orbit t := by
  have hfold : ∀ (l : List (E8 × E8 × E8)) (b : E8 × E8 × E8),
      b ∈ e8Orbit t → (∀ u ∈ l, u ∈ e8Orbit t) →
      l.foldl (fun best u ↦
        if e8TripleKey u < e8TripleKey best then u else best) b ∈ e8Orbit t := by
    intro l; induction l with
    | nil => intro b hb _; exact hb
    | cons u us ih =>
      intro b hb hl
      simp only [List.foldl_cons]
      split_ifs
      · exact ih u (hl u List.mem_cons_self) fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
      · exact ih b hb fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
  exact hfold (e8Orbit t) t List.mem_cons_self fun u hu ↦ hu

private lemma e8TripleKey_canon_le (t u : E8 × E8 × E8) (hu : u ∈ e8Orbit t) :
    e8TripleKey (e8TripleCanon t) ≤ e8TripleKey u := by
  have hfold : ∀ (l : List (E8 × E8 × E8)) (b : E8 × E8 × E8),
      let res := l.foldl (fun best v ↦ if e8TripleKey v < e8TripleKey best then v else best) b
      e8TripleKey res ≤ e8TripleKey b ∧ ∀ v ∈ l, e8TripleKey res ≤ e8TripleKey v := by
    intro l; induction l with
    | nil => intro b; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
    | cons w ws ih =>
      intro b
      simp only [List.foldl_cons]
      split_ifs with hlt
      · obtain ⟨h1, h2⟩ := ih w
        refine ⟨h1.trans (le_of_lt hlt), fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hws
        · exact h1
        · exact h2 v hws
      · obtain ⟨h1, h2⟩ := ih b
        refine ⟨h1, fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hws
        · exact h1.trans (Nat.le_of_not_lt hlt)
        · exact h2 v hws
  exact (hfold (e8Orbit t) t).2 u hu

private lemma e8TripleCanon_eq_of_mem_orbit {t u : E8 × E8 × E8} (hu : u ∈ e8Orbit t) :
    e8TripleCanon u = e8TripleCanon t := by
  have hsub1 : e8Orbit u ⊆ e8Orbit t := (e8Orbit_mem_iff t u).mp hu
  have ht_in_u : t ∈ e8Orbit u := by
    have hsymm : ∀ a b : E8 × E8 × E8, b ∈ e8Orbit a → a ∈ e8Orbit b := by
      intro a b hab
      have hf3 : ∀ x : E8, E8.sq (E8.sq (E8.sq x)) = x := fun x ↦ by cases x <;> rfl
      have hf3t : ∀ v : E8 × E8 × E8, e8Frob (e8Frob (e8Frob v)) = v := fun ⟨x, y, z⟩ ↦ by
        simp [e8Frob, hf3]
      have hs2 : ∀ v : E8 × E8 × E8, e8Swap (e8Swap v) = v := fun ⟨_, _, _⟩ ↦ rfl
      have hsf : ∀ v : E8 × E8 × E8, e8Frob (e8Swap v) = e8Swap (e8Frob v) := fun ⟨_, _, _⟩ ↦ rfl
      simp only [e8Orbit, List.mem_cons, List.not_mem_nil, or_false] at hab ⊢
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2, hsf, hf3t]
    exact hsymm t u hu
  have hsub2 : e8Orbit t ⊆ e8Orbit u := (e8Orbit_mem_iff u t).mp ht_in_u
  have hle1 : e8TripleKey (e8TripleCanon t) ≤ e8TripleKey (e8TripleCanon u) :=
    e8TripleKey_canon_le t _ (hsub1 (e8TripleCanon_mem_orbit u))
  have hle2 : e8TripleKey (e8TripleCanon u) ≤ e8TripleKey (e8TripleCanon t) :=
    e8TripleKey_canon_le u _ (hsub2 (e8TripleCanon_mem_orbit t))
  exact e8TripleKey_injective (le_antisymm hle2 hle1)

private lemma normInvFiberCard_e8Orbit (t u : E8 × E8 × E8) (ht : t.2.1 ≠ .e0)
    (hu : u ∈ e8Orbit t) :
    normInvFiberCard u.1.toGF8 u.2.1.toGF8 u.2.2.toGF8 =
      normInvFiberCard t.1.toGF8 t.2.1.toGF8 t.2.2.toGF8 := by
  have hf : ∀ v : E8 × E8 × E8,
      normInvFiberCard (e8Frob v).1.toGF8 (e8Frob v).2.1.toGF8 (e8Frob v).2.2.toGF8 =
        normInvFiberCard v.1.toGF8 v.2.1.toGF8 v.2.2.toGF8 := fun v ↦ by
    simpa only [e8Frob, E8.toGF8_sq] using normInvFiberCard_frob v.1.toGF8 v.2.1.toGF8 v.2.2.toGF8
  have hs : ∀ v : E8 × E8 × E8, v.2.1.toGF8 ≠ 0 →
      normInvFiberCard (e8Swap v).1.toGF8 (e8Swap v).2.1.toGF8 (e8Swap v).2.2.toGF8 =
        normInvFiberCard v.1.toGF8 v.2.1.toGF8 v.2.2.toGF8 :=
    fun v hv ↦ normInvFiberCard_swap hv
  have ht0 : t.2.1.toGF8 ≠ 0 := by rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne ht
  have ht1 : (e8Frob t).2.1.toGF8 ≠ 0 := by rw [e8Frob, E8.toGF8_sq]; exact pow_ne_zero 2 ht0
  have ht2 : (e8Frob (e8Frob t)).2.1.toGF8 ≠ 0 := by
    rw [e8Frob, E8.toGF8_sq]; exact pow_ne_zero 2 ht1
  simp only [e8Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact hs t ht0
  · exact hf t
  · rw [hs (e8Frob t) ht1, hf t]
  · rw [hf (e8Frob t), hf t]
  · rw [hs (e8Frob (e8Frob t)) ht2, hf (e8Frob t), hf t]

private def e8ValidB (t : E8 × E8 × E8) : Bool :=
  e8Ne t.1 .e0 && e8Ne t.2.1 .e0 && e8Ne t.2.2 .e0 &&
    e8Ne (E8.mul t.1 t.2.2) t.2.1 &&
    e8Ne (E8.mul (E8.add t.1 .e1) (E8.add t.2.2 .e1)) t.2.1

private lemma e8ValidB_of_mem_orbit {t u : E8 × E8 × E8} (ht : e8ValidB t = true)
    (hu : u ∈ e8Orbit t) : e8ValidB u = true := by
  have hv_iff : ∀ v : E8 × E8 × E8, e8ValidB v = true ↔
      v.1.toGF8 ≠ 0 ∧ v.2.1.toGF8 ≠ 0 ∧ v.2.2.toGF8 ≠ 0 ∧
      v.1.toGF8 * v.2.2.toGF8 ≠ v.2.1.toGF8 ∧
      (v.1.toGF8 + 1) * (v.2.2.toGF8 + 1) ≠ v.2.1.toGF8 := fun v ↦ by
    simp only [e8ValidB, Bool.and_eq_true, e8Ne_eq_true_iff, and_assoc]
    have h0 : ∀ x : E8, x ≠ .e0 ↔ x.toGF8 ≠ 0 := fun x ↦ by
      rw [← E8.toGF8_e0]; exact E8.toGF8_injective.ne_iff.symm
    have hm : ∀ x y z : E8, E8.mul x y ≠ z ↔ x.toGF8 * y.toGF8 ≠ z.toGF8 := fun x y z ↦ by
      rw [← E8.toGF8_mul]; exact E8.toGF8_injective.ne_iff.symm
    simp only [h0, hm, E8.toGF8_add, E8.toGF8_e1]
  have hs : ∀ v : E8 × E8 × E8, e8ValidB v = true → e8ValidB (e8Swap v) = true := by
    intro v hv
    rw [hv_iff] at hv ⊢
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h3, h2, h1, by simpa [e8Swap, mul_comm] using h4, by simpa [e8Swap, mul_comm] using h5⟩
  have hf : ∀ v : E8 × E8 × E8, e8ValidB v = true → e8ValidB (e8Frob v) = true := by
    intro v hv
    rw [hv_iff] at hv ⊢
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    have hinj := (frobEquiv (F := GF8)).injective
    have hsq : ∀ x y : GF8, x ≠ y → x ^ 2 ≠ y ^ 2 := fun x y hxy heq ↦
      hxy (hinj (by simpa [frobEquiv_apply] using heq))
    simp only [e8Frob, E8.toGF8_sq]
    refine ⟨pow_ne_zero 2 h1, pow_ne_zero 2 h2, pow_ne_zero 2 h3, ?_, ?_⟩
    · have := hsq _ _ h4; rwa [mul_pow] at this
    · have := hsq _ _ h5
      have hsq1 : ∀ x : GF8, (x + 1) ^ 2 = x ^ 2 + 1 := fun x ↦ by
        have h2 : (2 : GF8) = 0 := CharTwo.two_eq_zero
        calc (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
          _ = x ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
      rwa [mul_pow, hsq1, hsq1] at this
  simp only [e8Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht
  · exact hs t ht
  · exact hf t ht
  · exact hs _ (hf t ht)
  · exact hf _ (hf t ht)
  · exact hs _ (hf _ (hf t ht))

private def e8OrbitTerm (a1 a3 a4 : E8) : ℕ :=
  let t := (a1, a3, a4)
  if e8ValidB t && e8TripleBeq (e8TripleCanon t) t then
    (e8Dedup (e8Orbit t)).length * e8FiberFast a1 a3 a4
  else 0

private def e8Table2Sum : ℕ :=
  E8.all.foldl (fun acc1 a1 ↦
    acc1 + E8.all.foldl (fun acc2 a3 ↦
      acc2 + E8.all.foldl (fun acc3 a4 ↦ acc3 + e8OrbitTerm a1 a3 a4) 0) 0) 0

private lemma e8Table2Sum_eq : e8Table2Sum = 48 := rfl

/-- **Table 2 ($\mathbb{F}_{2^3}$)** (`main.tex:820, 837`): over any finite field `F` of cardinality
`8`, there are `48` involutory-liftable `4 × 4` representative MDS matrices. -/
theorem card_repInvolutoryMDS_four_card_eight {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 8) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } = 48 := by
  classical
  rw [card_repInvolutoryMDS_eq_of_card_eq (L := GF8) (hcard.trans card_gf8.symm),
    card_repInvolutoryMDS_four_eq_card_normInv, card_normInv_eq_sum_fiber]
  let eqv3 : (E8 × E8 × E8) ≃ (GF8 × GF8 × GF8) :=
    { toFun := fun ⟨a, b, c⟩ ↦ (a.toGF8, b.toGF8, c.toGF8)
      invFun := fun ⟨a, b, c⟩ ↦ (E8.ofGF8 a, E8.ofGF8 b, E8.ofGF8 c)
      left_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E8.ofGF8_toGF8 a) (Prod.ext (E8.ofGF8_toGF8 b) (E8.ofGF8_toGF8 c))
      right_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E8.toGF8_ofGF8 a) (Prod.ext (E8.toGF8_ofGF8 b) (E8.toGF8_ofGF8 c)) }
  have hsum_e8 : ∑ t : GF8 × GF8 × GF8, normInvFiberCard t.1 t.2.1 t.2.2 =
      ∑ t : E8 × E8 × E8, normInvFiberCard t.1.toGF8 t.2.1.toGF8 t.2.2.toGF8 := by
    symm
    exact Fintype.sum_equiv eqv3 _ _ fun ⟨_, _, _⟩ ↦ rfl
  rw [hsum_e8]
  let V : Finset (E8 × E8 × E8) := Finset.univ.filter fun t ↦ e8ValidB t = true
  let C : Finset (E8 × E8 × E8) := V.filter fun t ↦ e8TripleCanon t = t
  have hrestrict : ∑ t : E8 × E8 × E8, normInvFiberCard t.1.toGF8 t.2.1.toGF8 t.2.2.toGF8 =
      ∑ t ∈ V, normInvFiberCard t.1.toGF8 t.2.1.toGF8 t.2.2.toGF8 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
    rw [normInvFiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p _ hp
    apply ht
    have hc := hp.block11_cond
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, e8ValidB, Bool.and_eq_true,
      e8Ne_eq_true_iff]
    refine ⟨⟨⟨⟨fun h ↦ hc.1 (h ▸ E8.toGF8_e0), fun h ↦ hc.2.1 (h ▸ E8.toGF8_e0)⟩,
      fun h ↦ hc.2.2.1 (h ▸ E8.toGF8_e0)⟩,
      fun h ↦ hc.2.2.2.1 (by rw [← E8.toGF8_mul, h])⟩,
      fun h ↦ hc.2.2.2.2 (by
        rw [← E8.toGF8_e1, ← E8.toGF8_add, ← E8.toGF8_add, ← E8.toGF8_mul, h])⟩
  rw [hrestrict]
  have hmaps : ∀ t ∈ V, e8TripleCanon t ∈ C := fun t ht ↦ by
    have hvt : e8ValidB t = true := (Finset.mem_filter.mp ht).2
    have hmem := e8TripleCanon_mem_orbit t
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e8ValidB_of_mem_orbit hvt hmem⟩, e8TripleCanon_eq_of_mem_orbit hmem⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_sum : ∀ rep ∈ C,
      (∑ t ∈ V with e8TripleCanon t = rep,
          normInvFiberCard t.1.toGF8 t.2.1.toGF8 t.2.2.toGF8) =
        (e8Dedup (e8Orbit rep)).length * e8FiberFast rep.1 rep.2.1 rep.2.2 := by
    intro rep hrep
    have hrepV : rep ∈ V := (Finset.mem_filter.mp hrep).1
    have hrepC : e8TripleCanon rep = rep := (Finset.mem_filter.mp hrep).2
    have hrep_valid : e8ValidB rep = true := (Finset.mem_filter.mp hrepV).2
    have hrep_a3 : rep.2.1 ≠ .e0 := by
      simp only [e8ValidB, Bool.and_eq_true, e8Ne_eq_true_iff] at hrep_valid
      exact hrep_valid.1.1.1.2
    have hfiber_eq : V.filter (fun t ↦ e8TripleCanon t = rep) =
        (e8Dedup (e8Orbit rep)).toFinset := by
      ext t
      simp only [Finset.mem_filter, List.mem_toFinset, mem_e8Dedup]
      constructor
      · rintro ⟨_, hct⟩
        have hmem : rep ∈ e8Orbit t := hct ▸ e8TripleCanon_mem_orbit t
        have hsub := (e8Orbit_mem_iff t rep).mp hmem
        have hsymm : ∀ a b : E8 × E8 × E8, b ∈ e8Orbit a → a ∈ e8Orbit b := by
          intro a b hab
          have hf3 : ∀ x : E8, E8.sq (E8.sq (E8.sq x)) = x := fun x ↦ by cases x <;> rfl
          have hf3t : ∀ v : E8 × E8 × E8, e8Frob (e8Frob (e8Frob v)) = v := fun ⟨x, y, z⟩ ↦ by
            simp [e8Frob, hf3]
          have hs2 : ∀ v : E8 × E8 × E8, e8Swap (e8Swap v) = v := fun ⟨_, _, _⟩ ↦ rfl
          have hsf : ∀ v : E8 × E8 × E8,
              e8Frob (e8Swap v) = e8Swap (e8Frob v) := fun ⟨_, _, _⟩ ↦ rfl
          simp only [e8Orbit, List.mem_cons, List.not_mem_nil, or_false] at hab ⊢
          rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2, hsf, hf3t]
        exact hsymm t rep hmem
      · intro ht
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e8ValidB_of_mem_orbit hrep_valid ht⟩,
          (e8TripleCanon_eq_of_mem_orbit ht).trans hrepC⟩
    rw [hfiber_eq]
    have hconst : ∀ t ∈ (e8Dedup (e8Orbit rep)).toFinset,
        normInvFiberCard t.1.toGF8 t.2.1.toGF8 t.2.2.toGF8 =
          e8FiberFast rep.1 rep.2.1 rep.2.2 := fun t ht ↦ by
      rw [List.mem_toFinset, mem_e8Dedup] at ht
      rw [normInvFiberCard_e8Orbit rep t hrep_a3 ht, e8FiberFast_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      List.toFinset_card_of_nodup (nodup_e8Dedup _)]
  rw [Finset.sum_congr rfl hfiber_sum]
  have hsum_all : ∑ rep ∈ C, (e8Dedup (e8Orbit rep)).length * e8FiberFast rep.1 rep.2.1 rep.2.2 =
      ∑ a1 : E8, ∑ a3 : E8, ∑ a4 : E8, e8OrbitTerm a1 a3 a4 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let sw : (E8 × E8) × E8 ≃ E8 × E8 × E8 := Equiv.prodAssoc E8 E8 E8
    rw [Fintype.sum_equiv sw _ (fun t : E8 × E8 × E8 ↦ e8OrbitTerm t.1 t.2.1 t.2.2)
      (fun ⟨⟨_, _⟩, _⟩ ↦ rfl)]
    simp only [e8OrbitTerm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [C, V, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      e8TripleBeq_eq_true_iff]
  rw [hsum_all]
  have hfold_sum : ∀ f : E8 → ℕ, E8.all.foldl (fun acc x ↦ acc + f x) 0 = ∑ x : E8, f x := by
    intro f
    have hgen : ∀ (l : List E8) (init : ℕ),
        l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, add_assoc]
    rw [hgen, zero_add, ← List.sum_toFinset _ E8.nodup_all]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp [E8.mem_all]
  have hfold_eq : ∑ a1 : E8, ∑ a3 : E8, ∑ a4 : E8, e8OrbitTerm a1 a3 a4 = e8Table2Sum := by
    rw [e8Table2Sum]
    simp only [hfold_sum]
  rw [hfold_eq, e8Table2Sum_eq]

/-- **Table 2 ($\mathbb{F}_{2^3}$)** (`main.tex:820, 837`): over any finite field `F` of cardinality
`8`, there are `7^3 × 48` involutory `4 × 4` MDS matrices. -/
theorem card_involutoryMDS_four_card_eight {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 8) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M } = 7 ^ 3 * 48 := by
  have hchar : CharP F 2 := (charP_two_of_card_eq_two_pow (m := 3) hcard).1
  rw [card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two,
    card_repInvolutoryMDS_four_card_eight hcard, hcard]

end Table2GF8

end

end Papers.arxiv_2403_10372
