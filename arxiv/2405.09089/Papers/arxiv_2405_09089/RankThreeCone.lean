module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.HurwitzRadon
public import Papers.arxiv_2405_09089.Defs
public import Papers.arxiv_2405_09089.ConeProperties
public import Papers.arxiv_2405_09089.PolyDefs
public import Papers.arxiv_2405_09089.Irreducibility
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Real.Sqrt

/-!
# Homogeneous Cones of Rank 3 and the Hurwitz Problem

This module formalizes the Hurwitz composition bridge, the general rank-3 Schur-complement
positivity criterion, Proposition 4.3(1), and the canonical isometric cone isomorphism for rank-3
cones in Section 4 of Hideto Nakashima (arXiv:2405.09089v1), proved under standard Lean axioms:

## Main declarations

- `sumOfSquaresOfRank3`, `isHurwitzAdmissible_of_rank3`, `rank3_max_le`: Hurwitz sum-of-squares
  formula `(r, s, n) = (d₃₂, d₂₁, d₃₁)` induced by block multiplication in any rank-3 Ishi system,
  and the necessary bound `max(r, s) ≤ n`.
- `not_exists_rank3_of_not_isHurwitzAdmissible`, `rank3_eq_dims_mem_hurwitz`, `blockNorm_mul`:
  non-existence for non-admissible triples, Hurwitz `1, 2, 4, 8` restriction for equal structure
  constants, and norm multiplicativity `‖X_{kj} X_{ji}‖ = ‖X_{kj}‖ · ‖X_{ji}‖`.
- `rank3System`, `rank3ParamEquiv`, `isHomogeneousCone_rank3System`, `rank3System_det`,
  `exists_rank3_iff_isHurwitzAdmissible`: explicit lower-triangular rank-3 cone realization for
  any Hurwitz sum-of-squares formula `F` of size `(r, s, n)` (`r, s, n ≥ 1`) and exact determinant
  formula.
- `rank3CanonEquiv`, `rank3CanonEquiv_ambientInner`, `rank3CanonEquiv_mem_cone_iff`: canonical
  isometric linear isomorphism between any rank-3 Ishi system `S` with positive structure
  constants and `rank3System (sumOfSquaresOfRank3 S)`.

## Source correspondence

- `note_deg.tex`:
  - Equations `\label{eq:coord}`–`\label{eq:Hurwitz}` (lines 625–643): `sumOfSquaresOfRank3`,
    `isHurwitzAdmissible_of_rank3`, `rank3_max_le`.
  - Remark `\label{rem:1}` (lines 653–669): `not_exists_rank3_of_not_isHurwitzAdmissible`,
    `rank3_eq_dims_mem_hurwitz`, `exists_rank3_iff_isHurwitzAdmissible`,
    `exists_rank3_16_16_31_iff`.
  - Remark at lines 671–684: `blockNorm_mul`.
  - Proposition `\label{prop:cone-rsn}`(1), `\label{eq:cone-rsn}` (lines 720–755):
    `rank3System`, `rank3ParamEquiv`, `isHomogeneousCone_rank3System`, `rank3System_det`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Hurwitz Bridge and Remarks -/

section HurwitzBridge

private def blockMulBilin (S : IshiSystem 3) :
    S.space 2 1 (by decide) →ₗ[ℝ] S.space 1 0 (by decide) →ₗ[ℝ] S.space 2 0 (by decide) :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ ⟨X.1 * Y.1, S.v1 (by decide) (by decide) X.2 Y.2⟩)
    (fun X₁ X₂ Y ↦ Subtype.ext (Matrix.add_mul X₁.1 X₂.1 Y.1))
    (fun c X Y ↦ Subtype.ext (Matrix.smul_mul c X.1 Y.1))
    (fun X Y₁ Y₂ ↦ Subtype.ext (Matrix.mul_add X.1 Y₁.1 Y₂.1))
    (fun c X Y ↦ Subtype.ext (Matrix.mul_smul X.1 c Y.1))

/-- The Hurwitz sum-of-squares formula of size `(d₃₂, d₂₁, d₃₁)` induced by block multiplication
`V₃₂ × V₂₁ → V₃₁` in a rank-3 Ishi system. -/
noncomputable def sumOfSquaresOfRank3 (S : IshiSystem 3) :
    HurwitzRadon.SumOfSquaresFormula
      (S.dim 2 1 (by decide)) (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) where
  bilin :=
    let b32 := S.offBasis (by decide : (1 : Fin 3) < 2)
    let b21 := S.offBasis (by decide : (0 : Fin 3) < 1)
    let b31 := S.offBasis (by decide : (0 : Fin 3) < 2)
    LinearMap.mk₂ ℝ
      (fun x y ↦ b31.equivFun (blockMulBilin S (b32.equivFun.symm x) (b21.equivFun.symm y)))
      (fun x₁ x₂ y ↦ by rw [map_add, map_add, LinearMap.add_apply, map_add])
      (fun c x y ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, map_smul])
      (fun x y₁ y₂ ↦ by rw [map_add, map_add, map_add])
      (fun c x y ↦ by rw [map_smul, map_smul, map_smul])
  sum_sq x y := by
    let b32 := S.offBasis (by decide : (1 : Fin 3) < 2)
    let b21 := S.offBasis (by decide : (0 : Fin 3) < 1)
    let b31 := S.offBasis (by decide : (0 : Fin 3) < 2)
    let X : S.space 2 1 (by decide) := b32.equivFun.symm x
    let Y : S.space 1 0 (by decide) := b21.equivFun.symm y
    let Z : S.space 2 0 (by decide) := blockMulBilin S X Y
    have hx : ∑ i, x i ^ 2 = S.blockInner (by decide) X X := by
      rw [S.blockInner_self_eq_sum_repr_sq (by decide) X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : b32.repr X i = x i := by
        change b32.equivFun (b32.equivFun.symm x) i = x i
        exact congrFun (b32.equivFun.apply_symm_apply x) i
      rw [hi]
    have hy : ∑ j, y j ^ 2 = S.blockInner (by decide) Y Y := by
      rw [S.blockInner_self_eq_sum_repr_sq (by decide) Y]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : b21.repr Y j = y j := by
        change b21.equivFun (b21.equivFun.symm y) j = y j
        exact congrFun (b21.equivFun.apply_symm_apply y) j
      rw [hj]
    have hz : ∑ k, (b31.equivFun Z k) ^ 2 = S.blockInner (by decide) Z Z := by
      rw [S.blockInner_self_eq_sum_repr_sq (by decide) Z]
      rfl
    change (∑ i, x i ^ 2) * (∑ j, y j ^ 2) = ∑ k, (b31.equivFun Z k) ^ 2
    rw [hx, hy, hz]
    exact (S.blockInner_mul_self (by decide) (by decide) X Y).symm

/-- Explicit evaluation of `(sumOfSquaresOfRank3 S).bilin` in the orthonormal block bases. -/
@[simp]
theorem sumOfSquaresOfRank3_bilin_apply (S : IshiSystem 3)
    (x : Fin (S.dim 2 1 (by decide)) → ℝ) (y : Fin (S.dim 1 0 (by decide)) → ℝ) :
    (sumOfSquaresOfRank3 S).bilin x y =
      (S.offBasis (by decide : (0 : Fin 3) < 2)).equivFun
        ⟨((S.offBasis (by decide : (1 : Fin 3) < 2)).equivFun.symm x).1 *
            ((S.offBasis (by decide : (0 : Fin 3) < 1)).equivFun.symm y).1,
          S.v1 (by decide) (by decide)
            ((S.offBasis (by decide : (1 : Fin 3) < 2)).equivFun.symm x).2
            ((S.offBasis (by decide : (0 : Fin 3) < 1)).equivFun.symm y).2⟩ := by
  rfl

/-- Every rank-3 Ishi system induces a Hurwitz-admissible dimension triple `(d₃₂, d₂₁, d₃₁)`. -/
theorem isHurwitzAdmissible_of_rank3 (S : IshiSystem 3) :
    HurwitzRadon.IsHurwitzAdmissible
      (S.dim 2 1 (by decide)) (S.dim 1 0 (by decide)) (S.dim 2 0 (by decide)) :=
  HurwitzRadon.isHurwitzAdmissible_iff.mpr ⟨sumOfSquaresOfRank3 S⟩

/-- Necessary dimension inequality `max(d₃₂, d₂₁) ≤ d₃₁` for any rank-3 Ishi system with
positive `d₃₂` and `d₂₁`. -/
theorem rank3_max_le (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide)) :
    max (S.dim 2 1 (by decide)) (S.dim 1 0 (by decide)) ≤ S.dim 2 0 (by decide) :=
  (isHurwitzAdmissible_of_rank3 S).le_of_pos hr hs

/-- If `(r, s, n)` is not Hurwitz-admissible, no rank-3 Ishi system has structure constants
`(d₃₂, d₂₁, d₃₁) = (r, s, n)`. -/
theorem not_exists_rank3_of_not_isHurwitzAdmissible {r s n : ℕ}
    (h : ¬ HurwitzRadon.IsHurwitzAdmissible r s n) :
    ¬ ∃ S : IshiSystem 3,
      S.dim 2 1 (by decide) = r ∧ S.dim 1 0 (by decide) = s ∧ S.dim 2 0 (by decide) = n := by
  rintro ⟨S, rfl, rfl, rfl⟩
  exact h (isHurwitzAdmissible_of_rank3 S)

/-- If a rank-3 Ishi system has equal positive structure constants `d = d₃₂ = d₂₁ = d₃₁`, then
`d ∈ {1, 2, 4, 8}`. -/
theorem rank3_eq_dims_mem_hurwitz (S : IshiSystem 3) {d : ℕ} (hd : 0 < d)
    (hr : S.dim 2 1 (by decide) = d) (hs : S.dim 1 0 (by decide) = d)
    (hn : S.dim 2 0 (by decide) = d) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  have hadm := isHurwitzAdmissible_of_rank3 S
  rw [hr, hs, hn] at hadm
  exact (HurwitzRadon.isHurwitzAdmissible_triple_eq_iff hd).mp hadm

/-- Multiplicativity of the block norm `‖X_{kj} X_{ji}‖_{ki} = ‖X_{kj}‖_{kj} · ‖X_{ji}‖_{ji}`
for any Ishi system of rank `r` and `i < j < k`. -/
theorem blockNorm_mul {r : ℕ} (S : IshiSystem r) {i j k : Fin r} (hij : i < j) (hjk : j < k)
    (X : S.space k j hjk) (Y : S.space j i hij) :
    Real.sqrt (S.blockInner (hij.trans hjk)
        ⟨X.1 * Y.1, S.v1 hij hjk X.2 Y.2⟩ ⟨X.1 * Y.1, S.v1 hij hjk X.2 Y.2⟩) =
      Real.sqrt (S.blockInner hjk X X) * Real.sqrt (S.blockInner hij Y Y) := by
  rw [S.blockInner_mul_self hij hjk X Y, Real.sqrt_mul (S.blockInner_self_nonneg hjk X)]

end HurwitzBridge

/-! ### Section 2: General Rank-3 Positivity Criterion -/

section Rank3PosDef

private lemma sum_sq_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) :
    ∑ i, v i ^ 2 = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : v i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; simp

private lemma dotProduct_self_eq_sum_sq {m : ℕ} (v : Fin m → ℝ) :
    v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp [dotProduct, sq]

/-- Block expansion of the quadratic form `v ⬝ᵥ X.1 *ᵥ v` for `X` in a rank-3 Ishi system. -/
theorem quad_rank3_expand (S : IshiSystem 3) (X : S.ambientSpace) (v : S.BlockIdx → ℝ) :
    v ⬝ᵥ X.1 *ᵥ v =
      S.diagVal X 0 * ((fun a ↦ v ⟨0, a⟩) ⬝ᵥ (fun a ↦ v ⟨0, a⟩)) +
        S.diagVal X 1 * ((fun a ↦ v ⟨1, a⟩) ⬝ᵥ (fun a ↦ v ⟨1, a⟩)) +
        S.diagVal X 2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ (fun a ↦ v ⟨2, a⟩)) +
        2 * ((fun a ↦ v ⟨1, a⟩) ⬝ᵥ ((S.offBlock X (by decide)).1 *ᵥ (fun a ↦ v ⟨0, a⟩))) +
        2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ ((S.offBlock X (by decide)).1 *ᵥ (fun a ↦ v ⟨0, a⟩))) +
        2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ ((S.offBlock X (by decide)).1 *ᵥ (fun a ↦ v ⟨1, a⟩))) := by
  set v0 : Fin (S.n 0) → ℝ := fun a ↦ v ⟨0, a⟩
  set v1 : Fin (S.n 1) → ℝ := fun a ↦ v ⟨1, a⟩
  set v2 : Fin (S.n 2) → ℝ := fun a ↦ v ⟨2, a⟩
  set A21 := (S.offBlock X (by decide : (0 : Fin 3) < 1)).1
  set A31 := (S.offBlock X (by decide : (0 : Fin 3) < 2)).1
  set A32 := (S.offBlock X (by decide : (1 : Fin 3) < 2)).1
  have hsum : ∀ f : S.BlockIdx → ℝ,
      ∑ idx : S.BlockIdx, f idx =
        (∑ a : Fin (S.n 0), f ⟨0, a⟩) + (∑ a : Fin (S.n 1), f ⟨1, a⟩) +
          (∑ a : Fin (S.n 2), f ⟨2, a⟩) := fun f ↦ by
    rw [Fintype.sum_sigma, Fin.sum_univ_three]
  have hblk : ∀ (k j : Fin 3) (u : Fin (S.n k) → ℝ) (w : Fin (S.n j) → ℝ),
      ∑ a : Fin (S.n k), u a * ∑ b : Fin (S.n j), X.1 ⟨k, a⟩ ⟨j, b⟩ * w b =
        u ⬝ᵥ (blockMat X.1 k j *ᵥ w) := fun k j u w ↦ by
    simp only [dotProduct, Matrix.mulVec, blockMat_apply]
  have h00 : v0 ⬝ᵥ (blockMat X.1 0 0 *ᵥ v0) = S.diagVal X 0 * (v0 ⬝ᵥ v0) := by
    rw [S.blockMat_diag_eq X 0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h11 : v1 ⬝ᵥ (blockMat X.1 1 1 *ᵥ v1) = S.diagVal X 1 * (v1 ⬝ᵥ v1) := by
    rw [S.blockMat_diag_eq X 1, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h22 : v2 ⬝ᵥ (blockMat X.1 2 2 *ᵥ v2) = S.diagVal X 2 * (v2 ⬝ᵥ v2) := by
    rw [S.blockMat_diag_eq X 2, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h01 : v0 ⬝ᵥ (blockMat X.1 0 1 *ᵥ v1) = v1 ⬝ᵥ (A21 *ᵥ v0) := by
    rw [S.blockMat_upper_eq X (by decide), dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h02 : v0 ⬝ᵥ (blockMat X.1 0 2 *ᵥ v2) = v2 ⬝ᵥ (A31 *ᵥ v0) := by
    rw [S.blockMat_upper_eq X (by decide), dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h12 : v1 ⬝ᵥ (blockMat X.1 1 2 *ᵥ v2) = v2 ⬝ᵥ (A32 *ᵥ v1) := by
    rw [S.blockMat_upper_eq X (by decide), dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec]
  rw [hsum]
  simp_rw [hsum, mul_add, Finset.sum_add_distrib]
  have e00 := hblk 0 0 v0 v0
  have e01 := hblk 0 1 v0 v1
  have e02 := hblk 0 2 v0 v2
  have e10 := hblk 1 0 v1 v0
  have e11 := hblk 1 1 v1 v1
  have e12 := hblk 1 2 v1 v2
  have e20 := hblk 2 0 v2 v0
  have e21 := hblk 2 1 v2 v1
  have e22 := hblk 2 2 v2 v2
  change (∑ a, v0 a * ∑ b, X.1 ⟨0, a⟩ ⟨0, b⟩ * v0 b) +
      (∑ a, v0 a * ∑ b, X.1 ⟨0, a⟩ ⟨1, b⟩ * v1 b) +
      (∑ a, v0 a * ∑ b, X.1 ⟨0, a⟩ ⟨2, b⟩ * v2 b) +
      ((∑ a, v1 a * ∑ b, X.1 ⟨1, a⟩ ⟨0, b⟩ * v0 b) +
        (∑ a, v1 a * ∑ b, X.1 ⟨1, a⟩ ⟨1, b⟩ * v1 b) +
        (∑ a, v1 a * ∑ b, X.1 ⟨1, a⟩ ⟨2, b⟩ * v2 b)) +
      ((∑ a, v2 a * ∑ b, X.1 ⟨2, a⟩ ⟨0, b⟩ * v0 b) +
        (∑ a, v2 a * ∑ b, X.1 ⟨2, a⟩ ⟨1, b⟩ * v1 b) +
        (∑ a, v2 a * ∑ b, X.1 ⟨2, a⟩ ⟨2, b⟩ * v2 b)) =
      S.diagVal X 0 * (v0 ⬝ᵥ v0) + S.diagVal X 1 * (v1 ⬝ᵥ v1) + S.diagVal X 2 * (v2 ⬝ᵥ v2) +
        2 * (v1 ⬝ᵥ (A21 *ᵥ v0)) + 2 * (v2 ⬝ᵥ (A31 *ᵥ v0)) + 2 * (v2 ⬝ᵥ (A32 *ᵥ v1))
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, h00, h11, h22, h01, h02, h12]
  have c10 : blockMat X.1 1 0 = A21 := (S.coe_offBlock X (by decide)).symm
  have c20 : blockMat X.1 2 0 = A31 := (S.coe_offBlock X (by decide)).symm
  have c21 : blockMat X.1 2 1 = A32 := (S.coe_offBlock X (by decide)).symm
  rw [c10, c20, c21]
  ring

private lemma h01_lt : (0 : Fin 3) < 1 := by decide
private lemma h02_lt : (0 : Fin 3) < 2 := by decide
private lemma h12_lt : (1 : Fin 3) < 2 := by decide

private lemma quad_rank3_complete_sq (S : IshiSystem 3) (X : S.ambientSpace)
    (hx0 : S.diagVal X 0 ≠ 0)
    (ht22 : S.diagVal X 1 - (S.diagVal X 0)⁻¹ *
      S.blockInner h01_lt (S.offBlock X h01_lt) (S.offBlock X h01_lt) ≠ 0)
    (v : S.BlockIdx → ℝ) :
    let x11 := S.diagVal X 0
    let x22 := S.diagVal X 1
    let x33 := S.diagVal X 2
    let A21 := S.offBlock X h01_lt
    let A31 := S.offBlock X h02_lt
    let A32 := S.offBlock X h12_lt
    let xt22 := x22 - x11⁻¹ * S.blockInner h01_lt A21 A21
    let xt33 := x33 - x11⁻¹ * S.blockInner h02_lt A31 A31
    let At32 : S.space 2 1 h12_lt :=
      A32 - x11⁻¹ • ⟨A31.1 * A21.1ᵀ, S.v2 h01_lt h12_lt A31.2 A21.2⟩
    let xtt33 := xt33 - xt22⁻¹ * S.blockInner h12_lt At32 At32
    let v0 : Fin (S.n 0) → ℝ := fun a ↦ v ⟨0, a⟩
    let v1 : Fin (S.n 1) → ℝ := fun a ↦ v ⟨1, a⟩
    let v2 : Fin (S.n 2) → ℝ := fun a ↦ v ⟨2, a⟩
    let u0 := v0 + x11⁻¹ • (A21.1ᵀ *ᵥ v1 + A31.1ᵀ *ᵥ v2)
    let u1 := v1 + xt22⁻¹ • (At32.1ᵀ *ᵥ v2)
    v ⬝ᵥ X.1 *ᵥ v = x11 * (u0 ⬝ᵥ u0) + xt22 * (u1 ⬝ᵥ u1) + xtt33 * (v2 ⬝ᵥ v2) := by
  intro x11 x22 x33 A21 A31 A32 xt22 xt33 At32 xtt33 v0 v1 v2 u0 u1
  rw [quad_rank3_expand S X v]
  have h21_sq :
      (A21.1ᵀ *ᵥ v1) ⬝ᵥ (A21.1ᵀ *ᵥ v1) = S.blockInner h01_lt A21 A21 * (v1 ⬝ᵥ v1) := by
    rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec,
      S.mul_transpose_self_eq h01_lt A21, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_dotProduct, smul_eq_mul]
  have h31_sq :
      (A31.1ᵀ *ᵥ v2) ⬝ᵥ (A31.1ᵀ *ᵥ v2) = S.blockInner h02_lt A31 A31 * (v2 ⬝ᵥ v2) := by
    rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec,
      S.mul_transpose_self_eq h02_lt A31, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_dotProduct, smul_eq_mul]
  have h32_sq :
      (At32.1ᵀ *ᵥ v2) ⬝ᵥ (At32.1ᵀ *ᵥ v2) = S.blockInner h12_lt At32 At32 * (v2 ⬝ᵥ v2) := by
    rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec,
      S.mul_transpose_self_eq h12_lt At32, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_dotProduct, smul_eq_mul]
  have hcross1 : (A21.1ᵀ *ᵥ v1) ⬝ᵥ (A31.1ᵀ *ᵥ v2) = v2 ⬝ᵥ ((A31.1 * A21.1ᵀ) *ᵥ v1) := by
    rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hv0_21 : v0 ⬝ᵥ (A21.1ᵀ *ᵥ v1) = v1 ⬝ᵥ (A21.1 *ᵥ v0) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hv0_31 : v0 ⬝ᵥ (A31.1ᵀ *ᵥ v2) = v2 ⬝ᵥ (A31.1 *ᵥ v0) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hv1_32 : v1 ⬝ᵥ (At32.1ᵀ *ᵥ v2) =
      v2 ⬝ᵥ (A32.1 *ᵥ v1) - x11⁻¹ * (v2 ⬝ᵥ ((A31.1 * A21.1ᵀ) *ᵥ v1)) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    change v2 ⬝ᵥ ((A32.1 - x11⁻¹ • (A31.1 * A21.1ᵀ)) *ᵥ v1) = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hu0 : u0 ⬝ᵥ u0 = v0 ⬝ᵥ v0 + 2 * x11⁻¹ * (v1 ⬝ᵥ (A21.1 *ᵥ v0) + v2 ⬝ᵥ (A31.1 *ᵥ v0)) +
      (x11⁻¹) ^ 2 * (S.blockInner h01_lt A21 A21 * (v1 ⬝ᵥ v1) +
        S.blockInner h02_lt A31 A31 * (v2 ⬝ᵥ v2) + 2 * (v2 ⬝ᵥ ((A31.1 * A21.1ᵀ) *ᵥ v1))) := by
    dsimp only [u0]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (A21.1ᵀ *ᵥ v1) v0, dotProduct_comm (A31.1ᵀ *ᵥ v2) v0,
      dotProduct_comm (A31.1ᵀ *ᵥ v2) (A21.1ᵀ *ᵥ v1), h21_sq, h31_sq, hcross1, hv0_21, hv0_31]
    ring
  have hu1 : u1 ⬝ᵥ u1 = v1 ⬝ᵥ v1 +
      2 * xt22⁻¹ * (v2 ⬝ᵥ (A32.1 *ᵥ v1) - x11⁻¹ * (v2 ⬝ᵥ ((A31.1 * A21.1ᵀ) *ᵥ v1))) +
      (xt22⁻¹) ^ 2 * (S.blockInner h12_lt At32 At32 * (v2 ⬝ᵥ v2)) := by
    dsimp only [u1]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (At32.1ᵀ *ᵥ v2) v1, h32_sq, hv1_32]
    ring
  have hx22_eq : x22 = xt22 + x11⁻¹ * S.blockInner h01_lt A21 A21 := by
    dsimp only [xt22]; ring
  have hx11' : x11 ≠ 0 := hx0
  have ht22' : xt22 ≠ 0 := ht22
  change x11 * (v0 ⬝ᵥ v0) + x22 * (v1 ⬝ᵥ v1) + x33 * (v2 ⬝ᵥ v2) +
      2 * (v1 ⬝ᵥ (A21.1 *ᵥ v0)) + 2 * (v2 ⬝ᵥ (A31.1 *ᵥ v0)) + 2 * (v2 ⬝ᵥ (A32.1 *ᵥ v1)) =
      x11 * (u0 ⬝ᵥ u0) + xt22 * (u1 ⬝ᵥ u1) + xtt33 * (v2 ⬝ᵥ v2)
  rw [hu0, hu1]
  dsimp only [xtt33, xt33]
  rw [hx22_eq]
  field_simp [hx11', ht22']
  ring

/-- Exact Schur-complement characterization of positive definiteness in any rank-3 Ishi system. -/
theorem mem_cone_iff_rank3 (S : IshiSystem 3) (X : S.ambientSpace) :
    X ∈ S.cone ↔
      0 < S.diagVal X 0 ∧
      0 < S.diagVal X 0 * S.diagVal X 1 -
          S.blockInner (by decide : (0 : Fin 3) < 1)
            (S.offBlock X (by decide)) (S.offBlock X (by decide)) ∧
      0 < (S.diagVal X 0 * S.diagVal X 1 -
            S.blockInner (by decide : (0 : Fin 3) < 1)
              (S.offBlock X (by decide)) (S.offBlock X (by decide))) *
          (S.diagVal X 0 * S.diagVal X 2 -
            S.blockInner (by decide : (0 : Fin 3) < 2)
              (S.offBlock X (by decide)) (S.offBlock X (by decide))) -
          S.blockInner (by decide : (1 : Fin 3) < 2)
            (S.diagVal X 0 • S.offBlock X (by decide) -
              ⟨(S.offBlock X (by decide : (0 : Fin 3) < 2)).1 *
                  (S.offBlock X (by decide : (0 : Fin 3) < 1)).1ᵀ,
                S.v2 (by decide) (by decide) (S.offBlock X _).2 (S.offBlock X _).2⟩)
            (S.diagVal X 0 • S.offBlock X (by decide) -
              ⟨(S.offBlock X (by decide : (0 : Fin 3) < 2)).1 *
                  (S.offBlock X (by decide : (0 : Fin 3) < 1)).1ᵀ,
                S.v2 (by decide) (by decide) (S.offBlock X _).2 (S.offBlock X _).2⟩) := by
  set x11 := S.diagVal X 0
  set x22 := S.diagVal X 1
  set x33 := S.diagVal X 2
  set A21 := S.offBlock X (by decide : (0 : Fin 3) < 1)
  set A31 := S.offBlock X (by decide : (0 : Fin 3) < 2)
  set A32 := S.offBlock X (by decide : (1 : Fin 3) < 2)
  set B32 : S.space 2 1 (by decide) := ⟨A31.1 * A21.1ᵀ, S.v2 (by decide) (by decide) A31.2 A21.2⟩
  set P := x11 * x22 - S.blockInner (by decide) A21 A21
  set Q := x11 * x33 - S.blockInner (by decide) A31 A31
  set R := x11 • A32 - B32
  have hAt32_eq : ∀ hx0 : x11 ≠ 0,
      S.blockInner (by decide) (A32 - x11⁻¹ • B32) (A32 - x11⁻¹ • B32) =
        S.blockInner (by decide) R R / x11 ^ 2 := by
    intro hx0
    have hsm : R = x11 • (A32 - x11⁻¹ • B32) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hx0, one_smul]
    rw [hsm, S.blockInner_smul_left, S.blockInner_smul_right]
    field_simp [hx0]
  constructor
  · intro hX
    have hpd : X.1.PosDef := S.mem_cone_iff.mp hX
    have hx0 : 0 < x11 := by
      let e0 : S.BlockIdx → ℝ := Pi.single ⟨0, ⟨0, S.hn 0⟩⟩ 1
      have he0 : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h ⟨0, ⟨0, S.hn 0⟩⟩
      have hpos := hpd.dotProduct_mulVec_pos he0
      simpa [e0, x11, IshiSystem.diagVal_def, blockMat_apply, dotProduct, Matrix.mulVec,
        Pi.single_apply] using hpos
    have hP : 0 < P := by
      let w1 : Fin (S.n 1) → ℝ := Pi.single ⟨0, S.hn 1⟩ 1
      let w0 : Fin (S.n 0) → ℝ := (-x11⁻¹) • (A21.1ᵀ *ᵥ w1)
      let v : S.BlockIdx → ℝ := fun
        | ⟨0, a⟩ => w0 a
        | ⟨1, a⟩ => w1 a
        | ⟨2, _⟩ => 0
      have hv : v ≠ 0 := fun h ↦ by simpa [v, w1] using congrFun h ⟨1, ⟨0, S.hn 1⟩⟩
      have hpos := hpd.dotProduct_mulVec_pos hv
      rw [star_trivial, quad_rank3_expand S X v] at hpos
      have hw1 : w1 ⬝ᵥ w1 = 1 := by simp [w1, dotProduct, Pi.single_apply]
      have hA : (A21.1ᵀ *ᵥ w1) ⬝ᵥ (A21.1ᵀ *ᵥ w1) = S.blockInner (by decide) A21 A21 := by
        rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec,
          S.mul_transpose_self_eq (by decide) A21, Matrix.smul_mulVec, Matrix.one_mulVec,
          smul_dotProduct, smul_eq_mul, hw1, mul_one]
      have hcr : w1 ⬝ᵥ (A21.1 *ᵥ (A21.1ᵀ *ᵥ w1)) = S.blockInner (by decide) A21 A21 := by
        rw [Matrix.mulVec_mulVec, S.mul_transpose_self_eq (by decide) A21, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hw1, mul_one]
      have hval : x11 * (w0 ⬝ᵥ w0) + x22 * (w1 ⬝ᵥ w1) + 2 * (w1 ⬝ᵥ (A21.1 *ᵥ w0)) = P / x11 := by
        simp only [w0, smul_dotProduct, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul,
          hw1, hA, hcr]
        dsimp only [P]
        field_simp [hx0.ne']
        ring
      have hpos' : 0 < P / x11 := by
        have hv0 : (fun a ↦ v ⟨0, a⟩) = w0 := rfl
        have hv1 : (fun a ↦ v ⟨1, a⟩) = w1 := rfl
        have hv2 : (fun a ↦ v ⟨2, a⟩) = 0 := rfl
        rw [hv0, hv1, hv2] at hpos
        simp only [zero_dotProduct, dotProduct_zero, mul_zero, add_zero] at hpos
        change 0 < x11 * (w0 ⬝ᵥ w0) + x22 * (w1 ⬝ᵥ w1) + 2 * (w1 ⬝ᵥ (A21.1 *ᵥ w0)) at hpos
        rwa [hval] at hpos
      exact (div_pos_iff_of_pos_right hx0).mp hpos'
    have hxt22 : 0 < x22 - x11⁻¹ * S.blockInner (by decide) A21 A21 := by
      have : x22 - x11⁻¹ * S.blockInner (by decide) A21 A21 = P / x11 := by
        dsimp only [P]; field_simp [hx0.ne']
      rw [this]; exact div_pos hP hx0
    refine ⟨hx0, hP, ?_⟩
    let xt22 := x22 - x11⁻¹ * S.blockInner (by decide) A21 A21
    let At32 : S.space 2 1 (by decide) := A32 - x11⁻¹ • B32
    let w2 : Fin (S.n 2) → ℝ := Pi.single ⟨0, S.hn 2⟩ 1
    let w1 : Fin (S.n 1) → ℝ := (-xt22⁻¹) • (At32.1ᵀ *ᵥ w2)
    let w0 : Fin (S.n 0) → ℝ := (-x11⁻¹) • (A21.1ᵀ *ᵥ w1 + A31.1ᵀ *ᵥ w2)
    let v : S.BlockIdx → ℝ := fun
      | ⟨0, a⟩ => w0 a
      | ⟨1, a⟩ => w1 a
      | ⟨2, a⟩ => w2 a
    have hv : v ≠ 0 := fun h ↦ by simpa [v, w2] using congrFun h ⟨2, ⟨0, S.hn 2⟩⟩
    have hpos := hpd.dotProduct_mulVec_pos hv
    rw [star_trivial, quad_rank3_complete_sq S X hx0.ne' hxt22.ne' v] at hpos
    have hu0 : w0 + x11⁻¹ • (A21.1ᵀ *ᵥ w1 + A31.1ᵀ *ᵥ w2) = 0 := by
      dsimp only [w0]; rw [neg_smul, neg_add_cancel]
    have hu1 : w1 + xt22⁻¹ • (At32.1ᵀ *ᵥ w2) = 0 := by
      dsimp only [w1]; rw [neg_smul, neg_add_cancel]
    have hw2 : w2 ⬝ᵥ w2 = 1 := by simp [w2, dotProduct, Pi.single_apply]
    have hxtt : 0 < (x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
        xt22⁻¹ * S.blockInner (by decide) At32 At32 := by
      have h0 : (fun a ↦ v ⟨0, a⟩) = w0 := rfl
      have h1 : (fun a ↦ v ⟨1, a⟩) = w1 := rfl
      have h2 : (fun a ↦ v ⟨2, a⟩) = w2 := rfl
      change 0 < x11 *
          (((fun a ↦ v ⟨0, a⟩) + x11⁻¹ • (A21.1ᵀ *ᵥ (fun a ↦ v ⟨1, a⟩) +
              A31.1ᵀ *ᵥ (fun a ↦ v ⟨2, a⟩))) ⬝ᵥ
            ((fun a ↦ v ⟨0, a⟩) + x11⁻¹ • (A21.1ᵀ *ᵥ (fun a ↦ v ⟨1, a⟩) +
              A31.1ᵀ *ᵥ (fun a ↦ v ⟨2, a⟩)))) +
        xt22 *
          (((fun a ↦ v ⟨1, a⟩) + xt22⁻¹ • (At32.1ᵀ *ᵥ (fun a ↦ v ⟨2, a⟩))) ⬝ᵥ
            ((fun a ↦ v ⟨1, a⟩) + xt22⁻¹ • (At32.1ᵀ *ᵥ (fun a ↦ v ⟨2, a⟩)))) +
        ((x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
          xt22⁻¹ * S.blockInner (by decide) At32 At32) *
          ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ (fun a ↦ v ⟨2, a⟩)) at hpos
      rw [h0, h1, h2, hu0, hu1, zero_dotProduct, zero_dotProduct, mul_zero, zero_add, mul_zero,
        zero_add, hw2, mul_one] at hpos
      exact hpos
    have hnum :
        (x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
            xt22⁻¹ * S.blockInner (by decide) At32 At32 =
          (P * Q - S.blockInner (by decide) R R) / (x11 * P) := by
      rw [hAt32_eq hx0.ne']
      have hxt_eq : xt22 = P / x11 := by dsimp only [xt22, P]; field_simp [hx0.ne']
      have hQ_eq : x33 - x11⁻¹ * S.blockInner (by decide) A31 A31 = Q / x11 := by
        dsimp only [Q]; field_simp [hx0.ne']
      rw [hxt_eq, hQ_eq]
      field_simp [hx0.ne', hP.ne']
    rw [hnum] at hxtt
    exact (div_pos_iff_of_pos_right (mul_pos hx0 hP)).mp hxtt
  · rintro ⟨hx0, hP, hNum⟩
    rw [IshiSystem.mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (S.mem_ambientSpace_iff.mp X.2).1
    · have hxt22 : 0 < x22 - x11⁻¹ * S.blockInner (by decide) A21 A21 := by
        have : x22 - x11⁻¹ * S.blockInner (by decide) A21 A21 = P / x11 := by
          dsimp only [P]; field_simp [hx0.ne']
        rw [this]; exact div_pos hP hx0
      let xt22 := x22 - x11⁻¹ * S.blockInner (by decide) A21 A21
      let At32 : S.space 2 1 (by decide) := A32 - x11⁻¹ • B32
      have hxtt : 0 < (x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
          xt22⁻¹ * S.blockInner (by decide) At32 At32 := by
        have hnum :
            (x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
                xt22⁻¹ * S.blockInner (by decide) At32 At32 =
              (P * Q - S.blockInner (by decide) R R) / (x11 * P) := by
          rw [hAt32_eq hx0.ne']
          have hxt_eq : xt22 = P / x11 := by dsimp only [xt22, P]; field_simp [hx0.ne']
          have hQ_eq : x33 - x11⁻¹ * S.blockInner (by decide) A31 A31 = Q / x11 := by
            dsimp only [Q]; field_simp [hx0.ne']
          rw [hxt_eq, hQ_eq]
          field_simp [hx0.ne', hP.ne']
        rw [hnum]
        exact div_pos hNum (mul_pos hx0 hP)
      rw [star_trivial, quad_rank3_complete_sq S X hx0.ne' hxt22.ne' v]
      set v0 : Fin (S.n 0) → ℝ := fun a ↦ v ⟨0, a⟩
      set v1 : Fin (S.n 1) → ℝ := fun a ↦ v ⟨1, a⟩
      set v2 : Fin (S.n 2) → ℝ := fun a ↦ v ⟨2, a⟩
      set u0 := v0 + x11⁻¹ • (A21.1ᵀ *ᵥ v1 + A31.1ᵀ *ᵥ v2)
      set u1 := v1 + xt22⁻¹ • (At32.1ᵀ *ᵥ v2)
      have h0nn : 0 ≤ x11 * (u0 ⬝ᵥ u0) :=
        mul_nonneg hx0.le (by
          rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h1nn : 0 ≤ xt22 * (u1 ⬝ᵥ u1) :=
        mul_nonneg hxt22.le (by
          rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2nn : 0 ≤ ((x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
          xt22⁻¹ * S.blockInner (by decide) At32 At32) * (v2 ⬝ᵥ v2) :=
        mul_nonneg hxtt.le (by
          rw [dotProduct_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hge : 0 ≤ x11 * (u0 ⬝ᵥ u0) + xt22 * (u1 ⬝ᵥ u1) +
          ((x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
            xt22⁻¹ * S.blockInner (by decide) At32 At32) * (v2 ⬝ᵥ v2) := by linarith
      refine lt_of_le_of_ne hge (Ne.symm fun hzero ↦ hv ?_)
      have h2z : v2 ⬝ᵥ v2 = 0 := by
        have : ((x33 - x11⁻¹ * S.blockInner (by decide) A31 A31) -
            xt22⁻¹ * S.blockInner (by decide) At32 At32) * (v2 ⬝ᵥ v2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hxtt.ne'
      have hv2_0 : v2 = 0 := (sum_sq_eq_zero_iff v2).mp (by rwa [← dotProduct_self_eq_sum_sq])
      have h1z : u1 ⬝ᵥ u1 = 0 := by
        have : xt22 * (u1 ⬝ᵥ u1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hxt22.ne'
      have hu1_0 : u1 = 0 := (sum_sq_eq_zero_iff u1).mp (by rwa [← dotProduct_self_eq_sum_sq])
      have hv1_0 : v1 = 0 := by simpa [u1, hv2_0] using hu1_0
      have h0z : u0 ⬝ᵥ u0 = 0 := by
        have : x11 * (u0 ⬝ᵥ u0) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hx0.ne'
      have hu0_0 : u0 = 0 := (sum_sq_eq_zero_iff u0).mp (by rwa [← dotProduct_self_eq_sum_sq])
      have hv0_0 : v0 = 0 := by simpa [u0, hv1_0, hv2_0] using hu0_0
      ext ⟨k, a⟩
      fin_cases k
      · exact congrFun hv0_0 a
      · exact congrFun hv1_0 a
      · exact congrFun hv2_0 a

end Rank3PosDef

/-! ### Section 3: Explicit Rank-3 Lower-Triangular Cone Realization -/

section Prop43Part1

variable {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n)

/-- The linear map `y ↦ (F.rightMatrix y)ᵀ` from `ℝ^s` into `Mat(r, n; ℝ)`. -/
def rightMatT : (Fin s → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin n) ℝ where
  toFun y := (F.rightMatrix y)ᵀ
  map_add' y₁ y₂ := by simp [Matrix.transpose_add]
  map_smul' c y := by simp [Matrix.transpose_smul]

@[simp]
theorem rightMatT_apply (y : Fin s → ℝ) : rightMatT F y = (F.rightMatrix y)ᵀ := by rfl

/-- Injectivity of `rightMatT F` when `0 < r`. -/
theorem rightMatT_injective (hr : 0 < r) : Function.Injective (rightMatT F) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hmul : (F.rightMatrix y)ᵀ * F.rightMatrix y = 0 := by
    rw [← rightMatT_apply, hy, Matrix.zero_mul]
  rw [F.transpose_rightMatrix_mul_rightMatrix] at hmul
  have h0 : ∑ j, y j ^ 2 = 0 := by
    simpa using congrFun (congrFun hmul ⟨0, hr⟩) ⟨0, hr⟩
  exact (sum_sq_eq_zero_iff y).mp h0

/-- Block sizes `(n, r, 1)` for `rank3System`. -/
@[reducible, expose] def rank3BlockSizes (r n : ℕ) (i : Fin 3) : ℕ :=
  if i.1 == 0 then n else if i.1 == 1 then r else 1

/-- Off-diagonal subspaces for `rank3System F`. -/
@[expose] def rank3Space (k j : Fin 3) (_hjk : j < k) :
    Submodule ℝ (Matrix (Fin (rank3BlockSizes r n k)) (Fin (rank3BlockSizes r n j)) ℝ) :=
  match k, j with
  | ⟨1, _⟩, ⟨0, _⟩ => LinearMap.range (rightMatT F)
  | _, _ => ⊤

/-- The explicit rank-3 Ishi system associated to a Hurwitz sum-of-squares formula `F`
of size `(r, s, n)` with `r, s, n > 0`. -/
@[expose] def rank3System (hr : 0 < r) (_hs : 0 < s) (hn : 0 < n) : IshiSystem 3 where
  n := rank3BlockSizes r n
  hn i := by fin_cases i <;> simp [rank3BlockSizes, hn, hr]
  space := rank3Space F
  v1 := fun {i j k} hij hjk {_ _} _ _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact Submodule.mem_top
  v2 := fun {i j k} hij hjk {_ _} _ _ ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact Submodule.mem_top
  v3 := fun {j k} hjk {X} hX ↦ by
    fin_cases k <;> fin_cases j
    · exact absurd hjk (lt_irrefl _)
    · exact absurd hjk (by decide)
    · exact absurd hjk (by decide)
    · obtain ⟨y, rfl⟩ := hX
      refine ⟨∑ l, y l ^ 2, ?_⟩
      rw [rightMatT_apply, Matrix.transpose_transpose]
      exact F.transpose_rightMatrix_mul_rightMatrix y
    · exact absurd hjk (lt_irrefl _)
    · exact absurd hjk (by decide)
    · refine ⟨(X * Xᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩, ?_⟩
      ext a b; fin_cases a; fin_cases b; simp
    · refine ⟨(X * Xᵀ) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩, ?_⟩
      ext a b; fin_cases a; fin_cases b; simp
    · exact absurd hjk (lt_irrefl _)

/-- Structure constant `d₃₂ = r` for `rank3System F`. -/
theorem rank3System_dim_21 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (rank3System F hr hs hn).dim 2 1 (by decide) = r := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin r) ℝ)) = r
  rw [finrank_top, Module.finrank_matrix]
  simp

/-- Structure constant `d₂₁ = s` for `rank3System F`. -/
theorem rank3System_dim_10 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (rank3System F hr hs hn).dim 1 0 (by decide) = s := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (LinearMap.range (rightMatT F)) = s
  rw [← (LinearEquiv.ofInjective (rightMatT F) (rightMatT_injective F hr)).finrank_eq]
  simp

/-- Structure constant `d₃₁ = n` for `rank3System F`. -/
theorem rank3System_dim_20 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (rank3System F hr hs hn).dim 2 0 (by decide) = n := by
  rw [IshiSystem.dim_def]
  change Module.finrank ℝ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin n) ℝ)) = n
  rw [finrank_top, Module.finrank_matrix]
  simp

/-- For positive integers `r, s, n`, a rank-3 Ishi system with structure constants
`(d₃₂, d₂₁, d₃₁) = (r, s, n)` exists if and only if `(r, s, n)` is Hurwitz-admissible. -/
theorem exists_rank3_iff_isHurwitzAdmissible {r s n : ℕ} (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (∃ S : IshiSystem 3,
      S.dim 2 1 (by decide) = r ∧ S.dim 1 0 (by decide) = s ∧ S.dim 2 0 (by decide) = n) ↔
      HurwitzRadon.IsHurwitzAdmissible r s n := by
  constructor
  · rintro ⟨S, rfl, rfl, rfl⟩
    exact isHurwitzAdmissible_of_rank3 S
  · intro h
    obtain ⟨F⟩ := HurwitzRadon.isHurwitzAdmissible_iff.mp h
    exact ⟨rank3System F hr hs hn, rank3System_dim_21 F hr hs hn,
      rank3System_dim_10 F hr hs hn, rank3System_dim_20 F hr hs hn⟩

/-- Equivalence between existence of a rank-3 Ishi system with `(d₃₂, d₂₁, d₃₁) = (16, 16, 31)`
and Hurwitz admissibility of `(16, 16, 31)`. -/
theorem exists_rank3_16_16_31_iff :
    (∃ S : IshiSystem 3,
      S.dim 2 1 (by decide) = 16 ∧ S.dim 1 0 (by decide) = 16 ∧ S.dim 2 0 (by decide) = 31) ↔
      HurwitzRadon.IsHurwitzAdmissible 16 16 31 :=
  exists_rank3_iff_isHurwitzAdmissible (by decide) (by decide) (by decide)

/-- `(rank3System F hr hs hn).cone` is a homogeneous cone. -/
theorem isHomogeneousCone_rank3System (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    IsHomogeneousCone (rank3System F hr hs hn).cone :=
  (rank3System F hr hs hn).isHomogeneousCone_cone (by decide)

/-- `(rank3System F hr hs hn).cone` is an irreducible homogeneous cone. -/
theorem isIrreducibleHomogeneousCone_rank3System (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    IsIrreducibleHomogeneousCone (rank3System F hr hs hn).cone := by
  refine (rank3System F hr hs hn).isIrreducibleHomogeneousCone_of_pos_dim (by decide) ?_
  intro k j hjk
  fin_cases k <;> fin_cases j
  · exact absurd hjk (lt_irrefl _)
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)
  · change 0 < (rank3System F hr hs hn).dim 1 0 (by decide)
    rw [rank3System_dim_10]; exact hs
  · exact absurd hjk (lt_irrefl _)
  · exact absurd hjk (by decide)
  · change 0 < (rank3System F hr hs hn).dim 2 0 (by decide)
    rw [rank3System_dim_20]; exact hn
  · change 0 < (rank3System F hr hs hn).dim 2 1 (by decide)
    rw [rank3System_dim_21]; exact hr
  · exact absurd hjk (lt_irrefl _)

/-- Block-index equivalence `(rank3System F hr hs hn).BlockIdx ≃ Fin n ⊕ (Fin r ⊕ Fin 1)`. -/
def rank3BlockIdxEquiv (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (rank3System F hr hs hn).BlockIdx ≃ Fin n ⊕ (Fin r ⊕ Fin 1) where
  toFun
    | ⟨0, a⟩ => Sum.inl a
    | ⟨1, b⟩ => Sum.inr (Sum.inl b)
    | ⟨2, c⟩ => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl a => ⟨0, a⟩
    | Sum.inr (Sum.inl b) => ⟨1, b⟩
    | Sum.inr (Sum.inr c) => ⟨2, c⟩
  left_inv := fun ⟨k, a⟩ ↦ by fin_cases k <;> rfl
  right_inv := fun
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

/-- Coordinate isomorphism between `ℝ × ℝ × ℝ × ℝ^r × ℝ^s × ℝ^n` and
`(rank3System F hr hs hn).ambientSpace`. -/
noncomputable def rank3ParamEquiv (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      (rank3System F hr hs hn).ambientSpace :=
  let e10 : (Fin s → ℝ) ≃ₗ[ℝ] (rank3System F hr hs hn).space 1 0 (by decide) :=
    LinearEquiv.ofInjective (rightMatT F) (rightMatT_injective F hr)
  { toFun := fun ⟨x₁₁, x₂₂, x₃₃, x, y, z⟩ ↦
      (rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] fun {k j} hjk ↦
        match k, j, hjk with
        | ⟨1, _⟩, ⟨0, _⟩, _ => e10 y
        | ⟨2, _⟩, ⟨0, _⟩, _ =>
          ⟨Matrix.of fun _ a ↦ z a,
            (Submodule.mem_top : _ ∈ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin n) ℝ)))⟩
        | ⟨2, _⟩, ⟨1, _⟩, _ =>
          ⟨Matrix.of fun _ b ↦ x b,
            (Submodule.mem_top : _ ∈ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin r) ℝ)))⟩
    invFun := fun X ↦
      ((rank3System F hr hs hn).diagVal X 0,
        (rank3System F hr hs hn).diagVal X 1,
        (rank3System F hr hs hn).diagVal X 2,
        fun i ↦ ((rank3System F hr hs hn).offBlock X (by decide : (1 : Fin 3) < 2)).1
          ⟨0, Nat.zero_lt_one⟩ i,
        e10.symm ((rank3System F hr hs hn).offBlock X (by decide : (0 : Fin 3) < 1)),
        fun k ↦ ((rank3System F hr hs hn).offBlock X (by decide : (0 : Fin 3) < 2)).1
          ⟨0, Nat.zero_lt_one⟩ k)
    left_inv := fun ⟨x₁₁, x₂₂, x₃₃, x, y, z⟩ ↦ by
      simp only [IshiSystem.diagVal_mkAmbient, IshiSystem.offBlock_mkAmbient,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, LinearEquiv.symm_apply_apply]
      rfl
    right_inv := fun X ↦ by
      apply (rank3System F hr hs hn).ambientSpace_ext
      · intro i; fin_cases i <;> simp
      · intro k j hjk
        fin_cases k <;> fin_cases j
        · exact absurd hjk (lt_irrefl _)
        · exact absurd hjk (by decide)
        · exact absurd hjk (by decide)
        · rw [IshiSystem.offBlock_mkAmbient]
          exact e10.apply_symm_apply _
        · exact absurd hjk (lt_irrefl _)
        · exact absurd hjk (by decide)
        · rw [IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a b; fin_cases a; rfl
        · rw [IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a b; fin_cases a; rfl
        · exact absurd hjk (lt_irrefl _)
    map_add' := fun ⟨x₁₁, x₂₂, x₃₃, x, y, z⟩ ⟨x₁₁', x₂₂', x₃₃', x', y', z'⟩ ↦ by
      apply (rank3System F hr hs hn).ambientSpace_ext
      · intro i; fin_cases i <;> simp
      · intro k j hjk
        fin_cases k <;> fin_cases j
        · exact absurd hjk (lt_irrefl _)
        · exact absurd hjk (by decide)
        · exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          exact map_add e10 y y'
        · exact absurd hjk (lt_irrefl _)
        · exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a b; rfl
        · simp only [IshiSystem.offBlock_add, IshiSystem.offBlock_mkAmbient]
          apply Subtype.ext; ext a b; rfl
        · exact absurd hjk (lt_irrefl _)
    map_smul' := fun c ⟨x₁₁, x₂₂, x₃₃, x, y, z⟩ ↦ by
      apply (rank3System F hr hs hn).ambientSpace_ext
      · intro i; fin_cases i <;> simp
      · intro k j hjk
        fin_cases k <;> fin_cases j
        · exact absurd hjk (lt_irrefl _)
        · exact absurd hjk (by decide)
        · exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          exact map_smul e10 c y
        · exact absurd hjk (lt_irrefl _)
        · exact absurd hjk (by decide)
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          apply Subtype.ext; ext a b; rfl
        · simp only [IshiSystem.offBlock_smul, IshiSystem.offBlock_mkAmbient, RingHom.id_apply]
          apply Subtype.ext; ext a b; rfl
        · exact absurd hjk (lt_irrefl _) }

@[simp]
theorem rank3ParamEquiv_diagVal_0 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    (rank3System F hr hs hn).diagVal (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) 0 =
      x₁₁ := by
  change (rank3System F hr hs hn).diagVal ((rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] _)
      0 = x₁₁
  rw [IshiSystem.diagVal_mkAmbient]
  rfl

@[simp]
theorem rank3ParamEquiv_diagVal_1 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    (rank3System F hr hs hn).diagVal (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) 1 =
      x₂₂ := by
  change (rank3System F hr hs hn).diagVal ((rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] _)
      1 = x₂₂
  rw [IshiSystem.diagVal_mkAmbient]
  rfl

@[simp]
theorem rank3ParamEquiv_diagVal_2 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    (rank3System F hr hs hn).diagVal (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) 2 =
      x₃₃ := by
  change (rank3System F hr hs hn).diagVal ((rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] _)
      2 = x₃₃
  rw [IshiSystem.diagVal_mkAmbient]
  rfl

theorem rank3ParamEquiv_offBlock_10 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    ((rank3System F hr hs hn).offBlock
        (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) (by decide : (0 : Fin 3) < 1)).1 =
      (F.rightMatrix y)ᵀ := by
  change ((rank3System F hr hs hn).offBlock
      ((rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] _) (by decide : (0 : Fin 3) < 1)).1 = _
  rw [IshiSystem.offBlock_mkAmbient]
  rfl

theorem rank3ParamEquiv_offBlock_20 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    ((rank3System F hr hs hn).offBlock
        (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) (by decide : (0 : Fin 3) < 2)).1 =
      Matrix.of fun _ k ↦ z k := by
  change ((rank3System F hr hs hn).offBlock
      ((rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] _) (by decide : (0 : Fin 3) < 2)).1 = _
  rw [IshiSystem.offBlock_mkAmbient]
  rfl

theorem rank3ParamEquiv_offBlock_21 (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    ((rank3System F hr hs hn).offBlock
        (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) (by decide : (1 : Fin 3) < 2)).1 =
      Matrix.of fun _ i ↦ x i := by
  change ((rank3System F hr hs hn).offBlock
      ((rank3System F hr hs hn).mkAmbient ![x₁₁, x₂₂, x₃₃] _) (by decide : (1 : Fin 3) < 2)).1 = _
  rw [IshiSystem.offBlock_mkAmbient]
  rfl

/-- Explicit `fromBlocks` form of `rank3ParamEquiv` after reindexing by `rank3BlockIdxEquiv`. -/
theorem rank3ParamEquiv_reindex (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    Matrix.reindex (rank3BlockIdxEquiv F hr hs hn) (rank3BlockIdxEquiv F hr hs hn)
      (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)).1 =
    Matrix.fromBlocks
      (x₁₁ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Matrix.of fun a (j : Fin r ⊕ Fin 1) ↦ Sum.elim (F.rightMatrix y a) (fun _ ↦ z a) j)
      (Matrix.of fun (i : Fin r ⊕ Fin 1) a ↦ Sum.elim (fun b ↦ F.rightMatrix y a b) (fun _ ↦ z a) i)
      (Matrix.fromBlocks (x₂₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
        (Matrix.of fun i _ ↦ x i) (Matrix.of fun _ i ↦ x i)
        (x₃₃ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  let X := rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)
  have hd0 : (rank3System F hr hs hn).diagVal X 0 = x₁₁ :=
    rank3ParamEquiv_diagVal_0 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have hd1 : (rank3System F hr hs hn).diagVal X 1 = x₂₂ :=
    rank3ParamEquiv_diagVal_1 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have hd2 : (rank3System F hr hs hn).diagVal X 2 = x₃₃ :=
    rank3ParamEquiv_diagVal_2 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have h10 : ((rank3System F hr hs hn).offBlock X (by decide : (0 : Fin 3) < 1)).1 =
      (F.rightMatrix y)ᵀ :=
    rank3ParamEquiv_offBlock_10 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have h20 : ((rank3System F hr hs hn).offBlock X (by decide : (0 : Fin 3) < 2)).1 =
      Matrix.of fun _ a ↦ z a :=
    rank3ParamEquiv_offBlock_20 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have h21 : ((rank3System F hr hs hn).offBlock X (by decide : (1 : Fin 3) < 2)).1 =
      Matrix.of fun _ b ↦ x b :=
    rank3ParamEquiv_offBlock_21 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  ext i j
  rcases i with a | b | c <;> rcases j with a' | b' | c'
  · have hpt := congrFun (congrFun ((rank3System F hr hs hn).blockMat_diag_eq X 0) a) a'
    rw [hd0] at hpt
    exact (blockMat_apply X.1 0 0 a a').symm.trans hpt
  · have hpt := congrFun (congrFun ((rank3System F hr hs hn).blockMat_upper_eq X
      (by decide : (0 : Fin 3) < 1)) a) b'
    exact (blockMat_apply X.1 0 1 a b').symm.trans
      (hpt.trans (congrFun (congrFun (congrArg Matrix.transpose h10) a) b'))
  · have hpt := congrFun (congrFun ((rank3System F hr hs hn).blockMat_upper_eq X
      (by decide : (0 : Fin 3) < 2)) a) c'
    exact (blockMat_apply X.1 0 2 a c').symm.trans
      (hpt.trans (congrFun (congrFun (congrArg Matrix.transpose h20) a) c'))
  · rw [IshiSystem.coe_offBlock] at h10
    exact (blockMat_apply X.1 1 0 b a').symm.trans (congrFun (congrFun h10 b) a')
  · have hpt := congrFun (congrFun ((rank3System F hr hs hn).blockMat_diag_eq X 1) b) b'
    rw [hd1] at hpt
    exact (blockMat_apply X.1 1 1 b b').symm.trans hpt
  · have hpt := congrFun (congrFun ((rank3System F hr hs hn).blockMat_upper_eq X
      (by decide : (1 : Fin 3) < 2)) b) c'
    exact (blockMat_apply X.1 1 2 b c').symm.trans
      (hpt.trans (congrFun (congrFun (congrArg Matrix.transpose h21) b) c'))
  · rw [IshiSystem.coe_offBlock] at h20
    exact (blockMat_apply X.1 2 0 c a').symm.trans (congrFun (congrFun h20 c) a')
  · rw [IshiSystem.coe_offBlock] at h21
    exact (blockMat_apply X.1 2 1 c b').symm.trans (congrFun (congrFun h21 c) b')
  · have hpt := congrFun (congrFun ((rank3System F hr hs hn).blockMat_diag_eq X 2) c) c'
    rw [hd2] at hpt
    exact (blockMat_apply X.1 2 2 c c').symm.trans hpt

/-- Exact positivity criterion for `rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)`. -/
theorem rank3ParamEquiv_mem_cone_iff (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ) :
    rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z) ∈ (rank3System F hr hs hn).cone ↔
      0 < x₁₁ ∧
      0 < x₁₁ * x₂₂ - ∑ j, y j ^ 2 ∧
      0 < (x₁₁ * x₂₂ - ∑ j, y j ^ 2) * (x₁₁ * x₃₃ - ∑ k, z k ^ 2) -
          ∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 := by
  let S := rank3System F hr hs hn
  let X := rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)
  rw [mem_cone_iff_rank3 S X]
  have hd0 : S.diagVal X 0 = x₁₁ := rank3ParamEquiv_diagVal_0 F hr hs hn _ _ _ _ _ _
  have hd1 : S.diagVal X 1 = x₂₂ := rank3ParamEquiv_diagVal_1 F hr hs hn _ _ _ _ _ _
  have hd2 : S.diagVal X 2 = x₃₃ := rank3ParamEquiv_diagVal_2 F hr hs hn _ _ _ _ _ _
  have hb10 : S.blockInner h01_lt (S.offBlock X h01_lt) (S.offBlock X h01_lt) = ∑ j, y j ^ 2 := by
    let M10 : Matrix (Fin r) (Fin n) ℝ := (S.offBlock X h01_lt).1
    have hmul : M10 * M10ᵀ =
        S.blockInner h01_lt (S.offBlock X h01_lt) (S.offBlock X h01_lt) •
          (1 : Matrix (Fin r) (Fin r) ℝ) :=
      S.mul_transpose_self_eq h01_lt (S.offBlock X h01_lt)
    have hR : M10 = (F.rightMatrix y)ᵀ :=
      rank3ParamEquiv_offBlock_10 F hr hs hn _ _ _ _ _ _
    rw [hR, Matrix.transpose_transpose, F.transpose_rightMatrix_mul_rightMatrix] at hmul
    simpa using (congrFun (congrFun hmul ⟨0, hr⟩) ⟨0, hr⟩).symm
  have hb20 : S.blockInner h02_lt (S.offBlock X h02_lt) (S.offBlock X h02_lt) = ∑ k, z k ^ 2 := by
    let M20 : Matrix (Fin 1) (Fin n) ℝ := (S.offBlock X h02_lt).1
    have hsq : S.blockInner h02_lt (S.offBlock X h02_lt) (S.offBlock X h02_lt) =
        (∑ a : Fin 1, ∑ b : Fin n, (M20 a b) ^ 2) / (1 : ℕ) :=
      S.blockInner_self_eq_sum_sq h02_lt (S.offBlock X h02_lt)
    have hZ : M20 = Matrix.of fun _ k ↦ z k :=
      rank3ParamEquiv_offBlock_20 F hr hs hn _ _ _ _ _ _
    rw [hsq, hZ]
    simp [Matrix.of_apply]
  have hb21 : S.blockInner h12_lt
      (S.diagVal X 0 • S.offBlock X h12_lt -
        ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
          S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩)
      (S.diagVal X 0 • S.offBlock X h12_lt -
        ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
          S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩) =
      ∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 := by
    let M21 : Matrix (Fin 1) (Fin r) ℝ := (S.offBlock X h12_lt).1
    let M20 : Matrix (Fin 1) (Fin n) ℝ := (S.offBlock X h02_lt).1
    let M10 : Matrix (Fin r) (Fin n) ℝ := (S.offBlock X h01_lt).1
    have hsq : S.blockInner h12_lt
        (S.diagVal X 0 • S.offBlock X h12_lt -
          ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
            S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩)
        (S.diagVal X 0 • S.offBlock X h12_lt -
          ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
            S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩) =
        (∑ a : Fin 1, ∑ i : Fin r, ((S.diagVal X 0 • M21 - M20 * M10ᵀ) a i) ^ 2) / (1 : ℕ) :=
      S.blockInner_self_eq_sum_sq h12_lt _
    have hX21 : M21 = Matrix.of fun _ i ↦ x i :=
      rank3ParamEquiv_offBlock_21 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
    have hX20 : M20 = Matrix.of fun _ k ↦ z k :=
      rank3ParamEquiv_offBlock_20 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
    have hX10 : M10 = (F.rightMatrix y)ᵀ :=
      rank3ParamEquiv_offBlock_10 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
    rw [hsq, hd0, hX21, hX20, hX10, Matrix.transpose_transpose]
    simp only [Nat.cast_one, div_one, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : ((F.rightMatrix y)ᵀ *ᵥ z) i = ∑ k, z k * F.rightMatrix y k i := by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hm]
  rw [hb10, hb20, hb21, hd0, hd1, hd2]

/-- Coordinate formula for `(rank3System F hr hs hn).ambientInner`. -/
theorem rank3System_ambientInner_apply (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ x₁₁' x₂₂' x₃₃' : ℝ)
    (x x' : Fin r → ℝ) (y y' : Fin s → ℝ) (z z' : Fin n → ℝ) :
    (rank3System F hr hs hn).ambientInner
      (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z))
      (rank3ParamEquiv F hr hs hn (x₁₁', x₂₂', x₃₃', x', y', z')) =
    x₁₁ * x₁₁' + x₂₂ * x₂₂' + x₃₃ * x₃₃' +
      2 * (x ⬝ᵥ x') + 2 * (y ⬝ᵥ y') + 2 * (z ⬝ᵥ z') := by
  let S := rank3System F hr hs hn
  let X := rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)
  let X' := rank3ParamEquiv F hr hs hn (x₁₁', x₂₂', x₃₃', x', y', z')
  rw [S.ambientInner_apply, Fin.sum_univ_three]
  have h10_sq : ∀ w : Fin s → ℝ,
      S.blockInner h01_lt
        (S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, w, 0)) h01_lt)
        (S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, w, 0)) h01_lt) = w ⬝ᵥ w := by
    intro w
    let M10 : Matrix (Fin r) (Fin n) ℝ :=
      (S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, w, 0)) h01_lt).1
    have hmul : M10 * M10ᵀ =
        S.blockInner h01_lt
          (S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, w, 0)) h01_lt)
          (S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, w, 0)) h01_lt) •
            (1 : Matrix (Fin r) (Fin r) ℝ) :=
      S.mul_transpose_self_eq h01_lt
        (S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, w, 0)) h01_lt)
    have hR : M10 = (F.rightMatrix w)ᵀ :=
      rank3ParamEquiv_offBlock_10 F hr hs hn 0 0 0 0 w 0
    rw [hR, Matrix.transpose_transpose, F.transpose_rightMatrix_mul_rightMatrix] at hmul
    rw [dotProduct_self_eq_sum_sq]
    simpa using (congrFun (congrFun hmul ⟨0, hr⟩) ⟨0, hr⟩).symm
  have hb10 : S.blockInner h01_lt (S.offBlock X h01_lt) (S.offBlock X' h01_lt) = y ⬝ᵥ y' := by
    have hX10 : S.offBlock X h01_lt =
        S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, y, 0)) h01_lt := by
      apply Subtype.ext
      rw [rank3ParamEquiv_offBlock_10, rank3ParamEquiv_offBlock_10]
    have hX'10 : S.offBlock X' h01_lt =
        S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, y', 0)) h01_lt := by
      apply Subtype.ext
      rw [rank3ParamEquiv_offBlock_10, rank3ParamEquiv_offBlock_10]
    have hsum10 : S.offBlock (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, y + y', 0)) h01_lt =
        S.offBlock X h01_lt + S.offBlock X' h01_lt := by
      apply Subtype.ext
      change ((rank3System F hr hs hn).offBlock
          (rank3ParamEquiv F hr hs hn (0, 0, 0, 0, y + y', 0)) h01_lt).1 =
        ((rank3System F hr hs hn).offBlock X h01_lt).1 +
          ((rank3System F hr hs hn).offBlock X' h01_lt).1
      rw [rank3ParamEquiv_offBlock_10, rank3ParamEquiv_offBlock_10, rank3ParamEquiv_offBlock_10,
        map_add, Matrix.transpose_add]
      rfl
    have hpol := h10_sq (y + y')
    rw [hsum10, S.blockInner_add_left, S.blockInner_add_right, S.blockInner_add_right,
      S.blockInner_comm h01_lt (S.offBlock X' h01_lt),
      hX10, hX'10, h10_sq y, h10_sq y'] at hpol
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y' y] at hpol
    rw [hX10, hX'10]
    linarith
  have hb20 : S.blockInner (by decide : (0 : Fin 3) < 2)
      (S.offBlock X (by decide)) (S.offBlock X' (by decide)) = z ⬝ᵥ z' := by
    rw [S.blockInner_eq_sum_mul (by decide : (0 : Fin 3) < 2)]
    have h1 : (S.offBlock X (by decide : (0 : Fin 3) < 2)).1 = Matrix.of fun _ k ↦ z k :=
      rank3ParamEquiv_offBlock_20 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
    have h2 : (S.offBlock X' (by decide : (0 : Fin 3) < 2)).1 = Matrix.of fun _ k ↦ z' k :=
      rank3ParamEquiv_offBlock_20 F hr hs hn x₁₁' x₂₂' x₃₃' x' y' z'
    rw [h1, h2]
    change (∑ a : Fin 1, ∑ b : Fin n,
        Matrix.of (fun _ k ↦ z k) a b * Matrix.of (fun _ k ↦ z' k) a b) / (1 : ℕ) = _
    simp [dotProduct]
  have hb21 : S.blockInner (by decide : (1 : Fin 3) < 2)
      (S.offBlock X (by decide)) (S.offBlock X' (by decide)) = x ⬝ᵥ x' := by
    rw [S.blockInner_eq_sum_mul (by decide : (1 : Fin 3) < 2)]
    have h1 : (S.offBlock X (by decide : (1 : Fin 3) < 2)).1 = Matrix.of fun _ i ↦ x i :=
      rank3ParamEquiv_offBlock_21 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
    have h2 : (S.offBlock X' (by decide : (1 : Fin 3) < 2)).1 = Matrix.of fun _ i ↦ x' i :=
      rank3ParamEquiv_offBlock_21 F hr hs hn x₁₁' x₂₂' x₃₃' x' y' z'
    rw [h1, h2]
    change (∑ a : Fin 1, ∑ b : Fin r,
        Matrix.of (fun _ i ↦ x i) a b * Matrix.of (fun _ i ↦ x' i) a b) / (1 : ℕ) = _
    simp [dotProduct]
  have hoff : ∑ p : IshiSystem.OffDiagIdx 3,
      S.blockInner p.2 (S.offBlock X p.2) (S.offBlock X' p.2) =
      S.blockInner (by decide : (0 : Fin 3) < 1)
        (S.offBlock X (by decide)) (S.offBlock X' (by decide)) +
      S.blockInner (by decide : (0 : Fin 3) < 2)
        (S.offBlock X (by decide)) (S.offBlock X' (by decide)) +
      S.blockInner (by decide : (1 : Fin 3) < 2)
        (S.offBlock X (by decide)) (S.offBlock X' (by decide)) := by
    let s3 : Finset (IshiSystem.OffDiagIdx 3) :=
      {⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩}
    have hs3 : Finset.univ = s3 := by
      ext ⟨⟨k, j⟩, hjk⟩
      simp only [Finset.mem_univ, true_iff, s3, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, Prod.mk.injEq]
      fin_cases k <;> fin_cases j <;> first | exact absurd hjk (by decide) | simp
    rw [hs3]
    simp [s3, add_assoc]
  rw [hoff, hb10, hb20, hb21]
  have hd0 := rank3ParamEquiv_diagVal_0 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have hd1 := rank3ParamEquiv_diagVal_1 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have hd2 := rank3ParamEquiv_diagVal_2 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
  have hd0' := rank3ParamEquiv_diagVal_0 F hr hs hn x₁₁' x₂₂' x₃₃' x' y' z'
  have hd1' := rank3ParamEquiv_diagVal_1 F hr hs hn x₁₁' x₂₂' x₃₃' x' y' z'
  have hd2' := rank3ParamEquiv_diagVal_2 F hr hs hn x₁₁' x₂₂' x₃₃' x' y' z'
  change S.diagVal X 0 * S.diagVal X' 0 + S.diagVal X 1 * S.diagVal X' 1 +
      S.diagVal X 2 * S.diagVal X' 2 + 2 * (y ⬝ᵥ y' + z ⬝ᵥ z' + x ⬝ᵥ x') = _
  rw [hd0, hd1, hd2, hd0', hd1', hd2']
  ring

/-- Exact determinant formula for `X ∈ (rank3System F hr hs hn).cone`. -/
theorem rank3System_det (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ : ℝ) (x : Fin r → ℝ) (y : Fin s → ℝ) (z : Fin n → ℝ)
    (hX : rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z) ∈ (rank3System F hr hs hn).cone) :
    Matrix.det (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)).1 =
      x₁₁ ^ ((n : ℤ) - r - 1) * (x₁₁ * x₂₂ - ∑ j, y j ^ 2) ^ (r - 1) *
        ((x₁₁ * x₂₂ - ∑ j, y j ^ 2) * (x₁₁ * x₃₃ - ∑ k, z k ^ 2) -
          ∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2) := by
  obtain ⟨hx0, hP, _⟩ := (rank3ParamEquiv_mem_cone_iff F hr hs hn _ _ _ _ _ _).mp hX
  rw [← Matrix.det_reindex_self (rank3BlockIdxEquiv F hr hs hn),
    rank3ParamEquiv_reindex F hr hs hn]
  let A : Matrix (Fin n) (Fin n) ℝ := x₁₁ • 1
  let _ : Invertible A := ⟨x₁₁⁻¹ • 1, by simp [A, hx0.ne'], by simp [A, hx0.ne']⟩
  have hinvA : ⅟A = x₁₁⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
  rw [Matrix.det_fromBlocks₁₁]
  set xt22 := x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2
  set xt33 := x₃₃ - x₁₁⁻¹ * ∑ k, z k ^ 2
  set xt : Fin r → ℝ := x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z)
  have hS1 : Matrix.fromBlocks (x₂₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
        (Matrix.of fun i _ ↦ x i) (Matrix.of fun _ i ↦ x i)
        (x₃₃ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
      (Matrix.of fun (i : Fin r ⊕ Fin 1) a ↦
        Sum.elim (fun b ↦ F.rightMatrix y a b) (fun _ ↦ z a) i) * ⅟A *
        (Matrix.of fun a (j : Fin r ⊕ Fin 1) ↦ Sum.elim (F.rightMatrix y a) (fun _ ↦ z a) j) =
      Matrix.fromBlocks (xt22 • (1 : Matrix (Fin r) (Fin r) ℝ))
        (Matrix.of fun i _ ↦ xt i) (Matrix.of fun _ i ↦ xt i)
        (xt33 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hinvA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hR := congrFun (congrFun (F.transpose_rightMatrix_mul_rightMatrix y) i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, smul_eq_mul, xt22]
      have hmul : ∑ k : Fin n, F.rightMatrix y k i * F.rightMatrix y k j =
          ((F.rightMatrix y)ᵀ * F.rightMatrix y) i j := rfl
      rw [hmul, hR]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, xt,
        Pi.sub_apply, Pi.smul_apply]
      have hm : ((F.rightMatrix y)ᵀ *ᵥ z) i = ∑ k, F.rightMatrix y k i * z k := rfl
      rw [hm]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.mul_apply, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, smul_eq_mul, xt,
        Pi.sub_apply, Pi.smul_apply]
      have hm : ((F.rightMatrix y)ᵀ *ᵥ z) j = ∑ k, z k * F.rightMatrix y k j := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hm]
    · fin_cases i; fin_cases j
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.mul_apply, xt33, sq]
  rw [hS1]
  have hxt22 : xt22 ≠ 0 := by
    have : xt22 = (x₁₁ * x₂₂ - ∑ j, y j ^ 2) / x₁₁ := by dsimp [xt22]; field_simp [hx0.ne']
    rw [this]; exact div_ne_zero hP.ne' hx0.ne'
  let B : Matrix (Fin r) (Fin r) ℝ := xt22 • 1
  let _ : Invertible B := ⟨xt22⁻¹ • 1, by simp [B, hxt22], by simp [B, hxt22]⟩
  have hinvB : ⅟B = xt22⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := rfl
  rw [Matrix.det_fromBlocks₁₁]
  have hdetA : A.det = x₁₁ ^ n := by simp [A]
  have hdetB : B.det = xt22 ^ r := by simp [B]
  have hdet1 : (xt33 • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
      (Matrix.of fun (_ : Fin 1) i ↦ xt i) * ⅟B * (Matrix.of fun i (_ : Fin 1) ↦ xt i)).det =
      xt33 - xt22⁻¹ * ∑ i, xt i ^ 2 := by
    rw [Matrix.det_fin_one, hinvB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp [Matrix.mul_apply, sq]
  rw [hdetA, hdetB, hdet1]
  have hxt_sq : ∑ i, xt i ^ 2 =
      (∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2) / x₁₁ ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [xt]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hx0.ne']
  rw [hxt_sq]
  have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  have hzpow : x₁₁ ^ ((n : ℤ) - r - 1) = (x₁₁ ^ n) / (x₁₁ ^ r * x₁₁) := by
    rw [sub_sub, zpow_sub₀ hx0.ne', zpow_add₀ hx0.ne', zpow_natCast, zpow_natCast, zpow_one]
  rw [hzpow]
  have hxt22_eq : xt22 = (x₁₁ * x₂₂ - ∑ j, y j ^ 2) / x₁₁ := by
    dsimp only [xt22]; field_simp [hx0.ne']
  have hxt33_eq : xt33 = (x₁₁ * x₃₃ - ∑ k, z k ^ 2) / x₁₁ := by
    dsimp only [xt33]; field_simp [hx0.ne']
  rw [hxt22_eq, hxt33_eq]
  have hPpow : (x₁₁ * x₂₂ - ∑ j, y j ^ 2) ^ r =
      (x₁₁ * x₂₂ - ∑ j, y j ^ 2) ^ (r - 1) * (x₁₁ * x₂₂ - ∑ j, y j ^ 2) := by
    conv_lhs => rw [hr1, pow_succ]
  rw [div_pow, hPpow]
  field_simp [hx0.ne', hP.ne']

end Prop43Part1

/-! ### Section 4: Canonical Isometric Isomorphism for Any Rank-3 Ishi System -/

section CanonicalIso

/-- The canonical coordinate isomorphism from any rank-3 Ishi system `S` with positive structure
constants `(r, s, n)` to the explicit model `rank3System (sumOfSquaresOfRank3 S)`. -/
noncomputable def rank3CanonEquiv (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) :
    S.ambientSpace ≃ₗ[ℝ] (rank3System (sumOfSquaresOfRank3 S) hr hs hn).ambientSpace :=
  let eS : S.ambientSpace ≃ₗ[ℝ]
      (ℝ × ℝ × ℝ ×
        (Fin (S.dim 2 1 (by decide)) → ℝ) ×
        (Fin (S.dim 1 0 (by decide)) → ℝ) ×
        (Fin (S.dim 2 0 (by decide)) → ℝ)) :=
    { toFun := fun X ↦
        (S.diagVal X 0, S.diagVal X 1, S.diagVal X 2,
          (S.offBasis (by decide : (1 : Fin 3) < 2)).equivFun (S.offBlock X (by decide)),
          (S.offBasis (by decide : (0 : Fin 3) < 1)).equivFun (S.offBlock X (by decide)),
          (S.offBasis (by decide : (0 : Fin 3) < 2)).equivFun (S.offBlock X (by decide)))
      invFun := fun ⟨x₁₁, x₂₂, x₃₃, x, y, z⟩ ↦
        S.mkAmbient ![x₁₁, x₂₂, x₃₃] fun {k j} hjk ↦
          match k, j, hjk with
          | ⟨1, _⟩, ⟨0, _⟩, _ => (S.offBasis (by decide : (0 : Fin 3) < 1)).equivFun.symm y
          | ⟨2, _⟩, ⟨0, _⟩, _ => (S.offBasis (by decide : (0 : Fin 3) < 2)).equivFun.symm z
          | ⟨2, _⟩, ⟨1, _⟩, _ => (S.offBasis (by decide : (1 : Fin 3) < 2)).equivFun.symm x
      left_inv := fun X ↦ by
        apply S.ambientSpace_ext
        · intro i; fin_cases i <;> simp
        · intro k j hjk
          fin_cases k <;> fin_cases j
          · exact absurd hjk (lt_irrefl _)
          · exact absurd hjk (by decide)
          · exact absurd hjk (by decide)
          · simp
          · exact absurd hjk (lt_irrefl _)
          · exact absurd hjk (by decide)
          · simp
          · simp
          · exact absurd hjk (lt_irrefl _)
      right_inv := fun ⟨x₁₁, x₂₂, x₃₃, x, y, z⟩ ↦ by
        simp only [S.diagVal_mkAmbient, S.offBlock_mkAmbient, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          LinearEquiv.apply_symm_apply]
      map_add' := fun X Y ↦ by simp [map_add]
      map_smul' := fun c X ↦ by simp [map_smul] }
  eS.trans (rank3ParamEquiv (sumOfSquaresOfRank3 S) hr hs hn)

/-- `rank3CanonEquiv S` pulls back the model `ambientInner` to `S.ambientInner`. -/
theorem rank3CanonEquiv_ambientInner (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) (X Y : S.ambientSpace) :
    (rank3System (sumOfSquaresOfRank3 S) hr hs hn).ambientInner
        (rank3CanonEquiv S hr hs hn X) (rank3CanonEquiv S hr hs hn Y) =
      S.ambientInner X Y := by
  change (rank3System (sumOfSquaresOfRank3 S) hr hs hn).ambientInner
      (rank3ParamEquiv (sumOfSquaresOfRank3 S) hr hs hn
        (S.diagVal X 0, S.diagVal X 1, S.diagVal X 2,
          (S.offBasis h12_lt).equivFun (S.offBlock X h12_lt),
          (S.offBasis h01_lt).equivFun (S.offBlock X h01_lt),
          (S.offBasis h02_lt).equivFun (S.offBlock X h02_lt)))
      (rank3ParamEquiv (sumOfSquaresOfRank3 S) hr hs hn
        (S.diagVal Y 0, S.diagVal Y 1, S.diagVal Y 2,
          (S.offBasis h12_lt).equivFun (S.offBlock Y h12_lt),
          (S.offBasis h01_lt).equivFun (S.offBlock Y h01_lt),
          (S.offBasis h02_lt).equivFun (S.offBlock Y h02_lt))) = S.ambientInner X Y
  rw [rank3System_ambientInner_apply, S.ambientInner_apply, Fin.sum_univ_three]
  have hoff : ∑ p : IshiSystem.OffDiagIdx 3,
      S.blockInner p.2 (S.offBlock X p.2) (S.offBlock Y p.2) =
      S.blockInner h01_lt (S.offBlock X h01_lt) (S.offBlock Y h01_lt) +
      S.blockInner h02_lt (S.offBlock X h02_lt) (S.offBlock Y h02_lt) +
      S.blockInner h12_lt (S.offBlock X h12_lt) (S.offBlock Y h12_lt) := by
    let s3 : Finset (IshiSystem.OffDiagIdx 3) :=
      {⟨(1, 0), h01_lt⟩, ⟨(2, 0), h02_lt⟩, ⟨(2, 1), h12_lt⟩}
    have hs3 : Finset.univ = s3 := by
      ext ⟨⟨k, j⟩, hjk⟩
      simp only [Finset.mem_univ, true_iff, s3, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, Prod.mk.injEq]
      fin_cases k <;> fin_cases j <;> first | exact absurd hjk (by decide) | simp
    rw [hs3]; simp [s3, add_assoc]
  rw [hoff, S.blockInner_eq_sum_repr h01_lt, S.blockInner_eq_sum_repr h02_lt,
    S.blockInner_eq_sum_repr h12_lt]
  simp only [dotProduct, Module.Basis.equivFun_apply]
  ring

/-- `rank3CanonEquiv S` maps `S.cone` onto
`(rank3System (sumOfSquaresOfRank3 S) hr hs hn).cone`. -/
theorem rank3CanonEquiv_mem_cone_iff (S : IshiSystem 3)
    (hr : 0 < S.dim 2 1 (by decide)) (hs : 0 < S.dim 1 0 (by decide))
    (hn : 0 < S.dim 2 0 (by decide)) (X : S.ambientSpace) :
    rank3CanonEquiv S hr hs hn X ∈ (rank3System (sumOfSquaresOfRank3 S) hr hs hn).cone ↔
      X ∈ S.cone := by
  let F := sumOfSquaresOfRank3 S
  let x := (S.offBasis h12_lt).equivFun (S.offBlock X h12_lt)
  let y := (S.offBasis h01_lt).equivFun (S.offBlock X h01_lt)
  let z := (S.offBasis h02_lt).equivFun (S.offBlock X h02_lt)
  change rank3ParamEquiv F hr hs hn (S.diagVal X 0, S.diagVal X 1, S.diagVal X 2, x, y, z) ∈
      (rank3System F hr hs hn).cone ↔ X ∈ S.cone
  rw [rank3ParamEquiv_mem_cone_iff, mem_cone_iff_rank3 S X]
  have hy : ∑ j, y j ^ 2 = S.blockInner h01_lt (S.offBlock X h01_lt) (S.offBlock X h01_lt) := by
    rw [S.blockInner_self_eq_sum_repr_sq h01_lt]; rfl
  have hz : ∑ k, z k ^ 2 = S.blockInner h02_lt (S.offBlock X h02_lt) (S.offBlock X h02_lt) := by
    rw [S.blockInner_self_eq_sum_repr_sq h02_lt]; rfl
  have hprod : (S.offBasis h12_lt).equivFun
      ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
        S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩ =
      (F.rightMatrix y)ᵀ *ᵥ z := by
    ext i
    have h1 : (S.offBasis h12_lt).equivFun
        ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
          S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩ i =
        S.blockInner h12_lt (S.offBasis h12_lt i)
          ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
            S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩ := by
      rw [S.blockInner_eq_sum_repr h12_lt]
      simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [h1, ← S.blockInner_mul_left h01_lt h12_lt
      (S.offBasis h12_lt i) (S.offBlock X h01_lt) (S.offBlock X h02_lt),
      S.blockInner_eq_sum_repr h02_lt]
    have hbasis : (S.offBasis h12_lt).equivFun.symm (Pi.single i 1) = S.offBasis h12_lt i := by
      apply (S.offBasis h12_lt).equivFun.injective
      ext j
      rw [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self]
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hy' : (S.offBasis h01_lt).equivFun.symm y = S.offBlock X h01_lt :=
      (S.offBasis h01_lt).equivFun.symm_apply_apply _
    have hbil : F.bilin (Pi.single i 1) y =
        (S.offBasis h02_lt).equivFun
          ⟨(S.offBasis h12_lt i).1 * (S.offBlock X h01_lt).1,
            S.v1 h01_lt h12_lt (S.offBasis h12_lt i).2 (S.offBlock X h01_lt).2⟩ := by
      rw [sumOfSquaresOfRank3_bilin_apply, hbasis, hy']
    have hright : ((F.rightMatrix y)ᵀ *ᵥ z) i = (F.bilin (Pi.single i 1) y) ⬝ᵥ z := by
      rw [← F.rightMatrix_mulVec, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      rfl
    rw [hright, hbil]
    rfl
  have hR : ∑ i, (S.diagVal X 0 * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2 =
      S.blockInner h12_lt
        (S.diagVal X 0 • S.offBlock X h12_lt -
          ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
            S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩)
        (S.diagVal X 0 • S.offBlock X h12_lt -
          ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
            S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩) := by
    rw [S.blockInner_self_eq_sum_repr_sq h12_lt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (S.offBasis h12_lt).repr
        (S.diagVal X 0 • S.offBlock X h12_lt -
          ⟨(S.offBlock X h02_lt).1 * (S.offBlock X h01_lt).1ᵀ,
            S.v2 h01_lt h12_lt (S.offBlock X h02_lt).2 (S.offBlock X h01_lt).2⟩) i =
        S.diagVal X 0 * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i := by
      have hsub := congrFun hprod i
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      simpa [x, Module.Basis.equivFun_apply] using congrArg (S.diagVal X 0 * x i - ·) hsub
    rw [hi]
  rw [hy, hz, hR]

end CanonicalIso

end Papers.arxiv_2405_09089
