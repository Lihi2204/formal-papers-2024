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

public import Papers.arxiv_2405_09089.RankThreeCone

/-!
# Dual Realization, Mutual Duality, and the `(3, 5, 7)` Rank-3 Cone Example

This module formalizes Proposition 4.3(2)–(3) and the explicit `(3, 5, 7)` rank-3 cone pair in
Section 4 of Hideto Nakashima (arXiv:2405.09089v1), proved under standard Lean axioms:

## Main declarations

- `rank3DualCone`, `rank3DualGroup`, `rank3DualRho`, `rank3DualRho_transitive`,
  `isHomogeneousCone_rank3DualCone`, `rank3DualCone_det`: explicit upper-triangular dual cone
  realization, transitive group action, homogeneity, and exact determinant formula.
- `rank3Coupling`, `rank3Coupling_cholesky_eq`, `mem_rank3DualCone_iff_coupling_pos`,
  `mem_rank3Cone_iff_coupling_pos`, `dualCone_rank3System_eq`: Nakashima's block-Cholesky coupling
  identity and mutual duality between `(rank3System F).cone` and `rank3DualCone F`.
- `formula357`, `leftMat357`, `rightMat357`, `cone357System`, `cone357DualCone`: explicit
  `(3, 5, 7)` sum-of-squares composition, `7 × 5` and `7 × 3` matrices `L(x)` and `R(y)`, and
  `11 × 11` / `13 × 13` mutually dual homogeneous cones.

## Source correspondence

- `note_deg.tex`:
  - Proposition `\label{prop:cone-rsn}`(2), `\label{eq:dual-cone-rsn}` (lines 756–793):
    `rank3DualCone`, `rank3DualGroup`, `rank3DualRho`, `rank3DualRho_transitive`,
    `isHomogeneousCone_rank3DualCone`, `rank3DualCone_det`.
  - Proposition `\label{prop:cone-rsn}`(3) (lines 794–806, proof lines 863–987):
    `rank3Coupling`, `rank3Coupling_cholesky_eq`, `mem_rank3DualCone_iff_coupling_pos`,
    `mem_rank3Cone_iff_coupling_pos`, `dualCone_rank3System_eq`.
  - Remark at lines 999–1101: `formula357`, `leftMat357`, `rightMat357`, `formula357_leftMatrix`,
    `formula357_rightMatrix`, `cone357System`, `cone357DualCone`, `cone357_dims`,
    `dualCone_cone357System_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Upper-Triangular Dual Cone Realization -/

section Prop43Part2

variable {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n)

/-- Swapping the two input spaces of a Hurwitz sum-of-squares formula `F`. -/
def swapFormula : HurwitzRadon.SumOfSquaresFormula s r n where
  bilin := F.bilin.flip
  sum_sq y x := by rw [mul_comm, LinearMap.flip_apply, F.sum_sq]

@[simp]
theorem swapFormula_rightMatrix (x : Fin r → ℝ) :
    (swapFormula F).rightMatrix x = F.leftMatrix x := by
  ext k j
  have h := congrFun ((swapFormula F).rightMatrix_mulVec x (Pi.single j 1)) k
  have h' := congrFun (F.leftMatrix_mulVec x (Pi.single j 1)) k
  have hbil : (swapFormula F).bilin (Pi.single j 1) x = F.bilin x (Pi.single j 1) := rfl
  rw [hbil, ← h'] at h
  simpa [Matrix.mulVec_single] using h

@[simp]
theorem swapFormula_leftMatrix (y : Fin s → ℝ) :
    (swapFormula F).leftMatrix y = F.rightMatrix y := by
  ext k i
  have h := congrFun ((swapFormula F).leftMatrix_mulVec y (Pi.single i 1)) k
  have h' := congrFun (F.rightMatrix_mulVec y (Pi.single i 1)) k
  have hbil : (swapFormula F).bilin y (Pi.single i 1) = F.bilin (Pi.single i 1) y := rfl
  rw [hbil, ← h'] at h
  simpa [Matrix.mulVec_single] using h

/-- The reversed lower-triangular rank-3 Ishi system `(s, r, n)` with block sizes `(n, s, 1)`. -/
abbrev rank3DualSystem (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) : IshiSystem 3 :=
  rank3System (swapFormula F) hs hr hn

private lemma fin3_ind {motive : Fin 3 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (i : Fin 3) : motive i := by
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma fin1_eq {m : ℕ} (hm : m = 1) (a b : Fin m) : a = b := by
  subst hm
  exact Subsingleton.elim a b

/-- Block sizes `(1, s, n)` for the upper-triangular dual realization. -/
@[reducible, expose] def dualBlockSizes (s n : ℕ) (i : Fin 3) : ℕ :=
  if i.1 == 0 then 1 else if i.1 == 1 then s else n

/-- Block-matrix index type for the upper-triangular dual realization with block sizes
`(1, s, n)`. -/
abbrev DualBlockIdx (s n : ℕ) : Type :=
  Σ i : Fin 3, Fin (dualBlockSizes s n i)

/-- Block-reversal permutation between `DualBlockIdx s n` and
`(rank3DualSystem F hr hs hn).BlockIdx`. -/
def revBlockEquiv (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    DualBlockIdx s n ≃ (rank3DualSystem F hr hs hn).BlockIdx where
  toFun
    | ⟨0, a⟩ => ⟨2, a⟩
    | ⟨1, b⟩ => ⟨1, b⟩
    | ⟨2, c⟩ => ⟨0, c⟩
  invFun
    | ⟨0, c⟩ => ⟨2, c⟩
    | ⟨1, b⟩ => ⟨1, b⟩
    | ⟨2, a⟩ => ⟨0, a⟩
  left_inv := fun ⟨k, a⟩ ↦ by fin_cases k <;> rfl
  right_inv := fun ⟨k, a⟩ ↦ by fin_cases k <;> rfl

private def mkRank3DualMatFun (p : ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ)) :
    Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ :=
  fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => p.1
    | ⟨0, _⟩, ⟨1, b⟩ => p.2.2.2.2.1 b
    | ⟨0, _⟩, ⟨2, c⟩ => p.2.2.2.2.2 c
    | ⟨1, a⟩, ⟨0, _⟩ => p.2.2.2.2.1 a
    | ⟨1, a⟩, ⟨1, b⟩ => if a = b then p.2.1 else 0
    | ⟨1, a⟩, ⟨2, c⟩ => F.leftMatrix p.2.2.2.1 c a
    | ⟨2, a⟩, ⟨0, _⟩ => p.2.2.2.2.2 a
    | ⟨2, a⟩, ⟨1, b⟩ => F.leftMatrix p.2.2.2.1 a b
    | ⟨2, a⟩, ⟨2, c⟩ => if a = c then p.2.2.1 else 0

/-- Construct the symmetric upper-triangular block matrix `Ξ` from `(ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)`. -/
def mkRank3DualMat :
    (ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ)) →ₗ[ℝ]
      Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ where
  toFun := mkRank3DualMatFun F
  map_add' p q := by
    ext ⟨i, a⟩ ⟨j, b⟩
    cases i using fin3_ind <;> cases j using fin3_ind
    all_goals
      simp only [Matrix.add_apply, mkRank3DualMatFun, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, map_add]
    all_goals (by_cases hab : a = b <;> simp [hab])
  map_smul' c p := by
    ext ⟨i, a⟩ ⟨j, b⟩
    cases i using fin3_ind <;> cases j using fin3_ind
    all_goals
      simp only [Matrix.smul_apply, mkRank3DualMatFun, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
    all_goals (by_cases hab : a = b <;> simp [hab])

@[simp]
theorem mkRank3DualMat_apply (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η : Fin s → ℝ) (ζ : Fin n → ℝ)
    (i j : DualBlockIdx s n) :
    mkRank3DualMat F (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => ξ₁₁
      | ⟨0, _⟩, ⟨1, b⟩ => η b
      | ⟨0, _⟩, ⟨2, c⟩ => ζ c
      | ⟨1, a⟩, ⟨0, _⟩ => η a
      | ⟨1, a⟩, ⟨1, b⟩ => if a = b then ξ₂₂ else 0
      | ⟨1, a⟩, ⟨2, c⟩ => F.leftMatrix ξ c a
      | ⟨2, a⟩, ⟨0, _⟩ => ζ a
      | ⟨2, a⟩, ⟨1, b⟩ => F.leftMatrix ξ a b
      | ⟨2, a⟩, ⟨2, c⟩ => if a = c then ξ₃₃ else 0 := by
  rcases i with ⟨⟨_ | _ | _ | i, hi⟩, a⟩ <;> rcases j with ⟨⟨_ | _ | _ | j, hj⟩, b⟩ <;>
    try (exfalso; omega)
  all_goals rfl

/-- Reindexing `mkRank3DualMat` by `revBlockEquiv` produces the corresponding matrix of
`rank3DualSystem F hr hs hn`. -/
theorem reindex_mkRank3DualMat (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η : Fin s → ℝ) (ζ : Fin n → ℝ) :
    Matrix.reindex (revBlockEquiv F hr hs hn) (revBlockEquiv F hr hs hn)
      (mkRank3DualMat F (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
    (rank3ParamEquiv (swapFormula F) hs hr hn (ξ₃₃, ξ₂₂, ξ₁₁, η, ξ, ζ)).1 := by
  let S' := rank3System (swapFormula F) hs hr hn
  let X := rank3ParamEquiv (swapFormula F) hs hr hn (ξ₃₃, ξ₂₂, ξ₁₁, η, ξ, ζ)
  have hd0 : S'.diagVal X 0 = ξ₃₃ :=
    rank3ParamEquiv_diagVal_0 (swapFormula F) hs hr hn ξ₃₃ ξ₂₂ ξ₁₁ η ξ ζ
  have hd1 : S'.diagVal X 1 = ξ₂₂ :=
    rank3ParamEquiv_diagVal_1 (swapFormula F) hs hr hn ξ₃₃ ξ₂₂ ξ₁₁ η ξ ζ
  have hd2 : S'.diagVal X 2 = ξ₁₁ :=
    rank3ParamEquiv_diagVal_2 (swapFormula F) hs hr hn ξ₃₃ ξ₂₂ ξ₁₁ η ξ ζ
  have h10 : (S'.offBlock X (by decide : (0 : Fin 3) < 1)).1 = (F.leftMatrix ξ)ᵀ := by
    change ((rank3System (swapFormula F) hs hr hn).offBlock X (by decide)).1 = _
    rw [rank3ParamEquiv_offBlock_10, swapFormula_rightMatrix]
  have h20 : (S'.offBlock X (by decide : (0 : Fin 3) < 2)).1 = Matrix.of fun _ c ↦ ζ c :=
    rank3ParamEquiv_offBlock_20 (swapFormula F) hs hr hn ξ₃₃ ξ₂₂ ξ₁₁ η ξ ζ
  have h21 : (S'.offBlock X (by decide : (1 : Fin 3) < 2)).1 = Matrix.of fun _ b ↦ η b :=
    rank3ParamEquiv_offBlock_21 (swapFormula F) hs hr hn ξ₃₃ ξ₂₂ ξ₁₁ η ξ ζ
  ext ⟨i, a⟩ ⟨j, b⟩
  cases i using fin3_ind <;> cases j using fin3_ind
  · have hpt := congrFun (congrFun (S'.blockMat_diag_eq X 0) a) b
    rw [hd0, blockMat_apply] at hpt
    have h1 : (ξ₃₃ • (1 : Matrix (Fin (S'.n 0)) (Fin (S'.n 0)) ℝ)) a b =
        if a = b then ξ₃₃ else 0 := by
      change ξ₃₃ * (if a = b then 1 else 0) = if a = b then ξ₃₃ else 0
      split_ifs <;> ring
    exact h1.symm.trans hpt.symm
  · have hpt := congrFun (congrFun (S'.blockMat_upper_eq X (by decide : (0 : Fin 3) < 1)) a) b
    rw [h10, blockMat_apply] at hpt
    exact (congrFun (congrFun (Matrix.transpose_transpose (F.leftMatrix ξ)) a) b).symm.trans
      hpt.symm
  · have hpt := congrFun (congrFun (S'.blockMat_upper_eq X (by decide : (0 : Fin 3) < 2)) a) b
    rw [h20, blockMat_apply] at hpt
    exact hpt.symm
  · rw [IshiSystem.coe_offBlock] at h10
    have hpt := congrFun (congrFun h10 a) b
    rw [blockMat_apply] at hpt
    exact hpt.symm
  · have hpt := congrFun (congrFun (S'.blockMat_diag_eq X 1) a) b
    rw [hd1, blockMat_apply] at hpt
    have h1 : (ξ₂₂ • (1 : Matrix (Fin (S'.n 1)) (Fin (S'.n 1)) ℝ)) a b =
        if a = b then ξ₂₂ else 0 := by
      change ξ₂₂ * (if a = b then 1 else 0) = if a = b then ξ₂₂ else 0
      split_ifs <;> ring
    exact h1.symm.trans hpt.symm
  · have hpt := congrFun (congrFun (S'.blockMat_upper_eq X (by decide : (1 : Fin 3) < 2)) a) b
    rw [h21, blockMat_apply] at hpt
    exact hpt.symm
  · rw [IshiSystem.coe_offBlock] at h20
    have hpt := congrFun (congrFun h20 a) b
    rw [blockMat_apply] at hpt
    exact hpt.symm
  · rw [IshiSystem.coe_offBlock] at h21
    have hpt := congrFun (congrFun h21 a) b
    rw [blockMat_apply] at hpt
    exact hpt.symm
  · have hpt := congrFun (congrFun (S'.blockMat_diag_eq X 2) a) b
    rw [hd2, blockMat_apply] at hpt
    have hab : a = b := fin1_eq rfl a b
    subst hab
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, revBlockEquiv, mkRank3DualMat_apply]
    rw [hpt]
    simp

/-- The ambient symmetric space `V'` of upper-triangular dual block matrices. -/
def rank3DualAmbient : Submodule ℝ (Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ) :=
  LinearMap.range (mkRank3DualMat F)

@[simp]
theorem mem_rank3DualAmbient_iff {M : Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ} :
    M ∈ rank3DualAmbient F ↔
      ∃ p : ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ), mkRank3DualMat F p = M := by
  rfl

/-- Injectivity of `mkRank3DualMat F` when `r, s, n > 0`. -/
theorem mkRank3DualMat_injective (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    Function.Injective (mkRank3DualMat F) := by
  intro p q hpq
  have h := congrArg
    (Matrix.reindex (revBlockEquiv F hr hs hn) (revBlockEquiv F hr hs hn)) hpq
  rcases p with ⟨ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ⟩
  rcases q with ⟨ξ₁₁', ξ₂₂', ξ₃₃', ξ', η', ζ'⟩
  rw [reindex_mkRank3DualMat, reindex_mkRank3DualMat] at h
  have heq := (rank3ParamEquiv (swapFormula F) hs hr hn).injective (Subtype.ext h)
  simp only [Prod.mk.injEq] at heq ⊢
  exact ⟨heq.2.2.1, heq.2.1, heq.1, heq.2.2.2.2.1, heq.2.2.2.1, heq.2.2.2.2.2⟩

/-- Coordinate equivalence `(ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ≃ₗ[ℝ] rank3DualAmbient F`. -/
noncomputable def rank3DualParamEquiv (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] rank3DualAmbient F :=
  LinearEquiv.ofInjective (mkRank3DualMat F) (mkRank3DualMat_injective F hr hs hn)

@[simp]
theorem coe_rank3DualParamEquiv_apply (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (p : ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ)) :
    (rank3DualParamEquiv F hr hs hn p : Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ) =
      mkRank3DualMat F p := by rfl

/-- The open convex dual cone `Ω' = {Ξ ∈ V' | Ξ is positive definite}`. -/
def rank3DualCone : Set (rank3DualAmbient F) :=
  {Ξ | Ξ.1.PosDef}

@[simp]
theorem mem_rank3DualCone_iff {Ξ : rank3DualAmbient F} :
    Ξ ∈ rank3DualCone F ↔ Ξ.1.PosDef := by rfl

/-- Coordinate-swapping linear isomorphism `(ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ↦ (ξ₃₃, ξ₂₂, ξ₁₁, η, ξ, ζ)`. -/
private def rank3DualTupleSwap :
    (ℝ × ℝ × ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      (ℝ × ℝ × ℝ × (Fin s → ℝ) × (Fin r → ℝ) × (Fin n → ℝ)) where
  toFun p := (p.2.2.1, p.2.1, p.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2)
  invFun q := (q.2.2.1, q.2.1, q.1, q.2.2.2.2.1, q.2.2.2.1, q.2.2.2.2.2)
  left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

/-- Permutation-conjugation linear isomorphism between `rank3DualAmbient F` and
`(rank3DualSystem F hr hs hn).ambientSpace`. -/
noncomputable def rank3DualEquiv (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    rank3DualAmbient F ≃ₗ[ℝ] (rank3DualSystem F hr hs hn).ambientSpace :=
  ((rank3DualParamEquiv F hr hs hn).symm.trans rank3DualTupleSwap).trans
    (rank3ParamEquiv (swapFormula F) hs hr hn)

@[simp]
theorem rank3DualEquiv_param (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η : Fin s → ℝ) (ζ : Fin n → ℝ) :
    rank3DualEquiv F hr hs hn (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
      rank3ParamEquiv (swapFormula F) hs hr hn (ξ₃₃, ξ₂₂, ξ₁₁, η, ξ, ζ) := by
  simp [rank3DualEquiv, rank3DualTupleSwap]

@[simp]
theorem coe_rank3DualEquiv_apply (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (Ξ : rank3DualAmbient F) :
    (rank3DualEquiv F hr hs hn Ξ).1 =
      Matrix.reindex (revBlockEquiv F hr hs hn) (revBlockEquiv F hr hs hn) Ξ.1 := by
  obtain ⟨⟨ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ⟩, rfl⟩ := (rank3DualParamEquiv F hr hs hn).surjective Ξ
  rw [rank3DualEquiv_param, coe_rank3DualParamEquiv_apply, reindex_mkRank3DualMat]

private lemma posDef_reindex_iff {α β : Type*} (e : α ≃ β) (M : Matrix α α ℝ) :
    (Matrix.reindex e e M).PosDef ↔ M.PosDef := by
  constructor
  · intro h
    simpa [Matrix.reindex_apply] using h.submatrix e.injective
  · intro h
    simpa [Matrix.reindex_apply] using h.submatrix e.symm.injective

/-- `rank3DualEquiv` maps `rank3DualCone F` onto `(rank3DualSystem F hr hs hn).cone`. -/
theorem rank3DualEquiv_mem_cone_iff (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (Ξ : rank3DualAmbient F) :
    rank3DualEquiv F hr hs hn Ξ ∈ (rank3DualSystem F hr hs hn).cone ↔ Ξ ∈ rank3DualCone F := by
  rw [IshiSystem.mem_cone_iff, mem_rank3DualCone_iff, coe_rank3DualEquiv_apply]
  exact posDef_reindex_iff (revBlockEquiv F hr hs hn) Ξ.1

/-- Construct an upper-triangular block matrix `h' ∈ H'` acting on `rank3DualAmbient F`. -/
def mkRank3DualGroupMat (h₁₁ h₂₂ h₃₃ : ℝ)
    (a : Fin r → ℝ) (b : Fin n → ℝ) (c : Fin s → ℝ) :
    Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ :=
  fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => h₁₁
    | ⟨0, _⟩, ⟨1, k⟩ => c k
    | ⟨0, _⟩, ⟨2, k⟩ => b k
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, p⟩, ⟨1, q⟩ => if p = q then h₂₂ else 0
    | ⟨1, p⟩, ⟨2, q⟩ => F.leftMatrix a q p
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨2, p⟩, ⟨2, q⟩ => if p = q then h₃₃ else 0

/-- Predicate for membership in the upper-triangular matrix group `H'`. -/
def IsRank3DualGroupMat (h : Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ) : Prop :=
  ∃ (h₁₁ h₂₂ h₃₃ : ℝ) (a : Fin r → ℝ) (b : Fin n → ℝ) (c : Fin s → ℝ),
    h₁₁ ≠ 0 ∧ h₂₂ ≠ 0 ∧ h₃₃ ≠ 0 ∧ h = mkRank3DualGroupMat F h₁₁ h₂₂ h₃₃ a b c

/-- Characterization of `IsRank3DualGroupMat` via `IsLowerMat` under `revBlockEquiv`. -/
theorem isRank3DualGroupMat_iff_isLowerMat (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (h : Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ) :
    IsRank3DualGroupMat F h ↔
      (rank3DualSystem F hr hs hn).IsLowerMat
        (Matrix.reindex (revBlockEquiv F hr hs hn) (revBlockEquiv F hr hs hn) h) := by
  let S' := rank3DualSystem F hr hs hn
  let e := revBlockEquiv F hr hs hn
  constructor
  · rintro ⟨h₁₁, h₂₂, h₃₃, a, b, c, h1, h2, h3, rfl⟩
    rw [S'.isLowerMat_iff]
    refine ⟨fun i ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_⟩
    · cases i using fin3_ind
      · refine ⟨h₃₃, h3, ?_⟩
        ext p q
        rw [blockMat_apply]
        change (if p = q then h₃₃ else 0) = h₃₃ * (if p = q then 1 else 0)
        split_ifs <;> ring
      · refine ⟨h₂₂, h2, ?_⟩
        ext p q
        rw [blockMat_apply]
        change (if p = q then h₂₂ else 0) = h₂₂ * (if p = q then 1 else 0)
        split_ifs <;> ring
      · refine ⟨h₁₁, h1, ?_⟩
        ext p q
        have hpq : p = q := fin1_eq rfl p q
        subst hpq
        rw [blockMat_apply]
        simp [revBlockEquiv, mkRank3DualGroupMat]
    · cases k using fin3_ind <;> cases j using fin3_ind
      · intro hkj; exact absurd hkj (lt_irrefl _)
      · intro _; ext p q; rw [blockMat_apply]; simp [revBlockEquiv, mkRank3DualGroupMat]
      · intro _; ext p q; rw [blockMat_apply]; simp [revBlockEquiv, mkRank3DualGroupMat]
      · intro hkj; exact absurd hkj (by decide)
      · intro hkj; exact absurd hkj (lt_irrefl _)
      · intro _; ext p q; rw [blockMat_apply]; simp [revBlockEquiv, mkRank3DualGroupMat]
      · intro hkj; exact absurd hkj (by decide)
      · intro hkj; exact absurd hkj (by decide)
      · intro hkj; exact absurd hkj (lt_irrefl _)
    · cases k using fin3_ind <;> cases j using fin3_ind
      · intro hjk; exact absurd hjk (lt_irrefl _)
      · intro hjk; exact absurd hjk (by decide)
      · intro hjk; exact absurd hjk (by decide)
      · intro _
        refine ⟨a, ?_⟩
        ext p q
        exact (congrFun (congrFun (rightMatT_apply (swapFormula F) a) p) q).trans
          ((congrFun (congrFun (swapFormula_rightMatrix F a) q) p).trans
            (blockMat_apply (Matrix.reindex e e (mkRank3DualGroupMat F h₁₁ h₂₂ h₃₃ a b c))
              1 0 p q).symm)
      · intro hjk; exact absurd hjk (lt_irrefl _)
      · intro hjk; exact absurd hjk (by decide)
      · intro _
        change _ ∈ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin n) ℝ))
        exact Submodule.mem_top
      · intro _
        change _ ∈ (⊤ : Submodule ℝ (Matrix (Fin 1) (Fin s) ℝ))
        exact Submodule.mem_top
      · intro hjk; exact absurd hjk (lt_irrefl _)
  · intro hh
    have hh' := S'.isLowerMat_iff.mp hh
    obtain ⟨h₃₃, h3, hd0⟩ := hh'.1 0
    obtain ⟨h₂₂, h2, hd1⟩ := hh'.1 1
    obtain ⟨h₁₁, h1, hd2⟩ := hh'.1 2
    obtain ⟨a, ha⟩ := hh'.2.2 1 0 (by decide)
    let z0 : Fin (S'.n 2) := ⟨0, zero_lt_one⟩
    let b : Fin n → ℝ := fun q ↦ blockMat (Matrix.reindex e e h) 2 0 z0 q
    let c : Fin s → ℝ := fun q ↦ blockMat (Matrix.reindex e e h) 2 1 z0 q
    refine ⟨h₁₁, h₂₂, h₃₃, a, b, c, h1, h2, h3, ?_⟩
    ext ⟨i, p⟩ ⟨j, q⟩
    cases i using fin3_ind <;> cases j using fin3_ind
    · have hp : p = ⟨0, zero_lt_one⟩ := fin1_eq rfl p _
      have hq : q = ⟨0, zero_lt_one⟩ := fin1_eq rfl q _
      subst hp; subst hq
      exact ((blockMat_apply (Matrix.reindex e e h) 2 2 z0 z0).symm.trans
        (congrFun (congrFun hd2 z0) z0)).trans (by simp [mkRank3DualGroupMat])
    · have hp : p = ⟨0, zero_lt_one⟩ := fin1_eq rfl p _
      subst hp
      dsimp only [mkRank3DualGroupMat, c, z0]
      exact (blockMat_apply (Matrix.reindex e e h) 2 1 ⟨0, zero_lt_one⟩ q).symm
    · have hp : p = ⟨0, zero_lt_one⟩ := fin1_eq rfl p _
      subst hp
      dsimp only [mkRank3DualGroupMat, b, z0]
      exact (blockMat_apply (Matrix.reindex e e h) 2 0 ⟨0, zero_lt_one⟩ q).symm
    · exact ((blockMat_apply (Matrix.reindex e e h) 1 2 p q).symm.trans
        (congrFun (congrFun (hh'.2.1 1 2 (by decide)) p) q)).trans (Matrix.zero_apply p q)
    · have h0 : h ⟨1, p⟩ ⟨1, q⟩ = (h₂₂ • (1 : Matrix (Fin s) (Fin s) ℝ)) p q :=
        (blockMat_apply (Matrix.reindex e e h) 1 1 p q).symm.trans (congrFun (congrFun hd1 p) q)
      rw [h0]
      change (h₂₂ • (1 : Matrix (Fin s) (Fin s) ℝ)) p q = if p = q then h₂₂ else 0
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]
    · exact (blockMat_apply (Matrix.reindex e e h) 1 0 p q).symm.trans
        ((congrFun (congrFun ha p) q).symm.trans
          ((congrFun (congrFun (rightMatT_apply (swapFormula F) a) p) q).trans
            (congrFun (congrFun (swapFormula_rightMatrix F a) q) p)))
    · exact ((blockMat_apply (Matrix.reindex e e h) 0 2 p q).symm.trans
        (congrFun (congrFun (hh'.2.1 0 2 (by decide)) p) q)).trans (Matrix.zero_apply p q)
    · exact ((blockMat_apply (Matrix.reindex e e h) 0 1 p q).symm.trans
        (congrFun (congrFun (hh'.2.1 0 1 (by decide)) p) q)).trans (Matrix.zero_apply p q)
    · have h0 : h ⟨2, p⟩ ⟨2, q⟩ = (h₃₃ • (1 : Matrix (Fin n) (Fin n) ℝ)) p q :=
        (blockMat_apply (Matrix.reindex e e h) 0 0 p q).symm.trans (congrFun (congrFun hd0 p) q)
      rw [h0]
      change (h₃₃ • (1 : Matrix (Fin n) (Fin n) ℝ)) p q = if p = q then h₃₃ else 0
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq]

/-- The upper-triangular matrix group `H'` acting on `rank3DualAmbient F`. -/
def rank3DualGroup (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    Subgroup (Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ)ˣ :=
  let e := revBlockEquiv F hr hs hn
  let f : (Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ)ˣ ≃*
      (Matrix (rank3DualSystem F hr hs hn).BlockIdx (rank3DualSystem F hr hs hn).BlockIdx ℝ)ˣ :=
    Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℝ e).toMulEquiv
  (rank3DualSystem F hr hs hn).lowerGroup.comap f.toMonoidHom

@[simp]
theorem mem_rank3DualGroup_iff (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (u : (Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ)ˣ) :
    u ∈ rank3DualGroup F hr hs hn ↔ IsRank3DualGroupMat F (u : Matrix _ _ ℝ) := by
  rw [isRank3DualGroupMat_iff_isLowerMat F hr hs hn]
  simp [rank3DualGroup, IshiSystem.mem_lowerGroup_iff]

/-- The congruence action `ρ'(h') Ξ = h' Ξ h'ᵀ` of `rank3DualGroup F` on `rank3DualAmbient F`. -/
noncomputable def rank3DualRho (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    rank3DualGroup F hr hs hn →* (rank3DualAmbient F ≃ₗ[ℝ] rank3DualAmbient F) :=
  let e := revBlockEquiv F hr hs hn
  let E := rank3DualEquiv F hr hs hn
  let S' := rank3DualSystem F hr hs hn
  let mapGrp : rank3DualGroup F hr hs hn →* S'.lowerGroup :=
    { toFun := fun h ↦ ⟨Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toMonoidHom h.1, h.2⟩
      map_one' := by apply Subtype.ext; ext i j; simp
      map_mul' := fun h₁ h₂ ↦ by apply Subtype.ext; simp [map_mul] }
  let conjAut : (S'.ambientSpace ≃ₗ[ℝ] S'.ambientSpace) →*
      (rank3DualAmbient F ≃ₗ[ℝ] rank3DualAmbient F) :=
    { toFun := fun g ↦ (E.trans g).trans E.symm
      map_one' := by apply LinearEquiv.ext; intro x; simp
      map_mul' := fun g₁ g₂ ↦ by apply LinearEquiv.ext; intro x; simp }
  conjAut.comp (S'.rho.comp mapGrp)

@[simp]
theorem coe_rank3DualRho_apply (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (h : rank3DualGroup F hr hs hn) (Ξ : rank3DualAmbient F) :
    (rank3DualRho F hr hs hn h Ξ : Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ) =
      (h.1 : Matrix _ _ ℝ) * Ξ.1 * (h.1 : Matrix _ _ ℝ)ᵀ := by
  let e := revBlockEquiv F hr hs hn
  apply (Matrix.reindexAlgEquiv ℝ ℝ e).injective
  have h1 : Matrix.reindex e e (rank3DualRho F hr hs hn h Ξ).1 =
      (rank3DualEquiv F hr hs hn (rank3DualRho F hr hs hn h Ξ)).1 :=
    (coe_rank3DualEquiv_apply F hr hs hn _).symm
  change Matrix.reindex e e (rank3DualRho F hr hs hn h Ξ).1 =
    Matrix.reindex e e ((h.1 : Matrix _ _ ℝ) * Ξ.1 * (h.1 : Matrix _ _ ℝ)ᵀ)
  rw [h1]
  have h2 : rank3DualEquiv F hr hs hn (rank3DualRho F hr hs hn h Ξ) =
      (rank3DualSystem F hr hs hn).rho
        ⟨Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toMonoidHom h.1, h.2⟩
        (rank3DualEquiv F hr hs hn Ξ) := by
    simp [rank3DualRho, e]
  have hu_coe :
      ((Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toMonoidHom h.1 : (Matrix _ _ ℝ)ˣ) :
        Matrix _ _ ℝ) = Matrix.reindex e e (h.1 : Matrix _ _ ℝ) := rfl
  rw [h2, IshiSystem.coe_rho_apply, hu_coe, coe_rank3DualEquiv_apply]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, e]
  rw [← (revBlockEquiv F hr hs hn).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_mul]
  rw [← (revBlockEquiv F hr hs hn).symm.sum_comp]

/-- `rank3DualRho` preserves `rank3DualCone F`. -/
theorem rank3DualRho_mem_cone_iff (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (h : rank3DualGroup F hr hs hn) (Ξ : rank3DualAmbient F) :
    rank3DualRho F hr hs hn h Ξ ∈ rank3DualCone F ↔ Ξ ∈ rank3DualCone F := by
  rw [← rank3DualEquiv_mem_cone_iff F hr hs hn, ← rank3DualEquiv_mem_cone_iff F hr hs hn Ξ]
  let e := revBlockEquiv F hr hs hn
  have h2 : rank3DualEquiv F hr hs hn (rank3DualRho F hr hs hn h Ξ) =
      (rank3DualSystem F hr hs hn).rho
        ⟨Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toMonoidHom h.1, h.2⟩
        (rank3DualEquiv F hr hs hn Ξ) := by
    simp [rank3DualRho, e]
  rw [h2]
  exact (rank3DualSystem F hr hs hn).rho_mem_cone_iff _ _

/-- `rank3DualGroup F` acts transitively on `rank3DualCone F` via `rank3DualRho F`. -/
theorem rank3DualRho_transitive (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    {Ξ₁ Ξ₂ : rank3DualAmbient F} (h₁ : Ξ₁ ∈ rank3DualCone F) (h₂ : Ξ₂ ∈ rank3DualCone F) :
    ∃ h : rank3DualGroup F hr hs hn, rank3DualRho F hr hs hn h Ξ₁ = Ξ₂ := by
  let S' := rank3DualSystem F hr hs hn
  let e := revBlockEquiv F hr hs hn
  obtain ⟨g₁, hg₁⟩ := S'.exists_lowerGroup_rho_idElem
    ((rank3DualEquiv_mem_cone_iff F hr hs hn Ξ₁).mpr h₁)
  obtain ⟨g₂, hg₂⟩ := S'.exists_lowerGroup_rho_idElem
    ((rank3DualEquiv_mem_cone_iff F hr hs hn Ξ₂).mpr h₂)
  let g : S'.lowerGroup := g₂ * g₁⁻¹
  let u : (Matrix (DualBlockIdx s n) (DualBlockIdx s n) ℝ)ˣ :=
    Units.map (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toMonoidHom g.1
  have hu : u ∈ rank3DualGroup F hr hs hn := by
    rw [mem_rank3DualGroup_iff, isRank3DualGroupMat_iff_isLowerMat F hr hs hn]
    have hg_low : S'.IsLowerMat (g.1 : Matrix _ _ ℝ) := S'.mem_lowerGroup_iff.mp g.2
    simpa [u, e] using hg_low
  refine ⟨⟨u, hu⟩, ?_⟩
  apply (rank3DualEquiv F hr hs hn).injective
  have hmap :
      (⟨Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toMonoidHom u, hu⟩ : S'.lowerGroup) = g := by
    apply Subtype.ext; apply Units.ext; ext i j
    simp [u, e]
  have hact : rank3DualEquiv F hr hs hn (rank3DualRho F hr hs hn ⟨u, hu⟩ Ξ₁) =
      S'.rho g (rank3DualEquiv F hr hs hn Ξ₁) := by
    have h0 : rank3DualEquiv F hr hs hn (rank3DualRho F hr hs hn ⟨u, hu⟩ Ξ₁) =
        S'.rho ⟨Units.map (Matrix.reindexAlgEquiv ℝ ℝ e).toMonoidHom u, hu⟩
          (rank3DualEquiv F hr hs hn Ξ₁) := by
      simp [rank3DualRho, e, S']
    rw [h0, hmap]
  rw [hact, ← hg₁]
  change S'.rho (g₂ * g₁⁻¹) (S'.rho g₁ S'.idElem) = rank3DualEquiv F hr hs hn Ξ₂
  have hc : (S'.rho (g₂ * g₁⁻¹) * S'.rho g₁) S'.idElem = S'.rho g₂ S'.idElem := by
    rw [← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact hc.trans hg₂

/-- `rank3DualCone F` is a homogeneous cone. -/
theorem isHomogeneousCone_rank3DualCone (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    IsHomogeneousCone (rank3DualCone F) := by
  have himg : rank3DualCone F =
      (rank3DualEquiv F hr hs hn).symm '' (rank3DualSystem F hr hs hn).cone := by
    ext Ξ
    constructor
    · intro hΞ
      exact ⟨rank3DualEquiv F hr hs hn Ξ,
        (rank3DualEquiv_mem_cone_iff F hr hs hn Ξ).mpr hΞ, by simp⟩
    · rintro ⟨Y, hY, rfl⟩
      rw [← rank3DualEquiv_mem_cone_iff F hr hs hn]
      simpa using hY
  rw [himg]
  exact (isHomogeneousCone_rank3System (swapFormula F) hs hr hn).of_linearEquiv
    (rank3DualEquiv F hr hs hn).symm

/-- Exact positivity criterion for `rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)`. -/
theorem rank3DualParamEquiv_mem_cone_iff (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η : Fin s → ℝ) (ζ : Fin n → ℝ) :
    rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈ rank3DualCone F ↔
      0 < ξ₃₃ ∧
      0 < ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2 ∧
      0 < (ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) -
          ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 := by
  rw [← rank3DualEquiv_mem_cone_iff F hr hs hn, rank3DualEquiv_param,
    rank3ParamEquiv_mem_cone_iff (swapFormula F) hs hr hn, swapFormula_rightMatrix]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith

/-- Exact determinant formula for `Ξ ∈ rank3DualCone F`. -/
theorem rank3DualCone_det (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (ξ₁₁ ξ₂₂ ξ₃₃ : ℝ) (ξ : Fin r → ℝ) (η : Fin s → ℝ) (ζ : Fin n → ℝ)
    (hΞ : rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) ∈ rank3DualCone F) :
    Matrix.det (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)).1 =
      ξ₃₃ ^ ((n : ℤ) - s - 1) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) ^ (s - 1) *
        ((ξ₁₁ * ξ₃₃ - ∑ k, ζ k ^ 2) * (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) -
          ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2) := by
  rw [← Matrix.det_reindex_self (revBlockEquiv F hr hs hn), coe_rank3DualParamEquiv_apply,
    reindex_mkRank3DualMat]
  have hY : rank3ParamEquiv (swapFormula F) hs hr hn (ξ₃₃, ξ₂₂, ξ₁₁, η, ξ, ζ) ∈
      (rank3System (swapFormula F) hs hr hn).cone := by
    have h0 := (rank3DualEquiv_mem_cone_iff F hr hs hn _).mpr hΞ
    rwa [rank3DualEquiv_param] at h0
  rw [rank3System_det (swapFormula F) hs hr hn _ _ _ _ _ _ hY, swapFormula_rightMatrix]
  ring

end Prop43Part2

/-! ### Section 2: Mutual Duality of `rank3System` and `rank3DualCone` -/

section Prop43Part3

variable {r s n : ℕ} (F : HurwitzRadon.SumOfSquaresFormula r s n)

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

/-- Coordinate identification `(rank3System F hr hs hn).ambientSpace ≃ₗ[ℝ] rank3DualAmbient F`. -/
@[expose] noncomputable def rank3DualCoordEquiv (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (rank3System F hr hs hn).ambientSpace ≃ₗ[ℝ] rank3DualAmbient F :=
  (rank3ParamEquiv F hr hs hn).symm.trans (rank3DualParamEquiv F hr hs hn)

/-- The bilinear coupling `(X | Ξ)` between `(rank3System F).ambientSpace` and
`rank3DualAmbient F`. -/
noncomputable def rank3Coupling (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    (rank3System F hr hs hn).ambientSpace →ₗ[ℝ] rank3DualAmbient F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun X Ξ ↦
      (rank3System F hr hs hn).ambientInner X ((rank3DualCoordEquiv F hr hs hn).symm Ξ))
    (fun X₁ X₂ Ξ ↦ by simp [map_add])
    (fun c X Ξ ↦ by simp [map_smul])
    (fun X Ξ₁ Ξ₂ ↦ by simp [map_add])
    (fun c X Ξ ↦ by simp [map_smul])

/-- Explicit coordinate formula for `rank3Coupling F hr hs hn`. -/
@[simp]
theorem rank3Coupling_apply (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ ξ₁₁ ξ₂₂ ξ₃₃ : ℝ)
    (x ξ : Fin r → ℝ) (y η : Fin s → ℝ) (z ζ : Fin n → ℝ) :
    rank3Coupling F hr hs hn
      (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z))
      (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
    x₁₁ * ξ₁₁ + x₂₂ * ξ₂₂ + x₃₃ * ξ₃₃ + 2 * (x ⬝ᵥ ξ) + 2 * (y ⬝ᵥ η) + 2 * (z ⬝ᵥ ζ) := by
  change (rank3System F hr hs hn).ambientInner
    (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z))
    ((rank3DualCoordEquiv F hr hs hn).symm
      (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ))) = _
  have hsymm : (rank3DualCoordEquiv F hr hs hn).symm
      (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
      rank3ParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ) := by
    simp [rank3DualCoordEquiv]
  rw [hsymm]
  exact rank3System_ambientInner_apply F hr hs hn _ _ _ _ _ _ _ _ _ _ _ _

/-- Exact block-Cholesky decomposition identity for `rank3Coupling`. -/
theorem rank3Coupling_cholesky_eq (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (x₁₁ x₂₂ x₃₃ ξ₁₁ ξ₂₂ ξ₃₃ : ℝ)
    (x ξ : Fin r → ℝ) (y η : Fin s → ℝ) (z ζ : Fin n → ℝ)
    (hx0 : x₁₁ ≠ 0) (hξ0 : ξ₃₃ ≠ 0)
    (hxt22 : x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2 ≠ 0)
    (hξt22 : ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2 ≠ 0) :
    let xt22 := x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2
    let xt33 := x₃₃ - x₁₁⁻¹ * ∑ k, z k ^ 2
    let xt := x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z)
    let xtt33 := xt33 - xt22⁻¹ * ∑ i, xt i ^ 2
    let ξt22 := ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2
    let ξt11 := ξ₁₁ - ξ₃₃⁻¹ * ∑ k, ζ k ^ 2
    let ηt := η - ξ₃₃⁻¹ • ((F.leftMatrix ξ)ᵀ *ᵥ ζ)
    let ξtt11 := ξt11 - ξt22⁻¹ * ∑ j, ηt j ^ 2
    let c1 := ξt22⁻¹ • ηt + x₁₁⁻¹ • y
    let c2 := ξ₃₃⁻¹ • ζ + x₁₁⁻¹ • z + (x₁₁⁻¹ * ξ₃₃⁻¹) • (F.leftMatrix ξ *ᵥ y)
    let d := ξ₃₃⁻¹ • ξ + xt22⁻¹ • xt
    rank3Coupling F hr hs hn
      (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z))
      (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
    x₁₁ * ξtt11 + xt22 * ξt22 + xtt33 * ξ₃₃ +
      x₁₁ * (ξt22 * ∑ j, c1 j ^ 2 + ξ₃₃ * ∑ k, c2 k ^ 2) +
      xt22 * ξ₃₃ * ∑ i, d i ^ 2 := by
  intro xt22 xt33 xt xtt33 ξt22 ξt11 ηt ξtt11 c1 c2 d
  rw [rank3Coupling_apply]
  have hLy_sq : (F.leftMatrix ξ *ᵥ y) ⬝ᵥ (F.leftMatrix ξ *ᵥ y) =
      (∑ i, ξ i ^ 2) * (∑ j, y j ^ 2) := by
    rw [dotProduct_self_eq_sum_sq]
    simp_rw [F.leftMatrix_mulVec]
    exact (F.sum_sq ξ y).symm
  have hAdj1 : y ⬝ᵥ ((F.leftMatrix ξ)ᵀ *ᵥ ζ) = ζ ⬝ᵥ (F.leftMatrix ξ *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hAdj2 : ξ ⬝ᵥ ((F.rightMatrix y)ᵀ *ᵥ z) = z ⬝ᵥ (F.leftMatrix ξ *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, F.rightMatrix_mulVec, ← F.leftMatrix_mulVec,
      dotProduct_comm]
  have hc1 : ∑ j, c1 j ^ 2 =
      (ξt22⁻¹) ^ 2 * (∑ j, ηt j ^ 2) +
        2 * (ξt22⁻¹ * x₁₁⁻¹) * (y ⬝ᵥ η - ξ₃₃⁻¹ * (ζ ⬝ᵥ (F.leftMatrix ξ *ᵥ y))) +
        (x₁₁⁻¹) ^ 2 * (∑ j, y j ^ 2) := by
    rw [← dotProduct_self_eq_sum_sq]
    have hyη : y ⬝ᵥ ηt = y ⬝ᵥ η - ξ₃₃⁻¹ * (ζ ⬝ᵥ (F.leftMatrix ξ *ᵥ y)) := by
      simp only [ηt, dotProduct_sub, dotProduct_smul, smul_eq_mul, hAdj1]
    simp only [c1, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_sum_sq, dotProduct_comm ηt y, hyη]
    ring
  have hc2 : ∑ k, c2 k ^ 2 =
      (ξ₃₃⁻¹) ^ 2 * (∑ k, ζ k ^ 2) + (x₁₁⁻¹) ^ 2 * (∑ k, z k ^ 2) +
        (x₁₁⁻¹ * ξ₃₃⁻¹) ^ 2 * ((∑ i, ξ i ^ 2) * (∑ j, y j ^ 2)) +
        2 * (ξ₃₃⁻¹ * x₁₁⁻¹) * (z ⬝ᵥ ζ) +
        2 * (ξ₃₃⁻¹ * (x₁₁⁻¹ * ξ₃₃⁻¹)) * (ζ ⬝ᵥ (F.leftMatrix ξ *ᵥ y)) +
        2 * (x₁₁⁻¹ * (x₁₁⁻¹ * ξ₃₃⁻¹)) * (z ⬝ᵥ (F.leftMatrix ξ *ᵥ y)) := by
    rw [← dotProduct_self_eq_sum_sq]
    simp only [c2, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hLy_sq, dotProduct_comm ζ z, dotProduct_comm (F.leftMatrix ξ *ᵥ y) ζ,
      dotProduct_comm (F.leftMatrix ξ *ᵥ y) z]
    simp only [dotProduct_self_eq_sum_sq]
    ring
  have hd : ∑ i, d i ^ 2 =
      (ξ₃₃⁻¹) ^ 2 * (∑ i, ξ i ^ 2) + (xt22⁻¹) ^ 2 * (∑ i, xt i ^ 2) +
        2 * (ξ₃₃⁻¹ * xt22⁻¹) * (x ⬝ᵥ ξ - x₁₁⁻¹ * (z ⬝ᵥ (F.leftMatrix ξ *ᵥ y))) := by
    rw [← dotProduct_self_eq_sum_sq]
    have hξxt : ξ ⬝ᵥ xt = x ⬝ᵥ ξ - x₁₁⁻¹ * (z ⬝ᵥ (F.leftMatrix ξ *ᵥ y)) := by
      simp only [xt, dotProduct_sub, dotProduct_smul, smul_eq_mul, hAdj2, dotProduct_comm ξ x]
    simp only [d, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_sum_sq, dotProduct_comm xt ξ, hξxt]
    ring
  rw [hc1, hc2, hd]
  have hx22_eq : x₂₂ = xt22 + x₁₁⁻¹ * ∑ j, y j ^ 2 := by dsimp only [xt22]; ring
  have hξ22_eq : ξ₂₂ = ξt22 + ξ₃₃⁻¹ * ∑ i, ξ i ^ 2 := by dsimp only [ξt22]; ring
  have hxt22' : xt22 ≠ 0 := hxt22
  have hξt22' : ξt22 ≠ 0 := hξt22
  dsimp only [xtt33, xt33, ξtt11, ξt11]
  rw [hx22_eq, hξ22_eq]
  field_simp [hx0, hξ0, hxt22', hξt22']
  ring

/-- Positivity of `rank3Coupling F X Ξ` on `(rank3System F).cone × rank3DualCone F`. -/
theorem rank3Coupling_pos_of_mem_cone (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    {X : (rank3System F hr hs hn).ambientSpace} {Ξ : rank3DualAmbient F}
    (hX : X ∈ (rank3System F hr hs hn).cone) (hΞ : Ξ ∈ rank3DualCone F) :
    0 < rank3Coupling F hr hs hn X Ξ := by
  obtain ⟨⟨x₁₁, x₂₂, x₃₃, x, y, z⟩, rfl⟩ := (rank3ParamEquiv F hr hs hn).surjective X
  obtain ⟨⟨ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ⟩, rfl⟩ := (rank3DualParamEquiv F hr hs hn).surjective Ξ
  obtain ⟨hx0, hP, hNum⟩ := (rank3ParamEquiv_mem_cone_iff F hr hs hn _ _ _ _ _ _).mp hX
  obtain ⟨hξ0, hP', hNum'⟩ := (rank3DualParamEquiv_mem_cone_iff F hr hs hn _ _ _ _ _ _).mp hΞ
  have hxt22 : 0 < x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2 := by
    have : x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2 = (x₁₁ * x₂₂ - ∑ j, y j ^ 2) / x₁₁ := by
      field_simp [hx0.ne']
    rw [this]; exact div_pos hP hx0
  have hξt22 : 0 < ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2 := by
    have : ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2 = (ξ₂₂ * ξ₃₃ - ∑ i, ξ i ^ 2) / ξ₃₃ := by
      field_simp [hξ0.ne']
    rw [this]; exact div_pos hP' hξ0
  rw [rank3Coupling_cholesky_eq F hr hs hn _ _ _ _ _ _ _ _ _ _ _ _
    hx0.ne' hξ0.ne' hxt22.ne' hξt22.ne']
  have hxtt : 0 < (x₃₃ - x₁₁⁻¹ * ∑ k, z k ^ 2) -
      (x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2)⁻¹ *
        ∑ i, (x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z)) i ^ 2 := by
    have hsq : ∑ i, (x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z)) i ^ 2 =
        (∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2) / x₁₁ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hx0.ne']
    have hrew : (x₃₃ - x₁₁⁻¹ * ∑ k, z k ^ 2) -
        (x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2)⁻¹ *
          ∑ i, (x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z)) i ^ 2 =
        ((x₁₁ * x₂₂ - ∑ j, y j ^ 2) * (x₁₁ * x₃₃ - ∑ k, z k ^ 2) -
          ∑ i, (x₁₁ * x i - ((F.rightMatrix y)ᵀ *ᵥ z) i) ^ 2) /
        (x₁₁ * (x₁₁ * x₂₂ - ∑ j, y j ^ 2)) := by
      rw [hsq]; field_simp [hx0.ne', hP.ne', hxt22.ne']
    rw [hrew]; exact div_pos hNum (mul_pos hx0 hP)
  have hξtt : 0 < (ξ₁₁ - ξ₃₃⁻¹ * ∑ k, ζ k ^ 2) -
      (ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2)⁻¹ *
        ∑ j, (η - ξ₃₃⁻¹ • ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) j ^ 2 := by
    have hsq : ∑ j, (η - ξ₃₃⁻¹ • ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) j ^ 2 =
        (∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2) / ξ₃₃ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hξ0.ne']
    have hP'' : ξ₃₃ * ξ₂₂ - ∑ i, ξ i ^ 2 ≠ 0 := by linarith
    have hrew : (ξ₁₁ - ξ₃₃⁻¹ * ∑ k, ζ k ^ 2) -
        (ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2)⁻¹ *
          ∑ j, (η - ξ₃₃⁻¹ • ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) j ^ 2 =
        ((ξ₃₃ * ξ₂₂ - ∑ i, ξ i ^ 2) * (ξ₃₃ * ξ₁₁ - ∑ k, ζ k ^ 2) -
          ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2) /
        (ξ₃₃ * (ξ₃₃ * ξ₂₂ - ∑ i, ξ i ^ 2)) := by
      rw [hsq]; field_simp [hξ0.ne', hP'', hξt22.ne']
    have hNum'' : 0 < (ξ₃₃ * ξ₂₂ - ∑ i, ξ i ^ 2) * (ξ₃₃ * ξ₁₁ - ∑ k, ζ k ^ 2) -
        ∑ j, (ξ₃₃ * η j - ((F.leftMatrix ξ)ᵀ *ᵥ ζ) j) ^ 2 := by linarith
    have hP_pos : 0 < ξ₃₃ * ξ₂₂ - ∑ i, ξ i ^ 2 := by linarith
    rw [hrew]; exact div_pos hNum'' (mul_pos hξ0 hP_pos)
  have hnn1 : 0 ≤ x₁₁ * ((ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2) *
      ∑ j, ((ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2)⁻¹ • (η - ξ₃₃⁻¹ • ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) +
        x₁₁⁻¹ • y) j ^ 2 +
      ξ₃₃ * ∑ k, (ξ₃₃⁻¹ • ζ + x₁₁⁻¹ • z + (x₁₁⁻¹ * ξ₃₃⁻¹) • (F.leftMatrix ξ *ᵥ y)) k ^ 2) :=
    mul_nonneg hx0.le (add_nonneg
      (mul_nonneg hξt22.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hξ0.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hnn2 : 0 ≤ (x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2) * ξ₃₃ *
      ∑ i, (ξ₃₃⁻¹ • ξ + (x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2)⁻¹ •
        (x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z))) i ^ 2 :=
    mul_nonneg (mul_nonneg hxt22.le hξ0.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : 0 < x₁₁ * ((ξ₁₁ - ξ₃₃⁻¹ * ∑ k, ζ k ^ 2) -
      (ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2)⁻¹ *
        ∑ j, (η - ξ₃₃⁻¹ • ((F.leftMatrix ξ)ᵀ *ᵥ ζ)) j ^ 2) := mul_pos hx0 hξtt
  have h2 : 0 < (x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2) * (ξ₂₂ - ξ₃₃⁻¹ * ∑ i, ξ i ^ 2) :=
    mul_pos hxt22 hξt22
  have h3 : 0 < ((x₃₃ - x₁₁⁻¹ * ∑ k, z k ^ 2) -
      (x₂₂ - x₁₁⁻¹ * ∑ j, y j ^ 2)⁻¹ *
        ∑ i, (x - x₁₁⁻¹ • ((F.rightMatrix y)ᵀ *ᵥ z)) i ^ 2) * ξ₃₃ := mul_pos hxtt hξ0
  linarith

private lemma mem_closure_cone_of_quad_nonneg (S : IshiSystem 3) (X : S.ambientSpace)
    (hpsd : ∀ v : S.BlockIdx → ℝ, 0 ≤ v ⬝ᵥ X.1 *ᵥ v) :
    X ∈ closure S.cone := by
  rw [S.mem_closure_cone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ by simpa [star_trivial] using hpsd v⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (S.mem_ambientSpace_iff.mp X.2).1

private lemma rank3Coupling_nonneg_closure_left (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    {X : (rank3System F hr hs hn).ambientSpace} {Ξ : rank3DualAmbient F}
    (hX : X ∈ closure (rank3System F hr hs hn).cone) (hΞ : Ξ ∈ rank3DualCone F) :
    0 ≤ rank3Coupling F hr hs hn X Ξ := by
  have hcont : Continuous (fun Y ↦ rank3Coupling F hr hs hn Y Ξ) :=
    (rank3Coupling F hr hs hn).flip Ξ |>.continuous_of_finiteDimensional
  have hsub : (rank3System F hr hs hn).cone ⊆
      {Y | 0 ≤ rank3Coupling F hr hs hn Y Ξ} :=
    fun Y hY ↦ (rank3Coupling_pos_of_mem_cone F hr hs hn hY hΞ).le
  exact closure_minimal hsub (isClosed_le continuous_const hcont) hX

private lemma rank3Coupling_nonneg_closure_right (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    {X : (rank3System F hr hs hn).ambientSpace} {Ξ : rank3DualAmbient F}
    (hX : X ∈ (rank3System F hr hs hn).cone) (hΞ : Ξ ∈ closure (rank3DualCone F)) :
    0 ≤ rank3Coupling F hr hs hn X Ξ := by
  have hcont : Continuous (fun Y ↦ rank3Coupling F hr hs hn X Y) :=
    (rank3Coupling F hr hs hn X).continuous_of_finiteDimensional
  have hsub : rank3DualCone F ⊆ {Y | 0 ≤ rank3Coupling F hr hs hn X Y} :=
    fun Y hY ↦ (rank3Coupling_pos_of_mem_cone F hr hs hn hX hY).le
  exact closure_minimal hsub (isClosed_le continuous_const hcont) hΞ

/-- First mutual duality characterization:
`Ω' = {Ξ ∈ V' | ∀ X ∈ closure Ω \ {0}, (X | Ξ) > 0}`. -/
theorem mem_rank3DualCone_iff_coupling_pos (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (Ξ : rank3DualAmbient F) :
    Ξ ∈ rank3DualCone F ↔
      ∀ X ∈ closure (rank3System F hr hs hn).cone, X ≠ 0 → 0 < rank3Coupling F hr hs hn X Ξ := by
  let S := rank3System F hr hs hn
  constructor
  · intro hΞ X hX hX0
    have hopen : IsOpen (rank3DualCone F) :=
      (isOpenRegularConvexCone_iff.mp
        (isHomogeneousCone_iff.mp (isHomogeneousCone_rank3DualCone F hr hs hn)).1).1
    let dΞ : rank3DualAmbient F := rank3DualCoordEquiv F hr hs hn X
    have hcont : Continuous (fun t : ℝ ↦ Ξ - t • dΞ) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ Ξ - t • dΞ) ⁻¹' rank3DualCone F := by simpa using hΞ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont) 0 hmem0
    have hshift : Ξ - (ε / 2) • dΞ ∈ rank3DualCone F :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have hge := rank3Coupling_nonneg_closure_left F hr hs hn hX hshift
    rw [map_sub, map_smul, smul_eq_mul] at hge
    have hself : 0 < rank3Coupling F hr hs hn X dΞ := by
      have hInner : rank3Coupling F hr hs hn X dΞ = S.ambientInner X X := by
        change S.ambientInner X ((rank3DualCoordEquiv F hr hs hn).symm
          (rank3DualCoordEquiv F hr hs hn X)) = S.ambientInner X X
        simp
      rw [hInner]
      have hB := isInnerProductBilin_iff.mp S.isInnerProductBilin_ambientInner
      exact lt_of_le_of_ne (hB.2.1 X) (Ne.symm fun h0 ↦ hX0 (hB.2.2 X h0))
    have hpos : 0 < (ε / 2) * rank3Coupling F hr hs hn X dΞ := mul_pos (half_pos hε) hself
    linarith
  · intro hdual
    obtain ⟨⟨ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ⟩, rfl⟩ := (rank3DualParamEquiv F hr hs hn).surjective Ξ
    rw [mem_rank3DualCone_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext ⟨i, a⟩ ⟨j, b⟩
      cases i using fin3_ind <;> cases j using fin3_ind
      all_goals
        simp only [Matrix.transpose_apply, coe_rank3DualParamEquiv_apply, mkRank3DualMat_apply]
      all_goals
        by_cases hab : a = b
        · subst hab; simp
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]
    · set w1 : ℝ := w ⟨0, ⟨0, zero_lt_one⟩⟩
      set w2 : Fin s → ℝ := fun j ↦ w ⟨1, j⟩
      set w3 : Fin n → ℝ := fun k ↦ w ⟨2, k⟩
      let Xw := rank3ParamEquiv F hr hs hn
        (w1 ^ 2, ∑ j, w2 j ^ 2, ∑ k, w3 k ^ 2,
          (F.rightMatrix w2)ᵀ *ᵥ w3, w1 • w2, w1 • w3)
      have hXw_ne : Xw ≠ 0 := by
        intro h0
        apply hw
        have h1 := congrArg (fun Y ↦ S.diagVal Y 0) h0
        have h2 := congrArg (fun Y ↦ S.diagVal Y 1) h0
        have h3 := congrArg (fun Y ↦ S.diagVal Y 2) h0
        simp only [S, Xw, rank3ParamEquiv_diagVal_0, rank3ParamEquiv_diagVal_1,
          rank3ParamEquiv_diagVal_2, IshiSystem.diagVal_zero] at h1 h2 h3
        have hw1 : w1 = 0 := sq_eq_zero_iff.mp h1
        have hw2 : w2 = 0 := (sum_sq_eq_zero_iff w2).mp h2
        have hw3 : w3 = 0 := (sum_sq_eq_zero_iff w3).mp h3
        ext ⟨i, a⟩
        cases i using fin3_ind
        · have ha : a = ⟨0, zero_lt_one⟩ := fin1_eq rfl a _
          subst ha; exact hw1
        · exact congrFun hw2 a
        · exact congrFun hw3 a
      have hXw_cl : Xw ∈ closure S.cone := by
        refine mem_closure_cone_of_quad_nonneg S Xw fun v ↦ ?_
        rw [quad_rank3_expand S Xw v]
        set u1 : Fin n → ℝ := fun a ↦ v ⟨0, a⟩
        set u2 : Fin r → ℝ := fun b ↦ v ⟨1, b⟩
        set u3 : ℝ := v ⟨2, ⟨0, zero_lt_one⟩⟩
        let q : Fin n → ℝ := w1 • u1 + F.rightMatrix w2 *ᵥ u2 + u3 • w3
        have hq : q ⬝ᵥ q =
            S.diagVal Xw 0 * (u1 ⬝ᵥ u1) + S.diagVal Xw 1 * (u2 ⬝ᵥ u2) +
              S.diagVal Xw 2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ (fun a ↦ v ⟨2, a⟩)) +
              2 * (u2 ⬝ᵥ ((S.offBlock Xw (by decide : (0 : Fin 3) < 1)).1 *ᵥ u1)) +
              2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                ((S.offBlock Xw (by decide : (0 : Fin 3) < 2)).1 *ᵥ u1)) +
              2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                ((S.offBlock Xw (by decide : (1 : Fin 3) < 2)).1 *ᵥ u2)) := by
          have hRu2 : (F.rightMatrix w2 *ᵥ u2) ⬝ᵥ (F.rightMatrix w2 *ᵥ u2) =
              (∑ j, w2 j ^ 2) * (u2 ⬝ᵥ u2) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.mulVec_mulVec,
              F.transpose_rightMatrix_mul_rightMatrix, Matrix.smul_mulVec, Matrix.one_mulVec,
              smul_dotProduct, smul_eq_mul]
          have h10' : u2 ⬝ᵥ ((S.offBlock Xw (by decide : (0 : Fin 3) < 1)).1 *ᵥ u1) =
              w1 * (u1 ⬝ᵥ (F.rightMatrix w2 *ᵥ u2)) := by
            have hblk :
                ((S.offBlock Xw (by decide : (0 : Fin 3) < 1)).1 : Matrix (Fin r) (Fin n) ℝ) =
                  (F.rightMatrix (w1 • w2))ᵀ :=
              rank3ParamEquiv_offBlock_10 F hr hs hn
                (w1 ^ 2) (∑ j, w2 j ^ 2) (∑ k, w3 k ^ 2)
                ((F.rightMatrix w2)ᵀ *ᵥ w3) (w1 • w2) (w1 • w3)
            exact (congrArg (fun M : Matrix (Fin r) (Fin n) ℝ ↦ u2 ⬝ᵥ (M *ᵥ u1)) hblk).trans (by
              rw [map_smul, Matrix.transpose_smul, Matrix.smul_mulVec, dotProduct_smul,
                smul_eq_mul, dotProduct_mulVec, vecMul_transpose, dotProduct_comm])
          have h20' :
              (fun a ↦ v ⟨2, a⟩) ⬝ᵥ ((S.offBlock Xw (by decide : (0 : Fin 3) < 2)).1 *ᵥ u1) =
                u3 * (w1 * (u1 ⬝ᵥ w3)) := by
            have hblk :
                ((S.offBlock Xw (by decide : (0 : Fin 3) < 2)).1 : Matrix (Fin 1) (Fin n) ℝ) =
                  Matrix.of fun _ k ↦ (w1 • w3) k :=
              rank3ParamEquiv_offBlock_20 F hr hs hn
                (w1 ^ 2) (∑ j, w2 j ^ 2) (∑ k, w3 k ^ 2)
                ((F.rightMatrix w2)ᵀ *ᵥ w3) (w1 • w2) (w1 • w3)
            exact (congrArg (fun M : Matrix (Fin 1) (Fin n) ℝ ↦
              (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ (M *ᵥ u1)) hblk).trans (by
                simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul,
                  Fin.sum_univ_one, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                change v ⟨2, ⟨0, zero_lt_one⟩⟩ * (w1 * w3 k * u1 k) =
                  u3 * (w1 * (u1 k * w3 k))
                dsimp only [u3]
                ring)
          have h21' :
              (fun a ↦ v ⟨2, a⟩) ⬝ᵥ ((S.offBlock Xw (by decide : (1 : Fin 3) < 2)).1 *ᵥ u2) =
                u3 * (w3 ⬝ᵥ (F.rightMatrix w2 *ᵥ u2)) := by
            have hblk :
                ((S.offBlock Xw (by decide : (1 : Fin 3) < 2)).1 : Matrix (Fin 1) (Fin r) ℝ) =
                  Matrix.of fun _ i ↦ ((F.rightMatrix w2)ᵀ *ᵥ w3) i :=
              rank3ParamEquiv_offBlock_21 F hr hs hn
                (w1 ^ 2) (∑ j, w2 j ^ 2) (∑ k, w3 k ^ 2)
                ((F.rightMatrix w2)ᵀ *ᵥ w3) (w1 • w2) (w1 • w3)
            have hstep1 :
                (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ
                  ((Matrix.of fun (_ : Fin 1) i ↦ ((F.rightMatrix w2)ᵀ *ᵥ w3) i) *ᵥ u2) =
                u3 * (((F.rightMatrix w2)ᵀ *ᵥ w3) ⬝ᵥ u2) := by
              simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
              rfl
            have hstep2 :
                u3 * (((F.rightMatrix w2)ᵀ *ᵥ w3) ⬝ᵥ u2) =
                u3 * (w3 ⬝ᵥ (F.rightMatrix w2 *ᵥ u2)) := by
              rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
            exact (congrArg (fun M : Matrix (Fin 1) (Fin r) ℝ ↦
              (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ (M *ᵥ u2)) hblk).trans (hstep1.trans hstep2)
          have hu3 : (fun a : Fin (S.n 2) ↦ v ⟨2, a⟩) ⬝ᵥ (fun a : Fin (S.n 2) ↦ v ⟨2, a⟩) =
              u3 ^ 2 := by
            change (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ (fun a : Fin 1 ↦ v ⟨2, a⟩) = u3 ^ 2
            simp only [dotProduct, Fin.sum_univ_one, sq]
            rfl
          rw [h10', h20', h21', hu3]
          simp only [S, Xw, rank3ParamEquiv_diagVal_0, rank3ParamEquiv_diagVal_1,
            rank3ParamEquiv_diagVal_2, q, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, hRu2, dotProduct_self_eq_sum_sq w3,
            dotProduct_comm (F.rightMatrix w2 *ᵥ u2) u1, dotProduct_comm w3 u1,
            dotProduct_comm (F.rightMatrix w2 *ᵥ u2) w3]
          ring
        change 0 ≤ S.diagVal Xw 0 * (u1 ⬝ᵥ u1) + S.diagVal Xw 1 * (u2 ⬝ᵥ u2) +
            S.diagVal Xw 2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ (fun a ↦ v ⟨2, a⟩)) +
            2 * (u2 ⬝ᵥ ((S.offBlock Xw (by decide : (0 : Fin 3) < 1)).1 *ᵥ u1)) +
            2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
              ((S.offBlock Xw (by decide : (0 : Fin 3) < 2)).1 *ᵥ u1)) +
            2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
              ((S.offBlock Xw (by decide : (1 : Fin 3) < 2)).1 *ᵥ u2))
        rw [← hq, dotProduct_self_eq_sum_sq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hcoup : rank3Coupling F hr hs hn Xw
          (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)) =
          star w ⬝ᵥ (rank3DualParamEquiv F hr hs hn (ξ₁₁, ξ₂₂, ξ₃₃, ξ, η, ζ)).1 *ᵥ w := by
        rw [star_trivial, rank3Coupling_apply]
        have hsum : ∀ f : DualBlockIdx s n → ℝ,
            ∑ idx : DualBlockIdx s n, f idx =
              f ⟨0, ⟨0, zero_lt_one⟩⟩ + (∑ j : Fin s, f ⟨1, j⟩) + (∑ k : Fin n, f ⟨2, k⟩) :=
          fun f ↦ by
            rw [Fintype.sum_sigma, Fin.sum_univ_three]
            change (∑ x : Fin 1, f ⟨0, x⟩) + (∑ j : Fin s, f ⟨1, j⟩) +
                (∑ k : Fin n, f ⟨2, k⟩) = _
            rw [Fin.sum_univ_one]
            rfl
        simp only [dotProduct, Matrix.mulVec, coe_rank3DualParamEquiv_apply]
        rw [hsum]
        simp_rw [hsum, mkRank3DualMat_apply, mul_add, Finset.sum_add_distrib]
        have hd1 : ∑ j : Fin s, w2 j * ∑ j' : Fin s, (if j = j' then ξ₂₂ else 0) * w2 j' =
            (∑ j, w2 j ^ 2) * ξ₂₂ := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hd2 : ∑ k : Fin n, w3 k * ∑ k' : Fin n, (if k = k' then ξ₃₃ else 0) * w3 k' =
            (∑ k, w3 k ^ 2) * ξ₃₃ := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hcr : ((F.rightMatrix w2)ᵀ *ᵥ w3) ⬝ᵥ ξ =
            ∑ k : Fin n, w3 k * ∑ j : Fin s, F.leftMatrix ξ k j * w2 j := by
          rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, F.rightMatrix_mulVec,
            ← F.leftMatrix_mulVec]
          simp only [dotProduct, Matrix.mulVec, mul_comm]
        have hcr' : ∑ j : Fin s, w2 j * ∑ k : Fin n, F.leftMatrix ξ k j * w3 k =
            ∑ k : Fin n, w3 k * ∑ j : Fin s, F.leftMatrix ξ k j * w2 j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        change w1 ^ 2 * ξ₁₁ + (∑ j, w2 j ^ 2) * ξ₂₂ + (∑ k, w3 k ^ 2) * ξ₃₃ +
            2 * (((F.rightMatrix w2)ᵀ *ᵥ w3) ⬝ᵥ ξ) +
            2 * (∑ j, (w1 * w2 j) * η j) + 2 * (∑ k, (w1 * w3 k) * ζ k) =
          w1 * (ξ₁₁ * w1) + w1 * (∑ j, η j * w2 j) + w1 * (∑ k, ζ k * w3 k) +
            ((∑ j, w2 j * (η j * w1)) +
              (∑ j, w2 j * ∑ j', (if j = j' then ξ₂₂ else 0) * w2 j') +
              (∑ j, w2 j * ∑ k, F.leftMatrix ξ k j * w3 k)) +
            ((∑ k, w3 k * (ζ k * w1)) +
              (∑ k, w3 k * ∑ j, F.leftMatrix ξ k j * w2 j) +
              (∑ k, w3 k * ∑ k', (if k = k' then ξ₃₃ else 0) * w3 k'))
        rw [hd1, hd2, hcr, hcr']
        have hη : ∑ j, (w1 * w2 j) * η j = w1 * ∑ j, η j * w2 j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hη' : ∑ j, w2 j * (η j * w1) = w1 * ∑ j, η j * w2 j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hζ : ∑ k, (w1 * w3 k) * ζ k = w1 * ∑ k, ζ k * w3 k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hζ' : ∑ k, w3 k * (ζ k * w1) = w1 * ∑ k, ζ k * w3 k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hη, hη', hζ, hζ']
        ring
      rw [← hcoup]
      exact hdual Xw hXw_cl hXw_ne

/-- Second mutual duality characterization:
`Ω = {X ∈ V | ∀ Ξ ∈ closure Ω' \ {0}, (X | Ξ) > 0}`. -/
theorem mem_rank3Cone_iff_coupling_pos (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (X : (rank3System F hr hs hn).ambientSpace) :
    X ∈ (rank3System F hr hs hn).cone ↔
      ∀ Ξ ∈ closure (rank3DualCone F), Ξ ≠ 0 → 0 < rank3Coupling F hr hs hn X Ξ := by
  let S := rank3System F hr hs hn
  let S' := rank3DualSystem F hr hs hn
  constructor
  · intro hX Ξ hΞ hΞ0
    have hopen : IsOpen S.cone := S.isOpen_cone
    let dX : S.ambientSpace := (rank3DualCoordEquiv F hr hs hn).symm Ξ
    have hcont : Continuous (fun t : ℝ ↦ X - t • dX) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ X - t • dX) ⁻¹' S.cone := by simpa using hX
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hcont) 0 hmem0
    have hshift : X - (ε / 2) • dX ∈ S.cone :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have hge := rank3Coupling_nonneg_closure_right F hr hs hn hshift hΞ
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hge
    have hself : 0 < rank3Coupling F hr hs hn dX Ξ := by
      have hInner : rank3Coupling F hr hs hn dX Ξ = S.ambientInner dX dX := rfl
      rw [hInner]
      have hdX0 : dX ≠ 0 := fun h0 ↦ hΞ0 (by
        have := congrArg (rank3DualCoordEquiv F hr hs hn) h0; simpa [dX] using this)
      have hB := isInnerProductBilin_iff.mp S.isInnerProductBilin_ambientInner
      exact lt_of_le_of_ne (hB.2.1 dX) (Ne.symm fun h0 ↦ hdX0 (hB.2.2 dX h0))
    have hpos : 0 < (ε / 2) * rank3Coupling F hr hs hn dX Ξ := mul_pos (half_pos hε) hself
    linarith
  · intro hdual
    obtain ⟨⟨x₁₁, x₂₂, x₃₃, x, y, z⟩, rfl⟩ := (rank3ParamEquiv F hr hs hn).surjective X
    rw [IshiSystem.mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (S.mem_ambientSpace_iff.mp
        (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)).2).1
    · set u1 : Fin n → ℝ := fun k ↦ u ⟨0, k⟩
      set u2 : Fin r → ℝ := fun i ↦ u ⟨1, i⟩
      set u3 : ℝ := u ⟨2, ⟨0, zero_lt_one⟩⟩
      let Ξu := rank3DualParamEquiv F hr hs hn
        (∑ k, u1 k ^ 2, ∑ i, u2 i ^ 2, u3 ^ 2,
          u3 • u2, (F.leftMatrix u2)ᵀ *ᵥ u1, u3 • u1)
      have hΞu_ne : Ξu ≠ 0 := by
        intro h0
        apply hu
        have hY := congrArg (rank3DualEquiv F hr hs hn) h0
        rw [map_zero] at hY
        have hYeq : rank3DualEquiv F hr hs hn Ξu =
            rank3ParamEquiv (swapFormula F) hs hr hn
              (u3 ^ 2, ∑ i, u2 i ^ 2, ∑ k, u1 k ^ 2,
                (F.leftMatrix u2)ᵀ *ᵥ u1, u3 • u2, u3 • u1) :=
          rank3DualEquiv_param F hr hs hn _ _ _ _ _ _
        rw [hYeq] at hY
        have h1 := congrArg (fun Y ↦ S'.diagVal Y 0) hY
        have h2 := congrArg (fun Y ↦ S'.diagVal Y 1) hY
        have h3 := congrArg (fun Y ↦ S'.diagVal Y 2) hY
        simp only [S', rank3DualSystem, rank3ParamEquiv_diagVal_0, rank3ParamEquiv_diagVal_1,
          rank3ParamEquiv_diagVal_2, IshiSystem.diagVal_zero] at h1 h2 h3
        have hu3 : u3 = 0 := sq_eq_zero_iff.mp h1
        have hu2 : u2 = 0 := (sum_sq_eq_zero_iff u2).mp h2
        have hu1 : u1 = 0 := (sum_sq_eq_zero_iff u1).mp h3
        ext ⟨i, a⟩
        cases i using fin3_ind
        · exact congrFun hu1 a
        · exact congrFun hu2 a
        · have ha : a = ⟨0, zero_lt_one⟩ := fin1_eq rfl a _
          subst ha; exact hu3
      have hΞu_cl : Ξu ∈ closure (rank3DualCone F) := by
        let E := rank3DualEquiv F hr hs hn
        have hE_cl : E Ξu ∈ closure S'.cone := by
          refine mem_closure_cone_of_quad_nonneg S' (E Ξu) fun v ↦ ?_
          have hYeq : E Ξu = rank3ParamEquiv (swapFormula F) hs hr hn
              (u3 ^ 2, ∑ i, u2 i ^ 2, ∑ k, u1 k ^ 2,
                (F.leftMatrix u2)ᵀ *ᵥ u1, u3 • u2, u3 • u1) :=
            rank3DualEquiv_param F hr hs hn _ _ _ _ _ _
          rw [hYeq, quad_rank3_expand S' _ v]
          set v3 : Fin n → ℝ := fun k ↦ v ⟨0, k⟩
          set v2 : Fin s → ℝ := fun j ↦ v ⟨1, j⟩
          set v1 : ℝ := v ⟨2, ⟨0, zero_lt_one⟩⟩
          let Y0 := rank3ParamEquiv (swapFormula F) hs hr hn
            (u3 ^ 2, ∑ i, u2 i ^ 2, ∑ k, u1 k ^ 2,
              (F.leftMatrix u2)ᵀ *ᵥ u1, u3 • u2, u3 • u1)
          let q : Fin n → ℝ := u3 • v3 + F.leftMatrix u2 *ᵥ v2 + v1 • u1
          have hq : q ⬝ᵥ q =
              S'.diagVal Y0 0 * (v3 ⬝ᵥ v3) +
              S'.diagVal Y0 1 * (v2 ⬝ᵥ v2) +
              S'.diagVal Y0 2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ (fun a ↦ v ⟨2, a⟩)) +
              2 * (v2 ⬝ᵥ ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 1)).1 *ᵥ v3)) +
              2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 2)).1 *ᵥ v3)) +
              2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                ((S'.offBlock Y0 (by decide : (1 : Fin 3) < 2)).1 *ᵥ v2)) := by
            have hLv2 : (F.leftMatrix u2 *ᵥ v2) ⬝ᵥ (F.leftMatrix u2 *ᵥ v2) =
                (∑ i, u2 i ^ 2) * (v2 ⬝ᵥ v2) := by
              rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.mulVec_mulVec,
                F.transpose_leftMatrix_mul_leftMatrix, Matrix.smul_mulVec, Matrix.one_mulVec,
                smul_dotProduct, smul_eq_mul]
            have h10' : v2 ⬝ᵥ ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 1)).1 *ᵥ v3) =
                u3 * (v3 ⬝ᵥ (F.leftMatrix u2 *ᵥ v2)) := by
              have hblk :
                  ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 1)).1 : Matrix (Fin s) (Fin n) ℝ) =
                    ((swapFormula F).rightMatrix (u3 • u2))ᵀ :=
                rank3ParamEquiv_offBlock_10 (swapFormula F) hs hr hn
                  (u3 ^ 2) (∑ i, u2 i ^ 2) (∑ k, u1 k ^ 2)
                  ((F.leftMatrix u2)ᵀ *ᵥ u1) (u3 • u2) (u3 • u1)
              exact (congrArg (fun M : Matrix (Fin s) (Fin n) ℝ ↦ v2 ⬝ᵥ (M *ᵥ v3)) hblk).trans (by
                rw [swapFormula_rightMatrix, map_smul, Matrix.transpose_smul,
                  Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
                  vecMul_transpose, dotProduct_comm])
            have h20' :
                (fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                  ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 2)).1 *ᵥ v3) =
                v1 * (u3 * (v3 ⬝ᵥ u1)) := by
              have hblk :
                  ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 2)).1 : Matrix (Fin 1) (Fin n) ℝ) =
                    Matrix.of fun _ k ↦ (u3 • u1) k :=
                rank3ParamEquiv_offBlock_20 (swapFormula F) hs hr hn
                  (u3 ^ 2) (∑ i, u2 i ^ 2) (∑ k, u1 k ^ 2)
                  ((F.leftMatrix u2)ᵀ *ᵥ u1) (u3 • u2) (u3 • u1)
              exact (congrArg (fun M : Matrix (Fin 1) (Fin n) ℝ ↦
                (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ (M *ᵥ v3)) hblk).trans (by
                  simp only [dotProduct, Matrix.mulVec, Pi.smul_apply,
                    smul_eq_mul, Fin.sum_univ_one, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  change v ⟨2, ⟨0, zero_lt_one⟩⟩ * (u3 * u1 k * v3 k) =
                    v1 * (u3 * (v3 k * u1 k))
                  dsimp only [v1]
                  ring)
            have h21' :
                (fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                  ((S'.offBlock Y0 (by decide : (1 : Fin 3) < 2)).1 *ᵥ v2) =
                v1 * (u1 ⬝ᵥ (F.leftMatrix u2 *ᵥ v2)) := by
              have hblk :
                  ((S'.offBlock Y0 (by decide : (1 : Fin 3) < 2)).1 : Matrix (Fin 1) (Fin s) ℝ) =
                    Matrix.of fun _ j ↦ ((F.leftMatrix u2)ᵀ *ᵥ u1) j :=
                rank3ParamEquiv_offBlock_21 (swapFormula F) hs hr hn
                  (u3 ^ 2) (∑ i, u2 i ^ 2) (∑ k, u1 k ^ 2)
                  ((F.leftMatrix u2)ᵀ *ᵥ u1) (u3 • u2) (u3 • u1)
              have hstep1 :
                  (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ
                    ((Matrix.of fun (_ : Fin 1) j ↦ ((F.leftMatrix u2)ᵀ *ᵥ u1) j) *ᵥ v2) =
                  v1 * (((F.leftMatrix u2)ᵀ *ᵥ u1) ⬝ᵥ v2) := by
                simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
                rfl
              have hstep2 :
                  v1 * (((F.leftMatrix u2)ᵀ *ᵥ u1) ⬝ᵥ v2) =
                  v1 * (u1 ⬝ᵥ (F.leftMatrix u2 *ᵥ v2)) := by
                rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
              exact (congrArg (fun M : Matrix (Fin 1) (Fin s) ℝ ↦
                (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ (M *ᵥ v2)) hblk).trans (hstep1.trans hstep2)
            have hv1 : (fun a : Fin (S'.n 2) ↦ v ⟨2, a⟩) ⬝ᵥ (fun a : Fin (S'.n 2) ↦ v ⟨2, a⟩) =
                v1 ^ 2 := by
              change (fun a : Fin 1 ↦ v ⟨2, a⟩) ⬝ᵥ (fun a : Fin 1 ↦ v ⟨2, a⟩) = v1 ^ 2
              simp only [dotProduct, Fin.sum_univ_one, sq]
              rfl
            rw [h10', h20', h21', hv1]
            simp only [S', Y0, rank3DualSystem, rank3ParamEquiv_diagVal_0,
              rank3ParamEquiv_diagVal_1, rank3ParamEquiv_diagVal_2, q, add_dotProduct,
              dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hLv2,
              dotProduct_self_eq_sum_sq u1, dotProduct_comm (F.leftMatrix u2 *ᵥ v2) v3,
              dotProduct_comm u1 v3, dotProduct_comm (F.leftMatrix u2 *ᵥ v2) u1]
            ring
          change 0 ≤ S'.diagVal Y0 0 * (v3 ⬝ᵥ v3) + S'.diagVal Y0 1 * (v2 ⬝ᵥ v2) +
              S'.diagVal Y0 2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ (fun a ↦ v ⟨2, a⟩)) +
              2 * (v2 ⬝ᵥ ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 1)).1 *ᵥ v3)) +
              2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                ((S'.offBlock Y0 (by decide : (0 : Fin 3) < 2)).1 *ᵥ v3)) +
              2 * ((fun a ↦ v ⟨2, a⟩) ⬝ᵥ
                ((S'.offBlock Y0 (by decide : (1 : Fin 3) < 2)).1 *ᵥ v2))
          rw [← hq, dotProduct_self_eq_sum_sq]
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hcont : Continuous E.symm := E.symm.toLinearMap.continuous_of_finiteDimensional
        have hmem : E.symm (E Ξu) ∈ E.symm '' closure S'.cone := ⟨E Ξu, hE_cl, rfl⟩
        have hsub : E.symm '' closure S'.cone ⊆ closure (E.symm '' S'.cone) :=
          image_closure_subset_closure_image hcont
        have himg : E.symm '' S'.cone = rank3DualCone F := by
          ext Ξ; constructor
          · rintro ⟨Y, hY, rfl⟩
            rw [← rank3DualEquiv_mem_cone_iff F hr hs hn]; simpa [E] using hY
          · intro hΞ
            exact ⟨E Ξ, (rank3DualEquiv_mem_cone_iff F hr hs hn Ξ).mpr hΞ, by simp [E]⟩
        rw [himg] at hsub
        simpa [E] using hsub hmem
      have hcoup : rank3Coupling F hr hs hn
          (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)) Ξu =
          star u ⬝ᵥ (rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)).1 *ᵥ u := by
        let X0 := rank3ParamEquiv F hr hs hn (x₁₁, x₂₂, x₃₃, x, y, z)
        rw [star_trivial, rank3Coupling_apply, quad_rank3_expand S X0 u]
        have h10' : u2 ⬝ᵥ ((S.offBlock X0 (by decide : (0 : Fin 3) < 1)).1 *ᵥ u1) =
            y ⬝ᵥ ((F.leftMatrix u2)ᵀ *ᵥ u1) := by
          have hblk :
              ((S.offBlock X0 (by decide : (0 : Fin 3) < 1)).1 : Matrix (Fin r) (Fin n) ℝ) =
                (F.rightMatrix y)ᵀ :=
            rank3ParamEquiv_offBlock_10 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
          exact (congrArg (fun M : Matrix (Fin r) (Fin n) ℝ ↦ u2 ⬝ᵥ (M *ᵥ u1)) hblk).trans (by
            rw [dotProduct_mulVec, vecMul_transpose, F.rightMatrix_mulVec,
              ← F.leftMatrix_mulVec, dotProduct_comm, dotProduct_mulVec,
              ← mulVec_transpose, dotProduct_comm])
        have h20' : (fun a ↦ u ⟨2, a⟩) ⬝ᵥ
            ((S.offBlock X0 (by decide : (0 : Fin 3) < 2)).1 *ᵥ u1) = z ⬝ᵥ (u3 • u1) := by
          have hblk :
              ((S.offBlock X0 (by decide : (0 : Fin 3) < 2)).1 : Matrix (Fin 1) (Fin n) ℝ) =
                Matrix.of fun _ k ↦ z k :=
            rank3ParamEquiv_offBlock_20 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
          exact (congrArg (fun M : Matrix (Fin 1) (Fin n) ℝ ↦
            (fun a : Fin 1 ↦ u ⟨2, a⟩) ⬝ᵥ (M *ᵥ u1)) hblk).trans (by
              simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul,
                Fin.sum_univ_one, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              change u ⟨2, ⟨0, zero_lt_one⟩⟩ * (z k * u1 k) = z k * (u3 * u1 k)
              dsimp only [u3]
              ring)
        have h21' : (fun a ↦ u ⟨2, a⟩) ⬝ᵥ
            ((S.offBlock X0 (by decide : (1 : Fin 3) < 2)).1 *ᵥ u2) = x ⬝ᵥ (u3 • u2) := by
          have hblk :
              ((S.offBlock X0 (by decide : (1 : Fin 3) < 2)).1 : Matrix (Fin 1) (Fin r) ℝ) =
                Matrix.of fun _ i ↦ x i :=
            rank3ParamEquiv_offBlock_21 F hr hs hn x₁₁ x₂₂ x₃₃ x y z
          exact (congrArg (fun M : Matrix (Fin 1) (Fin r) ℝ ↦
            (fun a : Fin 1 ↦ u ⟨2, a⟩) ⬝ᵥ (M *ᵥ u2)) hblk).trans (by
              simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul,
                Fin.sum_univ_one, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change u ⟨2, ⟨0, zero_lt_one⟩⟩ * (x i * u2 i) = x i * (u3 * u2 i)
              dsimp only [u3]
              ring)
        have hu3' : (fun a : Fin (S.n 2) ↦ u ⟨2, a⟩) ⬝ᵥ (fun a : Fin (S.n 2) ↦ u ⟨2, a⟩) =
            u3 ^ 2 := by
          change (fun a : Fin 1 ↦ u ⟨2, a⟩) ⬝ᵥ (fun a : Fin 1 ↦ u ⟨2, a⟩) = u3 ^ 2
          simp only [dotProduct, Fin.sum_univ_one, sq]
          rfl
        change x₁₁ * ∑ k, u1 k ^ 2 + x₂₂ * ∑ i, u2 i ^ 2 + x₃₃ * u3 ^ 2 +
            2 * (x ⬝ᵥ (u3 • u2)) + 2 * (y ⬝ᵥ ((F.leftMatrix u2)ᵀ *ᵥ u1)) +
            2 * (z ⬝ᵥ (u3 • u1)) =
          S.diagVal X0 0 * (u1 ⬝ᵥ u1) + S.diagVal X0 1 * (u2 ⬝ᵥ u2) +
            S.diagVal X0 2 * ((fun a ↦ u ⟨2, a⟩) ⬝ᵥ (fun a ↦ u ⟨2, a⟩)) +
            2 * (u2 ⬝ᵥ ((S.offBlock X0 (by decide : (0 : Fin 3) < 1)).1 *ᵥ u1)) +
            2 * ((fun a ↦ u ⟨2, a⟩) ⬝ᵥ
              ((S.offBlock X0 (by decide : (0 : Fin 3) < 2)).1 *ᵥ u1)) +
            2 * ((fun a ↦ u ⟨2, a⟩) ⬝ᵥ
              ((S.offBlock X0 (by decide : (1 : Fin 3) < 2)).1 *ᵥ u2))
        rw [h10', h20', h21', hu3', dotProduct_self_eq_sum_sq u1, dotProduct_self_eq_sum_sq u2]
        simp only [S, X0, rank3ParamEquiv_diagVal_0, rank3ParamEquiv_diagVal_1,
          rank3ParamEquiv_diagVal_2]
        ring
      rw [← hcoup]
      exact hdual Ξu hΞu_cl hΞu_ne

/-- Identification of `dualCone (rank3System F).ambientInner (rank3System F).cone` with the
image of `rank3DualCone F` under `(rank3DualCoordEquiv F).symm`. -/
theorem dualCone_rank3System_eq (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) :
    dualCone (rank3System F hr hs hn).ambientInner (rank3System F hr hs hn).cone =
      (rank3DualCoordEquiv F hr hs hn).symm '' rank3DualCone F := by
  ext Y
  rw [mem_dualCone_iff]
  constructor
  · intro hY
    refine ⟨rank3DualCoordEquiv F hr hs hn Y, ?_, by simp⟩
    rw [mem_rank3DualCone_iff_coupling_pos F hr hs hn]
    intro X hX hX0
    have h := hY X hX hX0
    change 0 < (rank3System F hr hs hn).ambientInner X
      ((rank3DualCoordEquiv F hr hs hn).symm (rank3DualCoordEquiv F hr hs hn Y))
    simpa using h
  · rintro ⟨Ξ, hΞ, rfl⟩ X hX hX0
    exact (mem_rank3DualCone_iff_coupling_pos F hr hs hn Ξ).mp hΞ X hX hX0

end Prop43Part3

/-! ### Section 3: Explicit `(3, 5, 7)` Rank-3 Cone Realization -/

section Example357

/-- Explicit bilinear map `ℝ^3 × ℝ^5 → ℝ^7` realizing Hurwitz admissibility of `(3, 5, 7)`:
`(x₁y₁ + x₂y₄ - x₃y₃, x₁y₂ - x₂y₃ - x₃y₄, x₁y₃ + x₂y₂ + x₃y₁, x₁y₄ - x₂y₁ + x₃y₂,
  x₁y₅, x₂y₅, x₃y₅)`. -/
def bilin357Vec (x : Fin 3 → ℝ) (y : Fin 5 → ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => x 0 * y 0 + x 1 * y 3 - x 2 * y 2
  | ⟨1, _⟩ => x 0 * y 1 - x 1 * y 2 - x 2 * y 3
  | ⟨2, _⟩ => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | ⟨3, _⟩ => x 0 * y 3 - x 1 * y 0 + x 2 * y 1
  | ⟨4, _⟩ => x 0 * y 4
  | ⟨5, _⟩ => x 1 * y 4
  | ⟨6, _⟩ => x 2 * y 4

/-- Explicit Hurwitz sum-of-squares formula of size `(3, 5, 7)`. -/
def formula357 : HurwitzRadon.SumOfSquaresFormula 3 5 7 where
  bilin := LinearMap.mk₂ ℝ bilin357Vec
    (fun x₁ x₂ y ↦ by ext k; fin_cases k <;> simp [bilin357Vec] <;> ring)
    (fun c x y ↦ by ext k; fin_cases k <;> simp [bilin357Vec] <;> ring)
    (fun x y₁ y₂ ↦ by ext k; fin_cases k <;> simp [bilin357Vec] <;> ring)
    (fun c x y ↦ by ext k; fin_cases k <;> simp [bilin357Vec] <;> ring)
  sum_sq x y := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_seven, LinearMap.mk₂_apply,
      bilin357Vec]
    ring

/-- Explicit `7 × 5` left matrix `L(x)` for the `(3, 5, 7)` composition formula. -/
def leftMat357 (x : Fin 3 → ℝ) : Matrix (Fin 7) (Fin 5) ℝ :=
  Matrix.of fun k j ↦
    match k.1, j.1 with
    | 0, 0 => x 0
    | 0, 2 => -x 2
    | 0, 3 => x 1
    | 1, 1 => x 0
    | 1, 2 => -x 1
    | 1, 3 => -x 2
    | 2, 0 => x 2
    | 2, 1 => x 1
    | 2, 2 => x 0
    | 3, 0 => -x 1
    | 3, 1 => x 2
    | 3, 3 => x 0
    | 4, 4 => x 0
    | 5, 4 => x 1
    | 6, 4 => x 2
    | _, _ => 0

/-- Explicit `7 × 3` right matrix `R(y)` for the `(3, 5, 7)` composition formula. -/
def rightMat357 (y : Fin 5 → ℝ) : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of fun k i ↦
    match k.1, i.1 with
    | 0, 0 => y 0
    | 0, 1 => y 3
    | 0, 2 => -y 2
    | 1, 0 => y 1
    | 1, 1 => -y 2
    | 1, 2 => -y 3
    | 2, 0 => y 2
    | 2, 1 => y 1
    | 2, 2 => y 0
    | 3, 0 => y 3
    | 3, 1 => -y 0
    | 3, 2 => y 1
    | 4, 0 => y 4
    | 5, 1 => y 4
    | 6, 2 => y 4
    | _, _ => 0

/-- Agreement of `formula357.leftMatrix x` with the explicit `7 × 5` matrix `leftMat357 x`. -/
theorem formula357_leftMatrix (x : Fin 3 → ℝ) :
    formula357.leftMatrix x = leftMat357 x := by
  ext k j
  have h := congrFun (formula357.leftMatrix_mulVec x (Pi.single j 1)) k
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h
  rw [h]
  fin_cases k <;> fin_cases j <;> simp [formula357, bilin357Vec, leftMat357]

/-- Agreement of `formula357.rightMatrix y` with the explicit `7 × 3` matrix `rightMat357 y`. -/
theorem formula357_rightMatrix (y : Fin 5 → ℝ) :
    formula357.rightMatrix y = rightMat357 y := by
  ext k i
  have h := congrFun (formula357.rightMatrix_mulVec y (Pi.single i 1)) k
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h
  rw [h]
  fin_cases k <;> fin_cases i <;> simp [formula357, bilin357Vec, rightMat357]

/-- The explicit `11 × 11` rank-3 Ishi system realizing `(d₃₂, d₂₁, d₃₁) = (3, 5, 7)`. -/
abbrev cone357System : IshiSystem 3 :=
  rank3System formula357 (by decide) (by decide) (by decide)

/-- The explicit `13 × 13` upper-triangular dual cone for `(3, 5, 7)`. -/
def cone357DualCone : Set (rank3DualAmbient formula357) :=
  rank3DualCone formula357

/-- `cone357System.cone` is an irreducible homogeneous cone of matrix size `11` with structure
constants `(d₃₂, d₂₁, d₃₁) = (3, 5, 7)`. -/
theorem cone357_dims :
    IsIrreducibleHomogeneousCone cone357System.cone ∧
      cone357System.totalDim = 11 ∧
      cone357System.dim 2 1 (by decide) = 3 ∧
      cone357System.dim 1 0 (by decide) = 5 ∧
      cone357System.dim 2 0 (by decide) = 7 := by
  refine ⟨isIrreducibleHomogeneousCone_rank3System formula357 (by decide) (by decide) (by decide),
    ?_, rank3System_dim_21 formula357 (by decide) (by decide) (by decide),
    rank3System_dim_10 formula357 (by decide) (by decide) (by decide),
    rank3System_dim_20 formula357 (by decide) (by decide) (by decide)⟩
  rw [IshiSystem.totalDim_def, Fin.sum_univ_three]
  rfl

/-- `cone357DualCone` is linearly isomorphic to the dual cone of `cone357System.cone` via
`rank3DualCoordEquiv`. -/
theorem dualCone_cone357System_equiv :
    rank3DualCoordEquiv formula357 (by decide) (by decide) (by decide) ''
        dualCone cone357System.ambientInner cone357System.cone =
      cone357DualCone := by
  change rank3DualCoordEquiv formula357 (by decide) (by decide) (by decide) ''
      dualCone (rank3System formula357 (by decide) (by decide) (by decide)).ambientInner
        (rank3System formula357 (by decide) (by decide) (by decide)).cone =
    rank3DualCone formula357
  rw [dualCone_rank3System_eq]
  ext Ξ
  constructor
  · rintro ⟨_, ⟨Ξ', hΞ', rfl⟩, rfl⟩
    simpa [cone357DualCone] using hΞ'
  · intro hΞ
    exact ⟨_, ⟨Ξ, hΞ, rfl⟩, by simp⟩

end Example357

end Papers.arxiv_2405_09089
