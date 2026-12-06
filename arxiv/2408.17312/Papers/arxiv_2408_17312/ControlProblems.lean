module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, James R. Maddison, and
   John W. Pearson, "Automatic Differentiation for All-at-once Systems Arising in Certain
   PDE-Constrained Optimization Problems", arXiv:2408.17312 (v1, Control_Class.tex),
   https://arxiv.org/abs/2408.17312. Original paper copyright (c) 2024 Santolo Leveque,
   James R. Maddison, and John W. Pearson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_17312.InstationaryKKT
public import Papers.arxiv_2408_17312.MatchingPreconditioner
public import Papers.arxiv_2408_17312.StationaryKKT

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Incompressible Saddle-Point KKT Systems, Linearizations, and Model Control Problems

Formalization of coupled incompressible KKT systems, Picard vs. Gauss–Newton linearization, and
model benchmarks from Leveque, Maddison, and Pearson (`arXiv:2408.17312v1`, `Control_Class.tex`):

1. **Incompressible coupled KKT system (`Control_Class.tex:431–603`, Eq. (14))**: indefinite
   velocity KKT `(1,1)`-block `incompressibleVelocityKKT`, SPD-block special case
   `posDef_incompressibleSchurComplement`, inf–sup Schur nonsingularity and indefiniteness
   (`isUnit_incompressibleSchurComplement_velocityKKT`,
   `not_posDef_incompressibleSchurComplement_velocityKKT`), ideal/PCD outer preconditioning,
   stationary/BE/CN specializations, and `exists_incompressibleVelocityKKT_witness`.
2. **Picard vs. Gauss–Newton (`Control_Class.tex:584–802`, Table 1)**: `picardConvectionDiffOp`,
   `scalarPicardOp2D_comm_grad2D`, `gaussNewtonPrimalBlock`, `gaussNewtonConvectionCoupling`,
   `gaussNewtonCoupling_not_gradient_of_non_scalar`, and `isUnit_pcdSchurApprox_iff`.
3. **Model benchmarks (Sections 3.2, 4.1, and 4.2)**: heat boundary vanishing and KKT
   invertibility, Poisson analytical KKT solution on `(-1, 1)^2`, and Navier–Stokes double-vortex
   disjointness, boundary vanishing, and divergence-freeness.
-/

public section

namespace Papers.arxiv_2408_17312

open Matrix
open scoped Kronecker MatrixOrder

/-! ### 1. Incompressible Coupled KKT Saddle-Point System and Inf–Sup Schur Nonsingularity -/

section IncompressibleBasic

variable {v p : Type*}

/-- Block-diagonal negative divergence operator `(I_m ⊗ₖ (-Div))` coupling `m` space–time
velocity levels to `m` pressure levels (`Control_Class.tex`, lines 751–755). -/
@[nolint defsWithUnderscore] def incompressibleDivBlock (m : ℕ) (Div : Matrix p v ℝ) :
    Matrix (Fin m × p) (Fin m × v) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div)

/-- Definitional unfolding of `incompressibleDivBlock`. -/
theorem incompressibleDivBlock_def (m : ℕ) (Div : Matrix p v ℝ) :
    incompressibleDivBlock m Div = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Div) := by rfl

/-- Equivalence splitting `k + k` velocity or pressure blocks into state (`Sum.inl`) and
adjoint (`Sum.inr`) components: `(Fin k × α) ⊕ (Fin k × α) ≃ Fin (k + k) × α`. -/
@[nolint defsWithUnderscore] def incompressibleHalfEquiv (k : ℕ) (α : Type*) :
    (Fin k × α) ⊕ (Fin k × α) ≃ Fin (k + k) × α :=
  (Equiv.sumProdDistrib (Fin k) (Fin k) α).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl α))

/-- Definitional unfolding of `incompressibleHalfEquiv`. -/
theorem incompressibleHalfEquiv_def (k : ℕ) (α : Type*) :
    incompressibleHalfEquiv k α =
      (Equiv.sumProdDistrib (Fin k) (Fin k) α).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl α)) := by rfl

/-- Coupled velocity state–adjoint KKT `(1,1)`-block `[[Mv, Fᵀ], [F, -Cv]]` of Eq. (8)
(`Control_Class.tex`, lines 412–437 and 601–603), reindexed to `Fin (k + k) × v`. -/
@[nolint defsWithUnderscore]
def incompressibleVelocityKKT (k : ℕ) (Mv F Cv : Matrix (Fin k × v) (Fin k × v) ℝ) :
    Matrix (Fin (k + k) × v) (Fin (k + k) × v) ℝ :=
  Matrix.reindex (incompressibleHalfEquiv k v) (incompressibleHalfEquiv k v)
    (allAtOnceMatrix Mv F F Cv)

/-- Definitional unfolding of `incompressibleVelocityKKT`. -/
theorem incompressibleVelocityKKT_def (k : ℕ) (Mv F Cv : Matrix (Fin k × v) (Fin k × v) ℝ) :
    incompressibleVelocityKKT k Mv F Cv =
      Matrix.reindex (incompressibleHalfEquiv k v) (incompressibleHalfEquiv k v)
        (allAtOnceMatrix Mv F F Cv) := by rfl

/-- Coupled velocity–pressure KKT saddle-point matrix `[[A, Bᵀ], [B, 0]]` with
`B = incompressibleDivBlock m Div` and zero `(2,2)` pressure block. -/
@[nolint defsWithUnderscore]
def incompressibleAllAtOnceMatrix (m : ℕ) (A : Matrix (Fin m × v) (Fin m × v) ℝ)
    (Div : Matrix p v ℝ) :
    Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ :=
  allAtOnceMatrix A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0

/-- Definitional unfolding of `incompressibleAllAtOnceMatrix`. -/
theorem incompressibleAllAtOnceMatrix_def (m : ℕ) (A : Matrix (Fin m × v) (Fin m × v) ℝ)
    (Div : Matrix p v ℝ) :
    incompressibleAllAtOnceMatrix m A Div =
      allAtOnceMatrix A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0 := by rfl

/-- Symmetry of `incompressibleVelocityKKT` when `Mv` and `Cv` are symmetric. -/
theorem isSymm_incompressibleVelocityKKT (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.IsSymm) (hCv : Cv.IsSymm)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) :
    (incompressibleVelocityKKT k Mv F Cv).IsSymm := by
  have hA : (allAtOnceMatrix Mv F F Cv).IsSymm := by
    rw [allAtOnceMatrix_same_eq_stabilizedSaddleMatrix]
    exact isSymm_stabilizedSaddleMatrix hMv hCv F
  ext x y
  simp only [incompressibleVelocityKKT_def, transpose_apply, reindex_apply, submatrix_apply]
  exact congrFun (congrFun hA.eq ((incompressibleHalfEquiv k v).symm x))
    ((incompressibleHalfEquiv k v).symm y)

/-- Symmetry of `incompressibleAllAtOnceMatrix` when `A` is symmetric. -/
theorem isSymm_incompressibleAllAtOnceMatrix (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.IsSymm) (Div : Matrix p v ℝ) :
    (incompressibleAllAtOnceMatrix m A Div).IsSymm := by
  rw [incompressibleAllAtOnceMatrix_def, allAtOnceMatrix_same_eq_stabilizedSaddleMatrix]
  exact isSymm_stabilizedSaddleMatrix hA isSymm_zero _

/-- Discrete inf–sup / full row-rank preservation: if `Divᵀ` is injective (no spurious pressure
modes), then `(incompressibleDivBlock m Div)ᵀ` is injective for every `m : ℕ`. -/
theorem injective_incompressibleDivBlock_transpose [Fintype p] (m : ℕ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec) :
    Function.Injective (incompressibleDivBlock m Div)ᵀ.mulVec := by
  have htr : (incompressibleDivBlock m Div)ᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Divᵀ) := by
    ext ⟨k, j⟩ ⟨k', i⟩
    simp only [incompressibleDivBlock, transpose_apply, kroneckerMap_apply]
    by_cases hk : k' = k
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  have heval : ∀ (q : Fin m × p → ℝ) (k : Fin m) (j : v),
      (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (-Divᵀ)) *ᵥ q) (k, j) =
        -(Divᵀ *ᵥ fun i ↦ q (k, i)) j := fun q k j ↦ by
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk'])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    simp [Finset.sum_neg_distrib]
  intro q₁ q₂ heq
  ext ⟨k, j⟩
  have hslice : (fun i ↦ q₁ (k, i)) = fun i ↦ q₂ (k, i) := hDiv (funext fun i ↦ by
    have h1 := congrFun heq (k, i)
    rw [htr, heval q₁ k i, heval q₂ k i, neg_inj] at h1
    exact h1)
  exact congrFun hslice j

/-- **Indefiniteness of the velocity KKT block**: for nonempty `v`, `0 < k`, `Mv.PosDef`, and
`Cv.PosDef`, `incompressibleVelocityKKT k Mv F Cv` is neither positive definite nor negative
definite. -/
theorem not_posDef_incompressibleVelocityKKT [Finite v] [Nonempty v] (k : ℕ) (hk : 0 < k)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) :
    ¬ (incompressibleVelocityKKT k Mv F Cv).PosDef ∧
      ¬ (-incompressibleVelocityKKT k Mv F Cv).PosDef := by
  classical
  let _ : Fintype v := Fintype.ofFinite v
  let v₀ : v := Classical.arbitrary v
  let i₀ : Fin k := ⟨0, hk⟩
  let e := incompressibleHalfEquiv k v
  constructor
  · intro hpd
    let x : Fin (k + k) × v → ℝ := fun z ↦ if z = e (Sum.inr (i₀, v₀)) then 1 else 0
    have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 (e (Sum.inr (i₀, v₀)))
    have hpos := hpd.dotProduct_mulVec_pos hx
    have hquad : x ⬝ᵥ (incompressibleVelocityKKT k Mv F Cv *ᵥ x) = -Cv (i₀, v₀) (i₀, v₀) := by
      simp [x, dotProduct, mulVec, incompressibleVelocityKKT_def, e, allAtOnceMatrix_apply₂₂]
    rw [star_trivial, hquad] at hpos
    linarith [hCv.diag_pos (i := (i₀, v₀))]
  · intro hpd
    let x : Fin (k + k) × v → ℝ := fun z ↦ if z = e (Sum.inl (i₀, v₀)) then 1 else 0
    have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 (e (Sum.inl (i₀, v₀)))
    have hpos := hpd.dotProduct_mulVec_pos hx
    have hquad : x ⬝ᵥ ((-incompressibleVelocityKKT k Mv F Cv) *ᵥ x) = -Mv (i₀, v₀) (i₀, v₀) := by
      simp [x, dotProduct, mulVec, incompressibleVelocityKKT_def, e, allAtOnceMatrix_apply₁₁]
    rw [star_trivial, hquad] at hpos
    linarith [hMv.diag_pos (i := (i₀, v₀))]

end IncompressibleBasic

section IncompressibleSchurAndPrecond

variable {v p : Type*} [Fintype v] [DecidableEq v]

/-- Exact negative pressure Schur complement `B * A⁻¹ * Bᵀ` for `incompressibleAllAtOnceMatrix`. -/
@[nolint defsWithUnderscore] noncomputable def incompressibleSchurComplement (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    Matrix (Fin m × p) (Fin m × p) ℝ :=
  negSchurComplement A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0

/-- Definitional unfolding of `incompressibleSchurComplement`. -/
theorem incompressibleSchurComplement_def (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    incompressibleSchurComplement m A Div =
      negSchurComplement A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0 := by rfl

/-- Ideal outer block lower-triangular preconditioner `[[A, 0], [B, -S]]` for the coupled
incompressible system. -/
@[nolint defsWithUnderscore] noncomputable def incompressibleIdealPrecond (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ :=
  idealBlockPrecond A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0

/-- Definitional unfolding of `incompressibleIdealPrecond`. -/
theorem incompressibleIdealPrecond_def (m : ℕ)
    (A : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ) :
    incompressibleIdealPrecond m A Div =
      idealBlockPrecond A (incompressibleDivBlock m Div) (incompressibleDivBlock m Div) 0 := by rfl

/-- Approximate outer block lower-triangular preconditioner using `pcdSchurApprox m Kp Ap Mp`. -/
@[nolint defsWithUnderscore]
noncomputable def incompressiblePCDPrecond [Fintype p] [DecidableEq p] (m : ℕ)
    (ATilde : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ)
    (Kp : Matrix p p ℝ) (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ :=
  approxBlockPrecond ATilde (incompressibleDivBlock m Div) (pcdSchurApprox m Kp Ap Mp)

omit [Fintype v] [DecidableEq v] in
/-- Definitional unfolding of `incompressiblePCDPrecond`. -/
theorem incompressiblePCDPrecond_def [Fintype p] [DecidableEq p] (m : ℕ)
    (ATilde : Matrix (Fin m × v) (Fin m × v) ℝ) (Div : Matrix p v ℝ)
    (Kp : Matrix p p ℝ) (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    incompressiblePCDPrecond m ATilde Div Kp Ap Mp =
      approxBlockPrecond ATilde (incompressibleDivBlock m Div) (pcdSchurApprox m Kp Ap Mp) := by rfl

private lemma isUnit_reindex_self_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) :
    IsUnit (Matrix.reindex e e M) ↔ IsUnit M := by
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]

omit [Fintype v] [DecidableEq v] in
private lemma reindex_mul_reindex {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ') (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e₂.symm.sum_comp fun j ↦ A (e₁.symm i) j * B j (e₃.symm k)

omit [Fintype v] [DecidableEq v] in
private lemma incompressibleDivBlock_half_eq (k : ℕ) (Div : Matrix p v ℝ) :
    incompressibleDivBlock (k + k) Div =
      Matrix.reindex (incompressibleHalfEquiv k p) (incompressibleHalfEquiv k v)
        (Matrix.fromBlocks (incompressibleDivBlock k Div) 0 0 (incompressibleDivBlock k Div)) := by
  ext x y
  obtain ⟨x', rfl⟩ := (incompressibleHalfEquiv k p).surjective x
  obtain ⟨y', rfl⟩ := (incompressibleHalfEquiv k v).surjective y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hne : ∀ a b : Fin k, Fin.castAdd k a ≠ b.addNat k := fun a b h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rcases x' with ⟨i, ip⟩ | ⟨i, ip⟩ <;> rcases y' with ⟨j, jv⟩ | ⟨j, jv⟩ <;>
    simp [incompressibleDivBlock, incompressibleHalfEquiv, kroneckerMap_apply, Matrix.one_apply,
      hne, Ne.symm (hne _ _)]

private lemma reindex_incompressibleSchurComplement_velocityKKT
    (k : ℕ) (Mv F Cv : Matrix (Fin k × v) (Fin k × v) ℝ) (Div : Matrix p v ℝ) :
    let B₀ := incompressibleDivBlock k Div
    let B₂ := Matrix.fromBlocks B₀ 0 0 B₀
    let A₀ := allAtOnceMatrix Mv F F Cv
    Matrix.reindex (incompressibleHalfEquiv k p).symm (incompressibleHalfEquiv k p).symm
        (incompressibleSchurComplement (k + k) (incompressibleVelocityKKT k Mv F Cv) Div) =
      B₂ * A₀⁻¹ * B₂ᵀ := by
  intro B₀ B₂ A₀
  have hB : incompressibleDivBlock (k + k) Div =
      Matrix.reindex (incompressibleHalfEquiv k p) (incompressibleHalfEquiv k v) B₂ :=
    incompressibleDivBlock_half_eq k Div
  have hBt : (incompressibleDivBlock (k + k) Div)ᵀ =
      Matrix.reindex (incompressibleHalfEquiv k v) (incompressibleHalfEquiv k p) B₂ᵀ := by
    rw [hB, Matrix.transpose_reindex]
  have hAinv : (incompressibleVelocityKKT k Mv F Cv)⁻¹ =
      Matrix.reindex (incompressibleHalfEquiv k v) (incompressibleHalfEquiv k v) A₀⁻¹ := by
    rw [incompressibleVelocityKKT_def, Matrix.inv_reindex]
  rw [incompressibleSchurComplement_def, negSchurComplement_def, zero_add, hBt, hB, hAinv,
    reindex_mul_reindex, reindex_mul_reindex]
  simp [Matrix.reindex_apply]

omit [Fintype v] [DecidableEq v] in
private lemma posDef_inv_of_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.PosDef) : M⁻¹.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨by rw [IsHermitian,
    conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hM.isHermitian.isSymm.eq],
    fun x hx ↦ ?_⟩
  have hAx : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit), one_mulVec]
  have hne : M⁻¹ *ᵥ x ≠ 0 := fun h0 ↦ hx (by rw [← hAx, h0, mulVec_zero])
  have hpos := hM.dotProduct_mulVec_pos hne
  rw [star_trivial, hAx] at hpos; rw [star_trivial, dotProduct_comm]; exact hpos

/-- **SPD-block special case**: when the velocity `(1,1)`-block `A` is itself symmetric positive
definite (`A.PosDef`, e.g., a pure primal velocity operator) and `Divᵀ` is injective,
`incompressibleSchurComplement m A Div` is positive definite. For the full coupled optimal control
KKT `(1,1)`-block `incompressibleVelocityKKT` (which is symmetric indefinite), see
`isUnit_incompressibleSchurComplement_velocityKKT` and
`not_posDef_incompressibleSchurComplement_velocityKKT`. -/
theorem posDef_incompressibleSchurComplement [Fintype p] (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : A.PosDef)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    (incompressibleSchurComplement m A Div).PosDef := by
  let B := incompressibleDivBlock m Div
  have hAinv := posDef_inv_of_posDef hA
  refine posDef_iff_dotProduct_mulVec.mpr ⟨by rw [IsHermitian,
    conjTranspose_eq_transpose_of_trivial, incompressibleSchurComplement_def,
    negSchurComplement_def, zero_add, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_transpose, hAinv.isHermitian.isSymm.eq, Matrix.mul_assoc], fun q hq ↦ ?_⟩
  rw [star_trivial, incompressibleSchurComplement_def, negSchurComplement_def, zero_add]
  have hBtq : Bᵀ *ᵥ q ≠ 0 := fun h0 ↦
    hq (injective_incompressibleDivBlock_transpose m hDiv (by rw [h0, mulVec_zero]))
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    ← mulVec_mulVec, dotProduct_comm]
  simpa only [star_trivial] using hAinv.dotProduct_mulVec_pos hBtq

/-- Invertibility of the indefinite velocity state–adjoint KKT `(1,1)`-block
`incompressibleVelocityKKT k Mv F Cv` for any `Mv.PosDef`, `Cv.PosDef`, and arbitrary `F`. -/
theorem isUnit_incompressibleVelocityKKT (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) :
    IsUnit (incompressibleVelocityKKT k Mv F Cv) := by
  rw [incompressibleVelocityKKT_def, isUnit_reindex_self_iff,
    isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement _ _ _ hMv.isUnit]
  have hMv_inv := posDef_inv_of_posDef hMv
  have hpsd : (F * Mv⁻¹ * Fᵀ).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [IsHermitian,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      transpose_transpose, hMv_inv.isHermitian.isSymm.eq, Matrix.mul_assoc], fun x ↦ ?_⟩
    rw [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm, ← mulVec_mulVec, dotProduct_comm]
    simpa only [star_trivial] using hMv_inv.posSemidef.dotProduct_mulVec_nonneg (Fᵀ *ᵥ x)
  rw [negSchurComplement_same_eq_stabilizedSchur]
  exact (by simpa [Matrix.stabilizedSchur_def, add_comm] using hCv.add_posSemidef hpsd :
    (stabilizedSchur Mv F Cv).PosDef).isUnit

/-- Symmetry of the exact pressure Schur complement `incompressibleSchurComplement` associated with
`incompressibleVelocityKKT k Mv F Cv`. -/
theorem isSymm_incompressibleSchurComplement_velocityKKT (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.IsSymm) (hCv : Cv.IsSymm)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) (Div : Matrix p v ℝ) :
    (incompressibleSchurComplement (k + k) (incompressibleVelocityKKT k Mv F Cv) Div).IsSymm := by
  have hAinv : (incompressibleVelocityKKT k Mv F Cv)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, transpose_nonsing_inv, (isSymm_incompressibleVelocityKKT k hMv hCv F).eq]
  rw [incompressibleSchurComplement_def, negSchurComplement_def, zero_add, Matrix.IsSymm,
    Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hAinv.eq, Matrix.mul_assoc]

omit [DecidableEq v] in
private lemma velocityKKT_quad_identity (k : ℕ)
    {Mv F Cv : Matrix (Fin k × v) (Fin k × v) ℝ} {u₁ u₂ w₁ w₂ : Fin k × v → ℝ}
    (hAu : allAtOnceMatrix Mv F F Cv *ᵥ Sum.elim u₁ u₂ = Sum.elim w₁ w₂) :
    u₁ ⬝ᵥ (Mv *ᵥ u₁) + u₂ ⬝ᵥ (Cv *ᵥ u₂) = u₁ ⬝ᵥ w₁ - u₂ ⬝ᵥ w₂ := by
  have hA₁ : Mv *ᵥ u₁ + Fᵀ *ᵥ u₂ = w₁ := funext fun i ↦ by
    simpa [allAtOnceMatrix_def, fromBlocks_mulVec] using congrFun hAu (Sum.inl i)
  have hA₂ : F *ᵥ u₁ - Cv *ᵥ u₂ = w₂ := funext fun i ↦ by
    simpa [allAtOnceMatrix_def, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec] using
      congrFun hAu (Sum.inr i)
  have h1 := congrArg (u₁ ⬝ᵥ ·) hA₁; have h2 := congrArg (u₂ ⬝ᵥ ·) hA₂
  have hcross : u₁ ⬝ᵥ (Fᵀ *ᵥ u₂) = u₂ ⬝ᵥ (F *ᵥ u₁) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rw [dotProduct_add, hcross] at h1; rw [dotProduct_sub] at h2; linarith

/-- **Inf–sup Schur complement nonsingularity for the indefinite velocity KKT block**: when
`Mv.PosDef`, `Cv.PosDef`, and `Divᵀ` is injective (discrete inf–sup stability), the exact pressure
Schur complement `incompressibleSchurComplement (k + k) (incompressibleVelocityKKT k Mv F Cv) Div`
is invertible for **arbitrary** forward block `F`. -/
theorem isUnit_incompressibleSchurComplement_velocityKKT [Fintype p] [DecidableEq p] (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec) :
    IsUnit (incompressibleSchurComplement (k + k) (incompressibleVelocityKKT k Mv F Cv) Div) := by
  let B₀ := incompressibleDivBlock k Div; let B₂ := Matrix.fromBlocks B₀ 0 0 B₀
  let A₀ := allAtOnceMatrix Mv F F Cv
  rw [← isUnit_reindex_self_iff (incompressibleHalfEquiv k p).symm,
    reindex_incompressibleSchurComplement_velocityKKT k Mv F Cv Div,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hA₀ : IsUnit A₀ :=
    (isUnit_reindex_self_iff (incompressibleHalfEquiv k v) A₀).mp
      (isUnit_incompressibleVelocityKKT k hMv hCv F)
  by_contra hdet
  obtain ⟨q, hq_ne, hSq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : (Fin k × v) ⊕ (Fin k × v) → ℝ := A₀⁻¹ *ᵥ (B₂ᵀ *ᵥ q)
  have hAu : A₀ *ᵥ u = B₂ᵀ *ᵥ q := by
    dsimp [u]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv A₀ (A₀.isUnit_iff_isUnit_det.mp hA₀),
      one_mulVec]
  have hBu : B₂ *ᵥ u = 0 := by
    dsimp only [u, B₂, A₀]; rw [← mulVec_mulVec, ← mulVec_mulVec] at hSq; exact hSq
  let u₁ := u ∘ Sum.inl; let u₂ := u ∘ Sum.inr; let q₁ := q ∘ Sum.inl; let q₂ := q ∘ Sum.inr
  have hu_eq : u = Sum.elim u₁ u₂ := funext fun x ↦ by rcases x with x | x <;> rfl
  have hq_eq : q = Sum.elim q₁ q₂ := funext fun x ↦ by rcases x with x | x <;> rfl
  have hB₁ : B₀ *ᵥ u₁ = 0 := funext fun i ↦ by
    have hi := congrFun hBu (Sum.inl i); rw [hu_eq] at hi; simpa [B₂, fromBlocks_mulVec] using hi
  have hB₂ : B₀ *ᵥ u₂ = 0 := funext fun i ↦ by
    have hi := congrFun hBu (Sum.inr i); rw [hu_eq] at hi; simpa [B₂, fromBlocks_mulVec] using hi
  have hBtq : B₂ᵀ *ᵥ q = Sum.elim (B₀ᵀ *ᵥ q₁) (B₀ᵀ *ᵥ q₂) := by
    rw [hq_eq]; ext (i | i) <;> simp [B₂, fromBlocks_transpose, fromBlocks_mulVec]
  rw [hu_eq, hBtq] at hAu
  have hquad := velocityKKT_quad_identity k hAu
  have hdot0 : ∀ (M : Matrix (Fin k × p) (Fin k × v) ℝ) (x : Fin k × v → ℝ) (y : Fin k × p → ℝ),
      M *ᵥ x = 0 → x ⬝ᵥ (Mᵀ *ᵥ y) = 0 := fun M x y hMx ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hMx, zero_dotProduct]
  rw [hdot0 B₀ u₁ q₁ hB₁, hdot0 B₀ u₂ q₂ hB₂, sub_zero] at hquad
  have hu₁_zero : u₁ = 0 := by_contra fun hne ↦ by
    have hp1 := hMv.dotProduct_mulVec_pos hne
    have hp2 := hCv.posSemidef.dotProduct_mulVec_nonneg u₂
    rw [star_trivial] at hp1 hp2; linarith
  have hu₂_zero : u₂ = 0 := by_contra fun hne ↦ by
    have hp1 := hMv.posSemidef.dotProduct_mulVec_nonneg u₁
    have hp2 := hCv.dotProduct_mulVec_pos hne
    rw [star_trivial] at hp1 hp2; linarith
  rw [hu₁_zero, hu₂_zero, Sum.elim_zero_zero, mulVec_zero] at hAu
  have hBtinj := injective_incompressibleDivBlock_transpose k hDiv
  have hq₁_zero : q₁ = 0 := hBtinj (funext fun i ↦ by simpa using congrFun hAu.symm (Sum.inl i))
  have hq₂_zero : q₂ = 0 := hBtinj (funext fun i ↦ by simpa using congrFun hAu.symm (Sum.inr i))
  exact hq_ne (by rw [hq_eq, hq₁_zero, hq₂_zero]; ext (x | x) <;> rfl)

/-- **Indefiniteness of the exact pressure Schur complement**: for nonempty `p`, `0 < k`,
`Mv.PosDef`, `Cv.PosDef`, and injective `Divᵀ`, the exact pressure Schur complement of the coupled
incompressible optimal control system is neither positive definite nor negative definite. -/
theorem not_posDef_incompressibleSchurComplement_velocityKKT [Fintype p] [Nonempty p]
    (k : ℕ) (hk : 0 < k) {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ}
    (hMv : Mv.PosDef) (hCv : Cv.PosDef) (F : Matrix (Fin k × v) (Fin k × v) ℝ)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    ¬ (incompressibleSchurComplement (k + k) (incompressibleVelocityKKT k Mv F Cv) Div).PosDef ∧
      ¬ (-(incompressibleSchurComplement (k + k)
        (incompressibleVelocityKKT k Mv F Cv) Div)).PosDef := by
  classical
  let eₚ := incompressibleHalfEquiv k p; let B₀ := incompressibleDivBlock k Div
  let B₂ := Matrix.fromBlocks B₀ 0 0 B₀; let A₀ := allAtOnceMatrix Mv F F Cv
  let S := incompressibleSchurComplement (k + k) (incompressibleVelocityKKT k Mv F Cv) Div
  have hSre : Matrix.reindex eₚ.symm eₚ.symm S = B₂ * A₀⁻¹ * B₂ᵀ :=
    reindex_incompressibleSchurComplement_velocityKKT k Mv F Cv Div
  have hA₀ : IsUnit A₀ := (isUnit_reindex_self_iff (incompressibleHalfEquiv k v) A₀).mp
    (isUnit_incompressibleVelocityKKT k hMv hCv F)
  let q₀ : Fin k × p → ℝ := fun z ↦ if z = (⟨0, hk⟩, Classical.arbitrary p) then 1 else 0
  have hq₀ : q₀ ≠ 0 := fun h0 ↦ by simpa [q₀] using congrFun h0 (⟨0, hk⟩, Classical.arbitrary p)
  have hw_ne : B₀ᵀ *ᵥ q₀ ≠ 0 :=
    fun h0 ↦ hq₀ (injective_incompressibleDivBlock_transpose k hDiv (by rw [h0, mulVec_zero]))
  have hquad_re : ∀ y : (Fin k × p) ⊕ (Fin k × p) → ℝ,
      (y ∘ eₚ.symm) ⬝ᵥ (S *ᵥ (y ∘ eₚ.symm)) = y ⬝ᵥ ((B₂ * A₀⁻¹ * B₂ᵀ) *ᵥ y) := fun y ↦ by
    rw [← hSre, dotProduct, dotProduct]
    simp only [mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Function.comp_apply]
    rw [← eₚ.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.symm_apply_apply]; congr 1
    exact (eₚ.sum_comp fun j ↦ S (eₚ i) j * y (eₚ.symm j)).symm.trans (by simp)
  have hrel : ∀ {y : (Fin k × p) ⊕ (Fin k × p) → ℝ} {w₁ w₂ : Fin k × v → ℝ},
      B₂ᵀ *ᵥ y = Sum.elim w₁ w₂ → Sum.elim w₁ w₂ ≠ 0 →
      0 < ((A₀⁻¹ *ᵥ (B₂ᵀ *ᵥ y)) ∘ Sum.inl) ⬝ᵥ w₁ -
          ((A₀⁻¹ *ᵥ (B₂ᵀ *ᵥ y)) ∘ Sum.inr) ⬝ᵥ w₂ ∧
        y ⬝ᵥ ((B₂ * A₀⁻¹ * B₂ᵀ) *ᵥ y) = ((A₀⁻¹ *ᵥ (B₂ᵀ *ᵥ y)) ∘ Sum.inl) ⬝ᵥ w₁ +
          ((A₀⁻¹ *ᵥ (B₂ᵀ *ᵥ y)) ∘ Sum.inr) ⬝ᵥ w₂ := fun {y w₁ w₂} hBty hw ↦ by
    let u := A₀⁻¹ *ᵥ (B₂ᵀ *ᵥ y); let u₁ := u ∘ Sum.inl; let u₂ := u ∘ Sum.inr
    have hu_eq : u = Sum.elim u₁ u₂ := funext fun x ↦ by rcases x with x | x <;> rfl
    have hAu : A₀ *ᵥ u = B₂ᵀ *ᵥ y := by
      dsimp [u]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv A₀ (A₀.isUnit_iff_isUnit_det.mp hA₀),
        one_mulVec]
    have hu_ne : Sum.elim u₁ u₂ ≠ 0 := fun h0 ↦ hw (by rw [← hBty, ← hAu, hu_eq, h0, mulVec_zero])
    rw [hu_eq, hBty] at hAu
    have hps : 0 < u₁ ⬝ᵥ (Mv *ᵥ u₁) + u₂ ⬝ᵥ (Cv *ᵥ u₂) := by
      by_cases hu1 : u₁ = 0
      · have hu2 : u₂ ≠ 0 := fun h2 ↦ hu_ne (by rw [hu1, h2]; ext (x | x) <;> rfl)
        simpa [hu1] using hCv.dotProduct_mulVec_pos hu2
      · have hp1 := hMv.dotProduct_mulVec_pos hu1
        have hp2 := hCv.posSemidef.dotProduct_mulVec_nonneg u₂
        rw [star_trivial] at hp1 hp2; linarith
    have hdot : (B₂ᵀ *ᵥ y) ⬝ᵥ u = u₁ ⬝ᵥ w₁ + u₂ ⬝ᵥ w₂ := by
      rw [hBty, hu_eq]; simp [dotProduct, Fintype.sum_sum_type, mul_comm]
    refine ⟨velocityKKT_quad_identity k hAu ▸ hps, ?_⟩
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      ← mulVec_mulVec, dotProduct_comm]
    exact hdot
  refine ⟨fun hpd ↦ ?_, fun hpd ↦ ?_⟩
  · let y : (Fin k × p) ⊕ (Fin k × p) → ℝ := Sum.elim 0 q₀
    have hy : y ∘ eₚ.symm ≠ 0 := fun h0 ↦ by
      simpa [y, q₀] using congrFun h0 (eₚ (Sum.inr (⟨0, hk⟩, Classical.arbitrary p)))
    have hpos := hpd.dotProduct_mulVec_pos hy; rw [star_trivial, hquad_re y] at hpos
    have hBty : B₂ᵀ *ᵥ y = Sum.elim (0 : Fin k × v → ℝ) (B₀ᵀ *ᵥ q₀) := by
      ext (i | i) <;> simp [B₂, y, fromBlocks_transpose, fromBlocks_mulVec]
    obtain ⟨hp, hs⟩ := hrel hBty fun h0 ↦ hw_ne (funext fun i ↦ congrFun h0 (Sum.inr i))
    rw [dotProduct_zero, zero_sub] at hp; rw [dotProduct_zero, zero_add] at hs; linarith
  · let y : (Fin k × p) ⊕ (Fin k × p) → ℝ := Sum.elim q₀ 0
    have hy : y ∘ eₚ.symm ≠ 0 := fun h0 ↦ by
      simpa [y, q₀] using congrFun h0 (eₚ (Sum.inl (⟨0, hk⟩, Classical.arbitrary p)))
    have hpos := hpd.dotProduct_mulVec_pos hy
    rw [star_trivial, neg_mulVec, dotProduct_neg, hquad_re y] at hpos
    have hBty : B₂ᵀ *ᵥ y = Sum.elim (B₀ᵀ *ᵥ q₀) (0 : Fin k × v → ℝ) := by
      ext (i | i) <;> simp [B₂, y, fromBlocks_transpose, fromBlocks_mulVec]
    obtain ⟨hp, hs⟩ := hrel hBty fun h0 ↦ hw_ne (funext fun i ↦ congrFun h0 (Sum.inl i))
    rw [dotProduct_zero, sub_zero] at hp; rw [dotProduct_zero, add_zero] at hs; linarith

variable [Fintype p] [DecidableEq p]

/-- Invertibility of `incompressibleAllAtOnceMatrix` whenever `A` and the exact pressure Schur
complement `incompressibleSchurComplement m A Div` are invertible (without assuming `A.PosDef`).
-/
theorem isUnit_incompressibleAllAtOnceMatrix (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : IsUnit A)
    {Div : Matrix p v ℝ} (hS : IsUnit (incompressibleSchurComplement m A Div)) :
    IsUnit (incompressibleAllAtOnceMatrix m A Div) := by
  rw [incompressibleAllAtOnceMatrix_def,
    isUnit_allAtOnceMatrix_iff_isUnit_negSchurComplement _ _ _ hA]
  exact hS

/-- Real spectrum of the ideally preconditioned incompressible system equals `{1}` whenever `A` and
`incompressibleSchurComplement m A Div` are invertible. -/
theorem spectrum_incompressibleIdealPrecond_real (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : IsUnit A)
    {Div : Matrix p v ℝ} (hS : IsUnit (incompressibleSchurComplement m A Div)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ
      ((incompressibleIdealPrecond m A Div)⁻¹ * incompressibleAllAtOnceMatrix m A Div)) :
    μ = 1 := by
  by_cases hne : Nonempty ((Fin m × v) ⊕ (Fin m × p))
  · rw [incompressibleIdealPrecond_def, incompressibleAllAtOnceMatrix_def,
      spectrum_idealPrecond_real hA hS] at hμ
    exact Set.mem_singleton_iff.mp hμ
  · have : IsEmpty ((Fin m × v) ⊕ (Fin m × p)) := not_nonempty_iff.mp hne
    have : Subsingleton (Matrix ((Fin m × v) ⊕ (Fin m × p)) ((Fin m × v) ⊕ (Fin m × p)) ℝ) :=
      inferInstance
    rw [spectrum.of_subsingleton] at hμ; exact False.elim hμ

/-- Minimal polynomial degree of `(incompressibleIdealPrecond m A Div)⁻¹ *
incompressibleAllAtOnceMatrix m A Div` is `2` whenever `A` and `incompressibleSchurComplement` are
invertible, `0 < m`, and `Div ≠ 0`. -/
theorem minpoly_natDegree_incompressibleIdealPrecond_eq_two (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : IsUnit A)
    {Div : Matrix p v ℝ} (hS : IsUnit (incompressibleSchurComplement m A Div))
    (hm : 0 < m) (hDiv_ne : Div ≠ 0) :
    (minpoly ℝ
      ((incompressibleIdealPrecond m A Div)⁻¹ *
        incompressibleAllAtOnceMatrix m A Div)).natDegree = 2 := by
  refine (minpoly_natDegree_idealPrecond_eq_two_iff hA hS).mpr fun hB0 ↦ hDiv_ne ?_
  rw [incompressibleDivBlock_def] at hB0; ext i j
  have h00 := congrFun (congrFun hB0 (⟨0, hm⟩, i)) (⟨0, hm⟩, j)
  simp only [kroneckerMap_apply, one_apply_eq, one_mul] at h00; exact neg_eq_zero.mp h00

/-- Exact 2-iteration GMRES convergence for `incompressibleIdealPrecond` whenever `A` and
`incompressibleSchurComplement` are invertible. -/
theorem gmresIterate_incompressibleIdealPrecond_two (m : ℕ)
    {A : Matrix (Fin m × v) (Fin m × v) ℝ} (hA : IsUnit A)
    {Div : Matrix p v ℝ} (hS : IsUnit (incompressibleSchurComplement m A Div))
    (b : (Fin m × v) ⊕ (Fin m × p) → ℝ)
    (x₀ : EuclideanSpace ℝ ((Fin m × v) ⊕ (Fin m × p))) :
    ((incompressibleIdealPrecond m A Div)⁻¹ * incompressibleAllAtOnceMatrix m A Div).gmresIterate
        ((incompressibleIdealPrecond m A Div)⁻¹.toEuclideanLin (WithLp.toLp 2 b)) x₀ 2 =
      (incompressibleAllAtOnceMatrix m A Div)⁻¹.toEuclideanLin (WithLp.toLp 2 b) :=
  gmresIterate_idealPrecond_two hA hS b x₀

/-- Invertibility of the outer PCD preconditioner `incompressiblePCDPrecond`. -/
theorem isUnit_incompressiblePCDPrecond (m : ℕ)
    {ATilde : Matrix (Fin m × v) (Fin m × v) ℝ} (Div : Matrix p v ℝ)
    {Kp : Matrix p p ℝ} {Ap : Matrix (Fin m × p) (Fin m × p) ℝ} {Mp : Matrix p p ℝ}
    (hATilde : IsUnit ATilde) (hKp : IsUnit Kp) (hAp : IsUnit Ap) (hMp : IsUnit Mp) :
    IsUnit (incompressiblePCDPrecond m ATilde Div Kp Ap Mp) :=
  isUnit_incompressibleBlockPrecond m Div hATilde hKp hAp hMp

/-- Invertibility of the coupled incompressible system for the actual indefinite velocity
state–adjoint KKT `(1,1)`-block `incompressibleVelocityKKT k Mv F Cv` under `Mv.PosDef`,
`Cv.PosDef`, and discrete inf–sup stability. -/
theorem isUnit_incompressibleAllAtOnceMatrix_velocityKKT (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec) :
    IsUnit (incompressibleAllAtOnceMatrix (k + k) (incompressibleVelocityKKT k Mv F Cv) Div) :=
  isUnit_incompressibleAllAtOnceMatrix (k + k) (isUnit_incompressibleVelocityKKT k hMv hCv F)
    (isUnit_incompressibleSchurComplement_velocityKKT k hMv hCv F hDiv)

/-- Real spectrum `{1}` of the ideally preconditioned coupled incompressible system with the
indefinite velocity KKT `(1,1)`-block `incompressibleVelocityKKT k Mv F Cv`. -/
theorem spectrum_incompressibleIdealPrecond_real_velocityKKT (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ
      ((incompressibleIdealPrecond (k + k) (incompressibleVelocityKKT k Mv F Cv) Div)⁻¹ *
        incompressibleAllAtOnceMatrix (k + k) (incompressibleVelocityKKT k Mv F Cv) Div)) :
    μ = 1 :=
  spectrum_incompressibleIdealPrecond_real (k + k) (isUnit_incompressibleVelocityKKT k hMv hCv F)
    (isUnit_incompressibleSchurComplement_velocityKKT k hMv hCv F hDiv) hμ

/-- Minimal polynomial degree `2` for the ideally preconditioned coupled incompressible system with
the indefinite velocity KKT `(1,1)`-block when `0 < k` and `Div ≠ 0`. -/
theorem minpoly_natDegree_incompressibleIdealPrecond_eq_two_velocityKKT (k : ℕ) (hk : 0 < k)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec) (hDiv_ne : Div ≠ 0) :
    (minpoly ℝ ((incompressibleIdealPrecond (k + k) (incompressibleVelocityKKT k Mv F Cv) Div)⁻¹ *
      incompressibleAllAtOnceMatrix (k + k)
        (incompressibleVelocityKKT k Mv F Cv) Div)).natDegree = 2 :=
  minpoly_natDegree_incompressibleIdealPrecond_eq_two (k + k)
    (isUnit_incompressibleVelocityKKT k hMv hCv F)
    (isUnit_incompressibleSchurComplement_velocityKKT k hMv hCv F hDiv)
    (Nat.add_pos_left hk k) hDiv_ne

/-- Exact 2-step GMRES convergence for `incompressibleIdealPrecond` with the indefinite velocity
KKT `(1,1)`-block `incompressibleVelocityKKT k Mv F Cv`. -/
theorem gmresIterate_incompressibleIdealPrecond_two_velocityKKT (k : ℕ)
    {Mv Cv : Matrix (Fin k × v) (Fin k × v) ℝ} (hMv : Mv.PosDef) (hCv : Cv.PosDef)
    (F : Matrix (Fin k × v) (Fin k × v) ℝ) {Div : Matrix p v ℝ}
    (hDiv : Function.Injective Divᵀ.mulVec)
    (b : (Fin (k + k) × v) ⊕ (Fin (k + k) × p) → ℝ)
    (x₀ : EuclideanSpace ℝ ((Fin (k + k) × v) ⊕ (Fin (k + k) × p))) :
    ((incompressibleIdealPrecond (k + k) (incompressibleVelocityKKT k Mv F Cv) Div)⁻¹ *
        incompressibleAllAtOnceMatrix (k + k)
          (incompressibleVelocityKKT k Mv F Cv) Div).gmresIterate
        ((incompressibleIdealPrecond (k + k)
          (incompressibleVelocityKKT k Mv F Cv) Div)⁻¹.toEuclideanLin
          (WithLp.toLp 2 b)) x₀ 2 =
      (incompressibleAllAtOnceMatrix (k + k)
        (incompressibleVelocityKKT k Mv F Cv) Div)⁻¹.toEuclideanLin (WithLp.toLp 2 b) :=
  gmresIterate_incompressibleIdealPrecond_two (k + k) (isUnit_incompressibleVelocityKKT k hMv hCv F)
    (isUnit_incompressibleSchurComplement_velocityKKT k hMv hCv F hDiv) b x₀

/-- Invertibility of the outer block PCD preconditioner when `Ap` is the indefinite pressure-space
KKT block `incompressibleVelocityKKT k Mp Fp Cp` (`Mp.PosDef`, `Cp.PosDef`) and `ATilde`, `Kp`,
`Mp` are invertible. -/
theorem isUnit_incompressiblePCDPrecond_velocityKKT (k : ℕ)
    {ATilde : Matrix (Fin (k + k) × v) (Fin (k + k) × v) ℝ} (Div : Matrix p v ℝ)
    {Kp Mp0 : Matrix p p ℝ} {Mp Cp : Matrix (Fin k × p) (Fin k × p) ℝ}
    (Fp : Matrix (Fin k × p) (Fin k × p) ℝ)
    (hATilde : IsUnit ATilde) (hKp : IsUnit Kp) (hMp0 : IsUnit Mp0)
    (hMp : Mp.PosDef) (hCp : Cp.PosDef) :
    IsUnit
      (incompressiblePCDPrecond (k + k) ATilde Div Kp
        (incompressibleVelocityKKT k Mp Fp Cp) Mp0) :=
  isUnit_incompressiblePCDPrecond (k + k) Div hATilde hKp
    (isUnit_incompressibleVelocityKKT k hMp hCp Fp) hMp0

/-- Stationary Stokes / Oseen coupled KKT invertibility: reindexing `stationaryKKTMatrix Mv D β`
(`Control_Class.tex`, Eq. (5) and lines 431–437) as the velocity `(1,1)`-block yields an invertible
coupled velocity–pressure saddle-point system under `Mv.PosDef`, `0 < β`, and injective `Divᵀ`. -/
theorem isUnit_incompressibleAllAtOnceMatrix_stationaryStokes
    {Mv D : Matrix (Fin 1 × v) (Fin 1 × v) ℝ} (hMv : Mv.PosDef) {β : ℝ} (hβ : 0 < β)
    {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    IsUnit
      (incompressibleAllAtOnceMatrix 2
        (Matrix.reindex (incompressibleHalfEquiv 1 v) (incompressibleHalfEquiv 1 v)
          (stationaryKKTMatrix Mv D β)) Div) := by
  rw [show Matrix.reindex (incompressibleHalfEquiv 1 v) (incompressibleHalfEquiv 1 v)
      (stationaryKKTMatrix Mv D β) = incompressibleVelocityKKT 1 Mv D ((1 / β) • Mv) by
    rw [incompressibleVelocityKKT_def, stationaryKKTMatrix_def,
      allAtOnceMatrix_same_eq_stabilizedSaddleMatrix]]
  exact isUnit_incompressibleAllAtOnceMatrix_velocityKKT 1 hMv
    (hMv.smul (one_div_pos.mpr hβ)) D hDiv

/-- Backward-Euler instationary incompressible coupled KKT invertibility (`backwardEulerKKTMatrix`
as velocity `(1,1)`-block) under `Mv.PosDef`, `0 < τ`, `0 < β`, and injective `Divᵀ`. -/
theorem isUnit_incompressibleAllAtOnceMatrix_backwardEuler (K : ℕ)
    {Mv : Matrix v v ℝ} (hMv : Mv.PosDef) (D : Matrix v v ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    IsUnit
      (incompressibleAllAtOnceMatrix (K + K)
        (Matrix.reindex (incompressibleHalfEquiv K v) (incompressibleHalfEquiv K v)
          (backwardEulerKKTMatrix Mv D τ β K)) Div) := by
  rw [show Matrix.reindex (incompressibleHalfEquiv K v) (incompressibleHalfEquiv K v)
      (backwardEulerKKTMatrix Mv D τ β K) =
      incompressibleVelocityKKT K (backwardEulerPrimalBlock Mv τ K)
        (backwardEulerForwardBlock Mv D τ K) ((1 / β) • backwardEulerPrimalBlock Mv τ K) by
    rw [incompressibleVelocityKKT_def, backwardEulerKKTMatrix_def,
      allAtOnceMatrix_same_eq_stabilizedSaddleMatrix]]
  have hM := posDef_backwardEulerPrimalBlock hMv hτ K
  exact isUnit_incompressibleAllAtOnceMatrix_velocityKKT K hM (hM.smul (one_div_pos.mpr hβ))
    (backwardEulerForwardBlock Mv D τ K) hDiv

/-- Trapezoidal-rule instationary incompressible coupled KKT invertibility (`trapezoidalKKTMatrix`
as velocity `(1,1)`-block) under `Mv.PosDef`, `0 < τ`, `0 < β`, and injective `Divᵀ`. -/
theorem isUnit_incompressibleAllAtOnceMatrix_trapezoidal (K : ℕ)
    {Mv : Matrix v v ℝ} (hMv : Mv.PosDef) (D : Matrix v v ℝ) {τ β : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) {Div : Matrix p v ℝ} (hDiv : Function.Injective Divᵀ.mulVec) :
    IsUnit
      (incompressibleAllAtOnceMatrix (K + K)
        (Matrix.reindex (incompressibleHalfEquiv K v) (incompressibleHalfEquiv K v)
          (trapezoidalKKTMatrix Mv D τ β K)) Div) := by
  rw [show Matrix.reindex (incompressibleHalfEquiv K v) (incompressibleHalfEquiv K v)
      (trapezoidalKKTMatrix Mv D τ β K) =
      incompressibleVelocityKKT K (trapezoidalPrimalBlock Mv τ K)
        (trapezoidalForwardBlock Mv D τ K) ((1 / β) • trapezoidalPrimalBlock Mv τ K) by
    rw [incompressibleVelocityKKT_def, trapezoidalKKTMatrix_def,
      allAtOnceMatrix_same_eq_stabilizedSaddleMatrix]]
  have hM := posDef_trapezoidalPrimalBlock hMv hτ K
  exact isUnit_incompressibleAllAtOnceMatrix_velocityKKT K hM (hM.smul (one_div_pos.mpr hβ))
    (trapezoidalForwardBlock Mv D τ K) hDiv

/-- **Concrete incompressible KKT non-vacuity witness**: on `v = Fin 2` and `p = Fin 1` with
`k = 1`, there exist SPD `Mv, Cv`, non-symmetric `F`, and inf–sup stable `Div ≠ 0` such that both
the velocity KKT block and exact pressure Schur complement are symmetric indefinite and invertible,
the coupled system and PCD preconditioner are invertible, and the ideal minpoly has degree `2`. -/
theorem exists_incompressibleVelocityKKT_witness :
    ∃ (Mv F Cv : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) (Div : Matrix (Fin 1) (Fin 2) ℝ),
      Mv.PosDef ∧ Cv.PosDef ∧ F ≠ Fᵀ ∧ Div ≠ 0 ∧ Function.Injective Divᵀ.mulVec ∧
        ¬ (incompressibleVelocityKKT 1 Mv F Cv).PosDef ∧
        ¬ (-incompressibleVelocityKKT 1 Mv F Cv).PosDef ∧
        IsUnit (incompressibleVelocityKKT 1 Mv F Cv) ∧
        ¬ (incompressibleSchurComplement 2 (incompressibleVelocityKKT 1 Mv F Cv) Div).PosDef ∧
        ¬ (-(incompressibleSchurComplement 2 (incompressibleVelocityKKT 1 Mv F Cv) Div)).PosDef ∧
        IsUnit (incompressibleAllAtOnceMatrix 2 (incompressibleVelocityKKT 1 Mv F Cv) Div) ∧
        (minpoly ℝ ((incompressibleIdealPrecond 2 (incompressibleVelocityKKT 1 Mv F Cv) Div)⁻¹ *
          incompressibleAllAtOnceMatrix 2 (incompressibleVelocityKKT 1 Mv F Cv) Div)).natDegree =
            2 ∧
        IsUnit (incompressiblePCDPrecond 2 (incompressibleVelocityKKT 1 Mv F Cv) Div 1
          (incompressibleVelocityKKT 1 1 0 1) 1) := by
  let F : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.2 = 0 ∧ j.2 = 1 then 1 else 0
  let Div : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  have hF : F ≠ Fᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h (0, 0)) (0, 1); simp [F] at h01
  have hDiv0 : Div ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [Div] at h0
  have hDiv : Function.Injective Divᵀ.mulVec := fun q₁ q₂ h ↦ by
    ext i; fin_cases i
    have h0 := congrFun h 0
    simpa [Div, mulVec, dotProduct] using h0
  refine ⟨1, F, 1, Div, Matrix.PosDef.one, Matrix.PosDef.one, hF, hDiv0, hDiv,
    (not_posDef_incompressibleVelocityKKT 1 one_pos Matrix.PosDef.one Matrix.PosDef.one F).1,
    (not_posDef_incompressibleVelocityKKT 1 one_pos Matrix.PosDef.one Matrix.PosDef.one F).2,
    isUnit_incompressibleVelocityKKT 1 Matrix.PosDef.one Matrix.PosDef.one F,
    (not_posDef_incompressibleSchurComplement_velocityKKT 1 one_pos Matrix.PosDef.one
      Matrix.PosDef.one F hDiv).1,
    (not_posDef_incompressibleSchurComplement_velocityKKT 1 one_pos Matrix.PosDef.one
      Matrix.PosDef.one F hDiv).2,
    isUnit_incompressibleAllAtOnceMatrix_velocityKKT 1 Matrix.PosDef.one Matrix.PosDef.one F hDiv,
    minpoly_natDegree_incompressibleIdealPrecond_eq_two_velocityKKT 1 one_pos Matrix.PosDef.one
      Matrix.PosDef.one F hDiv hDiv0,
    isUnit_incompressiblePCDPrecond_velocityKKT 1 Div 0
      (isUnit_incompressibleVelocityKKT 1 Matrix.PosDef.one Matrix.PosDef.one F)
      isUnit_one isUnit_one Matrix.PosDef.one Matrix.PosDef.one⟩

end IncompressibleSchurAndPrecond

/-! ### 2. Picard vs. Gauss–Newton Linearization and Block PCD Well-Definedness -/

section PicardVsGaussNewton

variable {v : Type*}

/-- Picard-linearized time-stepped convection–diffusion operator `M + τ • (ν • K + N)`, where `N`
represents the skew-symmetric discrete convection matrix around the previous iterate
(`Control_Class.tex`, lines 584–586 and Table 1). -/
@[nolint defsWithUnderscore]
def picardConvectionDiffOp (M K N : Matrix v v ℝ) (ν τ : ℝ) : Matrix v v ℝ :=
  M + τ • (ν • K + N)

/-- Definitional unfolding of `picardConvectionDiffOp`. -/
theorem picardConvectionDiffOp_def (M K N : Matrix v v ℝ) (ν τ : ℝ) :
    picardConvectionDiffOp M K N ν τ = M + τ • (ν • K + N) := by rfl

/-- When `M` and `K` are symmetric and `N` is skew-symmetric (`Nᵀ = -N`), the symmetric part of
`picardConvectionDiffOp M K N ν τ` cancels `N` completely. -/
theorem picardConvectionDiffOp_add_transpose {M K N : Matrix v v ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hN : Nᵀ = -N) (ν τ : ℝ) :
    picardConvectionDiffOp M K N ν τ + (picardConvectionDiffOp M K N ν τ)ᵀ =
      (2 : ℝ) • M + (2 * τ * ν) • K := by
  rw [picardConvectionDiffOp_def]
  ext i j
  have hMij : M j i = M i j := congrFun (congrFun hM.eq i) j
  have hKij : K j i = K i j := congrFun (congrFun hK.eq i) j
  have hNij : N j i = -N i j := congrFun (congrFun hN i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hMij,
    hKij, hNij]
  ring

/-- **Picard positive-definiteness preservation**: for `M.PosDef`, `K.PosSemidef`, `0 < ν`,
`0 < τ`, and skew-symmetric discrete convection `Nᵀ = -N`, the symmetric part `B + Bᵀ` of the
Picard operator is strictly positive definite, guaranteeing the `[1 / 2, 1)` proportional
matching spectral enclosure. -/
theorem posDef_picardConvectionDiffOp_add_transpose {M K N : Matrix v v ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) (hN : Nᵀ = -N) {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    (picardConvectionDiffOp M K N ν τ + (picardConvectionDiffOp M K N ν τ)ᵀ).PosDef := by
  rw [picardConvectionDiffOp_add_transpose hM.isHermitian.isSymm hK.isHermitian.isSymm hN ν τ]
  exact (hM.smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef
    (hK.smul (by positivity : 0 ≤ 2 * τ * ν))

/-- Invertibility of the Picard-linearized incompressible velocity KKT block for `M.PosDef`,
`0 < β` (and arbitrary `K, N, ν, τ`). -/
theorem isUnit_picardIncompressibleVelocityKKT [Fintype v] [DecidableEq v]
    {M : Matrix (Fin 1 × v) (Fin 1 × v) ℝ} (hM : M.PosDef)
    (K N : Matrix (Fin 1 × v) (Fin 1 × v) ℝ) (ν τ : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsUnit
      (incompressibleVelocityKKT 1 M (picardConvectionDiffOp M K N ν τ) ((1 / β) • M)) :=
  isUnit_incompressibleVelocityKKT 1 hM (hM.smul (one_div_pos.mpr hβ))
    (picardConvectionDiffOp M K N ν τ)

/-- Second-order `(1,1)` state-Hessian block `Mv + G` adding constraint-Hessian coupling `G`.
For an exact Lagrangian Hessian, `G` is symmetric (`isSymm_gaussNewtonPrimalBlock`), though
potentially indefinite (`not_posDef_gaussNewtonPrimalBlock_of_neg_shift`), whereas
`not_isSymm_gaussNewtonPrimalBlock` captures non-symmetric perturbations `G ≠ Gᵀ`. The actual
obstruction preventing block PCD well-definedness in Navier–Stokes Gauss–Newton is formalized in
`gaussNewtonCoupling_not_gradient_of_non_scalar` (`Control_Class.tex`, lines 798–802). -/
@[nolint defsWithUnderscore]
def gaussNewtonPrimalBlock (Mv G : Matrix v v ℝ) : Matrix v v ℝ := Mv + G

/-- Definitional unfolding of `gaussNewtonPrimalBlock`. -/
theorem gaussNewtonPrimalBlock_def (Mv G : Matrix v v ℝ) :
    gaussNewtonPrimalBlock Mv G = Mv + G := by rfl

/-- When both `Mv` and the second-derivative coupling `G` are symmetric, `gaussNewtonPrimalBlock`
is symmetric. -/
theorem isSymm_gaussNewtonPrimalBlock {Mv G : Matrix v v ℝ}
    (hMv : Mv.IsSymm) (hG : G.IsSymm) : (gaussNewtonPrimalBlock Mv G).IsSymm := by
  rw [gaussNewtonPrimalBlock_def, Matrix.IsSymm, transpose_add, hMv.eq, hG.eq]

/-- When a matrix perturbation `G` is non-symmetric (`G ≠ Gᵀ`), `gaussNewtonPrimalBlock Mv G` is
not symmetric. -/
theorem not_isSymm_gaussNewtonPrimalBlock {Mv G : Matrix v v ℝ}
    (hMv : Mv.IsSymm) (hG : G ≠ Gᵀ) :
    ¬ (gaussNewtonPrimalBlock Mv G).IsSymm := fun hsym ↦ hG <| by
  have h1 : (Mv + G)ᵀ = Mv + G := hsym.eq
  rw [transpose_add, hMv.eq] at h1
  exact (add_right_injective Mv h1).symm

/-- Even for symmetric `G`, a negative shift `G = (-c) • Mv` (`1 ≤ c`) destroys positive
definiteness of `gaussNewtonPrimalBlock Mv G`. -/
theorem not_posDef_gaussNewtonPrimalBlock_of_neg_shift [Finite v] [Nonempty v]
    {Mv : Matrix v v ℝ} (hMv : Mv.PosDef) {c : ℝ} (hc : 1 ≤ c) :
    ¬ (gaussNewtonPrimalBlock Mv ((-c) • Mv)).PosDef := by
  have := Fintype.ofFinite v; intro hpd; obtain ⟨i₀⟩ := ‹Nonempty v›
  let x : v → ℝ := fun _ ↦ 1
  have hx : x ≠ 0 := fun h0 ↦ by have hval := congrFun h0 i₀; simp [x] at hval
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [star_trivial, gaussNewtonPrimalBlock_def, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hpos
  have hMx : 0 < x ⬝ᵥ (Mv *ᵥ x) := by simpa only [star_trivial] using hMv.dotProduct_mulVec_pos hx
  nlinarith

private lemma deriv_fst_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (y : ℝ × ℝ) :
    deriv (fun r ↦ f (r, y.2)) y.1 = fderiv ℝ f y (1, 0) := by
  simpa [Function.comp_def] using ((hf y).hasFDerivAt.comp y.1
    ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))).hasDerivAt.deriv

private lemma deriv_snd_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (y : ℝ × ℝ) :
    deriv (fun s ↦ f (y.1, s)) y.2 = fderiv ℝ f y (0, 1) := by
  simpa [Function.comp_def] using ((hf y).hasFDerivAt.comp y.2
    ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2))).hasDerivAt.deriv

private lemma contDiff_deriv_fst {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun y : ℝ × ℝ ↦ deriv (fun r ↦ f (r, y.2)) y.1) := by
  rw [show (fun y : ℝ × ℝ ↦ deriv (fun r ↦ f (r, y.2)) y.1) = fun y ↦ fderiv ℝ f y (1, 0) from
    funext (deriv_fst_eq_fderiv (hf.differentiable (by norm_num)))]
  exact (hf.fderiv_right (m := n) (le_refl _)).clm_apply contDiff_const

private lemma contDiff_deriv_snd {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (fun y : ℝ × ℝ ↦ deriv (fun s ↦ f (y.1, s)) y.2) := by
  rw [show (fun y : ℝ × ℝ ↦ deriv (fun s ↦ f (y.1, s)) y.2) = fun y ↦ fderiv ℝ f y (0, 1) from
    funext (deriv_snd_eq_fderiv (hf.differentiable (by norm_num)))]
  exact (hf.fderiv_right (m := n) (le_refl _)).clm_apply contDiff_const

private lemma partial_deriv_comm_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (y : ℝ × ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ f (r, s)) y.1) y.2 =
      deriv (fun r ↦ deriv (fun s ↦ f (r, s)) y.2) y.1 := by
  have hdiff := hf.differentiable (by norm_num)
  have hcd1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt
  have hs1 : deriv (fun s ↦ fderiv ℝ f (y.1, s) (1, 0)) y.2 =
      fderiv ℝ (fderiv ℝ f) y (0, 1) (1, 0) := by
    simpa using ((hcd1.hasFDerivAt.comp y.2
      ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2))).clm_apply
        (hasFDerivAt_const ((1, 0) : ℝ × ℝ) y.2)).hasDerivAt.deriv
  have hs2 : deriv (fun r ↦ fderiv ℝ f (r, y.2) (0, 1)) y.1 =
      fderiv ℝ (fderiv ℝ f) y (1, 0) (0, 1) := by
    simpa using ((hcd1.hasFDerivAt.comp y.1
      ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))).clm_apply
        (hasFDerivAt_const ((0, 1) : ℝ × ℝ) y.1)).hasDerivAt.deriv
  rw [show (fun s ↦ deriv (fun r ↦ f (r, s)) y.1) = fun s ↦ fderiv ℝ f (y.1, s) (1, 0) from
      funext fun s ↦ deriv_fst_eq_fderiv hdiff (y.1, s),
    show (fun r ↦ deriv (fun s ↦ f (r, s)) y.2) = fun r ↦ fderiv ℝ f (r, y.2) (0, 1) from
      funext fun r ↦ deriv_snd_eq_fderiv hdiff (r, y.2), hs1, hs2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)

/-- Two-dimensional gradient `∇ q = (∂₁ q, ∂₂ q)` on `ℝ × ℝ → ℝ`. -/
@[nolint defsWithUnderscore] noncomputable def grad2D (q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun r ↦ q (r, x.2)) x.1, deriv (fun s ↦ q (x.1, s)) x.2)

/-- Definitional unfolding of `grad2D`. -/
theorem grad2D_def (q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    grad2D q x = (deriv (fun r ↦ q (r, x.2)) x.1, deriv (fun s ↦ q (x.1, s)) x.2) := by rfl

/-- Scalar constant-coefficient convection–diffusion operator `L₀(q) = -ν Δ q + a · ∇ q` on `ℝ × ℝ`,
which acts componentwise on 2D velocities under Picard linearization (`Control_Class.tex`,
line 1043). -/
@[nolint defsWithUnderscore]
noncomputable def scalarPicardOp2D (ν a₁ a₂ : ℝ) (q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  -ν * (deriv (fun s ↦ deriv (fun r ↦ q (r, x.2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦ q (x.1, r)) s) x.2) +
    a₁ * deriv (fun r ↦ q (r, x.2)) x.1 + a₂ * deriv (fun s ↦ q (x.1, s)) x.2

/-- Definitional unfolding of `scalarPicardOp2D`. -/
theorem scalarPicardOp2D_def (ν a₁ a₂ : ℝ) (q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    scalarPicardOp2D ν a₁ a₂ q x =
      -ν * (deriv (fun s ↦ deriv (fun r ↦ q (r, x.2)) s) x.1 +
          deriv (fun s ↦ deriv (fun r ↦ q (x.1, r)) s) x.2) +
        a₁ * deriv (fun r ↦ q (r, x.2)) x.1 + a₂ * deriv (fun s ↦ q (x.1, s)) x.2 := by rfl

/-- **Picard componentwise gradient commutation**: a constant-coefficient scalar
convection–diffusion operator `L₀` acting componentwise `(w₁, w₂) ↦ (L₀ w₁, L₀ w₂)` commutes
with `grad2D` on `C³` functions `q`, justifying the block PCD commutator `L_v (∇ q) = ∇ (L_p q)`. -/
theorem scalarPicardOp2D_comm_grad2D (ν a₁ a₂ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : ContDiff ℝ 3 q) (x : ℝ × ℝ) :
    (scalarPicardOp2D ν a₁ a₂ (fun y ↦ (grad2D q y).1) x,
      scalarPicardOp2D ν a₁ a₂ (fun y ↦ (grad2D q y).2) x) =
      grad2D (scalarPicardOp2D ν a₁ a₂ q) x := by
  have h1 := contDiff_deriv_fst (n := 2) hq; have h2 := contDiff_deriv_snd (n := 2) hq
  have h1_d1 := contDiff_deriv_fst (n := 1) h1; have h2_d2 := contDiff_deriv_snd (n := 1) h2
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hdr : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → ∀ y : ℝ × ℝ,
      DifferentiableAt ℝ (fun r ↦ f (r, y.2)) y.1 := fun hf y ↦
    ((hf.differentiable (by norm_num)).differentiableAt (x := y)).comp y.1
      ((differentiableAt_id).prodMk (differentiableAt_const _))
  have hds : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → ∀ y : ℝ × ℝ,
      DifferentiableAt ℝ (fun s ↦ f (y.1, s)) y.2 := fun hf y ↦
    ((hf.differentiable (by norm_num)).differentiableAt (x := y)).comp y.2
      ((differentiableAt_const _).prodMk differentiableAt_id)
  ext <;> simp only [scalarPicardOp2D, grad2D]
  · rw [(((((hdr h1_d1 x).hasDerivAt.fun_add (hdr h2_d2 x).hasDerivAt).const_mul
      (-ν)).fun_add ((hdr (h1.of_le (by norm_num)) x).hasDerivAt.const_mul a₁)).fun_add
      ((hdr (h2.of_le (by norm_num)) x).hasDerivAt.const_mul a₂)).deriv,
      partial_deriv_comm_of_contDiff hq2 x,
      show deriv (fun s ↦ deriv (fun s' ↦ deriv (fun r' ↦ q (r', s')) x.1) s) x.2 =
          deriv (fun r ↦ deriv (fun s ↦ deriv (fun s' ↦ q (r, s')) s) x.2) x.1 from by
        rw [show (fun s ↦ deriv (fun s' ↦ deriv (fun r' ↦ q (r', s')) x.1) s) =
            fun s ↦ deriv (fun r' ↦ deriv (fun s' ↦ q (r', s')) s) x.1 from
          funext fun s ↦ partial_deriv_comm_of_contDiff hq2 (x.1, s)]
        exact partial_deriv_comm_of_contDiff h2 x]
  · rw [(((((hds h1_d1 x).hasDerivAt.fun_add (hds h2_d2 x).hasDerivAt).const_mul
      (-ν)).fun_add ((hds (h1.of_le (by norm_num)) x).hasDerivAt.const_mul a₁)).fun_add
      ((hds (h2.of_le (by norm_num)) x).hasDerivAt.const_mul a₂)).deriv,
      (partial_deriv_comm_of_contDiff hq2 x).symm,
      show deriv (fun r ↦ deriv (fun r' ↦ deriv (fun s' ↦ q (r', s')) x.2) r) x.1 =
          deriv (fun s ↦ deriv (fun s' ↦ deriv (fun r' ↦ q (r', s)) s') x.1) x.2 from by
        rw [show (fun r ↦ deriv (fun r' ↦ deriv (fun s' ↦ q (r', s')) x.2) r) =
            fun r ↦ deriv (fun s' ↦ deriv (fun r' ↦ q (r', s')) r) x.2 from
          funext fun r ↦ (partial_deriv_comm_of_contDiff hq2 (r, x.2)).symm]
        exact (partial_deriv_comm_of_contDiff h1 x).symm]

/-- Velocity-gradient tensor coupling `(w · ∇) v_k` arising in the Fréchet derivative of
Navier–Stokes convection under Gauss–Newton linearization, represented locally by the `2 × 2`
velocity Jacobian `J = D v_k(x) : Matrix (Fin 2) (Fin 2) ℝ` acting on `w : ℝ × ℝ`
(`Control_Class.tex`, lines 798–802). -/
@[nolint defsWithUnderscore]
def gaussNewtonConvectionCoupling (J : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (J 0 0 * w.1 + J 0 1 * w.2, J 1 0 * w.1 + J 1 1 * w.2)

/-- Definitional unfolding of `gaussNewtonConvectionCoupling`. -/
theorem gaussNewtonConvectionCoupling_def (J : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ × ℝ) :
    gaussNewtonConvectionCoupling J w =
      (J 0 0 * w.1 + J 0 1 * w.2, J 1 0 * w.1 + J 1 1 * w.2) := by rfl

/-- When the velocity-gradient tensor is scalar (`J = c • 1`), `gaussNewtonConvectionCoupling J`
maps `grad2D q x` to `grad2D (fun y ↦ c * q y) x`. -/
theorem gaussNewtonConvectionCoupling_scalar (c : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : Differentiable ℝ q) (x : ℝ × ℝ) :
    gaussNewtonConvectionCoupling (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (grad2D q x) =
      grad2D (fun y ↦ c * q y) x := by
  have hd1 : DifferentiableAt ℝ (fun r ↦ q (r, x.2)) x.1 :=
    (hq x).comp x.1 ((differentiableAt_id).prodMk (differentiableAt_const _))
  have hd2 : DifferentiableAt ℝ (fun s ↦ q (x.1, s)) x.2 :=
    (hq x).comp x.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  ext
  · simp [gaussNewtonConvectionCoupling_def, grad2D_def, deriv_const_mul _ hd1]
  · simp [gaussNewtonConvectionCoupling_def, grad2D_def, deriv_const_mul _ hd2]

private lemma not_exists_grad2D_of_curl_ne {F : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hcurl : deriv (fun r ↦ (F (r, x.2)).2) x.1 ≠ deriv (fun s ↦ (F (x.1, s)).1) x.2) :
    ¬ ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 2 ψ ∧ ∀ y : ℝ × ℝ, grad2D ψ y = F y := by
  rintro ⟨ψ, hψ, hgrad⟩
  have hcomm := partial_deriv_comm_of_contDiff hψ x
  rw [show (fun s ↦ deriv (fun r ↦ ψ (r, s)) x.1) = fun s ↦ (F (x.1, s)).1 from
      funext fun s ↦ congrArg Prod.fst (hgrad (x.1, s)),
    show (fun r ↦ deriv (fun s ↦ ψ (r, s)) x.2) = fun r ↦ (F (r, x.2)).2 from
      funext fun r ↦ congrArg Prod.snd (hgrad (r, x.2))] at hcomm
  exact hcurl hcomm.symm

/-- **Concrete Navier–Stokes Gauss–Newton PCD commutator failure on shear flow**: for the
divergence-free shear velocity `v_k(x₁, x₂) = (x₂, 0)` (with Jacobian `J = !![0, 1; 0, 0]`) and
smooth pressure `q(x₁, x₂) = (1 / 2) * x₂ ^ 2`, the Gauss–Newton coupling
`gaussNewtonConvectionCoupling J (grad2D q x) = (x₂, 0)` has curl `-1 ≠ 0` and cannot equal
`grad2D ψ` for any `C²` scalar pressure function `ψ` (`Control_Class.tex`, lines 798–802). -/
theorem gaussNewtonConvectionCoupling_shear_not_grad :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let q : ℝ × ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x.2 ^ 2
    ContDiff ℝ ⊤ q ∧
      ¬ ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 2 ψ ∧
        ∀ x : ℝ × ℝ, grad2D ψ x = gaussNewtonConvectionCoupling J (grad2D q x) := by
  intro J q
  refine ⟨by unfold q; fun_prop, not_exists_grad2D_of_curl_ne (x := (0, 0)) ?_⟩
  have hF : ∀ x : ℝ × ℝ, gaussNewtonConvectionCoupling J (grad2D q x) = (x.2, (0 : ℝ)) :=
    fun x ↦ by simp [gaussNewtonConvectionCoupling_def, grad2D_def, J, q]
  simp [hF]

/-- **General Navier–Stokes Gauss–Newton PCD commutator obstruction**: whenever the velocity
gradient `J : Matrix (Fin 2) (Fin 2) ℝ` is not a scalar multiple of the identity
(`¬ ∃ c : ℝ, J = c • 1`), there exists a smooth scalar pressure function `q : ℝ × ℝ → ℝ` such that
`x ↦ gaussNewtonConvectionCoupling J (grad2D q x)` has nonzero curl and cannot be realized as
`grad2D ψ` for any `C²` scalar function `ψ`. Hence no scalar pressure-space operator `L_p` can
satisfy the block PCD commutator `W (∇ q) = ∇ (L_p q)` (`Control_Class.tex`, lines 798–802). -/
theorem gaussNewtonCoupling_not_gradient_of_non_scalar {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : ¬ ∃ c : ℝ, J = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ q : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ q ∧
      ¬ ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 2 ψ ∧
        ∀ x : ℝ × ℝ, grad2D ψ x = gaussNewtonConvectionCoupling J (grad2D q x) := by
  by_cases h01 : J 0 1 ≠ 0
  · refine ⟨fun x ↦ (1 / 2 : ℝ) * x.2 ^ 2, by fun_prop,
      not_exists_grad2D_of_curl_ne (x := (0, 0)) ?_⟩
    have hF : ∀ y : ℝ × ℝ, gaussNewtonConvectionCoupling J
        (grad2D (fun z ↦ (1 / 2 : ℝ) * z.2 ^ 2) y) = (J 0 1 * y.2, J 1 1 * y.2) :=
      fun y ↦ by simp [gaussNewtonConvectionCoupling_def, grad2D_def]
    simp only [hF, mul_zero, deriv_const]
    rw [show deriv (fun s : ℝ ↦ J 0 1 * s) 0 = J 0 1 by simp]; exact Ne.symm h01
  · by_cases h10 : J 1 0 ≠ 0
    · refine ⟨fun x ↦ (1 / 2 : ℝ) * x.1 ^ 2, by fun_prop,
        not_exists_grad2D_of_curl_ne (x := (0, 0)) ?_⟩
      have hF : ∀ y : ℝ × ℝ, gaussNewtonConvectionCoupling J
          (grad2D (fun z ↦ (1 / 2 : ℝ) * z.1 ^ 2) y) = (J 0 0 * y.1, J 1 0 * y.1) :=
        fun y ↦ by simp [gaussNewtonConvectionCoupling_def, grad2D_def]
      simp only [hF, mul_zero, deriv_const]
      rw [show deriv (fun r : ℝ ↦ J 1 0 * r) 0 = J 1 0 by simp]; exact h10
    · have hdiag : J 0 0 ≠ J 1 1 := fun heq ↦ hJ ⟨J 0 0, by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [not_ne_iff.mp h01, not_ne_iff.mp h10, heq]⟩
      refine ⟨fun x ↦ x.1 * x.2, by fun_prop, not_exists_grad2D_of_curl_ne (x := (0, 0)) ?_⟩
      have hF : ∀ y : ℝ × ℝ, gaussNewtonConvectionCoupling J
          (grad2D (fun z ↦ z.1 * z.2) y) =
            (J 0 0 * y.2 + J 0 1 * y.1, J 1 0 * y.2 + J 1 1 * y.1) := fun y ↦ by
        simp [gaussNewtonConvectionCoupling_def, grad2D_def]
      simpa [hF] using Ne.symm hdiag

/-- **Exact invertibility characterization for `pcdSchurApprox`**: for `0 < m`,
`pcdSchurApprox m Kp Ap Mp` is invertible if and only if `Kp`, `Ap`, and `Mp` are all invertible.
In particular, if `Ap` is ill-defined or singular—or if `Kp` is singular without pressure
nullspace removal (`Control_Class.tex`, lines 798–802 and 1093–1095)—the block PCD
preconditioner fails to be nonsingular. -/
theorem isUnit_pcdSchurApprox_iff {p : Type*} [Fintype p] [DecidableEq p] {m : ℕ} (hm : 0 < m)
    (Kp : Matrix p p ℝ) (Ap : Matrix (Fin m × p) (Fin m × p) ℝ) (Mp : Matrix p p ℝ) :
    IsUnit (pcdSchurApprox m Kp Ap Mp) ↔ IsUnit Kp ∧ IsUnit Ap ∧ IsUnit Mp := by
  have hkron : ∀ M : Matrix p p ℝ,
      IsUnit ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ M) → IsUnit M := fun M h1 ↦ by
    have h1det := ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ M).isUnit_iff_isUnit_det.mp h1
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin] at h1det
    exact M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr fun hm0 ↦
      isUnit_iff_ne_zero.mp h1det (by rw [hm0, zero_pow hm.ne']))
  constructor
  · intro h
    rw [pcdSchurApprox_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul,
      isUnit_iff_ne_zero, mul_ne_zero_iff, mul_ne_zero_iff] at h
    exact ⟨hkron Kp (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Kp).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr h.1.1)),
      Matrix.isUnit_nonsing_inv_iff.mp (Ap⁻¹.isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr h.1.2)),
      hkron Mp (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Mp).isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr h.2))⟩
  · rintro ⟨hKp, hAp, hMp⟩
    exact isUnit_pcdSchurApprox m hKp hAp hMp

end PicardVsGaussNewton

/-! ### 3. Section 3.2 Heat Control Problem -/

section HeatControlBenchmark

/-- Desired state `v_d(x₁, x₂, t) = t * cos(π(x₁ - 1)/2) * cos(π(x₂ - 1)/2)` from Section 3.2
(`Control_Class.tex`, Figure 1, line 521). -/
@[nolint defsWithUnderscore] noncomputable def heatDesiredState (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  t * Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2)

/-- Definitional unfolding of `heatDesiredState`. -/
theorem heatDesiredState_def (x : ℝ × ℝ) (t : ℝ) :
    heatDesiredState x t =
      t * Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2) := by rfl

/-- Distributed forcing `f(x₁, x₂) = cos(π(x₁ - 1)/2) * cos(π(x₂ - 1)/2)` from Section 3.2
(`Control_Class.tex`, Figure 1, line 533). -/
@[nolint defsWithUnderscore] noncomputable def heatForcing (x : ℝ × ℝ) : ℝ :=
  Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2)

/-- Definitional unfolding of `heatForcing`. -/
theorem heatForcing_def (x : ℝ × ℝ) :
    heatForcing x =
      Real.cos (Real.pi * (x.1 - 1) / 2) * Real.cos (Real.pi * (x.2 - 1) / 2) := by rfl

private lemma cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one {z : ℝ} (hz : z = -1 ∨ z = 1) :
    Real.cos (Real.pi * z / 2) = 0 := by
  rcases hz with rfl | rfl
  · rw [show Real.pi * (-1) / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  · rw [show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- Homogeneous Dirichlet boundary vanishing of `heatDesiredState` on `∂(0, 2)^2`. -/
theorem heatDesiredState_eq_zero_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 2 ∨ x.2 = 0 ∨ x.2 = 2) (t : ℝ) :
    heatDesiredState x t = 0 := by
  rw [heatDesiredState_def]
  rcases hx with h | h | h | h
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl (by linarith))]; simp
  · rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr (by linarith))]; simp
  · rw [show Real.cos (Real.pi * (x.2 - 1) / 2) = 0 from
      cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl (by linarith)), mul_zero]
  · rw [show Real.cos (Real.pi * (x.2 - 1) / 2) = 0 from
      cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr (by linarith)), mul_zero]

/-- Homogeneous Dirichlet boundary vanishing of `heatForcing` on `∂(0, 2)^2`. -/
theorem heatForcing_eq_zero_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = 0 ∨ x.1 = 2 ∨ x.2 = 0 ∨ x.2 = 2) :
    heatForcing x = 0 := by
  simpa [heatDesiredState_def, heatForcing_def] using heatDesiredState_eq_zero_of_boundary hx 1

/-- Well-posedness of the trapezoidal all-at-once KKT matrix (`β = 10⁻⁴`, `τ = 2 / 9`, `K = 10`)
for the Section 3.2 heat control benchmark (`Control_Class.tex`, lines 497 and 540–543). -/
theorem heatTrapezoidalKKT_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {Mv : Matrix n n ℝ} (hMv : Mv.PosDef) (D : Matrix n n ℝ) :
    IsUnit (trapezoidalKKTMatrix Mv D (2 / 9 : ℝ) (1e-4 : ℝ) 10) :=
  isUnit_trapezoidalKKTMatrix hMv D (by norm_num) (by norm_num) 10

end HeatControlBenchmark

/-! ### 4. Section 4.1 Poisson Control Problem and Exact Analytical Solution -/

section PoissonControlBenchmark

/-- Desired state `v_d(x₁, x₂) = cos(π x₁ / 2) cos(π x₂ / 2) + 1` on `Ω = (-1, 1)^2`
(`Control_Class.tex`, Section 4.1, lines 851–854). -/
@[nolint defsWithUnderscore] noncomputable def poissonDesiredState (x : ℝ × ℝ) : ℝ :=
  Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) + 1

/-- Definitional unfolding of `poissonDesiredState`. -/
theorem poissonDesiredState_def (x : ℝ × ℝ) :
    poissonDesiredState x =
      Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) + 1 := by rfl

/-- `poissonDesiredState` satisfies the inhomogeneous Dirichlet boundary condition `v = 1` on
`∂(-1, 1)^2` (`Control_Class.tex`, line 846). -/
theorem poissonDesiredState_eq_one_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1) :
    poissonDesiredState x = 1 := by
  rw [poissonDesiredState_def]
  rcases hx with h | h | h | h <;> rw [h] <;> first
    | (rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl rfl)]; ring)
    | (rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr rfl)]; ring)

private lemma deriv_cos_pi_div_two (z : ℝ) :
    deriv (fun s : ℝ ↦ Real.cos (Real.pi * s / 2)) z =
      -(Real.pi / 2) * Real.sin (Real.pi * z / 2) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul Real.pi).div_const 2
  rw [hd.cos.deriv]; ring

private lemma deriv_sin_pi_div_two (z : ℝ) :
    deriv (fun s : ℝ ↦ Real.sin (Real.pi * s / 2)) z =
      (Real.pi / 2) * Real.cos (Real.pi * z / 2) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) z := by
    simpa using ((hasDerivAt_id z).const_mul Real.pi).div_const 2
  rw [hd.sin.deriv]; ring

private lemma second_deriv_cos_pi_div_two (z : ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.cos (Real.pi * r / 2)) s) z =
      -(Real.pi ^ 2 / 4) * Real.cos (Real.pi * z / 2) := by
  rw [show (fun s : ℝ ↦ deriv (fun r : ℝ ↦ Real.cos (Real.pi * r / 2)) s) =
      fun s : ℝ ↦ -(Real.pi / 2) * Real.sin (Real.pi * s / 2) from funext deriv_cos_pi_div_two,
    deriv_const_mul_field, deriv_sin_pi_div_two]; ring

private lemma second_deriv_const_add_mul_cos (a c z : ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ a + c * Real.cos (Real.pi * r / 2)) s) z =
      c * (-(Real.pi ^ 2 / 4) * Real.cos (Real.pi * z / 2)) := by
  have h1 : ∀ s : ℝ, deriv (fun r : ℝ ↦ a + c * Real.cos (Real.pi * r / 2)) s =
      c * deriv (fun r : ℝ ↦ Real.cos (Real.pi * r / 2)) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi * r / 2) (Real.pi / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const 2
    rw [((hasDerivAt_const s a).fun_add (hlin.cos.const_mul c)).deriv, deriv_cos_pi_div_two]
    ring
  rw [funext h1, deriv_const_mul_field, second_deriv_cos_pi_div_two]

private lemma neg_laplacian_sep_cos (a b : ℝ) (x : ℝ × ℝ) :
    -(deriv (fun s ↦ deriv (fun r ↦
        a + b * Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦
        a + b * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2)) s) x.2) =
      b * (Real.pi ^ 2 / 2) * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) := by
  rw [show (fun r ↦ a + b * Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2)) =
      fun r ↦ a + (b * Real.cos (Real.pi * x.2 / 2)) * Real.cos (Real.pi * r / 2) by ext r; ring,
    show (fun r ↦ a + b * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2)) =
      fun r ↦ a + (b * Real.cos (Real.pi * x.1 / 2)) * Real.cos (Real.pi * r / 2) by ext r; ring,
    second_deriv_const_add_mul_cos, second_deriv_const_add_mul_cos]; ring

/-- **Exact negative Laplacian of `poissonDesiredState`**:
`-Δ v_d(x₁, x₂) = (π² / 2) cos(π x₁ / 2) cos(π x₂ / 2)`. -/
theorem neg_laplacian_poissonDesiredState (x : ℝ × ℝ) :
    -(deriv (fun s ↦ deriv (fun r ↦ poissonDesiredState (r, x.2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦ poissonDesiredState (x.1, r)) s) x.2) =
      (Real.pi ^ 2 / 2) * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) := by
  rw [show (fun r ↦ poissonDesiredState (r, x.2)) =
      fun r ↦ 1 + (1 : ℝ) * Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2) by
      ext r; simp [poissonDesiredState_def]; ring,
    show (fun r ↦ poissonDesiredState (x.1, r)) =
      fun r ↦ 1 + (1 : ℝ) * Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2) by
      ext r; simp [poissonDesiredState_def]; ring, neg_laplacian_sep_cos]; ring

/-- Analytical optimal state `v*(x₁, x₂)` for the continuous Section 4.1 Poisson control problem
with standard `(1/2)‖v - v_d‖² + (β/2)‖u‖²` scaling. -/
@[nolint defsWithUnderscore] noncomputable def poissonExactOptimalState (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  1 + (1 / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) *
    Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2)

/-- Definitional unfolding of `poissonExactOptimalState`. -/
theorem poissonExactOptimalState_def (β : ℝ) (x : ℝ × ℝ) :
    poissonExactOptimalState β x = 1 + (1 / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) *
      Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) := by rfl

/-- Analytical optimal control `u*(x₁, x₂)` for the continuous Section 4.1 Poisson control
problem. -/
@[nolint defsWithUnderscore] noncomputable def poissonExactOptimalControl (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) *
    Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2)

/-- Definitional unfolding of `poissonExactOptimalControl`. -/
theorem poissonExactOptimalControl_def (β : ℝ) (x : ℝ × ℝ) :
    poissonExactOptimalControl β x = ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2)) *
      Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * x.2 / 2) := by rfl

/-- Analytical optimal adjoint state `ζ*(x₁, x₂) = β u*(x₁, x₂)` for Section 4.1. -/
@[nolint defsWithUnderscore] noncomputable def poissonExactOptimalAdjoint (β : ℝ) (x : ℝ × ℝ) : ℝ :=
  β * poissonExactOptimalControl β x

/-- Definitional unfolding of `poissonExactOptimalAdjoint`. -/
theorem poissonExactOptimalAdjoint_def (β : ℝ) (x : ℝ × ℝ) :
    poissonExactOptimalAdjoint β x = β * poissonExactOptimalControl β x := by rfl

/-- `poissonExactOptimalState β` satisfies the Dirichlet boundary condition `v* = 1` on
`∂(-1, 1)^2`. -/
theorem poissonExactOptimalState_eq_one_of_boundary (β : ℝ) {x : ℝ × ℝ}
    (hx : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1) :
    poissonExactOptimalState β x = 1 := by
  dsimp only [poissonExactOptimalState]
  rcases hx with h | h | h | h <;> rw [h] <;> first
    | (rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inl rfl)]; ring)
    | (rw [cos_pi_mul_div_two_eq_zero_of_eq_one_or_neg_one (Or.inr rfl)]; ring)

/-- **Exact state PDE**: `-Δ v* = u*` everywhere on `ℝ × ℝ` for `poissonExactOptimalState β`. -/
theorem neg_laplacian_poissonExactOptimalState (β : ℝ) (x : ℝ × ℝ) :
    -(deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalState β (r, x.2)) s) x.1 +
      deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalState β (x.1, r)) s) x.2) =
      poissonExactOptimalControl β x := by
  dsimp only [poissonExactOptimalState, poissonExactOptimalControl]
  rw [neg_laplacian_sep_cos]
  ring

/-- **Exact adjoint PDE**: `(v* - v_d) - Δ ζ* = 0` everywhere on `ℝ × ℝ` for every `β ≥ 0`. -/
theorem poissonExact_adjoint_pde {β : ℝ} (hβ : 0 ≤ β) (x : ℝ × ℝ) :
    (poissonExactOptimalState β x - poissonDesiredState x) +
      (-(deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalAdjoint β (r, x.2)) s) x.1 +
        deriv (fun s ↦ deriv (fun r ↦ poissonExactOptimalAdjoint β (x.1, r)) s) x.2)) = 0 := by
  have hden : 1 + β * (Real.pi ^ 2 / 2) ^ 2 ≠ 0 := by positivity
  have h1 : (fun r ↦ poissonExactOptimalAdjoint β (r, x.2)) =
      fun r ↦ 0 + (β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2))) *
        Real.cos (Real.pi * r / 2) * Real.cos (Real.pi * x.2 / 2) := by
    ext r; simp [poissonExactOptimalAdjoint, poissonExactOptimalControl]; ring
  have h2 : (fun r ↦ poissonExactOptimalAdjoint β (x.1, r)) =
      fun r ↦ 0 + (β * ((Real.pi ^ 2 / 2) / (1 + β * (Real.pi ^ 2 / 2) ^ 2))) *
        Real.cos (Real.pi * x.1 / 2) * Real.cos (Real.pi * r / 2) := by
    ext r; simp [poissonExactOptimalAdjoint, poissonExactOptimalControl]; ring
  rw [h1, h2, neg_laplacian_sep_cos]
  dsimp only [poissonExactOptimalState, poissonDesiredState]
  field_simp [hden]
  ring

/-- **Exact control optimality condition**: `u* = (1 / β) ζ*` for every `β > 0`. -/
theorem poissonExact_control_optimality {β : ℝ} (hβ : 0 < β) (x : ℝ × ℝ) :
    poissonExactOptimalControl β x = (1 / β) * poissonExactOptimalAdjoint β x := by
  dsimp only [poissonExactOptimalAdjoint]
  field_simp [hβ.ne']

end PoissonControlBenchmark

/-! ### 5. Section 4.2 Navier–Stokes Control Benchmark Functions -/

section NavierStokesBenchmark

/-- Lid-driven cavity boundary velocity `g(x, t)` on `∂(-1, 1)^2 × (0, 2)`
(`Control_Class.tex`, Section 4.2, lines 974–986). -/
@[nolint defsWithUnderscore] noncomputable def nsBoundaryVelocity (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if x.2 = 1 ∧ (-1 < x.1 ∧ x.1 < 1) then
    if 0 < t ∧ t < 1 then (t, 0)
    else if 1 ≤ t ∧ t < 2 then (1, 0)
    else (0, 0)
  else (0, 0)

/-- Definitional unfolding of `nsBoundaryVelocity`. -/
theorem nsBoundaryVelocity_def (x : ℝ × ℝ) (t : ℝ) :
    nsBoundaryVelocity x t =
      if x.2 = 1 ∧ (-1 < x.1 ∧ x.1 < 1) then
        if 0 < t ∧ t < 1 then (t, 0)
        else if 1 ≤ t ∧ t < 2 then (1, 0)
        else (0, 0)
      else (0, 0) := by rfl

/-- Right-hand vortex radial level-set function `c₁(x₁, x₂)` (`Control_Class.tex`, line 1007). -/
@[nolint defsWithUnderscore] noncomputable def nsVortexC1 (x : ℝ × ℝ) : ℝ :=
  1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)

/-- Definitional unfolding of `nsVortexC1`. -/
theorem nsVortexC1_def (x : ℝ × ℝ) :
    nsVortexC1 x =
      1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2) := by rfl

/-- Left-hand vortex radial level-set function `c₂(x₁, x₂)` (`Control_Class.tex`, line 1009). -/
@[nolint defsWithUnderscore] noncomputable def nsVortexC2 (x : ℝ × ℝ) : ℝ :=
  1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)

/-- Definitional unfolding of `nsVortexC2`. -/
theorem nsVortexC2_def (x : ℝ × ℝ) :
    nsVortexC2 x =
      1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 + 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2) := by rfl

/-- Double-vortex desired velocity field `v_d(x₁, x₂, t)` (`Control_Class.tex`, lines 989–1003).
-/
@[nolint defsWithUnderscore] noncomputable def nsDesiredVelocity (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if 0 ≤ nsVortexC1 x then
    (nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2),
      -(nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 - 1 / 2))))
  else if 0 ≤ nsVortexC2 x then
    (-(nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2)),
      nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 + 1 / 2)))
  else (0, 0)

/-- Definitional unfolding of `nsDesiredVelocity`. -/
theorem nsDesiredVelocity_def (x : ℝ × ℝ) (t : ℝ) :
    nsDesiredVelocity x t =
      if 0 ≤ nsVortexC1 x then
        (nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2),
          -(nsVortexC1 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 - 1 / 2))))
      else if 0 ≤ nsVortexC2 x then
        (-(nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2)),
          nsVortexC2 x * Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 + 1 / 2)))
      else (0, 0) := by rfl

private lemma vortex_bounds {c : ℝ} {x : ℝ × ℝ}
    (hc : 0 ≤ 1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - c)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)) :
    c - 49 / 100 ≤ x.1 ∧ x.1 ≤ c + 49 / 100 ∧ -(99 / 100 : ℝ) ≤ x.2 ∧ x.2 ≤ 99 / 100 := by
  rw [sub_nonneg, Real.sqrt_le_iff] at hc
  have hx1 : |(100 / 49 : ℝ) * (x.1 - c)| ≤ 1 := by
    nlinarith [hc.2, sq_nonneg ((100 / 99 : ℝ) * x.2),
      sq_abs ((100 / 49 : ℝ) * (x.1 - c)), abs_nonneg ((100 / 49 : ℝ) * (x.1 - c))]
  have hx2 : |(100 / 99 : ℝ) * x.2| ≤ 1 := by
    nlinarith [hc.2, sq_nonneg ((100 / 49 : ℝ) * (x.1 - c)),
      sq_abs ((100 / 99 : ℝ) * x.2), abs_nonneg ((100 / 99 : ℝ) * x.2)]
  rw [abs_le] at hx1 hx2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinate bounds on the right vortex support `{x | 0 ≤ nsVortexC1 x}`:
`1 / 100 ≤ x₁ ≤ 99 / 100` and `|x₂| ≤ 99 / 100`. -/
theorem nsVortexC1_nonneg_imp_bounds {x : ℝ × ℝ} (hc : 0 ≤ nsVortexC1 x) :
    (1 / 100 : ℝ) ≤ x.1 ∧ x.1 ≤ 99 / 100 ∧ -(99 / 100 : ℝ) ≤ x.2 ∧ x.2 ≤ 99 / 100 := by
  obtain ⟨h1, h2, h3, h4⟩ := vortex_bounds (c := 1 / 2) hc
  exact ⟨by linarith, by linarith, h3, h4⟩

/-- Coordinate bounds on the left vortex support `{x | 0 ≤ nsVortexC2 x}`:
`-(99 / 100) ≤ x₁ ≤ -(1 / 100)` and `|x₂| ≤ 99 / 100`. -/
theorem nsVortexC2_nonneg_imp_bounds {x : ℝ × ℝ} (hc : 0 ≤ nsVortexC2 x) :
    -(99 / 100 : ℝ) ≤ x.1 ∧ x.1 ≤ -(1 / 100 : ℝ) ∧ -(99 / 100 : ℝ) ≤ x.2 ∧ x.2 ≤ 99 / 100 := by
  rw [nsVortexC2_def] at hc
  obtain ⟨h1, h2, h3, h4⟩ := vortex_bounds (c := -(1 / 2)) (by simpa [sub_neg_eq_add] using hc)
  exact ⟨by linarith, by linarith, h3, h4⟩

/-- **Disjointness of the two vortex supports**: no point `(x₁, x₂)` can lie in both
`{x | 0 ≤ nsVortexC1 x}` and `{x | 0 ≤ nsVortexC2 x}`. -/
theorem not_nsVortexC1_and_nsVortexC2_nonneg (x : ℝ × ℝ) :
    ¬ (0 ≤ nsVortexC1 x ∧ 0 ≤ nsVortexC2 x) := by
  rintro ⟨h1, h2⟩
  obtain ⟨h1_lo, _, _, _⟩ := nsVortexC1_nonneg_imp_bounds h1
  obtain ⟨_, h2_hi, _, _⟩ := nsVortexC2_nonneg_imp_bounds h2
  linarith

/-- **Boundary vanishing of `nsDesiredVelocity`**: `nsDesiredVelocity x t = (0, 0)` on the entire
boundary `∂(-1, 1)^2`. -/
theorem nsDesiredVelocity_eq_zero_of_boundary {x : ℝ × ℝ}
    (hx : x.1 = -1 ∨ x.1 = 1 ∨ x.2 = -1 ∨ x.2 = 1) (t : ℝ) :
    nsDesiredVelocity x t = (0, 0) := by
  have hc1 : ¬ (0 ≤ nsVortexC1 x) := by
    intro h
    obtain ⟨h1, h2, h3, h4⟩ := nsVortexC1_nonneg_imp_bounds h
    rcases hx with hb | hb | hb | hb <;> linarith
  have hc2 : ¬ (0 ≤ nsVortexC2 x) := by
    intro h
    obtain ⟨h1, h2, h3, h4⟩ := nsVortexC2_nonneg_imp_bounds h
    rcases hx with hb | hb | hb | hb <;> linarith
  simp only [nsDesiredVelocity_def, hc1, hc2, ↓reduceIte]

private lemma vortex_stream_div_free (c t : ℝ) {x : ℝ × ℝ} (hne : x ≠ (c, 0)) :
    let q : ℝ × ℝ → ℝ := fun y ↦
      ((100 / 49 : ℝ) * (y.1 - c)) ^ 2 + ((100 / 99 : ℝ) * y.2) ^ 2
    deriv (fun r ↦ (1 - Real.sqrt (q (r, x.2))) * Real.cos (Real.pi * t / 2) *
        ((100 / 99 : ℝ) ^ 2 * x.2)) x.1 +
      deriv (fun s ↦ -((1 - Real.sqrt (q (x.1, s))) * Real.cos (Real.pi * t / 2) *
        ((100 / 49 : ℝ) ^ 2 * (x.1 - c)))) x.2 = 0 := by
  intro q; let a : ℝ := (100 / 49 : ℝ) ^ 2; let b : ℝ := (100 / 99 : ℝ) ^ 2
  have hq_pos : 0 < q x := by
    by_contra hle; push Not at hle; dsimp only [q] at hle
    have h1 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg ((100 / 99 : ℝ) * x.2)]) (sq_nonneg ((100 / 49 : ℝ) * (x.1 - c))))
    have h2 := sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg ((100 / 49 : ℝ) * (x.1 - c))]) (sq_nonneg ((100 / 99 : ℝ) * x.2)))
    exact hne (Prod.ext (by linarith) (by linarith))
  have hdq1 : HasDerivAt (fun r ↦ q (r, x.2)) (2 * a * (x.1 - c)) x.1 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (100 / 49 : ℝ) * (r - c)) (100 / 49 : ℝ) x.1 := by
      simpa using ((hasDerivAt_id x.1).sub_const c).const_mul (100 / 49 : ℝ)
    convert (hlin.pow 2).add_const (((100 / 99 : ℝ) * x.2) ^ 2) using 1; dsimp only [a]; ring
  have hdq2 : HasDerivAt (fun s ↦ q (x.1, s)) (2 * b * x.2) x.2 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (100 / 99 : ℝ) * s) (100 / 99 : ℝ) x.2 := by
      simpa using (hasDerivAt_id x.2).const_mul (100 / 99 : ℝ)
    convert (hlin.pow 2).const_add (((100 / 49 : ℝ) * (x.1 - c)) ^ 2) using 1; dsimp only [b]; ring
  have hds1 : HasDerivAt (fun r ↦ 1 - Real.sqrt (q (r, x.2)))
      (-(2 * a * (x.1 - c)) / (2 * Real.sqrt (q x))) x.1 := by
    have hs : HasDerivAt (fun r ↦ Real.sqrt (q (r, x.2)))
        (1 / (2 * Real.sqrt (q x)) * (2 * a * (x.1 - c))) x.1 :=
      (Real.hasDerivAt_sqrt hq_pos.ne').comp x.1 hdq1
    convert (hasDerivAt_const x.1 (1 : ℝ)).fun_sub hs using 1; ring
  have hds2 : HasDerivAt (fun s ↦ 1 - Real.sqrt (q (x.1, s)))
      (-(2 * b * x.2) / (2 * Real.sqrt (q x))) x.2 := by
    have hs : HasDerivAt (fun s ↦ Real.sqrt (q (x.1, s)))
        (1 / (2 * Real.sqrt (q x)) * (2 * b * x.2)) x.2 :=
      (Real.hasDerivAt_sqrt hq_pos.ne').comp x.2 hdq2
    convert (hasDerivAt_const x.2 (1 : ℝ)).fun_sub hs using 1; ring
  rw [((hds1.mul_const (Real.cos (Real.pi * t / 2))).mul_const (b * x.2)).deriv,
    (((hds2.mul_const (Real.cos (Real.pi * t / 2))).mul_const (a * (x.1 - c))).fun_neg).deriv]
  ring

/-- **Exact pointwise divergence-freeness of `nsDesiredVelocity`** inside the open punctured
right vortex `{x | 0 < nsVortexC1 x ∧ x ≠ (1 / 2, 0)}`. -/
theorem nsDesiredVelocity_div_free_vortex1 {x : ℝ × ℝ} (hc1 : 0 < nsVortexC1 x)
    (hne : x ≠ (1 / 2, 0)) (t : ℝ) :
    deriv (fun r ↦ (nsDesiredVelocity (r, x.2) t).1) x.1 +
      deriv (fun s ↦ (nsDesiredVelocity (x.1, s) t).2) x.2 = 0 := by
  have hopen : IsOpen {y : ℝ × ℝ | 0 < nsVortexC1 y} :=
    isOpen_lt continuous_const (by unfold nsVortexC1; fun_prop)
  have h1 : ∀ᶠ r in nhds x.1, (nsDesiredVelocity (r, x.2) t).1 =
      (1 - Real.sqrt (((100 / 49 : ℝ) * (r - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)) *
        Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2) := by
    filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hc1]
      with r hr
    rw [nsDesiredVelocity_def]; split_ifs with hc
    · rfl
    · exact absurd hr.le hc
    · exact absurd hr.le hc
  have h2 : ∀ᶠ s in nhds x.2, (nsDesiredVelocity (x.1, s) t).2 =
      -((1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - 1 / 2)) ^ 2 + ((100 / 99 : ℝ) * s) ^ 2)) *
        Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 - 1 / 2))) := by
    filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hc1]
      with s hs
    rw [nsDesiredVelocity_def]; split_ifs with hc
    · rfl
    · exact absurd hs.le hc
    · exact absurd hs.le hc
  rw [Filter.EventuallyEq.deriv_eq h1, Filter.EventuallyEq.deriv_eq h2]
  exact vortex_stream_div_free (1 / 2) t hne

/-- **Exact pointwise divergence-freeness of `nsDesiredVelocity`** inside the open punctured
left vortex `{x | 0 < nsVortexC2 x ∧ x ≠ (-1 / 2, 0)}`. -/
theorem nsDesiredVelocity_div_free_vortex2 {x : ℝ × ℝ} (hc2 : 0 < nsVortexC2 x)
    (hne : x ≠ (-1 / 2, 0)) (t : ℝ) :
    deriv (fun r ↦ (nsDesiredVelocity (r, x.2) t).1) x.1 +
      deriv (fun s ↦ (nsDesiredVelocity (x.1, s) t).2) x.2 = 0 := by
  have hc1_neg : nsVortexC1 x < 0 := by
    by_contra hle; push Not at hle; exact not_nsVortexC1_and_nsVortexC2_nonneg x ⟨hle, hc2.le⟩
  have hopen : IsOpen {y : ℝ × ℝ | nsVortexC1 y < 0 ∧ 0 < nsVortexC2 y} :=
    (isOpen_lt (by unfold nsVortexC1; fun_prop : Continuous nsVortexC1) continuous_const).inter
      (isOpen_lt continuous_const (by unfold nsVortexC2; fun_prop : Continuous nsVortexC2))
  have h1 : ∀ᶠ r in nhds x.1, (nsDesiredVelocity (r, x.2) t).1 =
      -((1 - Real.sqrt (((100 / 49 : ℝ) * (r - (-1 / 2))) ^ 2 + ((100 / 99 : ℝ) * x.2) ^ 2)) *
        Real.cos (Real.pi * t / 2) * ((100 / 99 : ℝ) ^ 2 * x.2)) := by
    filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      ⟨hc1_neg, hc2⟩] with r ⟨hr1, hr2⟩
    rw [nsDesiredVelocity_def]; split_ifs with c1 c2
    · exact absurd hr1 (not_lt.mpr c1)
    · simp only [nsVortexC2_def, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, sub_neg_eq_add]
    · exact absurd hr2.le c2
  have h2 : ∀ᶠ s in nhds x.2, (nsDesiredVelocity (x.1, s) t).2 =
      -(-((1 - Real.sqrt (((100 / 49 : ℝ) * (x.1 - (-1 / 2))) ^ 2 + ((100 / 99 : ℝ) * s) ^ 2)) *
        Real.cos (Real.pi * t / 2) * ((100 / 49 : ℝ) ^ 2 * (x.1 - (-1 / 2))))) := by
    filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      ⟨hc1_neg, hc2⟩] with s ⟨hs1, hs2⟩
    rw [nsDesiredVelocity_def]; split_ifs with c1 c2
    · exact absurd hs1 (not_lt.mpr c1)
    · simp only [nsVortexC2_def, neg_neg, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        sub_neg_eq_add]
    · exact absurd hs2.le c2
  rw [Filter.EventuallyEq.deriv_eq h1, Filter.EventuallyEq.deriv_eq h2, deriv.fun_neg,
    deriv.fun_neg]
  linarith [vortex_stream_div_free (-1 / 2) t hne]

end NavierStokesBenchmark

end Papers.arxiv_2408_17312
