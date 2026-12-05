module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03147.Elimination
public import Papers.arxiv_2401_03147.LayerMatrices2D

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# 2D QR Layer Sweeps, Assembled Square Local Systems, and Automatic Local Nonsingularity

Formalizes general 2D forward and backward four-block QR layer elimination sweeps (`\eqref{RL2dl}`,
`\eqref{RL2dr}`), exterior invariance of backward sweeps under `Ω_1` variations, assembled square
local layer systems `M_s β_s = b_s` (`\eqref{ass2d}`), automatic invertibility of every local matrix
`M_s` from global homogeneous kernel triviality alone, and exact bidirectional PLU solvability
equivalence for `arXiv:2401.03147v1` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_03147.FourBlockQRElim.castBlocks`, `LayerDecomp2D.lHalfAPlus`,
  `LayerDecomp2D.lHalfAMinus`, `LayerDecomp2D.fwd_qr_top_eq_lBeta`, `LayerDecomp2D.fwd_qr_hsize`,
  `LayerDecomp2D.bwd_qr_top_eq_lBeta`, `LayerDecomp2D.bwd_qr_hsize`,
  `LayerDecomp2D.local_row_eq_lBeta`, `LayerDecomp2D.assembleLocalMat`,
  `LayerDecomp2D.assembleLocalVec`, `LayerDecomp2D.eq_zero_of_homog_layerEquations`.
- `Papers.arxiv_2401_03147.ForwardSweep2D`, `ForwardSweep2D.rhs`, `ForwardSweep2D.mulVec_eq`,
  `ForwardSweep2D.mat_mulVec_eq_zero_iff`, `exists_forwardSweep2D`.
- `Papers.arxiv_2401_03147.BackwardSweep2D`, `BackwardSweep2D.rhs`, `BackwardSweep2D.mulVec_eq`,
  `BackwardSweep2D.transportAboveZero`, `BackwardSweep2D.invariance_above_zero`,
  `BackwardSweep2D.mat_mulVec_eq_zero_iff`,
  `BackwardSweep2D.mat_mulVec_eq_zero_iff_of_exterior_trivial_kernel`, `exists_backwardSweep2D`.
- `Papers.arxiv_2401_03147.General2DCache`, `General2DCache.localMat`, `General2DCache.localRhs`,
  `General2DCache.fwd_mat_mulVec_eq_zero_iff`, `General2DCache.bwd_mat_mulVec_eq_zero_iff`,
  `General2DCache.isUnit_localMat_of_trivial_kernel`,
  `General2DCache.plu_eq_iff_of_trivial_kernel`,
  `General2DCache.existsUnique_plu_of_trivial_kernel`, `exists_general2DCache`.

## Source correspondence
- Section 4.1 (`\label{proposition1}`, `main.tex:1250–1255`):
  `LayerDecomp2D.fwd_qr_top_eq_lBeta`, `LayerDecomp2D.fwd_qr_hsize`,
  `LayerDecomp2D.bwd_qr_top_eq_lBeta`, `LayerDecomp2D.bwd_qr_hsize`,
  `LayerDecomp2D.local_row_eq_lBeta`.
- Section 4.1 (`\label{ass2d}`, `main.tex:1256–1288`):
  `ForwardSweep2D`, `exists_forwardSweep2D`, `BackwardSweep2D`, `exists_backwardSweep2D`,
  `General2DCache`, `General2DCache.isUnit_localMat_of_trivial_kernel`,
  `General2DCache.plu_eq_iff_of_trivial_kernel`,
  `General2DCache.existsUnique_plu_of_trivial_kernel`, `exists_general2DCache`.
- Section 4.2 Case II (`main.tex:1333–1337, 1384–1394`):
  `BackwardSweep2D.transportAboveZero`, `BackwardSweep2D.invariance_above_zero`,
  `BackwardSweep2D.mat_mulVec_eq_zero_iff_of_exterior_trivial_kernel`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix

/-! ### 1. Block Casting, Layer Dimension Arithmetic, and Local System Assembly -/

namespace FourBlockQRElim
section CastBlocks
variable {lB lD lA r r' n : ℕ} {B₁ B₂ : Matrix (Fin lB) (Fin n) ℝ}
  {D₁ D₂ : Matrix (Fin lD) (Fin n) ℝ} {A₁ A₂ : Matrix (Fin lA) (Fin n) ℝ}
  {M₁ M₂ : Matrix (Fin r) (Fin n) ℝ}
  {hsize : (lB + lD + lA + r - r') + r' = (((lB + lD) + lA) + r)}
  (qr : FourBlockQRElim B₁ D₁ A₁ M₁ hsize)
  (hB : B₁ = B₂) (hD : D₁ = D₂) (hA : A₁ = A₂) (hM : M₁ = M₂)
/-- Transport `FourBlockQRElim` across equalities of its four input blocks while keeping the
orthogonal factor `Q` and annihilator subblocks `X`, `Y`, `W`, `Z` definitionally fixed. -/
def castBlocks : FourBlockQRElim B₂ D₂ A₂ M₂ hsize :=
  ⟨{ qr.elim with hQR := by rw [← hB, ← hD, ← hA, ← hM]; exact qr.elim.hQR }⟩
@[simp] theorem castBlocks_X : (qr.castBlocks hB hD hA hM).X = qr.X := rfl
@[simp] theorem castBlocks_Y : (qr.castBlocks hB hD hA hM).Y = qr.Y := rfl
@[simp] theorem castBlocks_W : (qr.castBlocks hB hD hA hM).W = qr.W := rfl
@[simp] theorem castBlocks_Z : (qr.castBlocks hB hD hA hM).Z = qr.Z := rfl
end CastBlocks
end FourBlockQRElim

private lemma submatrix_cast_mulVec_eq_iff {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    {M : Matrix (Fin m₂) (Fin n) ℝ} {x : Fin n → ℝ} {v : Fin m₂ → ℝ} :
    (M.submatrix (Fin.cast h) id) *ᵥ x = v ∘ Fin.cast h ↔ M *ᵥ x = v :=
  ⟨fun hmul ↦ funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul (Fin.cast h.symm i),
   fun hmul ↦ funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul (Fin.cast h i)⟩

private lemma submatrix_cast_mulVec_eq_zero_iff {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    {M : Matrix (Fin m₂) (Fin n) ℝ} {x : Fin n → ℝ} :
    (M.submatrix (Fin.cast h) id) *ᵥ x = 0 ↔ M *ᵥ x = 0 :=
  submatrix_cast_mulVec_eq_iff h (v := 0)

namespace LayerDecomp2D

section Dimensions
variable {nx ny L : ℕ} (D : LayerDecomp2D nx ny L)
/-- Half-row count `l^{A,+}_s / 2` of reduced backward sweep constraints `M_s^+` on layer `s`. -/
abbrev lHalfAPlus (q : ℕ) (s : Fin (L + 1)) : ℕ := D.lAPlus q s / 2
/-- Half-row count `l^{A,-}_s / 2` of reduced forward sweep constraints `M_s^-` on layer `s`. -/
abbrev lHalfAMinus (q : ℕ) (s : Fin (L + 1)) : ℕ := D.lAMinus q s / 2

/-- Full inter-layer row count `lInter q j` equals twice `lHalfInter q j`. -/
theorem lInter_eq_two_mul_lHalfInter (q : ℕ) (j : Fin L) :
    D.lInter q j = 2 * D.lHalfInter q j := by
  change (D.interEdges j).card * (2 * q) = 2 * ((D.interEdges j).card * q); ring

/-- Top-block row count identity for the forward four-block QR step on layer `j.castSucc`. -/
theorem fwd_qr_top_eq_lBeta (q : ℕ) (j : Fin L) :
    D.lB q j.castSucc + D.lD q j.castSucc + D.lInter q j + D.lAMinus q j.castSucc / 2 -
      D.lHalfInter q j = D.lBeta q j.castSucc := by
  have hdof := D.proposition_4_1_dof_nat q j.castSucc; rw [D.lAPlus_castSucc_div_two] at hdof
  have hinter := D.lInter_eq_two_mul_lHalfInter q j; omega

/-- Row-partition identity `hsize` required by `FourBlockQRElim` in the forward QR sweep at `j`. -/
theorem fwd_qr_hsize (q : ℕ) (j : Fin L) :
    (D.lB q j.castSucc + D.lD q j.castSucc + D.lInter q j + D.lAMinus q j.castSucc / 2 -
      D.lHalfInter q j) + D.lHalfInter q j =
      (((D.lB q j.castSucc + D.lD q j.castSucc) + D.lInter q j) + D.lAMinus q j.castSucc / 2) := by
  have hinter := D.lInter_eq_two_mul_lHalfInter q j; omega

/-- Top-block row count identity for the backward four-block QR step on layer `j.succ`. -/
theorem bwd_qr_top_eq_lBeta (q : ℕ) (j : Fin L) :
    D.lB q j.succ + D.lD q j.succ + D.lInter q j + D.lAPlus q j.succ / 2 -
      D.lHalfInter q j = D.lBeta q j.succ := by
  have hdof := D.proposition_4_1_dof_nat q j.succ; rw [D.lAMinus_succ_div_two] at hdof
  have hinter := D.lInter_eq_two_mul_lHalfInter q j; omega

/-- Row-partition identity `hsize` required by `FourBlockQRElim` in the backward QR sweep at `j`. -/
theorem bwd_qr_hsize (q : ℕ) (j : Fin L) :
    (D.lB q j.succ + D.lD q j.succ + D.lInter q j + D.lAPlus q j.succ / 2 -
      D.lHalfInter q j) + D.lHalfInter q j =
      (((D.lB q j.succ + D.lD q j.succ) + D.lInter q j) + D.lAPlus q j.succ / 2) := by
  have hinter := D.lInter_eq_two_mul_lHalfInter q j; omega

/-- Square dimension identity `\eqref{l2}` matching the four stacked row blocks of `M_s` in
`\eqref{ass2d}` to the layer unknown count `lBeta q s`. -/
theorem local_row_eq_lBeta (q : ℕ) (s : Fin (L + 1)) :
    (((D.lB q s + D.lD q s) + D.lAMinus q s / 2) + D.lAPlus q s / 2) = D.lBeta q s :=
  (D.proposition_4_1_dof_nat q s).symm
end Dimensions

section LocalAssembly
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q)

/-- Assemble a square `lBeta q s × lBeta q s` local layer matrix `[B_s; D_s; mMinus; mPlus]`
(`\eqref{ass2d}`, `main.tex:1256–1266`) from arbitrary half-interface constraint blocks. -/
noncomputable def assembleLocalMat (s : Fin (L + 1))
    (mMinus : Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ)
    (mPlus : Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ) :
    Matrix (Fin (D.lBeta q s)) (Fin (D.lBeta q s)) ℝ :=
  (stackMat4 (D.matB G s) (D.matD G s) mMinus mPlus).submatrix
    (Fin.cast (D.local_row_eq_lBeta q s).symm) id

theorem assembleLocalMat_def (s : Fin (L + 1))
    (mMinus : Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ)
    (mPlus : Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ) :
    D.assembleLocalMat G s mMinus mPlus =
      (stackMat4 (D.matB G s) (D.matD G s) mMinus mPlus).submatrix
        (Fin.cast (D.local_row_eq_lBeta q s).symm) id := rfl

/-- Assemble a four-block local layer right-hand side vector `[vB; vD; vMinus; vPlus]` indexed on
`Fin (D.lBeta q s)` (`\eqref{ass2d}`). -/
def assembleLocalVec {D : LayerDecomp2D nx ny L} (s : Fin (L + 1))
    (vB : Fin (D.lB q s) → ℝ) (vD : Fin (D.lD q s) → ℝ)
    (vMinus : Fin (D.lAMinus q s / 2) → ℝ) (vPlus : Fin (D.lAPlus q s / 2) → ℝ) :
    Fin (D.lBeta q s) → ℝ :=
  stackVec4 vB vD vMinus vPlus ∘ Fin.cast (D.local_row_eq_lBeta q s).symm

theorem assembleLocalVec_def {D : LayerDecomp2D nx ny L} (s : Fin (L + 1))
    (vB : Fin (D.lB q s) → ℝ) (vD : Fin (D.lD q s) → ℝ)
    (vMinus : Fin (D.lAMinus q s / 2) → ℝ) (vPlus : Fin (D.lAPlus q s / 2) → ℝ) :
    D.assembleLocalVec s vB vD vMinus vPlus =
      stackVec4 vB vD vMinus vPlus ∘ Fin.cast (D.local_row_eq_lBeta q s).symm := rfl

@[simp] theorem assembleLocalVec_zero {D : LayerDecomp2D nx ny L} (s : Fin (L + 1)) :
    D.assembleLocalVec (q := q) s 0 0 0 0 = 0 := by
  ext k
  have h0 : (0 : Fin ((((D.lB q s + D.lD q s) + D.lAMinus q s / 2) + D.lAPlus q s / 2)) → ℝ) =
      stackVec4 0 0 0 0 := by
    ext r; refine Fin.addCases (fun i₁₂₃ ↦ ?_) (fun _ ↦ by simp) r
    refine Fin.addCases (fun i₁₂ ↦ ?_) (fun _ ↦ by simp) i₁₂₃
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i₁₂ <;> simp
  simpa [assembleLocalVec_def] using (congrFun h0 (Fin.cast (D.local_row_eq_lBeta q s).symm k)).symm

/-- Equality of two assembled local vectors holds iff all four component blocks agree. -/
@[simp] theorem assembleLocalVec_eq_iff {D : LayerDecomp2D nx ny L} {s : Fin (L + 1)}
    {uB vB : Fin (D.lB q s) → ℝ} {uD vD : Fin (D.lD q s) → ℝ}
    {uMinus vMinus : Fin (D.lAMinus q s / 2) → ℝ} {uPlus vPlus : Fin (D.lAPlus q s / 2) → ℝ} :
    D.assembleLocalVec s uB uD uMinus uPlus = D.assembleLocalVec s vB vD vMinus vPlus ↔
      uB = vB ∧ uD = vD ∧ uMinus = vMinus ∧ uPlus = vPlus := by
  rw [← stackVec4_eq_iff (u₁ := uB) (v₁ := vB) (u₂ := uD) (v₂ := vD)
    (u₃ := uMinus) (v₃ := vMinus) (u₄ := uPlus) (v₄ := vPlus)]
  exact ⟨fun h ↦ funext fun i ↦ by
      simpa [assembleLocalVec_def] using congrFun h (Fin.cast (D.local_row_eq_lBeta q s) i),
    fun h ↦ by simp [assembleLocalVec_def, h]⟩

/-- Blockwise characterization of `D.assembleLocalMat G s mMinus mPlus *ᵥ u`. -/
theorem assembleLocalMat_mulVec_eq_iff (s : Fin (L + 1))
    (mMinus : Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ)
    (mPlus : Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ)
    (u : Fin (D.lBeta q s) → ℝ) (vB : Fin (D.lB q s) → ℝ) (vD : Fin (D.lD q s) → ℝ)
    (vMinus : Fin (D.lAMinus q s / 2) → ℝ) (vPlus : Fin (D.lAPlus q s / 2) → ℝ) :
    D.assembleLocalMat G s mMinus mPlus *ᵥ u = D.assembleLocalVec s vB vD vMinus vPlus ↔
      D.matB G s *ᵥ u = vB ∧ D.matD G s *ᵥ u = vD ∧ mMinus *ᵥ u = vMinus ∧ mPlus *ᵥ u = vPlus := by
  rw [assembleLocalMat_def, assembleLocalVec_def,
    submatrix_cast_mulVec_eq_iff (D.local_row_eq_lBeta q s).symm, stackMat4_mulVec_eq_iff]

/-- Homogeneous kernel characterization of `D.assembleLocalMat G s mMinus mPlus *ᵥ u = 0`. -/
theorem assembleLocalMat_mulVec_eq_zero_iff (s : Fin (L + 1))
    (mMinus : Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ)
    (mPlus : Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ)
    (u : Fin (D.lBeta q s) → ℝ) :
    D.assembleLocalMat G s mMinus mPlus *ᵥ u = 0 ↔
      D.matB G s *ᵥ u = 0 ∧ D.matD G s *ᵥ u = 0 ∧ mMinus *ᵥ u = 0 ∧ mPlus *ᵥ u = 0 := by
  rw [← D.assembleLocalVec_zero (q := q) s, D.assembleLocalMat_mulVec_eq_iff]

/-- If `G.IsGlobalSolution 0 α → α = 0`, any family of layer vectors `γ` satisfying all homogeneous
boundary, intra-layer, and inter-layer equations vanishes identically. -/
theorem eq_zero_of_homog_layerEquations (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    {γ : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ}
    (hBD : ∀ s, D.matB G s *ᵥ γ s = 0 ∧ D.matD G s *ᵥ γ s = 0)
    (hA : ∀ j : Fin L, D.matAPlus G j *ᵥ γ j.castSucc = D.matAMinus G j *ᵥ γ j.succ) :
    γ = 0 := by
  have hsol : G.IsGlobalSolution 0 (D.unpackLayers γ) := by
    rw [D.isGlobalSolution_iff_layerEquations, D.packLayer_unpackLayers]
    exact ⟨fun s ↦ by rw [(hBD s).1, D.rhsB_zero], fun s ↦ (hBD s).2, hA⟩
  rw [← D.packLayer_unpackLayers γ, hker _ hsol]; ext s col; simp
end LocalAssembly
end LayerDecomp2D

/-! ### 2. General 2D Forward and Backward QR Layer Sweeps (`\eqref{RL2dl}`, `\eqref{RL2dr}`) -/

/-- Forward 2D QR layer sweep (`\eqref{RL2dl}`, `main.tex:1268–1282`) propagating reduced incoming
constraints `M_s^- β_s = b_s^-` from `s = 0` (`Ω_1`) to `s = Fin.last L` (`Ω_S`). -/
structure ForwardSweep2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) where
  /-- Propagated forward constraint matrices `M_s^-` of size `(lAMinus q s / 2) × lBeta q s`. -/
  mat : ∀ s : Fin (L + 1), Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ
  /-- Empty initial constraint `M_0^- = 0` on layer `0` (`lAMinus q 0 / 2 = 0`). -/
  mat_zero : mat 0 = 0
  /-- Four-block QR elimination step on `[B_j; D_j; A_j^+; M_j^-]` at `j.castSucc`. -/
  qrStep : ∀ j : Fin L,
    FourBlockQRElim (D.matB G j.castSucc) (D.matD G j.castSucc)
      (D.matAPlus G j) (mat j.castSucc) (D.fwd_qr_hsize q j)
  /-- Forward matrix recurrence `M_{j+1}^- = W_j^- A_{j+1}^-` (`\eqref{RL2dl}`). -/
  mat_succ : ∀ j : Fin L,
    mat j.succ = ((qrStep j).W * D.matAMinus G j).submatrix
      (Fin.cast (D.lAMinus_succ_div_two q j)) id

namespace ForwardSweep2D
section Basic
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L} {G : Mesh2D q nx ny Q}
  (sw : ForwardSweep2D D G)

/-- Reindexed `X_j^-` block aligned with `Fin (D.lAMinus q j.succ / 2)`. -/
noncomputable def blockX (j : Fin L) :
    Matrix (Fin (D.lAMinus q j.succ / 2)) (Fin (D.lB q j.castSucc)) ℝ :=
  (sw.qrStep j).X.submatrix (Fin.cast (D.lAMinus_succ_div_two q j)) id
theorem blockX_def (j : Fin L) :
    sw.blockX j = (sw.qrStep j).X.submatrix (Fin.cast (D.lAMinus_succ_div_two q j)) id := rfl
/-- Reindexed `Z_j^-` block aligned with `Fin (D.lAMinus q j.succ / 2)`. -/
noncomputable def blockZ (j : Fin L) :
    Matrix (Fin (D.lAMinus q j.succ / 2)) (Fin (D.lAMinus q j.castSucc / 2)) ℝ :=
  (sw.qrStep j).Z.submatrix (Fin.cast (D.lAMinus_succ_div_two q j)) id
theorem blockZ_def (j : Fin L) :
    sw.blockZ j = (sw.qrStep j).Z.submatrix (Fin.cast (D.lAMinus_succ_div_two q j)) id := rfl

/-- Propagated forward right-hand sides `b_s^-` (`\eqref{RL2dl}`): `b_0^- = 0` and
`b_{j+1}^- = -X_j^- b_j^B - Z_j^- b_j^-`. -/
noncomputable def rhs (bdy : BoundaryInflow2D q nx ny) :
    ∀ s : Fin (L + 1), Fin (D.lAMinus q s / 2) → ℝ :=
  Fin.induction 0 fun j ih ↦ -(sw.blockX j *ᵥ D.rhsB bdy j.castSucc) - sw.blockZ j *ᵥ ih
theorem rhs_def (bdy : BoundaryInflow2D q nx ny) :
    sw.rhs bdy =
      Fin.induction 0 fun j ih ↦ -(sw.blockX j *ᵥ D.rhsB bdy j.castSucc) - sw.blockZ j *ᵥ ih := rfl
@[simp, grind =] theorem rhs_zero (bdy : BoundaryInflow2D q nx ny) : sw.rhs bdy 0 = 0 :=
  Fin.induction_zero _ _
@[simp, grind =] theorem rhs_succ (bdy : BoundaryInflow2D q nx ny) (j : Fin L) :
    sw.rhs bdy j.succ =
      -(sw.blockX j *ᵥ D.rhsB bdy j.castSucc) - sw.blockZ j *ᵥ sw.rhs bdy j.castSucc :=
  Fin.induction_succ _ _ j
/-- Expression of `sw.rhs bdy j.succ` directly via `(sw.qrStep j).X` and `(sw.qrStep j).Z`. -/
theorem rhs_succ_qrStep (bdy : BoundaryInflow2D q nx ny) (j : Fin L) :
    sw.rhs bdy j.succ =
      (-((sw.qrStep j).X *ᵥ D.rhsB bdy j.castSucc) - (sw.qrStep j).Z *ᵥ sw.rhs bdy j.castSucc) ∘
        Fin.cast (D.lAMinus_succ_div_two q j) := by rw [sw.rhs_succ]; rfl
@[simp] theorem rhs_zero_bdy (s : Fin (L + 1)) : sw.rhs 0 s = 0 := by
  refine Fin.induction (sw.rhs_zero 0) (fun j ih ↦ ?_) s; simp [sw.rhs_succ, ih]

/-- Soundness of the forward QR sweep on layer unknown vectors `β` satisfying the assembled layer
equations. -/
theorem mulVec_eq_of_layerEquations {bdy : BoundaryInflow2D q nx ny}
    {β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ}
    (hB : ∀ s, D.matB G s *ᵥ β s = D.rhsB bdy s) (hD : ∀ s, D.matD G s *ᵥ β s = 0)
    (hA : ∀ j : Fin L, D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) :
    ∀ s : Fin (L + 1), sw.mat s *ᵥ β s = sw.rhs bdy s := by
  refine Fin.induction (by rw [sw.mat_zero, sw.rhs_zero, Matrix.zero_mulVec]) fun j ih ↦ ?_
  rw [sw.mat_succ j, sw.rhs_succ_qrStep, submatrix_cast_mulVec_eq_iff (D.lAMinus_succ_div_two q j)]
  have helim := (sw.qrStep j).elim_eq (D.fwd_qr_top_eq_lBeta q j).symm.le
    (hB j.castSucc) (hD j.castSucc) (hA j) ih
  rw [helim, neg_add_rev, sub_eq_add_neg]; abel

/-- Soundness of the forward QR sweep (`\eqref{RL2dl}`): any global solution `G.IsGlobalSolution`
satisfies `sw.mat s *ᵥ D.packLayer α s = sw.rhs bdy s` on every layer `s : Fin (L + 1)`. -/
theorem mulVec_eq {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α)
    (s : Fin (L + 1)) : sw.mat s *ᵥ D.packLayer α s = sw.rhs bdy s := by
  obtain ⟨hB, hD, hA⟩ := (D.isGlobalSolution_iff_layerEquations G bdy α).mp hsol
  exact sw.mulVec_eq_of_layerEquations hB hD hA s

/-- Homogeneous kernel characterization of `sw.mat s *ᵥ u = 0` under global homogeneous uniqueness:
`M_s^- u = 0` iff `u` extends across layers `0, …, s` with homogeneous boundary, intra-layer, and
inter-layer conditions. -/
theorem mat_mulVec_eq_zero_iff (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    sw.mat s *ᵥ u = 0 ↔ ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ (∀ t, t < s → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
        (∀ j : Fin L, j.succ ≤ s →
          D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) := by
  revert u; refine Fin.induction ?_ (fun j ih u ↦ ?_) s
  · intro u; rw [sw.mat_zero, Matrix.zero_mulVec]
    let z : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ := 0
    exact ⟨fun _ ↦ ⟨Function.update z 0 u, Function.update_self 0 u z,
      fun t ht ↦ (Fin.not_lt_zero t ht).elim,
      fun j hj ↦ (not_le_of_gt (Fin.succ_pos j) hj).elim⟩, fun _ ↦ rfl⟩
  · have hinj : ∀ x : Fin (D.lBeta q j.castSucc) → ℝ,
        D.matB G j.castSucc *ᵥ x = 0 → D.matD G j.castSucc *ᵥ x = 0 →
        D.matAPlus G j *ᵥ x = 0 → sw.mat j.castSucc *ᵥ x = 0 → x = 0 := by
      intro x hBx hDx hAx hMx; obtain ⟨β, hβx, hβBD, hβA⟩ := (ih x).mp hMx
      let γ : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ := fun t ↦ if t ≤ j.castSucc then β t else 0
      have hγ0 : γ = 0 := D.eq_zero_of_homog_layerEquations G hker
        (fun t ↦ by
          by_cases hle : t ≤ j.castSucc
          · rcases eq_or_lt_of_le hle with rfl | hlt
            · simpa [γ, hβx] using ⟨hBx, hDx⟩
            · simpa [γ, hle] using hβBD t hlt
          · simp [γ, hle])
        (fun r ↦ by
          by_cases hr_lt : r < j
          · simpa [γ, Fin.castSucc_le_castSucc_iff.mpr hr_lt.le,
              Fin.succ_le_castSucc_iff.mpr hr_lt] using hβA r (Fin.succ_le_castSucc_iff.mpr hr_lt)
          · by_cases hr_eq : r = j
            · subst hr_eq; simp [γ, not_le_of_gt r.castSucc_lt_succ, hβx, hAx]
            · have hj_lt : j < r := lt_of_le_of_ne (not_lt.mp hr_lt) (Ne.symm hr_eq)
              simp [γ, not_le_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hj_lt),
                not_le_of_gt (j.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.mpr hj_lt))])
      simpa [γ, hβx] using congrFun hγ0 j.castSucc
    have helim := (sw.qrStep j).elim_iff (D.fwd_qr_top_eq_lBeta q j) hinj (D.matAMinus G j) u 0 0
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, neg_zero,
      ← submatrix_cast_mulVec_eq_zero_iff (D.lAMinus_succ_div_two q j), ← sw.mat_succ j] at helim
    rw [← helim]; refine ⟨?_, fun ⟨β', hβ'u, hβ'BD, hβ'A⟩ ↦ ?_⟩
    · rintro ⟨x, hBx, hDx, hAx, hMx⟩; obtain ⟨β, hβx, hβBD, hβA⟩ := (ih x).mp hMx
      refine ⟨Function.update β j.succ u, Function.update_self j.succ u β,
        fun t ht ↦ ?_, fun r hr ↦ ?_⟩
      · rw [Function.update_of_ne ht.ne]
        rcases eq_or_lt_of_le (Fin.le_castSucc_iff.mpr ht) with rfl | hlt
        · rw [hβx]; exact ⟨hBx, hDx⟩
        · exact hβBD t hlt
      · rcases eq_or_lt_of_le (Fin.succ_le_succ_iff.mp hr) with rfl | hlt
        · rw [Function.update_self, Function.update_of_ne r.castSucc_lt_succ.ne, hβx]; exact hAx
        · have h1 : r.castSucc ≠ j.succ := (r.castSucc_lt_succ.trans
            (Fin.succ_lt_succ_iff.mpr hlt)).ne
          rw [Function.update_of_ne h1, Function.update_of_ne (Fin.succ_lt_succ_iff.mpr hlt).ne]
          exact hβA r (Fin.succ_le_castSucc_iff.mpr hlt)
    · subst hβ'u; have hj_lt : j.castSucc < j.succ := j.castSucc_lt_succ
      exact ⟨β' j.castSucc, (hβ'BD j.castSucc hj_lt).1, (hβ'BD j.castSucc hj_lt).2,
        hβ'A j le_rfl, (ih _).mpr ⟨β', rfl, fun t ht ↦ hβ'BD t (ht.trans hj_lt),
          fun r hr ↦ hβ'A r (hr.trans hj_lt.le)⟩⟩
end Basic
end ForwardSweep2D

/-- Unconditional existence of a `ForwardSweep2D D G` on any 2D mesh and layer decomposition. -/
theorem exists_forwardSweep2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) : Nonempty (ForwardSweep2D D G) := by
  let chooseQR := fun (j : Fin L)
      (mPrev : Matrix (Fin (D.lAMinus q j.castSucc / 2)) (Fin (D.lBeta q j.castSucc)) ℝ) ↦
    Classical.choice (exists_fourBlockQRElim (D.matB G j.castSucc) (D.matD G j.castSucc)
      (D.matAPlus G j) mPrev (D.fwd_qr_hsize q j))
  let mat : ∀ s : Fin (L + 1), Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ :=
    Fin.induction 0 fun j mPrev ↦
      ((chooseQR j mPrev).W * D.matAMinus G j).submatrix (Fin.cast (D.lAMinus_succ_div_two q j)) id
  exact ⟨⟨mat, Fin.induction_zero _ _, fun j ↦ chooseQR j (mat j.castSucc),
    fun j ↦ Fin.induction_succ _ _ j⟩⟩

/-- Backward 2D QR layer sweep (`\eqref{RL2dr}`, `main.tex:1268–1287`) propagating reduced outgoing
constraints `M_s^+ β_s = b_s^+` from `s = Fin.last L` (`Ω_S`) down to `s = 0` (`Ω_1`). -/
structure BackwardSweep2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) where
  /-- Propagated backward constraint matrices `M_s^+` of size `(lAPlus q s / 2) × lBeta q s`. -/
  mat : ∀ s : Fin (L + 1), Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ
  /-- Empty final constraint `M_L^+ = 0` on `Fin.last L` (`lAPlus q (Fin.last L) / 2 = 0`). -/
  mat_last : mat (Fin.last L) = 0
  /-- Four-block QR elimination step on `[B_{j+1}; D_{j+1}; A_{j+1}^-; M_{j+1}^+]` at `j.succ`. -/
  qrStep : ∀ j : Fin L,
    FourBlockQRElim (D.matB G j.succ) (D.matD G j.succ)
      (D.matAMinus G j) (mat j.succ) (D.bwd_qr_hsize q j)
  /-- Backward matrix recurrence `M_j^+ = W_{j+1}^+ A_j^+` (`\eqref{RL2dr}`). -/
  mat_castSucc : ∀ j : Fin L,
    mat j.castSucc = ((qrStep j).W * D.matAPlus G j).submatrix
      (Fin.cast (D.lAPlus_castSucc_div_two q j)) id

namespace BackwardSweep2D
section Basic
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L} {G : Mesh2D q nx ny Q}
  (sw : BackwardSweep2D D G)

/-- Reindexed `X_{j+1}^+` block aligned with `Fin (D.lAPlus q j.castSucc / 2)`. -/
noncomputable def blockX (j : Fin L) :
    Matrix (Fin (D.lAPlus q j.castSucc / 2)) (Fin (D.lB q j.succ)) ℝ :=
  (sw.qrStep j).X.submatrix (Fin.cast (D.lAPlus_castSucc_div_two q j)) id
theorem blockX_def (j : Fin L) :
    sw.blockX j = (sw.qrStep j).X.submatrix (Fin.cast (D.lAPlus_castSucc_div_two q j)) id := rfl
/-- Reindexed `Z_{j+1}^+` block aligned with `Fin (D.lAPlus q j.castSucc / 2)`. -/
noncomputable def blockZ (j : Fin L) :
    Matrix (Fin (D.lAPlus q j.castSucc / 2)) (Fin (D.lAPlus q j.succ / 2)) ℝ :=
  (sw.qrStep j).Z.submatrix (Fin.cast (D.lAPlus_castSucc_div_two q j)) id
theorem blockZ_def (j : Fin L) :
    sw.blockZ j = (sw.qrStep j).Z.submatrix (Fin.cast (D.lAPlus_castSucc_div_two q j)) id := rfl

/-- Propagated backward right-hand sides `b_s^+` (`\eqref{RL2dr}`): `b_L^+ = 0` and
`b_j^+ = -X_{j+1}^+ b_{j+1}^B - Z_{j+1}^+ b_{j+1}^+`. -/
noncomputable def rhs (bdy : BoundaryInflow2D q nx ny) :
    ∀ s : Fin (L + 1), Fin (D.lAPlus q s / 2) → ℝ :=
  Fin.reverseInduction 0 fun j ih ↦ -(sw.blockX j *ᵥ D.rhsB bdy j.succ) - sw.blockZ j *ᵥ ih
theorem rhs_def (bdy : BoundaryInflow2D q nx ny) :
    sw.rhs bdy =
      Fin.reverseInduction 0 fun j ih ↦ -(sw.blockX j *ᵥ D.rhsB bdy j.succ) - sw.blockZ j *ᵥ ih :=
  rfl
@[simp, grind =] theorem rhs_last (bdy : BoundaryInflow2D q nx ny) : sw.rhs bdy (Fin.last L) = 0 :=
  Fin.reverseInduction_last
@[simp, grind =] theorem rhs_castSucc (bdy : BoundaryInflow2D q nx ny) (j : Fin L) :
    sw.rhs bdy j.castSucc =
      -(sw.blockX j *ᵥ D.rhsB bdy j.succ) - sw.blockZ j *ᵥ sw.rhs bdy j.succ :=
  Fin.reverseInduction_castSucc j
/-- Expression of `sw.rhs bdy j.castSucc` directly via `(sw.qrStep j).X` and `(sw.qrStep j).Z`. -/
theorem rhs_castSucc_qrStep (bdy : BoundaryInflow2D q nx ny) (j : Fin L) :
    sw.rhs bdy j.castSucc =
      (-((sw.qrStep j).X *ᵥ D.rhsB bdy j.succ) - (sw.qrStep j).Z *ᵥ sw.rhs bdy j.succ) ∘
        Fin.cast (D.lAPlus_castSucc_div_two q j) := by rw [sw.rhs_castSucc]; rfl
@[simp] theorem rhs_zero_bdy (s : Fin (L + 1)) : sw.rhs 0 s = 0 := by
  refine Fin.reverseInduction (sw.rhs_last 0) (fun j ih ↦ ?_) s; simp [sw.rhs_castSucc, ih]

/-- Soundness of the backward QR sweep on layer unknown vectors `β` satisfying the assembled layer
equations. -/
theorem mulVec_eq_of_layerEquations {bdy : BoundaryInflow2D q nx ny}
    {β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ}
    (hB : ∀ s, D.matB G s *ᵥ β s = D.rhsB bdy s) (hD : ∀ s, D.matD G s *ᵥ β s = 0)
    (hA : ∀ j : Fin L, D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) :
    ∀ s : Fin (L + 1), sw.mat s *ᵥ β s = sw.rhs bdy s := by
  refine Fin.reverseInduction (by rw [sw.mat_last, sw.rhs_last, Matrix.zero_mulVec]) fun j ih ↦ ?_
  rw [sw.mat_castSucc j, sw.rhs_castSucc_qrStep,
    submatrix_cast_mulVec_eq_iff (D.lAPlus_castSucc_div_two q j)]
  have helim := (sw.qrStep j).elim_eq (D.bwd_qr_top_eq_lBeta q j).symm.le
    (hB j.succ) (hD j.succ) (hA j).symm ih
  rw [helim, neg_add_rev, sub_eq_add_neg]; abel

/-- Soundness of the backward QR sweep (`\eqref{RL2dr}`): any global solution `G.IsGlobalSolution`
satisfies `sw.mat s *ᵥ D.packLayer α s = sw.rhs bdy s` on every layer `s : Fin (L + 1)`. -/
theorem mulVec_eq {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α)
    (s : Fin (L + 1)) : sw.mat s *ᵥ D.packLayer α s = sw.rhs bdy s := by
  obtain ⟨hB, hD, hA⟩ := (D.isGlobalSolution_iff_layerEquations G bdy α).mp hsol
  exact sw.mulVec_eq_of_layerEquations hB hD hA s

/-- Homogeneous kernel characterization of `sw.mat s *ᵥ u = 0` under homogeneous uniqueness for
families vanishing on layer `0`. -/
theorem mat_mulVec_eq_zero_iff_of_homog
    (hhomog : ∀ γ : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ, γ 0 = 0 →
      (∀ t, t ≠ 0 → D.matB G t *ᵥ γ t = 0 ∧ D.matD G t *ᵥ γ t = 0) →
      (∀ j : Fin L, D.matAPlus G j *ᵥ γ j.castSucc = D.matAMinus G j *ᵥ γ j.succ) → γ = 0)
    (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    sw.mat s *ᵥ u = 0 ↔ ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ (∀ t, s < t → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
        (∀ j : Fin L, s ≤ j.castSucc →
          D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) := by
  revert u; refine Fin.reverseInduction ?_ (fun j ih u ↦ ?_) s
  · intro u; rw [sw.mat_last, Matrix.zero_mulVec]
    let z : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ := 0
    exact ⟨fun _ ↦ ⟨Function.update z (Fin.last L) u, Function.update_self (Fin.last L) u z,
      fun t ht ↦ (not_le_of_gt ht (Fin.le_last t)).elim,
      fun j hj ↦ (not_le_of_gt (Fin.castSucc_lt_last j) hj).elim⟩, fun _ ↦ rfl⟩
  · have hinj : ∀ x : Fin (D.lBeta q j.succ) → ℝ,
        D.matB G j.succ *ᵥ x = 0 → D.matD G j.succ *ᵥ x = 0 →
        D.matAMinus G j *ᵥ x = 0 → sw.mat j.succ *ᵥ x = 0 → x = 0 := by
      intro x hBx hDx hAx hMx; obtain ⟨β, hβx, hβBD, hβA⟩ := (ih x).mp hMx
      let γ : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ := fun t ↦ if j.succ ≤ t then β t else 0
      have hγ0 : γ = 0 := hhomog γ (by simp [γ, not_le_of_gt (Fin.succ_pos j)])
        (fun t _ ↦ by
          by_cases hle : j.succ ≤ t
          · rcases eq_or_lt_of_le hle with hts | hlt
            · rw [← hts]; simpa [γ, hβx] using ⟨hBx, hDx⟩
            · simpa [γ, hle] using hβBD t hlt
          · simp [γ, hle])
        (fun r ↦ by
          by_cases hj_lt : j < r
          · simpa [γ, Fin.succ_le_castSucc_iff.mpr hj_lt, Fin.succ_le_succ_iff.mpr hj_lt.le] using
              hβA r (Fin.succ_le_castSucc_iff.mpr hj_lt)
          · by_cases hr_eq : r = j
            · subst hr_eq; simp [γ, not_le_of_gt r.castSucc_lt_succ, hβx, hAx]
            · have hr_lt : r < j := lt_of_le_of_ne (not_lt.mp hj_lt) hr_eq
              simp [γ, not_le_of_gt (r.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.mpr hr_lt)),
                not_le_of_gt (Fin.succ_lt_succ_iff.mpr hr_lt)])
      simpa [γ, hβx] using congrFun hγ0 j.succ
    have helim := (sw.qrStep j).elim_iff (D.bwd_qr_top_eq_lBeta q j) hinj (D.matAPlus G j) u 0 0
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, neg_zero,
      ← submatrix_cast_mulVec_eq_zero_iff (D.lAPlus_castSucc_div_two q j),
      ← sw.mat_castSucc j] at helim
    rw [← helim]; refine ⟨?_, fun ⟨β', hβ'u, hβ'BD, hβ'A⟩ ↦ ?_⟩
    · rintro ⟨x, hBx, hDx, hAx, hMx⟩; obtain ⟨β, hβx, hβBD, hβA⟩ := (ih x).mp hMx
      refine ⟨Function.update β j.castSucc u, Function.update_self j.castSucc u β,
        fun t ht ↦ ?_, fun r hr ↦ ?_⟩
      · rw [Function.update_of_ne ht.ne']
        have hle : j.succ ≤ t := by
          simp only [Fin.le_def, Fin.val_succ]; rw [Fin.lt_def, Fin.val_castSucc] at ht; omega
        rcases eq_or_lt_of_le hle with hts | hlt
        · rw [← hts, hβx]; exact ⟨hBx, hDx⟩
        · exact hβBD t hlt
      · rcases eq_or_lt_of_le (Fin.castSucc_le_castSucc_iff.mp hr) with hrj | hlt
        · subst hrj
          rw [Function.update_self, Function.update_of_ne j.castSucc_lt_succ.ne', hβx]
          exact hAx.symm
        · have h1 : r.castSucc ≠ j.castSucc := (Fin.castSucc_lt_castSucc_iff.mpr hlt).ne'
          have h2 : r.succ ≠ j.castSucc :=
            ((Fin.castSucc_lt_castSucc_iff.mpr hlt).trans r.castSucc_lt_succ).ne'
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hβA r (Fin.succ_le_castSucc_iff.mpr hlt)
    · subst hβ'u; have hj_lt : j.castSucc < j.succ := j.castSucc_lt_succ
      exact ⟨β' j.succ, (hβ'BD j.succ hj_lt).1, (hβ'BD j.succ hj_lt).2,
        (hβ'A j le_rfl).symm, (ih _).mpr ⟨β', rfl, fun t ht ↦ hβ'BD t (hj_lt.trans ht),
          fun r hr ↦ hβ'A r (hj_lt.le.trans hr)⟩⟩

/-- Homogeneous kernel characterization of `sw.mat s *ᵥ u = 0` under global homogeneous uniqueness
`∀ α, G.IsGlobalSolution 0 α → α = 0`. -/
theorem mat_mulVec_eq_zero_iff (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    sw.mat s *ᵥ u = 0 ↔ ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ (∀ t, s < t → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
        (∀ j : Fin L, s ≤ j.castSucc →
          D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) :=
  sw.mat_mulVec_eq_zero_iff_of_homog (fun _ h0 hBD hA ↦ D.eq_zero_of_homog_layerEquations G hker
    (fun t ↦ by
      rcases eq_or_ne t 0 with rfl | ht
      · simp [h0]
      · exact hBD t ht) hA) s u

/-- Homogeneous kernel characterization of `sw.mat s *ᵥ u = 0` under Case II homogeneous exterior
uniqueness (`∀ β, D.IsExteriorSolution G hL 0 0 β → β = 0`). -/
theorem mat_mulVec_eq_zero_iff_of_exterior_trivial_kernel (hL : 0 < L)
    (hext : ∀ β, D.IsExteriorSolution G hL 0 0 β → β = 0)
    (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    sw.mat s *ᵥ u = 0 ↔ ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ (∀ t, s < t → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
        (∀ j : Fin L, s ≤ j.castSucc →
          D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) := by
  refine sw.mat_mulVec_eq_zero_iff_of_homog (fun γ h0 hBD hA ↦ ?_) s u
  have hext_sol : D.IsExteriorSolution G hL 0 0 (fun s' ↦ γ s'.1) := by
    refine ⟨fun s' ↦ (hBD s'.1 s'.2).1, fun s' ↦ (hBD s'.1 s'.2).2, ?_, fun j ↦ hA j.1⟩
    have h0eq : γ (⟨0, hL⟩ : Fin L).castSucc = 0 := by
      rw [show (⟨0, hL⟩ : Fin L).castSucc = 0 from Fin.ext rfl, h0]
    have hin := ((D.inter_mulVec_eq_iff_out_and_in G ⟨0, hL⟩ _ _).mp (hA ⟨0, hL⟩)).1.symm
    rwa [h0eq, Matrix.mulVec_zero] at hin
  have hβ0 := hext _ hext_sol; ext t k
  rcases eq_or_ne t 0 with rfl | ht
  · rw [h0]; rfl
  · exact congrFun (congrFun hβ0 ⟨t, ht⟩) k
end Basic

section Invariance
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L}
  {G₁ G₂ : Mesh2D q nx ny Q} (sw : BackwardSweep2D D G₁)

section Transport
variable (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
  (hout : ∀ p, D.layerOf p ≠ 0 → G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p))

/-- Transport `sw : BackwardSweep2D D G₁` identically onto `G₂` whenever `G₁` and `G₂` share grid
coordinates and agree on all exterior cells `D.layerOf p ≠ 0`, preserving every `qrStep` orthogonal
factor (`X, Y, W, Z`), every `rhs`, and `mat s` on all exterior layers `s ≠ 0`. -/
noncomputable def transportAboveZero : BackwardSweep2D D G₂ :=
  let hinv := D.caseII_layerMatrices_invariant hx hy hout
  let mat₂ : ∀ s : Fin (L + 1), Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ :=
    Fin.reverseInduction 0 fun j _ ↦
      ((sw.qrStep j).W * D.matAPlus G₂ j).submatrix (Fin.cast (D.lAPlus_castSucc_div_two q j)) id
  have hmat_ne_zero : ∀ s : Fin (L + 1), s ≠ 0 → sw.mat s = mat₂ s := fun s ↦ by
    refine Fin.lastCases (fun _ ↦ ?_) (fun j hne ↦ ?_) s
    · dsimp only [mat₂]; rw [sw.mat_last, Fin.reverseInduction_last]
    · have hj : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      dsimp only [mat₂]; rw [Fin.reverseInduction_castSucc, ← hinv.2.2 j hj, ← sw.mat_castSucc j]
  { mat := mat₂
    mat_last := Fin.reverseInduction_last
    qrStep := fun j ↦ (sw.qrStep j).castBlocks (hinv.1 j.succ (Fin.succ_ne_zero j)).1
      (hinv.1 j.succ (Fin.succ_ne_zero j)).2 (hinv.2.1 j).1
      (hmat_ne_zero j.succ (Fin.succ_ne_zero j))
    mat_castSucc := fun j ↦ Fin.reverseInduction_castSucc j }

@[simp] theorem transportAboveZero_mat_of_ne_zero {s : Fin (L + 1)} (hs : s ≠ 0) :
    (sw.transportAboveZero hx hy hout).mat s = sw.mat s := by
  have hinv := D.caseII_layerMatrices_invariant hx hy hout; revert hs
  refine Fin.lastCases (fun _ ↦ ?_) (fun j hne ↦ ?_) s
  · rw [(sw.transportAboveZero hx hy hout).mat_last, sw.mat_last]
  · have hj : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    rw [(sw.transportAboveZero hx hy hout).mat_castSucc j, sw.mat_castSucc j, hinv.2.2 j hj]; rfl
@[simp] theorem transportAboveZero_qrStep_X (j : Fin L) :
    ((sw.transportAboveZero hx hy hout).qrStep j).X = (sw.qrStep j).X := rfl
@[simp] theorem transportAboveZero_qrStep_Y (j : Fin L) :
    ((sw.transportAboveZero hx hy hout).qrStep j).Y = (sw.qrStep j).Y := rfl
@[simp] theorem transportAboveZero_qrStep_W (j : Fin L) :
    ((sw.transportAboveZero hx hy hout).qrStep j).W = (sw.qrStep j).W := rfl
@[simp] theorem transportAboveZero_qrStep_Z (j : Fin L) :
    ((sw.transportAboveZero hx hy hout).qrStep j).Z = (sw.qrStep j).Z := rfl
@[simp] theorem transportAboveZero_blockX (j : Fin L) :
    (sw.transportAboveZero hx hy hout).blockX j = sw.blockX j := rfl
@[simp] theorem transportAboveZero_blockZ (j : Fin L) :
    (sw.transportAboveZero hx hy hout).blockZ j = sw.blockZ j := rfl
@[simp] theorem transportAboveZero_rhs (bdy : BoundaryInflow2D q nx ny) :
    (sw.transportAboveZero hx hy hout).rhs bdy = sw.rhs bdy := rfl
end Transport

/-- Case II exterior invariance of `BackwardSweep2D` (`main.tex:1333–1337, 1384–1394`): when `G₁`
and `G₂` share `xNodes`, `yNodes` and agree on `cells, basis` outside layer `0`, `sw` transports to
`sw₂ : BackwardSweep2D D G₂` with identical `mat s` (`s ≠ 0`), identical `(qrStep j).X/Y/W/Z` for
all `j : Fin L` (including `W_1^+ = (qrStep 0).W`), and identical `rhs bdy s` for all `s`. -/
theorem invariance_above_zero (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    ∃ sw₂ : BackwardSweep2D D G₂,
      (∀ s : Fin (L + 1), s ≠ 0 → sw₂.mat s = sw.mat s) ∧
      (∀ j : Fin L, (sw₂.qrStep j).X = (sw.qrStep j).X ∧ (sw₂.qrStep j).Y = (sw.qrStep j).Y ∧
        (sw₂.qrStep j).W = (sw.qrStep j).W ∧ (sw₂.qrStep j).Z = (sw.qrStep j).Z) ∧
      (∀ bdy : BoundaryInflow2D q nx ny, sw₂.rhs bdy = sw.rhs bdy) :=
  ⟨sw.transportAboveZero hx hy hout,
    fun _ hs ↦ sw.transportAboveZero_mat_of_ne_zero hx hy hout hs,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ ↦ rfl⟩
end Invariance
end BackwardSweep2D

/-- Unconditional existence of a `BackwardSweep2D D G` on any 2D mesh and layer decomposition. -/
theorem exists_backwardSweep2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) : Nonempty (BackwardSweep2D D G) := by
  let chooseQR := fun (j : Fin L)
      (mNext : Matrix (Fin (D.lAPlus q j.succ / 2)) (Fin (D.lBeta q j.succ)) ℝ) ↦
    Classical.choice (exists_fourBlockQRElim (D.matB G j.succ) (D.matD G j.succ)
      (D.matAMinus G j) mNext (D.bwd_qr_hsize q j))
  let mat : ∀ s : Fin (L + 1), Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lBeta q s)) ℝ :=
    Fin.reverseInduction 0 fun j mNext ↦
      ((chooseQR j mNext).W * D.matAPlus G j).submatrix
        (Fin.cast (D.lAPlus_castSucc_div_two q j)) id
  exact ⟨⟨mat, Fin.reverseInduction_last, fun j ↦ chooseQR j (mat j.succ),
    fun j ↦ Fin.reverseInduction_castSucc j⟩⟩

/-! ### 3. Assembled Square Local Systems `\eqref{ass2d}`, Nonsingularity, and PLU Equivalence -/

/-- General 2D offline/online cache bundling forward and backward QR sweeps together with PLU
factorizations `P_s M_s = L_s U_s` of the assembled square local layer matrices
`M_s = [B_s; D_s; M_s^-; M_s^+]` (`\eqref{ass2d}`, `main.tex:1256–1266`). -/
structure General2DCache {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) where
  /-- Forward QR sweep propagating `M_s^-` and `b_s^-` from `0` to `Fin.last L`. -/
  fwd : ForwardSweep2D D G
  /-- Backward QR sweep propagating `M_s^+` and `b_s^+` from `Fin.last L` to `0`. -/
  bwd : BackwardSweep2D D G
  /-- PLU factorizations `P_s M_s = L_s U_s` of each square `lBeta q s × lBeta q s` layer matrix. -/
  plu : ∀ s : Fin (L + 1), PLUFactor (D.assembleLocalMat G s (fwd.mat s) (bwd.mat s))

namespace General2DCache
section
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L} {G : Mesh2D q nx ny Q}
  (C : General2DCache D G)

/-- Assembled square `lBeta q s × lBeta q s` local layer matrix `M_s = [B_s; D_s; M_s^-; M_s^+]`
(`\eqref{ass2d}`, `main.tex:1256–1266`). -/
noncomputable def localMat (s : Fin (L + 1)) : Matrix (Fin (D.lBeta q s)) (Fin (D.lBeta q s)) ℝ :=
  D.assembleLocalMat G s (C.fwd.mat s) (C.bwd.mat s)
theorem localMat_def (s : Fin (L + 1)) :
    C.localMat s = D.assembleLocalMat G s (C.fwd.mat s) (C.bwd.mat s) := rfl

/-- Assembled local layer right-hand side `b_s = [b_s^B; 0; b_s^-; b_s^+]` (`\eqref{ass2d}`). -/
noncomputable def localRhs (bdy : BoundaryInflow2D q nx ny) (s : Fin (L + 1)) :
    Fin (D.lBeta q s) → ℝ :=
  D.assembleLocalVec s (D.rhsB bdy s) 0 (C.fwd.rhs bdy s) (C.bwd.rhs bdy s)
theorem localRhs_def (bdy : BoundaryInflow2D q nx ny) (s : Fin (L + 1)) :
    C.localRhs bdy s = D.assembleLocalVec s (D.rhsB bdy s) 0 (C.fwd.rhs bdy s) (C.bwd.rhs bdy s) :=
  rfl
@[simp] theorem localRhs_zero (s : Fin (L + 1)) : C.localRhs 0 s = 0 := by simp [localRhs_def]

/-- Four-block splitting of `C.localMat s *ᵥ u = C.localRhs bdy s` (`\eqref{ass2d}`). -/
theorem localMat_mulVec_eq_localRhs_iff (bdy : BoundaryInflow2D q nx ny) (s : Fin (L + 1))
    (u : Fin (D.lBeta q s) → ℝ) :
    C.localMat s *ᵥ u = C.localRhs bdy s ↔
      D.matB G s *ᵥ u = D.rhsB bdy s ∧ D.matD G s *ᵥ u = 0 ∧
        C.fwd.mat s *ᵥ u = C.fwd.rhs bdy s ∧ C.bwd.mat s *ᵥ u = C.bwd.rhs bdy s :=
  D.assembleLocalMat_mulVec_eq_iff G s (C.fwd.mat s) (C.bwd.mat s) u
    (D.rhsB bdy s) 0 (C.fwd.rhs bdy s) (C.bwd.rhs bdy s)

/-- Homogeneous kernel splitting of `C.localMat s *ᵥ u = 0`. -/
theorem localMat_mulVec_eq_zero_iff (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    C.localMat s *ᵥ u = 0 ↔
      D.matB G s *ᵥ u = 0 ∧ D.matD G s *ᵥ u = 0 ∧ C.fwd.mat s *ᵥ u = 0 ∧ C.bwd.mat s *ᵥ u = 0 :=
  D.assembleLocalMat_mulVec_eq_zero_iff G s (C.fwd.mat s) (C.bwd.mat s) u

/-- Any global 2D TFPM solution `α` satisfies `C.localMat s *ᵥ D.packLayer α s = C.localRhs bdy s`
on every layer `s : Fin (L + 1)` (`\eqref{ass2d}`). -/
theorem solvesGlobal_implies_localMat {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α)
    (s : Fin (L + 1)) : C.localMat s *ᵥ D.packLayer α s = C.localRhs bdy s := by
  obtain ⟨hB, hD, _⟩ := (D.isGlobalSolution_iff_layerEquations G bdy α).mp hsol
  exact (C.localMat_mulVec_eq_localRhs_iff bdy s _).mpr
    ⟨hB s, hD s, C.fwd.mulVec_eq hsol s, C.bwd.mulVec_eq hsol s⟩

/-- Any global 2D TFPM solution `α` solves every decoupled local PLU system
`(L_s * U_s) *ᵥ D.packLayer α s = P_s *ᵥ C.localRhs bdy s`. -/
theorem solvesGlobal_implies_plu {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α)
    (s : Fin (L + 1)) :
    ((C.plu s).L * (C.plu s).U) *ᵥ D.packLayer α s = (C.plu s).P *ᵥ C.localRhs bdy s :=
  ((C.plu s).mulVec_eq_iff _ _).mp (C.solvesGlobal_implies_localMat hsol s)

/-- Exact homogeneous forward kernel characterization `C.fwd.mat s *ᵥ u = 0` under global
homogeneous uniqueness. -/
theorem fwd_mat_mulVec_eq_zero_iff (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    C.fwd.mat s *ᵥ u = 0 ↔ ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ (∀ t, t < s → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
        (∀ j : Fin L, j.succ ≤ s →
          D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) :=
  C.fwd.mat_mulVec_eq_zero_iff hker s u

/-- Exact homogeneous backward kernel characterization `C.bwd.mat s *ᵥ u = 0` under global
homogeneous uniqueness. -/
theorem bwd_mat_mulVec_eq_zero_iff (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) :
    C.bwd.mat s *ᵥ u = 0 ↔ ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ (∀ t, s < t → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
        (∀ j : Fin L, s ≤ j.castSucc →
          D.matAPlus G j *ᵥ β j.castSucc = D.matAMinus G j *ᵥ β j.succ) :=
  C.bwd.mat_mulVec_eq_zero_iff hker s u

/-- Automatic local nonsingularity of every assembled square layer matrix `C.localMat s` from
global homogeneous kernel triviality `∀ α, G.IsGlobalSolution 0 α → α = 0` alone: gluing the
homogeneous prefix and suffix extensions across `s` yields a global homogeneous solution. -/
theorem isUnit_localMat_of_trivial_kernel (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (s : Fin (L + 1)) : IsUnit (C.localMat s) := by
  refine isUnit_of_mulVec_eq_zero fun u hu ↦ ?_
  obtain ⟨hBu, hDu, hFu, hBwdu⟩ := (C.localMat_mulVec_eq_zero_iff s u).mp hu
  obtain ⟨βL, hβLs, hβLBD, hβLA⟩ := (C.fwd_mat_mulVec_eq_zero_iff hker s u).mp hFu
  obtain ⟨βR, hβRs, hβRBD, hβRA⟩ := (C.bwd_mat_mulVec_eq_zero_iff hker s u).mp hBwdu
  let γ : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ := fun t ↦ if t ≤ s then βL t else βR t
  have hγL : ∀ t : Fin (L + 1), t ≤ s → γ t = βL t := fun t ht ↦ by simp [γ, ht]
  have hγR : ∀ t : Fin (L + 1), s ≤ t → γ t = βR t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hβLs, hβRs]
    · simp [γ, not_le_of_gt hlt]
  have hγ0 : γ = 0 := D.eq_zero_of_homog_layerEquations G hker
    (fun t ↦ by
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · rw [hγL t hlt.le]; exact hβLBD t hlt
      · rw [hγL t le_rfl, hβLs]; exact ⟨hBu, hDu⟩
      · rw [hγR t hgt.le]; exact hβRBD t hgt)
    (fun j ↦ by
      by_cases hj : j.succ ≤ s
      · rw [hγL j.castSucc (j.castSucc_lt_succ.le.trans hj), hγL j.succ hj]; exact hβLA j hj
      · have hs_le : s ≤ j.castSucc := Fin.le_castSucc_iff.mpr (not_le.mp hj)
        rw [hγR j.castSucc hs_le, hγR j.succ (hs_le.trans j.castSucc_lt_succ.le)]
        exact hβRA j hs_le)
  calc u = βL s := hβLs.symm
    _ = γ s := (hγL s le_rfl).symm
    _ = 0 := congrFun hγ0 s

/-- Exact bidirectional equivalence between the decoupled local PLU solves
`(L_s * U_s) *ᵥ β s = P_s *ᵥ C.localRhs bdy s` for all layers `s` and the global 2D TFPM system
`G.IsGlobalSolution bdy (D.unpackLayers β)` whenever `G.IsGlobalSolution 0` has trivial kernel. -/
theorem plu_eq_iff_of_trivial_kernel (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (bdy : BoundaryInflow2D q nx ny) (β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ) :
    (∀ s : Fin (L + 1),
      ((C.plu s).L * (C.plu s).U) *ᵥ β s = (C.plu s).P *ᵥ C.localRhs bdy s) ↔
      G.IsGlobalSolution bdy (D.unpackLayers β) := by
  refine ⟨fun hplu ↦ ?_, fun hsol s ↦ ?_⟩
  · obtain ⟨α₀, hα₀, _⟩ := G.existsUnique_isGlobalSolution_of_trivial_kernel hker bdy
    have hβ_eq : β = D.packLayer α₀ := by
      ext s col
      have hdet : IsUnit (C.localMat s).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (C.isUnit_localMat_of_trivial_kernel hker s)
      have h1 : C.localMat s *ᵥ β s = C.localRhs bdy s :=
        ((C.plu s).mulVec_eq_iff (β s) (C.localRhs bdy s)).mpr (hplu s)
      have h2 : C.localMat s *ᵥ D.packLayer α₀ s = C.localRhs bdy s :=
        C.solvesGlobal_implies_localMat hα₀ s
      have hinv := congrArg (C.localMat s)⁻¹.mulVec (h1.trans h2.symm)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
      exact congrFun hinv col
    rwa [hβ_eq, D.unpackLayers_packLayer]
  · simpa [D.packLayer_unpackLayers] using C.solvesGlobal_implies_plu hsol s

/-- Unique solvability of the decoupled local PLU systems `(L_s * U_s) *ᵥ β s = P_s *ᵥ localRhs`
across all layers `s : Fin (L + 1)` whenever `G.IsGlobalSolution 0` has trivial kernel. -/
theorem existsUnique_plu_of_trivial_kernel (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (bdy : BoundaryInflow2D q nx ny) :
    ∃! β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ,
      ∀ s : Fin (L + 1),
        ((C.plu s).L * (C.plu s).U) *ᵥ β s = (C.plu s).P *ᵥ C.localRhs bdy s := by
  simp_rw [C.plu_eq_iff_of_trivial_kernel hker bdy]
  obtain ⟨α, hα, huniq⟩ := G.existsUnique_isGlobalSolution_of_trivial_kernel hker bdy
  refine ⟨D.packLayer α, by dsimp only; rwa [D.unpackLayers_packLayer], fun β hβ ↦ ?_⟩
  rw [← huniq (D.unpackLayers β) hβ, D.packLayer_unpackLayers]
end
end General2DCache

/-- Unconditional existence of `General2DCache D G` on any 2D mesh and layer decomposition. -/
theorem exists_general2DCache {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) : Nonempty (General2DCache D G) := by
  obtain ⟨fwd⟩ := exists_forwardSweep2D D G
  obtain ⟨bwd⟩ := exists_backwardSweep2D D G
  exact ⟨⟨fwd, bwd, fun _ ↦ Classical.choice (exists_pluFactor _)⟩⟩

end Papers.arxiv_2401_03147
