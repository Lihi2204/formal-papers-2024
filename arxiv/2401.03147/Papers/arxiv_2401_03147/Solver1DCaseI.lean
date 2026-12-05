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

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockTridiagonal.Sweeping
public import Papers.arxiv_2401_03147.CellBasis1D
public import Papers.arxiv_2401_03147.Elimination

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# 1D Global Block-Tridiagonal Assembly, Unconditional Well-Posedness, and Case I Fast Solver

Formalizes the 1D global block-tridiagonal TFPM linear system, unconditional
well-posedness of the global 1D TFPM discretization on physical partitions, forward and backward
QR left-nullspace elimination sweeps (`\label{Mb1dl}`–`\label{RL1dr}`), Case I offline/online
PLU decomposition (`\label{ass}`, `P_i M_i = L_i U_i`), automatic
invertibility of every local `2 * M × 2 * M` cell matrix `M_i` from global nonsingularity, and a
concrete multi-cell heterogeneous thin-thick-thin intended-domain witness for `arXiv:2401.03147v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03147.globalMatrix1D`, `globalRhs1D`, `globalMatrix1D_mulVec_eq_iff`:
  `(k + 1)`-block tridiagonal global 1D TFPM linear system `A α = b` assembled
  via `Matrix.blockTridiag` and proved equivalent to `Partition1D.IsGlobalSolution`.
- `Papers.arxiv_2401_03147.Cell1D.solvesODE_eq_zero_of_eq_zero_at`,
  `isUnit_globalMatrix1D_of_physical`, `existsUnique_isGlobalSolution_of_physical`:
  ODE initial-value uniqueness and unconditional nonsingularity of `globalMatrix1D G` on physical
  partitions (`ε_i² σ_{a,i} ≤ σ_{T,i}`, `∑ ω_m = 1`, and linearly independent cell basis modes).
- `Papers.arxiv_2401_03147.ForwardSweep1D`, `exists_forwardSweep1D`,
  `ForwardSweep1D.rhs_eq_HPrefix_mulVec`, `BackwardSweep1D`, `exists_backwardSweep1D`,
  `BackwardSweep1D.rhs_eq_HSuffix_mulVec`: forward and backward QR nullspace sweeps and closed-form
  offline propagation identities (`\label{Mb1dl}`–`\label{RL1dr}`).
- `Papers.arxiv_2401_03147.Offline1DCache`, `exists_offline1DCache`,
  `Offline1DCache.solvesGlobal_implies_plu`,
  `Offline1DCache.isUnit_localMat_of_isUnit_globalMatrix`,
  `Offline1DCache.plu_eq_iff_of_isUnit_global`, `Offline1DCache.plu_eq_iff_of_physical`:
  Case I offline QR + PLU cache, automatic nonsingularity of all `M_i` whenever `globalMatrix1D G`
  is nonsingular, and unconditional online parallel PLU equivalence.
- `Papers.arxiv_2401_03147.heterogeneous3CellPartition1D`,
  `heterogeneous3Cell_caseI_nonvacuous`: concrete 3-cell heterogeneous partition on `[0, 1]` with
  discontinuous rescaled mean free paths `ε = 1, 1/100, 1` (`main.tex` Section 5, Example 1)
  exhibiting joint non-vacuity of global and local nonsingularity and unique online PLU solvability.

## Source correspondence

- Appendix B (`\label{defA}`, `main.tex:1843–1876`): `globalDiag1D`, `globalSub1D`, `globalSup1D`,
  `globalMatrix1D`, `globalRhs1D`, `globalMatrix1D_mulVec_eq_iff` (where Appendix B writes physical
  right-moving/left-moving superscripts `A_i^r` and `A_i^l` for the positive/negative half-velocity
  blocks `botMatrixAt` (`A_i^b`) and `topMatrixAt` (`A_i^t`) of Section 3).
- Section 2.2 & Section 3.1: `Cell1D.solvesODE_eq_zero_of_eq_zero_at`,
  `isUnit_globalMatrix1D_of_physical`, `existsUnique_isGlobalSolution_of_physical`.
- Section 3.1: `ForwardSweep1D`,
  `exists_forwardSweep1D`, `BackwardSweep1D`, `exists_backwardSweep1D`.
- Section 3.2 Case I (`\label{defH}`, `P_i M_i = L_i U_i`): `Offline1DCache`,
  `exists_offline1DCache`, `Offline1DCache.isUnit_localMat_of_isUnit_globalMatrix`,
  `Offline1DCache.plu_eq_iff_of_isUnit_global`, `Offline1DCache.plu_eq_iff_of_physical`.
- Section 5.1 Example 1 (`main.tex:1416–1435`): `heterogeneous3CellPartition1D`,
  `heterogeneous3Cell_caseI_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open PaperLib

/-! ### 1. Global Block-Tridiagonal 1D System (Appendix B) -/

section GlobalSystem

variable {M k : ℕ} {Q : Quad1D M}

/-- Pack cell coefficient vectors `α : Fin (k + 1) → Fin (2 * M) → ℝ` into a sigma-indexed
global vector on `(Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ`. -/
def packVec1D (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ :=
  fun ⟨i, m⟩ ↦ α i m

/-- Unfolding formula for `packVec1D`. -/
theorem packVec1D_def (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    packVec1D α = fun ⟨i, m⟩ ↦ α i m := rfl

/-- Unpack a sigma-indexed global vector back into cell coefficient vectors. -/
def unpackVec1D (v : (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ) :
    Fin (k + 1) → Fin (2 * M) → ℝ :=
  fun i m ↦ v ⟨i, m⟩

/-- Unfolding formula for `unpackVec1D`. -/
theorem unpackVec1D_def (v : (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ) :
    unpackVec1D v = fun i m ↦ v ⟨i, m⟩ := rfl

@[simp, grind =]
theorem packVec1D_apply (α : Fin (k + 1) → Fin (2 * M) → ℝ) (i : Fin (k + 1))
    (m : Fin (2 * M)) : packVec1D α ⟨i, m⟩ = α i m := rfl

@[simp, grind =]
theorem unpackVec1D_apply (v : (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ) (i : Fin (k + 1))
    (m : Fin (2 * M)) : unpackVec1D v i m = v ⟨i, m⟩ := rfl

@[simp]
theorem unpackVec1D_packVec1D (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    unpackVec1D (packVec1D α) = α := rfl

@[simp]
theorem packVec1D_unpackVec1D (v : (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ) :
    packVec1D (unpackVec1D v) = v := rfl

@[simp]
theorem packVec1D_zero :
    packVec1D (0 : Fin (k + 1) → Fin (2 * M) → ℝ) = 0 := rfl

@[simp]
theorem unpackVec1D_zero :
    unpackVec1D (0 : (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ) = 0 := rfl

/-- Diagonal `2 * M × 2 * M` block `D_i` of the global 1D TFPM matrix: top `M`
rows encode the left inflow or positive-velocity interface rows (`A_i^b(x_i)`) and bottom `M` rows
encode the right inflow or negative-velocity interface rows (`A_i^t(x_{i+1})`). -/
noncomputable def globalDiag1D (G : Partition1D M k Q) (i : Fin (k + 1)) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m c ↦
    if hm : m.val < M then
      let r : Fin M := ⟨m.val, hm⟩
      if i.val = 0 then G.leftBdyBlock r c
      else (G.basis i).botMatrixAt (G.nodes i.castSucc) r c
    else
      let r : Fin M := ⟨m.val - M, by omega⟩
      if i = Fin.last k then G.rightBdyBlock r c
      else (G.basis i).topMatrixAt (G.nodes i.succ) r c

/-- Unfolding formula for `globalDiag1D`. -/
theorem globalDiag1D_def (G : Partition1D M k Q) (i : Fin (k + 1)) :
    globalDiag1D G i = Matrix.of fun m c ↦
      if hm : m.val < M then
        let r : Fin M := ⟨m.val, hm⟩
        if i.val = 0 then G.leftBdyBlock r c
        else (G.basis i).botMatrixAt (G.nodes i.castSucc) r c
      else
        let r : Fin M := ⟨m.val - M, by omega⟩
        if i = Fin.last k then G.rightBdyBlock r c
        else (G.basis i).topMatrixAt (G.nodes i.succ) r c := rfl

/-- Subdiagonal `2 * M × 2 * M` block `L_j` (row `j.succ`, column `j.castSucc`) of `\label{defA}`:
top `M` rows contain `-A_j^b(x_{j+1})` and bottom `M` rows vanish. -/
noncomputable def globalSub1D (G : Partition1D M k Q) (j : Fin k) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m c ↦
    if hm : m.val < M then
      -(G.basis j.castSucc).botMatrixAt (G.nodes j.castSucc.succ) ⟨m.val, hm⟩ c
    else 0

/-- Unfolding formula for `globalSub1D`. -/
theorem globalSub1D_def (G : Partition1D M k Q) (j : Fin k) :
    globalSub1D G j = Matrix.of fun m c ↦
      if hm : m.val < M then
        -(G.basis j.castSucc).botMatrixAt (G.nodes j.castSucc.succ) ⟨m.val, hm⟩ c
      else 0 := rfl

/-- Superdiagonal `2 * M × 2 * M` block `U_j` (row `j.castSucc`, column `j.succ`) of `\label{defA}`:
top `M` rows vanish and bottom `M` rows contain `-A_{j+1}^t(x_{j+1})`. -/
noncomputable def globalSup1D (G : Partition1D M k Q) (j : Fin k) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m c ↦
    if hm : m.val < M then 0
    else -(G.basis j.succ).topMatrixAt (G.nodes j.succ.castSucc) ⟨m.val - M, by omega⟩ c

/-- Unfolding formula for `globalSup1D`. -/
theorem globalSup1D_def (G : Partition1D M k Q) (j : Fin k) :
    globalSup1D G j = Matrix.of fun m c ↦
      if hm : m.val < M then 0
      else -(G.basis j.succ).topMatrixAt (G.nodes j.succ.castSucc) ⟨m.val - M, by omega⟩ c := rfl

/-- Global `(k + 1)`-block tridiagonal 1D TFPM matrix `A` assembled via
`Matrix.blockTridiag`. -/
noncomputable def globalMatrix1D (G : Partition1D M k Q) :
    Matrix (Σ _ : Fin (k + 1), Fin (2 * M)) (Σ _ : Fin (k + 1), Fin (2 * M)) ℝ :=
  Matrix.blockTridiag (globalDiag1D G) (globalSub1D G) (globalSup1D G)

/-- Unfolding formula for `globalMatrix1D`. -/
theorem globalMatrix1D_def (G : Partition1D M k Q) :
    globalMatrix1D G = Matrix.blockTridiag (globalDiag1D G) (globalSub1D G) (globalSup1D G) := rfl

/-- Global right-hand side vector `b` carrying `psiL` in the top `M` entries of
block `0` and `psiR` in the bottom `M` entries of block `Fin.last k`. -/
def globalRhs1D (psiL psiR : Fin M → ℝ) :
    (Σ _ : Fin (k + 1), Fin (2 * M)) → ℝ :=
  fun ⟨i, m⟩ ↦
    if hm : m.val < M then
      if i.val = 0 then psiL ⟨m.val, hm⟩ else 0
    else
      if i = Fin.last k then psiR ⟨m.val - M, by omega⟩ else 0

/-- Unfolding formula for `globalRhs1D`. -/
theorem globalRhs1D_def (psiL psiR : Fin M → ℝ) :
    globalRhs1D (k := k) psiL psiR = fun ⟨i, m⟩ ↦
      if hm : m.val < M then
        if i.val = 0 then psiL ⟨m.val, hm⟩ else 0
      else
        if i = Fin.last k then psiR ⟨m.val - M, by omega⟩ else 0 := rfl

@[simp]
theorem globalRhs1D_zero :
    globalRhs1D (k := k) (0 : Fin M → ℝ) (0 : Fin M → ℝ) = 0 := by
  ext ⟨i, m⟩
  simp only [globalRhs1D, Pi.zero_apply]
  split_ifs <;> rfl

private lemma globalDiag1D_mulVec_negIdx (G : Partition1D M k Q)
    (α : Fin (2 * M) → ℝ) (i : Fin (k + 1)) (r : Fin M) :
    (globalDiag1D G i *ᵥ α) (Quad1D.negIdx r) =
      if i.val = 0 then (G.leftBdyBlock *ᵥ α) r
      else ((G.basis i).botMatrixAt (G.nodes i.castSucc) *ᵥ α) r := by
  simp only [Matrix.mulVec, dotProduct, globalDiag1D, Matrix.of_apply, Quad1D.negIdx_val, r.isLt,
    ↓reduceDIte]
  split_ifs <;> rfl

private lemma globalDiag1D_mulVec_posIdx (G : Partition1D M k Q)
    (α : Fin (2 * M) → ℝ) (i : Fin (k + 1)) (r : Fin M) :
    (globalDiag1D G i *ᵥ α) (Quad1D.posIdx r) =
      if i = Fin.last k then (G.rightBdyBlock *ᵥ α) r
      else ((G.basis i).topMatrixAt (G.nodes i.succ) *ᵥ α) r := by
  have hnot : ¬ (M + r.val < M) := by omega
  simp only [Matrix.mulVec, dotProduct, globalDiag1D, Matrix.of_apply, Quad1D.posIdx_val, hnot,
    ↓reduceDIte, Nat.add_sub_cancel_left]
  split_ifs <;> rfl

private lemma globalSub1D_mulVec_negIdx (G : Partition1D M k Q)
    (α : Fin (2 * M) → ℝ) (j : Fin k) (r : Fin M) :
    (globalSub1D G j *ᵥ α) (Quad1D.negIdx r) =
      -((G.basis j.castSucc).botMatrixAt (G.nodes j.castSucc.succ) *ᵥ α) r := by
  simp only [Matrix.mulVec, dotProduct, globalSub1D, Matrix.of_apply, Quad1D.negIdx_val, r.isLt,
    ↓reduceDIte, neg_mul, Finset.sum_neg_distrib]

private lemma globalSub1D_mulVec_posIdx (G : Partition1D M k Q)
    (α : Fin (2 * M) → ℝ) (j : Fin k) (r : Fin M) :
    (globalSub1D G j *ᵥ α) (Quad1D.posIdx r) = 0 := by
  have hnot : ¬ (M + r.val < M) := by omega
  simp [Matrix.mulVec, dotProduct, globalSub1D, hnot]

private lemma globalSup1D_mulVec_negIdx (G : Partition1D M k Q)
    (α : Fin (2 * M) → ℝ) (j : Fin k) (r : Fin M) :
    (globalSup1D G j *ᵥ α) (Quad1D.negIdx r) = 0 := by
  simp [Matrix.mulVec, dotProduct, globalSup1D, r.isLt]

private lemma globalSup1D_mulVec_posIdx (G : Partition1D M k Q)
    (α : Fin (2 * M) → ℝ) (j : Fin k) (r : Fin M) :
    (globalSup1D G j *ᵥ α) (Quad1D.posIdx r) =
      -((G.basis j.succ).topMatrixAt (G.nodes j.succ.castSucc) *ᵥ α) r := by
  have hnot : ¬ (M + r.val < M) := by omega
  simp only [Matrix.mulVec, dotProduct, globalSup1D, Matrix.of_apply, Quad1D.posIdx_val, hnot,
    ↓reduceDIte, neg_mul, Finset.sum_neg_distrib, Nat.add_sub_cancel_left]

private lemma globalMatrix1D_mulVec_row_zero_block {m : ℕ} (G : Partition1D M (m + 1) Q)
    (α : Fin (m + 2) → Fin (2 * M) → ℝ) (idx : Fin (2 * M)) :
    (globalMatrix1D G *ᵥ packVec1D α) ⟨0, idx⟩ =
      (globalDiag1D G 0 *ᵥ α 0) idx + (globalSup1D G 0 *ᵥ α (0 : Fin (m + 1)).succ) idx := by
  rw [globalMatrix1D_def, Matrix.blockTridiag_mulVec_zero]
  rfl

private lemma globalMatrix1D_mulVec_row_mid_block {m : ℕ} (G : Partition1D M (m + 1) Q)
    (α : Fin (m + 2) → Fin (2 * M) → ℝ) (j' : Fin m) (idx : Fin (2 * M)) :
    (globalMatrix1D G *ᵥ packVec1D α) ⟨j'.castSucc.succ, idx⟩ =
      (globalSub1D G j'.castSucc *ᵥ α j'.castSucc.castSucc) idx +
        (globalDiag1D G j'.castSucc.succ *ᵥ α j'.castSucc.succ) idx +
        (globalSup1D G j'.succ *ᵥ α j'.succ.succ) idx := by
  rw [globalMatrix1D_def, Matrix.blockTridiag_mulVec_castSucc_succ]
  rfl

private lemma globalMatrix1D_mulVec_row_last_block {m : ℕ} (G : Partition1D M (m + 1) Q)
    (α : Fin (m + 2) → Fin (2 * M) → ℝ) (idx : Fin (2 * M)) :
    (globalMatrix1D G *ᵥ packVec1D α) ⟨Fin.last (m + 1), idx⟩ =
      (globalSub1D G (Fin.last m) *ᵥ α (Fin.last m).castSucc) idx +
        (globalDiag1D G (Fin.last (m + 1)) *ᵥ α (Fin.last (m + 1))) idx := by
  rw [globalMatrix1D_def, Matrix.blockTridiag_mulVec_last]
  rfl

/-- Exact equivalence between the global `(k + 1)`-block tridiagonal linear system
`globalMatrix1D G *ᵥ packVec1D α = globalRhs1D psiL psiR` and the 1D TFPM
boundary and interface conditions `G.IsGlobalSolution psiL psiR α`. -/
theorem globalMatrix1D_mulVec_eq_iff (G : Partition1D M k Q)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    globalMatrix1D G *ᵥ packVec1D α = globalRhs1D psiL psiR ↔
      G.IsGlobalSolution psiL psiR α := by
  rw [G.isGlobalSolution_def]
  cases k with
  | zero =>
    constructor
    · intro h
      refine ⟨?_, fun i ↦ Fin.elim0 i, ?_⟩
      · ext r
        have h0 := congrFun h ⟨0, Quad1D.negIdx r⟩
        have hm := congrFun (Matrix.blockTridiag_mulVec_zero_blocks
          (globalDiag1D G) (globalSub1D G) (globalSup1D G) (packVec1D α)) (Quad1D.negIdx r)
        rw [globalMatrix1D_def, hm, globalDiag1D_mulVec_negIdx] at h0
        simpa [globalRhs1D, r.isLt] using h0
      · ext r
        have h0 := congrFun h ⟨0, Quad1D.posIdx r⟩
        have hm := congrFun (Matrix.blockTridiag_mulVec_zero_blocks
          (globalDiag1D G) (globalSub1D G) (globalSup1D G) (packVec1D α)) (Quad1D.posIdx r)
        rw [globalMatrix1D_def, hm, globalDiag1D_mulVec_posIdx] at h0
        have hnot : ¬ (M + r.val < M) := by omega
        simpa [globalRhs1D, hnot, Nat.add_sub_cancel_left] using h0
    · rintro ⟨hL, _, hR⟩
      ext ⟨i, m⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      have hm := congrFun (Matrix.blockTridiag_mulVec_zero_blocks
        (globalDiag1D G) (globalSub1D G) (globalSup1D G) (packVec1D α)) m
      rw [globalMatrix1D_def, hm]
      by_cases hlt : m.val < M
      · rw [← Quad1D.negIdx_of_lt hlt, globalDiag1D_mulVec_negIdx]
        simp only [ Fin.val_zero, ↓reduceIte, globalRhs1D, Quad1D.negIdx_val, hlt, ↓reduceDIte ]
        exact congrFun hL ⟨m.val, hlt⟩
      · rw [← Quad1D.posIdx_of_not_lt hlt, globalDiag1D_mulVec_posIdx]
        have hnot : ¬ (M + (m.val - M) < M) := by omega
        simp only [Fin.last_zero, ↓reduceIte, globalRhs1D, Quad1D.posIdx_val, hnot, ↓reduceDIte,
          Nat.add_sub_cancel_left]
        exact congrFun hR ⟨m.val - M, by omega⟩
  | succ m =>
    constructor
    · intro h
      have hL : G.leftBdyBlock *ᵥ α 0 = psiL := by
        ext r
        have h0 := congrFun h ⟨0, Quad1D.negIdx r⟩
        rw [globalMatrix1D_mulVec_row_zero_block, globalDiag1D_mulVec_negIdx,
          globalSup1D_mulVec_negIdx] at h0
        simpa [globalRhs1D, r.isLt] using h0
      have hR : G.rightBdyBlock *ᵥ α (Fin.last (m + 1)) = psiR := by
        ext r
        have hlast := congrFun h ⟨Fin.last (m + 1), Quad1D.posIdx r⟩
        rw [globalMatrix1D_mulVec_row_last_block, globalSub1D_mulVec_posIdx,
          globalDiag1D_mulVec_posIdx] at hlast
        have hnot : ¬ (M + r.val < M) := by omega
        simpa [globalRhs1D, hnot, Nat.add_sub_cancel_left] using hlast
      have hInt : ∀ j : Fin (m + 1),
          (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
            (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ := by
        intro j
        rw [CellBasis1D.matrixAt_mulVec_eq_iff]
        constructor
        · ext r
          have hrow := congrFun h ⟨j.castSucc, Quad1D.posIdx r⟩
          have hne_last : j.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last j
          have hnot : ¬ (M + r.val < M) := by omega
          have hrhs0 : globalRhs1D psiL psiR ⟨j.castSucc, Quad1D.posIdx r⟩ = 0 := by
            simp [globalRhs1D, hnot, hne_last]
          rw [hrhs0] at hrow
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · have hz : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext rfl
            have h0ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := Fin.ext_iff.not.mpr (by simp)
            rw [hz, globalMatrix1D_mulVec_row_zero_block, globalDiag1D_mulVec_posIdx,
              globalSup1D_mulVec_posIdx] at hrow
            simp only [h0ne, ↓reduceIte] at hrow
            rw [hz]
            linarith
          · have hs : j'.succ.castSucc = j'.castSucc.succ := rfl
            have hneL : j'.castSucc.succ ≠ Fin.last (m + 1) := hs ▸ hne_last
            rw [hs, globalMatrix1D_mulVec_row_mid_block, globalSub1D_mulVec_posIdx,
              globalDiag1D_mulVec_posIdx, globalSup1D_mulVec_posIdx, zero_add] at hrow
            simp only [hneL, ↓reduceIte] at hrow
            rw [hs]
            linarith
        · ext r
          have hrow := congrFun h ⟨j.succ, Quad1D.negIdx r⟩
          have hrhs0 : globalRhs1D psiL psiR ⟨j.succ, Quad1D.negIdx r⟩ = 0 := by
            simp [globalRhs1D, r.isLt]
          rw [hrhs0] at hrow
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · have hne0 : j'.castSucc.succ.val ≠ 0 := by simp
            rw [globalMatrix1D_mulVec_row_mid_block, globalSub1D_mulVec_negIdx,
              globalDiag1D_mulVec_negIdx, globalSup1D_mulVec_negIdx, add_zero] at hrow
            simp only [hne0, ↓reduceIte] at hrow
            linarith
          · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
            have hne0 : (Fin.last (m + 1)).val ≠ 0 := by simp
            rw [hl, globalMatrix1D_mulVec_row_last_block, globalSub1D_mulVec_negIdx,
              globalDiag1D_mulVec_negIdx] at hrow
            simp only [hne0, ↓reduceIte] at hrow
            rw [hl]
            linarith
      exact ⟨hL, hInt, hR⟩
    · rintro ⟨hL, hInt, hR⟩
      ext ⟨i, idx⟩
      by_cases hlt : idx.val < M
      · let r : Fin M := ⟨idx.val, hlt⟩
        rw [← Quad1D.negIdx_of_lt hlt]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [globalMatrix1D_mulVec_row_zero_block, globalDiag1D_mulVec_negIdx,
            globalSup1D_mulVec_negIdx]
          simp only [Fin.val_zero, ↓reduceIte, add_zero, globalRhs1D, Quad1D.negIdx_val, hlt,
            ↓reduceDIte]
          exact congrFun hL r
        · have hbot := ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mp (hInt j)).2
          have hr := congrFun hbot r
          have hsum0 : -((G.basis j.castSucc).botMatrixAt (G.nodes j.castSucc.succ) *ᵥ
              α j.castSucc) r +
              ((G.basis j.succ).botMatrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) r = 0 := by
            linarith
          have hrhs0 : globalRhs1D psiL psiR ⟨j.succ, Quad1D.negIdx r⟩ = 0 := by
            simp [globalRhs1D, r.isLt]
          rw [hrhs0]
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · have hne0 : j'.castSucc.succ.val ≠ 0 := by simp
            rw [globalMatrix1D_mulVec_row_mid_block, globalSub1D_mulVec_negIdx,
              globalDiag1D_mulVec_negIdx, globalSup1D_mulVec_negIdx, add_zero]
            simpa [hne0] using hsum0
          · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
            have hne0 : (Fin.last (m + 1)).val ≠ 0 := by simp
            rw [hl, globalMatrix1D_mulVec_row_last_block, globalSub1D_mulVec_negIdx,
              globalDiag1D_mulVec_negIdx]
            rw [hl] at hsum0
            simpa [hne0] using hsum0
      · let r : Fin M := ⟨idx.val - M, by omega⟩
        rw [← Quad1D.posIdx_of_not_lt hlt]
        have hnot : ¬ (M + (idx.val - M) < M) := by omega
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have hne_last : j.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last j
          have htop := ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mp (hInt j)).1
          have hr := congrFun htop r
          have hsum0 : ((G.basis j.castSucc).topMatrixAt (G.nodes j.castSucc.succ) *ᵥ
              α j.castSucc) r +
              -((G.basis j.succ).topMatrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) r = 0 := by
            linarith
          have hrhs0 : globalRhs1D psiL psiR ⟨j.castSucc, Quad1D.posIdx r⟩ = 0 := by
            simp [globalRhs1D, r, hnot, hne_last]
          rw [hrhs0]
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · have hz : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext rfl
            have h0ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := Fin.ext_iff.not.mpr (by simp)
            rw [hz, globalMatrix1D_mulVec_row_zero_block, globalDiag1D_mulVec_posIdx,
              globalSup1D_mulVec_posIdx]
            rw [hz] at hsum0
            simpa [h0ne] using hsum0
          · have hs : j'.succ.castSucc = j'.castSucc.succ := rfl
            have hneL : j'.castSucc.succ ≠ Fin.last (m + 1) := hs ▸ hne_last
            rw [hs, globalMatrix1D_mulVec_row_mid_block, globalSub1D_mulVec_posIdx,
              globalDiag1D_mulVec_posIdx, globalSup1D_mulVec_posIdx, zero_add]
            rw [hs] at hsum0
            simpa [hneL] using hsum0
        · rw [globalMatrix1D_mulVec_row_last_block, globalSub1D_mulVec_posIdx,
            globalDiag1D_mulVec_posIdx]
          simp only [zero_add, ↓reduceIte, globalRhs1D, Quad1D.posIdx_val, hnot, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          exact congrFun hR r

end GlobalSystem

/-! ### 2. Unconditional Well-Posedness of the Global 1D TFPM System -/

section WellPosedness

private lemma antitone_of_hasDerivAt_nonpos {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, ∃ d : ℝ, HasDerivAt f d x ∧ d ≤ 0) : Antitone f :=
  antitone_of_deriv_nonpos (fun x ↦ (hf x).choose_spec.1.differentiableAt) fun x ↦ by
    obtain ⟨d, hd, hd_le⟩ := hf x
    rwa [hd.deriv]

private lemma monotone_of_hasDerivAt_nonneg {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : Monotone f :=
  monotone_of_deriv_nonneg (fun x ↦ (hf x).choose_spec.1.differentiableAt) fun x ↦ by
    obtain ⟨d, hd, hd_ge⟩ := hf x
    rwa [hd.deriv]

/-- Initial-value uniqueness for the constant-coefficient 1D discrete-ordinate cell ODE
`Cell1D.SolvesODE`: any global solution `ψ : ℝ → Fin (2 * M) → ℝ` vanishing at a point `x₀`
vanishes identically on `ℝ`. -/
theorem Cell1D.solvesODE_eq_zero_of_eq_zero_at {M : ℕ} {C : Cell1D} {Q : Quad1D M}
    {ψ : ℝ → Fin (2 * M) → ℝ} (hode : C.SolvesODE Q ψ) {x₀ : ℝ} (hx₀ : ψ x₀ = 0) :
    ∀ x : ℝ, ψ x = 0 := by
  rw [Cell1D.solvesODE_def] at hode
  let g : ℝ → ℝ := fun x ↦ ∑ m : Fin (2 * M), (ψ x m) ^ 2
  let c₁ : ℝ := C.sigmaT / C.eps
  let c₂ : ℝ := |c₁ - C.eps * C.sigmaA|
  let Km : Fin (2 * M) → ℝ := fun m ↦
    (2 * c₁ + 2 * c₂ * ∑ k : Fin (2 * M), Q.omega k) / |Q.mu m|
  let L : ℝ := 1 + ∑ m : Fin (2 * M), Km m
  let dm : ℝ → Fin (2 * M) → ℝ := fun x m ↦
    (-c₁ * ψ x m + (c₁ - C.eps * C.sigmaA) * ∑ k : Fin (2 * M), Q.omega k * ψ x k) / Q.mu m
  let g' : ℝ → ℝ := fun x ↦ ∑ m : Fin (2 * M), 2 * ψ x m * dm x m
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg (ψ x m)
  have hg_x0 : g x₀ = 0 := by simp [g, hx₀]
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hm : HasDerivAt (fun t ↦ ψ t m) (dm x m) x := hode x m
    have hsq : (fun t ↦ (ψ t m) ^ 2) = fun t ↦ ψ t m * ψ t m := funext fun t ↦ sq (ψ t m)
    rw [hsq, show 2 * ψ x m * dm x m = dm x m * ψ x m + ψ x m * dm x m by ring]
    exact hm.mul hm
  have hc₁_pos : 0 < c₁ := div_pos C.sigmaT_pos C.eps_pos
  have hsq_le : ∀ (x : ℝ) (m : Fin (2 * M)), (ψ x m) ^ 2 ≤ g x := fun x m ↦
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (ψ x j)) (Finset.mem_univ m)
  have hterm_bound : ∀ (x : ℝ) (m : Fin (2 * M)), |2 * ψ x m * dm x m| ≤ Km m * g x := by
    intro x m
    have hmu_pos : 0 < |Q.mu m| := abs_pos.mpr (Q.mu_ne_zero m)
    have hprod : ∀ k : Fin (2 * M), 2 * |ψ x m| * |ψ x k| ≤ 2 * g x := fun k ↦ by
      have h1 : 2 * |ψ x m| * |ψ x k| ≤ (ψ x m) ^ 2 + (ψ x k) ^ 2 := by
        nlinarith [sq_nonneg (|ψ x m| - |ψ x k|), sq_abs (ψ x m), sq_abs (ψ x k)]
      linarith [hsq_le x m, hsq_le x k]
    have hsum_abs : |∑ k : Fin (2 * M), Q.omega k * ψ x k| ≤
        ∑ k : Fin (2 * M), Q.omega k * |ψ x k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [abs_mul, abs_of_pos (Q.omega_pos k)]
    have hnum : |2 * ψ x m * (-c₁ * ψ x m + (c₁ - C.eps * C.sigmaA) *
        ∑ k : Fin (2 * M), Q.omega k * ψ x k)| ≤
        (2 * c₁ + 2 * c₂ * ∑ k : Fin (2 * M), Q.omega k) * g x := by
      calc |2 * ψ x m * (-c₁ * ψ x m + (c₁ - C.eps * C.sigmaA) *
            ∑ k : Fin (2 * M), Q.omega k * ψ x k)|
          = 2 * |ψ x m| * |-c₁ * ψ x m + (c₁ - C.eps * C.sigmaA) *
              ∑ k : Fin (2 * M), Q.omega k * ψ x k| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |ψ x m| * (|-c₁ * ψ x m| + |(c₁ - C.eps * C.sigmaA) *
              ∑ k : Fin (2 * M), Q.omega k * ψ x k|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ = 2 * c₁ * (ψ x m) ^ 2 +
              2 * |ψ x m| * (c₂ * |∑ k : Fin (2 * M), Q.omega k * ψ x k|) := by
            rw [abs_mul, abs_neg, abs_of_pos hc₁_pos, abs_mul]
            have habs2 : |ψ x m| * |ψ x m| = (ψ x m) ^ 2 := by rw [← sq, sq_abs]
            dsimp only [c₂]; linear_combination 2 * c₁ * habs2
        _ ≤ 2 * c₁ * g x + c₂ * ∑ k : Fin (2 * M), Q.omega k * (2 * |ψ x m| * |ψ x k|) := by
            have h2 : 2 * |ψ x m| * (c₂ * |∑ k : Fin (2 * M), Q.omega k * ψ x k|) ≤
                2 * |ψ x m| * (c₂ * ∑ k : Fin (2 * M), Q.omega k * |ψ x k|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)) (by positivity)
            have h3 : 2 * |ψ x m| * (c₂ * ∑ k : Fin (2 * M), Q.omega k * |ψ x k|) =
                c₂ * ∑ k : Fin (2 * M), Q.omega k * (2 * |ψ x m| * |ψ x k|) := by
              rw [← mul_assoc, mul_comm (2 * |ψ x m|) c₂, mul_assoc, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
            linarith [mul_le_mul_of_nonneg_left (hsq_le x m) (by positivity : 0 ≤ 2 * c₁)]
        _ ≤ 2 * c₁ * g x + c₂ * ∑ k : Fin (2 * M), Q.omega k * (2 * g x) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
            exact Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hprod k) (Q.omega_pos k).le
        _ = (2 * c₁ + 2 * c₂ * ∑ k : Fin (2 * M), Q.omega k) * g x := by
            rw [← Finset.sum_mul]; ring
    have hdiv_eq : 2 * ψ x m * dm x m =
        (2 * ψ x m * (-c₁ * ψ x m + (c₁ - C.eps * C.sigmaA) *
          ∑ k : Fin (2 * M), Q.omega k * ψ x k)) / Q.mu m := by
      dsimp only [dm]; ring
    rw [hdiv_eq, abs_div]
    calc |2 * ψ x m * (-c₁ * ψ x m + (c₁ - C.eps * C.sigmaA) *
          ∑ k : Fin (2 * M), Q.omega k * ψ x k)| / |Q.mu m|
        ≤ ((2 * c₁ + 2 * c₂ * ∑ k : Fin (2 * M), Q.omega k) * g x) / |Q.mu m| :=
          div_le_div_of_nonneg_right hnum hmu_pos.le
      _ = Km m * g x := by dsimp only [Km]; ring
  have hg'_abs : ∀ x : ℝ, |g' x| ≤ L * g x := fun x ↦ by
    calc |g' x| ≤ ∑ m : Fin (2 * M), |2 * ψ x m * dm x m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin (2 * M), Km m * g x := Finset.sum_le_sum fun m _ ↦ hterm_bound x m
      _ = (∑ m : Fin (2 * M), Km m) * g x := (Finset.sum_mul _ _ _).symm
      _ ≤ L * g x := by dsimp only [L]; linarith [hg_nn x]
  have hf_pos_anti : Antitone (fun x ↦ Real.exp (-L * (x - x₀)) * g x) := by
    refine antitone_of_hasDerivAt_nonpos fun x ↦ ?_
    have hexp : HasDerivAt (fun t ↦ Real.exp (-L * (t - x₀)))
        (Real.exp (-L * (x - x₀)) * (-L)) x := by
      have hlin : HasDerivAt (fun t ↦ -L * (t - x₀)) (-L) x := by
        simpa using ((hasDerivAt_id x).sub_const x₀).const_mul (-L)
      exact hlin.exp
    refine ⟨_, hexp.mul (hg_deriv x), ?_⟩
    have hle : g' x ≤ L * g x := (abs_le.mp (hg'_abs x)).2
    have hprod : Real.exp (-L * (x - x₀)) * (-L) * g x + Real.exp (-L * (x - x₀)) * g' x =
        Real.exp (-L * (x - x₀)) * (g' x - L * g x) := by ring
    rw [hprod]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)
  have hf_neg_mono : Monotone (fun x ↦ Real.exp (L * (x - x₀)) * g x) := by
    refine monotone_of_hasDerivAt_nonneg fun x ↦ ?_
    have hexp : HasDerivAt (fun t ↦ Real.exp (L * (t - x₀)))
        (Real.exp (L * (x - x₀)) * L) x := by
      have hlin : HasDerivAt (fun t ↦ L * (t - x₀)) L x := by
        simpa using ((hasDerivAt_id x).sub_const x₀).const_mul L
      exact hlin.exp
    refine ⟨_, hexp.mul (hg_deriv x), ?_⟩
    have hge : -(L * g x) ≤ g' x := (abs_le.mp (hg'_abs x)).1
    have hprod : Real.exp (L * (x - x₀)) * L * g x + Real.exp (L * (x - x₀)) * g' x =
        Real.exp (L * (x - x₀)) * (L * g x + g' x) := by ring
    rw [hprod]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  intro x
  have hgx_zero : g x = 0 := by
    rcases le_total x₀ x with hx | hx
    · have hle := hf_pos_anti hx
      dsimp only at hle
      rw [hg_x0, mul_zero] at hle
      have h0 : Real.exp (-L * (x - x₀)) * g x = 0 :=
        le_antisymm hle (mul_nonneg (Real.exp_pos _).le (hg_nn x))
      exact (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)
    · have hle := hf_neg_mono hx
      dsimp only at hle
      rw [hg_x0, mul_zero] at hle
      have h0 : Real.exp (L * (x - x₀)) * g x = 0 :=
        le_antisymm hle (mul_nonneg (Real.exp_pos _).le (hg_nn x))
      exact (mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _)
  ext m
  have hsq0 : (ψ x m) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (ψ x k))).mp hgx_zero m
      (Finset.mem_univ m)
  exact sq_eq_zero_iff.mp hsq0

section GlobalSolvability

variable {M k : ℕ} {Q : Quad1D M}

/-- Whenever `globalMatrix1D G` is nonsingular, every pair of inflow boundary vectors
`(psiL, psiR)` admits a unique global 1D TFPM solution `α`. -/
theorem existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D {G : Partition1D M k Q}
    (hglob : IsUnit (globalMatrix1D G)) (psiL psiR : Fin M → ℝ) :
    ∃! α : Fin (k + 1) → Fin (2 * M) → ℝ, G.IsGlobalSolution psiL psiR α := by
  have hdet : IsUnit (globalMatrix1D G).det := (Matrix.isUnit_iff_isUnit_det _).mp hglob
  let v₀ := (globalMatrix1D G)⁻¹ *ᵥ globalRhs1D psiL psiR
  refine ⟨unpackVec1D v₀, ?_, fun α hα ↦ ?_⟩
  · dsimp only
    rw [← globalMatrix1D_mulVec_eq_iff, packVec1D_unpackVec1D]
    dsimp only [v₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · dsimp only at hα
    rw [← globalMatrix1D_mulVec_eq_iff] at hα
    have hinv := congrArg (globalMatrix1D G)⁻¹.mulVec hα
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
    rw [← unpackVec1D_packVec1D α, hinv]

/-- Homogeneous global uniqueness under nonsingularity of `globalMatrix1D G`. -/
theorem eq_zero_of_isGlobalSolution_zero_of_isUnit_globalMatrix1D {G : Partition1D M k Q}
    (hglob : IsUnit (globalMatrix1D G)) {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hsol : G.IsGlobalSolution 0 0 α) : α = 0 := by
  have h0 : G.IsGlobalSolution 0 0 0 := by
    rw [← globalMatrix1D_mulVec_eq_iff, packVec1D_zero, Matrix.mulVec_zero, globalRhs1D_zero]
  exact (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D hglob 0 0).unique hsol h0

/-- Unconditional nonsingularity of the global `(k + 1)`-block tridiagonal 1D TFPM matrix
`globalMatrix1D G` on any physical partition `G` satisfying scattering consistency
`ε_i² σ_{a,i} ≤ σ_{T,i}`, unit quadrature weight sum `∑ ω_m = 1`, and cellwise mode linear
independence. -/
theorem isUnit_globalMatrix1D_of_physical (G : Partition1D M k Q)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent) :
    IsUnit (globalMatrix1D G) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv_ne
  let α := unpackVec1D v
  have hsol : G.IsGlobalSolution 0 0 α := by
    rw [← globalMatrix1D_mulVec_eq_iff]
    dsimp only [α]
    rw [packVec1D_unpackVec1D, hv_zero, globalRhs1D_zero]
  obtain ⟨hode, hL, hInt, hR⟩ := G.reconstructed_field_exact hsol
  let flux : (Fin (2 * M) → ℝ) → ℝ := fun u ↦
    (1 / 2 : ℝ) * ∑ m : Fin (2 * M), Q.omega m * Q.mu m * (u m) ^ 2
  let F : Fin (k + 1) → ℝ → ℝ := fun i x ↦ flux ((G.basis i).eval (α i) x)
  have hF_cell : ∀ i : Fin (k + 1), F i (G.nodes i.succ) ≤ F i (G.nodes i.castSucc) := fun i ↦ by
    have hanti : Antitone (F i) := antitone_of_hasDerivAt_nonpos fun x ↦ by
      obtain ⟨d, hd, hd_le⟩ := Cell1D.solvesODE_energy_dissipation (hode i) (hscat i) hw x
      refine ⟨d, hd, hd_le.trans ?_⟩
      have hsum_nn : 0 ≤ ∑ m : Fin (2 * M), Q.omega m * ((G.basis i).eval (α i) x m) ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (Q.omega_pos m).le (sq_nonneg _)
      have heps_sa : 0 ≤ (G.cells i).eps * (G.cells i).sigmaA :=
        mul_nonneg (G.cells i).eps_pos.le (G.cells i).sigmaA_nonneg
      nlinarith
    exact hanti (G.nodes_strictMono i.castSucc_lt_succ).le
  have hF_int : ∀ j : Fin k, F j.castSucc (G.nodes j.castSucc.succ) =
      F j.succ (G.nodes j.succ.castSucc) := fun j ↦ by
    dsimp only [F, flux]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [hInt j m]
  have hF_le_zero : ∀ i : Fin (k + 1), F i (G.nodes i.succ) ≤ F 0 (G.nodes 0) := by
    refine Fin.induction ?_ ?_
    · exact hF_cell 0
    · intro j ih
      exact (hF_cell j.succ).trans ((hF_int j).symm.trans_le ih)
  have hF_last_nn : 0 ≤ F (Fin.last k) (G.nodes (Fin.last (k + 1))) := by
    dsimp only [F, flux]
    rw [Quad1D.sum_half_split]
    have hneg0 : (∑ r : Fin M, Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r) *
        ((G.basis (Fin.last k)).eval (α (Fin.last k)) (G.nodes (Fin.last (k + 1)))
          (Quad1D.negIdx r)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hR r, Pi.zero_apply]; ring
    rw [hneg0, zero_add]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (Q.omega_pos _).le (Q.mu_posIdx_pos r).le) (sq_nonneg _)
  have hF0_split : F 0 (G.nodes 0) =
      (1 / 2 : ℝ) * ∑ r : Fin M, Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r) *
        ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2 := by
    dsimp only [F, flux]
    rw [Quad1D.sum_half_split]
    have hpos0 : (∑ r : Fin M, Q.omega (Quad1D.posIdx r) * Q.mu (Quad1D.posIdx r) *
        ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.posIdx r)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hL r, Pi.zero_apply]; ring
    rw [hpos0, add_zero]
  have hsum_neg_zero : (∑ r : Fin M, (-(Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r))) *
      ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2) = 0 := by
    have htele : 0 ≤ F 0 (G.nodes 0) := hF_last_nn.trans (hF_le_zero (Fin.last k))
    rw [hF0_split] at htele
    have hnn : ∀ r : Fin M, 0 ≤ (-(Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r))) *
        ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2 := fun r ↦
      mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Q.omega_pos _).le (Q.mu_negIdx_neg r).le)) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ r : Fin M, (-(Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r))) *
        ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ hnn r
    have hneg_eq : (∑ r : Fin M, (-(Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r))) *
        ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2) =
        -∑ r : Fin M, Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r) *
          ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  have hzero0_at : (G.basis 0).eval (α 0) (G.nodes 0) = 0 := by
    ext m
    by_cases hm : m.val < M
    · let r : Fin M := ⟨m.val, hm⟩
      rw [← Quad1D.negIdx_of_lt hm, Pi.zero_apply]
      have hterm0 : (-(Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r))) *
          ((G.basis 0).eval (α 0) (G.nodes 0) (Quad1D.negIdx r)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (Q.omega_pos _).le (Q.mu_negIdx_neg j).le))
          (sq_nonneg _))).mp hsum_neg_zero r (Finset.mem_univ r)
      have hcoeff_pos : 0 < -(Q.omega (Quad1D.negIdx r) * Q.mu (Quad1D.negIdx r)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (Q.omega_pos _) (Q.mu_negIdx_neg r))
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hcoeff_pos.ne')
    · rw [← Quad1D.posIdx_of_not_lt hm]
      exact hL ⟨m.val - M, by omega⟩
  have heval_zero : ∀ i : Fin (k + 1), ∀ x : ℝ, (G.basis i).eval (α i) x = 0 := by
    refine Fin.induction ?_ ?_
    · exact Cell1D.solvesODE_eq_zero_of_eq_zero_at (hode 0) hzero0_at
    · intro j ih
      have hat : (G.basis j.succ).eval (α j.succ) (G.nodes j.succ.castSucc) = 0 := by
        ext m; rw [← hInt j m, ih (G.nodes j.castSucc.succ)]
      exact Cell1D.solvesODE_eq_zero_of_eq_zero_at (hode j.succ) hat
  have hα_zero : α = 0 := funext fun i ↦ by
    have hi := hindep i
    rw [CellBasis1D.modesLinearIndependent_def] at hi
    exact hi (α i) (heval_zero i)
  rw [← packVec1D_unpackVec1D v]
  change packVec1D α = 0
  rw [hα_zero, packVec1D_zero]

/-- Unconditional existence and uniqueness of the global 1D TFPM solution `α` on any physical
partition `G` for arbitrary inflow boundary conditions `(psiL, psiR)`. -/
theorem existsUnique_isGlobalSolution_of_physical (G : Partition1D M k Q)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent)
    (psiL psiR : Fin M → ℝ) :
    ∃! α : Fin (k + 1) → Fin (2 * M) → ℝ, G.IsGlobalSolution psiL psiR α :=
  existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D
    (isUnit_globalMatrix1D_of_physical G hscat hw hindep) psiL psiR

end GlobalSolvability

end WellPosedness

/-! ### 3. Forward and Backward QR Nullspace Sweeps (Section 3.1) -/

section Sweeps

variable {M k : ℕ} {Q : Quad1D M}

/-- Forward (left-to-right) QR elimination sweep on `G : Partition1D M k Q`. Stores the `M × 2 *
M` reduced local left matrices `mat i` and
the `k` QR elimination steps `qrStep j` eliminating `α_j` in favor of `α_{j+1}`. -/
structure ForwardSweep1D (G : Partition1D M k Q) where
  /-- Left local constraint matrices `M_i^l` (`M × 2 * M`) for `i : Fin (k + 1)`. -/
  mat : Fin (k + 1) → Matrix (Fin M) (Fin (2 * M)) ℝ
  /-- Base condition `M_0^l = A_0^b(x_0)`. -/
  mat_zero : mat 0 = G.leftBdyBlock
  /-- QR left-nullspace elimination object for `G_j^l = [A_j(x_{j+1}); M_j^l]`. -/
  qrStep : ∀ j : Fin k,
    TwoBlockQRElim ((G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ)) (mat j.castSucc)
  /-- Recurrence relation `M_{j+1}^l = W_j^l A_{j+1}(x_{j+1})`. -/
  mat_succ : ∀ j : Fin k,
    mat j.succ = (qrStep j).W * (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc)

namespace ForwardSweep1D

/-- Online propagated left right-hand side vector `b_i^l`, defined
recursively by `b_0^l = psiL` and `b_{j+1}^l = -Z_j^l b_j^l`. -/
noncomputable def rhs {G : Partition1D M k Q} (sw : ForwardSweep1D G) (psiL : Fin M → ℝ) :
    Fin (k + 1) → Fin M → ℝ :=
  Fin.induction psiL (fun j ih ↦ -((sw.qrStep j).Z *ᵥ ih))

/-- Unfolding formula for `ForwardSweep1D.rhs`. -/
theorem rhs_def {G : Partition1D M k Q} (sw : ForwardSweep1D G) (psiL : Fin M → ℝ) :
    sw.rhs psiL = Fin.induction psiL (fun j ih ↦ -((sw.qrStep j).Z *ᵥ ih)) := rfl

@[simp, grind =]
theorem rhs_zero {G : Partition1D M k Q} (sw : ForwardSweep1D G) (psiL : Fin M → ℝ) :
    sw.rhs psiL 0 = psiL := Fin.induction_zero _ _

@[simp, grind =]
theorem rhs_succ {G : Partition1D M k Q} (sw : ForwardSweep1D G) (psiL : Fin M → ℝ) (j : Fin k) :
    sw.rhs psiL j.succ = -((sw.qrStep j).Z *ᵥ sw.rhs psiL j.castSucc) :=
  Fin.induction_succ _ _ j

/-- Cumulative offline forward propagation prefix `H_i^l` for `i : Fin (k + 1)`, with `H_0^l = I`
and `H_{j+1}^l = -Z_j^l H_j^l`. -/
noncomputable def HPrefix {G : Partition1D M k Q} (sw : ForwardSweep1D G) :
    Fin (k + 1) → Matrix (Fin M) (Fin M) ℝ :=
  Fin.induction 1 (fun j ih ↦ -(sw.qrStep j).Z * ih)

/-- Unfolding formula for `ForwardSweep1D.HPrefix`. -/
theorem HPrefix_def {G : Partition1D M k Q} (sw : ForwardSweep1D G) :
    sw.HPrefix = Fin.induction 1 (fun j ih ↦ -(sw.qrStep j).Z * ih) := rfl

@[simp, grind =]
theorem HPrefix_zero {G : Partition1D M k Q} (sw : ForwardSweep1D G) :
    sw.HPrefix 0 = 1 := Fin.induction_zero _ _

@[simp, grind =]
theorem HPrefix_succ {G : Partition1D M k Q} (sw : ForwardSweep1D G) (j : Fin k) :
    sw.HPrefix j.succ = -(sw.qrStep j).Z * sw.HPrefix j.castSucc := Fin.induction_succ _ _ j

/-- Precomputed offline propagation matrices `H_j^l = (-1)^{j+1} Z_j^l ... Z_0^l`
indexed by `j : Fin k`, mapping `psiL` to `b_{j+1}^l`. -/
noncomputable def H {G : Partition1D M k Q} (sw : ForwardSweep1D G) (j : Fin k) :
    Matrix (Fin M) (Fin M) ℝ :=
  sw.HPrefix j.succ

/-- Unfolding formula for `ForwardSweep1D.H`. -/
theorem H_def {G : Partition1D M k Q} (sw : ForwardSweep1D G) (j : Fin k) :
    sw.H j = sw.HPrefix j.succ := rfl

/-- Base case `H_0^l = -Z_0^l` when `0 < k`. -/
theorem H_zero {G : Partition1D M k Q} (sw : ForwardSweep1D G) (hk : 0 < k) :
    sw.H ⟨0, hk⟩ = -(sw.qrStep ⟨0, hk⟩).Z := by
  have hpre : sw.HPrefix (⟨0, hk⟩ : Fin k).castSucc = sw.HPrefix 0 :=
    congrArg sw.HPrefix (Fin.ext rfl)
  rw [H_def, HPrefix_succ, hpre, HPrefix_zero, Matrix.mul_one]

/-- Step relation `H_{j+1}^l = -Z_{j+1}^l H_j^l` for `j + 1 < k`. -/
theorem H_succ {G : Partition1D M k Q} (sw : ForwardSweep1D G) (j : ℕ) (hj : j + 1 < k) :
    sw.H ⟨j + 1, hj⟩ = -(sw.qrStep ⟨j + 1, hj⟩).Z * sw.H ⟨j, by omega⟩ := by
  have hpre : sw.HPrefix (⟨j + 1, hj⟩ : Fin k).castSucc =
      sw.HPrefix (⟨j, by omega⟩ : Fin k).succ :=
    congrArg sw.HPrefix (by ext; simp)
  rw [H_def, HPrefix_succ, hpre, H_def]

/-- Closed-form forward propagation identity `b_i^l = HPrefix i *ᵥ psiL` for all `i : Fin (k +
1)`. -/
theorem rhs_eq_HPrefix_mulVec {G : Partition1D M k Q} (sw : ForwardSweep1D G)
    (psiL : Fin M → ℝ) (i : Fin (k + 1)) :
    sw.rhs psiL i = sw.HPrefix i *ᵥ psiL := by
  refine Fin.induction (motive := fun idx ↦ sw.rhs psiL idx = sw.HPrefix idx *ᵥ psiL) ?_ ?_ i
  · rw [rhs_zero, HPrefix_zero, Matrix.one_mulVec]
  · intro j ih
    rw [rhs_succ, ih, HPrefix_succ, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]

/-- Closed-form online update formula `\label{blr}`: `b_{j+1}^l = H_j^l *ᵥ psiL`. -/
theorem rhs_succ_eq_H_mulVec {G : Partition1D M k Q} (sw : ForwardSweep1D G)
    (psiL : Fin M → ℝ) (j : Fin k) :
    sw.rhs psiL j.succ = sw.H j *ᵥ psiL :=
  sw.rhs_eq_HPrefix_mulVec psiL j.succ

/-- Soundness of the forward QR sweep: whenever `α` satisfies the left boundary condition
`G.leftBdyBlock *ᵥ α 0 = psiL` and the interface conditions on `G`, `M_i^l *ᵥ α_i = b_i^l` holds
for every cell `i : Fin (k + 1)`. -/
theorem mulVec_eq {G : Partition1D M k Q} (sw : ForwardSweep1D G)
    {psiL : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hL : G.leftBdyBlock *ᵥ α 0 = psiL)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) :
    ∀ i : Fin (k + 1), sw.mat i *ᵥ α i = sw.rhs psiL i := by
  refine Fin.induction ?_ ?_
  · rw [sw.mat_zero, sw.rhs_zero]
    exact hL
  · intro j ih
    rw [sw.mat_succ j, sw.rhs_succ]
    exact (sw.qrStep j).elim_eq (le_refl (2 * M)) (hInt j) ih

end ForwardSweep1D

/-- Unconditional existence of a `ForwardSweep1D G` on any `Partition1D M k Q`. -/
theorem exists_forwardSweep1D (G : Partition1D M k Q) : Nonempty (ForwardSweep1D G) := by
  let chooseQR := fun (A : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
      (B : Matrix (Fin M) (Fin (2 * M)) ℝ) ↦ Classical.choice (exists_twoBlockQRElim A B)
  let mat : Fin (k + 1) → Matrix (Fin M) (Fin (2 * M)) ℝ :=
    Fin.induction G.leftBdyBlock fun j mPrev ↦
      (chooseQR ((G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ)) mPrev).W *
        (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc)
  exact ⟨{
    mat := mat
    mat_zero := Fin.induction_zero _ _
    qrStep := fun j ↦ chooseQR ((G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ))
      (mat j.castSucc)
    mat_succ := fun j ↦ Fin.induction_succ _ _ j }⟩

/-- Backward (right-to-left) QR elimination sweep on `G : Partition1D M k Q`. Stores the `M × 2
* M` reduced local right matrices `mat i` and
the `k` QR elimination steps `qrStep j` eliminating `α_{j+1}` in favor of `α_j`. -/
structure BackwardSweep1D (G : Partition1D M k Q) where
  /-- Right local constraint matrices `M_i^r` (`M × 2 * M`) for `i : Fin (k + 1)`. -/
  mat : Fin (k + 1) → Matrix (Fin M) (Fin (2 * M)) ℝ
  /-- Base condition `M_k^r = A_k^t(x_{k+1})`. -/
  mat_last : mat (Fin.last k) = G.rightBdyBlock
  /-- QR left-nullspace elimination object for `G_{j+1}^r = [A_{j+1}(x_{j+1}); M_{j+1}^r]`. -/
  qrStep : ∀ j : Fin k,
    TwoBlockQRElim ((G.basis j.succ).matrixAt (G.nodes j.succ.castSucc)) (mat j.succ)
  /-- Recurrence relation `M_j^r = W_{j+1}^r A_j(x_{j+1})`. -/
  mat_castSucc : ∀ j : Fin k,
    mat j.castSucc = (qrStep j).W * (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ)

namespace BackwardSweep1D

/-- Online propagated right right-hand side vector `b_i^r`, defined
by reverse induction with `b_k^r = psiR` and `b_j^r = -Z_{j+1}^r b_{j+1}^r`. -/
noncomputable def rhs {G : Partition1D M k Q} (sw : BackwardSweep1D G) (psiR : Fin M → ℝ) :
    Fin (k + 1) → Fin M → ℝ :=
  Fin.reverseInduction psiR (fun j ih ↦ -((sw.qrStep j).Z *ᵥ ih))

/-- Unfolding formula for `BackwardSweep1D.rhs`. -/
theorem rhs_def {G : Partition1D M k Q} (sw : BackwardSweep1D G) (psiR : Fin M → ℝ) :
    sw.rhs psiR = Fin.reverseInduction psiR (fun j ih ↦ -((sw.qrStep j).Z *ᵥ ih)) := rfl

@[simp, grind =]
theorem rhs_last {G : Partition1D M k Q} (sw : BackwardSweep1D G) (psiR : Fin M → ℝ) :
    sw.rhs psiR (Fin.last k) = psiR := Fin.reverseInduction_last

@[simp, grind =]
theorem rhs_castSucc {G : Partition1D M k Q} (sw : BackwardSweep1D G) (psiR : Fin M → ℝ)
    (j : Fin k) :
    sw.rhs psiR j.castSucc = -((sw.qrStep j).Z *ᵥ sw.rhs psiR j.succ) :=
  Fin.reverseInduction_castSucc j

/-- Cumulative offline backward propagation suffix `H_i^r` (`i : Fin (k + 1)`), with `H_k^r = I`
and `H_j^r = -Z_{j+1}^r H_{j+1}^r`. -/
noncomputable def HSuffix {G : Partition1D M k Q} (sw : BackwardSweep1D G) :
    Fin (k + 1) → Matrix (Fin M) (Fin M) ℝ :=
  Fin.reverseInduction 1 (fun j ih ↦ -(sw.qrStep j).Z * ih)

/-- Unfolding formula for `BackwardSweep1D.HSuffix`. -/
theorem HSuffix_def {G : Partition1D M k Q} (sw : BackwardSweep1D G) :
    sw.HSuffix = Fin.reverseInduction 1 (fun j ih ↦ -(sw.qrStep j).Z * ih) := rfl

@[simp, grind =]
theorem HSuffix_last {G : Partition1D M k Q} (sw : BackwardSweep1D G) :
    sw.HSuffix (Fin.last k) = 1 := Fin.reverseInduction_last

@[simp, grind =]
theorem HSuffix_castSucc {G : Partition1D M k Q} (sw : BackwardSweep1D G) (j : Fin k) :
    sw.HSuffix j.castSucc = -(sw.qrStep j).Z * sw.HSuffix j.succ :=
  Fin.reverseInduction_castSucc j

/-- Precomputed offline propagation matrices `H_{j+1}^r = (-1)^{k - j} Z_{j+1}^r ... Z_k^r`
(`j : Fin k`), mapping `psiR` to `b_j^r`. -/
noncomputable def H {G : Partition1D M k Q} (sw : BackwardSweep1D G) (j : Fin k) :
    Matrix (Fin M) (Fin M) ℝ :=
  sw.HSuffix j.castSucc

/-- Unfolding formula for `BackwardSweep1D.H`. -/
theorem H_def {G : Partition1D M k Q} (sw : BackwardSweep1D G) (j : Fin k) :
    sw.H j = sw.HSuffix j.castSucc := rfl

/-- Closed-form backward propagation identity `b_i^r = HSuffix i *ᵥ psiR` for all
`i : Fin (k + 1)`. -/
theorem rhs_eq_HSuffix_mulVec {G : Partition1D M k Q} (sw : BackwardSweep1D G)
    (psiR : Fin M → ℝ) (i : Fin (k + 1)) :
    sw.rhs psiR i = sw.HSuffix i *ᵥ psiR := by
  refine Fin.reverseInduction (motive := fun idx ↦ sw.rhs psiR idx = sw.HSuffix idx *ᵥ psiR)
    ?_ ?_ i
  · rw [rhs_last, HSuffix_last, Matrix.one_mulVec]
  · intro j ih
    rw [rhs_castSucc, HSuffix_castSucc, ih, Matrix.neg_mul, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec]

/-- Closed-form online update formula `\label{blr}`: `b_j^r = H_{j+1}^r *ᵥ psiR`. -/
theorem rhs_castSucc_eq_H_mulVec {G : Partition1D M k Q} (sw : BackwardSweep1D G)
    (psiR : Fin M → ℝ) (j : Fin k) :
    sw.rhs psiR j.castSucc = sw.H j *ᵥ psiR :=
  sw.rhs_eq_HSuffix_mulVec psiR j.castSucc

/-- Soundness of the backward QR sweep: whenever `α` satisfies the right boundary condition
`G.rightBdyBlock *ᵥ α (Fin.last k) = psiR` and the interface conditions on `G`, `M_i^r *ᵥ α_i =
b_i^r` holds for every cell `i : Fin (k + 1)`. -/
theorem mulVec_eq {G : Partition1D M k Q} (sw : BackwardSweep1D G)
    {psiR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hR : G.rightBdyBlock *ᵥ α (Fin.last k) = psiR)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) :
    ∀ i : Fin (k + 1), sw.mat i *ᵥ α i = sw.rhs psiR i := by
  refine Fin.reverseInduction ?_ ?_
  · rw [sw.mat_last, sw.rhs_last]
    exact hR
  · intro j ih
    rw [sw.mat_castSucc j, sw.rhs_castSucc]
    exact (sw.qrStep j).elim_eq (le_refl (2 * M)) (hInt j).symm ih

end BackwardSweep1D

/-- Unconditional existence of a `BackwardSweep1D G` on any `Partition1D M k Q`. -/
theorem exists_backwardSweep1D (G : Partition1D M k Q) : Nonempty (BackwardSweep1D G) := by
  let chooseQR := fun (A : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ)
      (B : Matrix (Fin M) (Fin (2 * M)) ℝ) ↦ Classical.choice (exists_twoBlockQRElim A B)
  let mat : Fin (k + 1) → Matrix (Fin M) (Fin (2 * M)) ℝ :=
    Fin.reverseInduction G.rightBdyBlock fun j mNext ↦
      (chooseQR ((G.basis j.succ).matrixAt (G.nodes j.succ.castSucc)) mNext).W *
        (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ)
  exact ⟨{
    mat := mat
    mat_last := Fin.reverseInduction_last
    qrStep := fun j ↦ chooseQR ((G.basis j.succ).matrixAt (G.nodes j.succ.castSucc)) (mat j.succ)
    mat_castSucc := fun j ↦ Fin.reverseInduction_castSucc j }⟩

end Sweeps

/-! ### 4. Case I Offline/Online Cache, Automatic Local Invertibility, and Equivalence -/

section CaseI

variable {M k : ℕ} {Q : Quad1D M}

/-- Complete offline QR + PLU cache for Case I on `G : Partition1D M k Q` (`\label{ass}`, `P_i
M_i = L_i U_i`). Depends only on `G` and not on the inflow
boundary data `(psiL, psiR)`. -/
structure Offline1DCache (G : Partition1D M k Q) where
  /-- Forward left-to-right QR sweep. -/
  fwd : ForwardSweep1D G
  /-- Backward right-to-left QR sweep. -/
  bwd : BackwardSweep1D G
  /-- Offline PLU factorizations `P_i M_i = L_i U_i` for each square `2 * M × 2 * M` cell matrix
  `M_i = [M_i^l; M_i^r]` (`i : Fin (k + 1)`). -/
  plu : ∀ i : Fin (k + 1),
    PLUFactor ((stackMat2 (fwd.mat i) (bwd.mat i)).submatrix (Fin.cast (Nat.two_mul M)) id)

namespace Offline1DCache

/-- Assembled square `2 * M × 2 * M` local matrix `M_i = [M_i^l; M_i^r]`. -/
def localMat {G : Partition1D M k Q} (C : Offline1DCache G) (i : Fin (k + 1)) :
    Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  (stackMat2 (C.fwd.mat i) (C.bwd.mat i)).submatrix (Fin.cast (Nat.two_mul M)) id

/-- Unfolding formula for `Offline1DCache.localMat`. -/
theorem localMat_def {G : Partition1D M k Q} (C : Offline1DCache G) (i : Fin (k + 1)) :
    C.localMat i =
      (stackMat2 (C.fwd.mat i) (C.bwd.mat i)).submatrix (Fin.cast (Nat.two_mul M)) id := rfl

/-- Online local right-hand side `b_i = [b_i^l; b_i^r]` indexed on
`Fin (2 * M)`. -/
noncomputable def onlineRhs {G : Partition1D M k Q} (C : Offline1DCache G)
    (psiL psiR : Fin M → ℝ) (i : Fin (k + 1)) : Fin (2 * M) → ℝ :=
  stackVec2 (C.fwd.rhs psiL i) (C.bwd.rhs psiR i) ∘ Fin.cast (Nat.two_mul M)

/-- Unfolding formula for `Offline1DCache.onlineRhs`. -/
theorem onlineRhs_def {G : Partition1D M k Q} (C : Offline1DCache G)
    (psiL psiR : Fin M → ℝ) (i : Fin (k + 1)) :
    C.onlineRhs psiL psiR i =
      stackVec2 (C.fwd.rhs psiL i) (C.bwd.rhs psiR i) ∘ Fin.cast (Nat.two_mul M) := rfl

private lemma submatrix_two_mul_mulVec_eq_iff {A₁ A₂ : Matrix (Fin M) (Fin (2 * M)) ℝ}
    {u : Fin (2 * M) → ℝ} {v : Fin (M + M) → ℝ} :
    ((stackMat2 A₁ A₂).submatrix (Fin.cast (Nat.two_mul M)) id) *ᵥ u =
      v ∘ Fin.cast (Nat.two_mul M) ↔ stackMat2 A₁ A₂ *ᵥ u = v :=
  ⟨fun h ↦ funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun h (Fin.cast (Nat.two_mul M).symm r),
   fun h ↦ funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun h (Fin.cast (Nat.two_mul M) r)⟩

/-- Componentwise characterization of `C.localMat i *ᵥ u = C.onlineRhs psiL psiR i`.
-/
theorem localMat_mulVec_eq_onlineRhs_iff {G : Partition1D M k Q} (C : Offline1DCache G)
    (psiL psiR : Fin M → ℝ) (i : Fin (k + 1)) (u : Fin (2 * M) → ℝ) :
    C.localMat i *ᵥ u = C.onlineRhs psiL psiR i ↔
      C.fwd.mat i *ᵥ u = C.fwd.rhs psiL i ∧ C.bwd.mat i *ᵥ u = C.bwd.rhs psiR i := by
  rw [localMat_def, onlineRhs_def, submatrix_two_mul_mulVec_eq_iff, stackMat2_mulVec_eq_iff]

/-- Componentwise kernel characterization of `C.localMat i *ᵥ u = 0`. -/
theorem localMat_mulVec_eq_zero_iff {G : Partition1D M k Q} (C : Offline1DCache G)
    (i : Fin (k + 1)) (u : Fin (2 * M) → ℝ) :
    C.localMat i *ᵥ u = 0 ↔ C.fwd.mat i *ᵥ u = 0 ∧ C.bwd.mat i *ᵥ u = 0 := by
  have hzero2 : (0 : Fin (M + M) → ℝ) = stackVec2 0 0 := by
    ext s
    refine Fin.addCases (fun x ↦ ?_) (fun x ↦ ?_) s
    · rw [stackVec2_castAdd]; rfl
    · rw [stackVec2_natAdd]; rfl
  have h0 : (0 : Fin (2 * M) → ℝ) =
      stackVec2 (0 : Fin M → ℝ) 0 ∘ Fin.cast (Nat.two_mul M) := by
    rw [← hzero2]; rfl
  rw [localMat_def, h0, submatrix_two_mul_mulVec_eq_iff, stackMat2_mulVec_eq_iff]

/-- Unconditional Case I soundness: any global solution `α` satisfying
`G.IsGlobalSolution psiL psiR α` solves every offline PLU local system
`(L_i U_i) α_i = P_i b_i` (`\label{ass}`, `L_i U_i α_i = P_i b_i`). -/
theorem solvesGlobal_implies_plu {G : Partition1D M k Q} (C : Offline1DCache G)
    {psiL psiR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hsol : G.IsGlobalSolution psiL psiR α) (i : Fin (k + 1)) :
    ((C.plu i).L * (C.plu i).U) *ᵥ α i = (C.plu i).P *ᵥ C.onlineRhs psiL psiR i := by
  rw [G.isGlobalSolution_def] at hsol
  rw [← (C.plu i).mulVec_eq_iff, ← localMat_def, localMat_mulVec_eq_onlineRhs_iff]
  exact ⟨C.fwd.mulVec_eq hsol.1 hsol.2.1 i, C.bwd.mulVec_eq hsol.2.2 hsol.2.1 i⟩

private def HasHomogPrefix (G : Partition1D M k Q) (i : Fin (k + 1)) (u : Fin (2 * M) → ℝ) :
    Prop :=
  ∃ β : Fin (k + 1) → Fin (2 * M) → ℝ,
    β i = u ∧ G.leftBdyBlock *ᵥ β 0 = 0 ∧
      ∀ j : Fin k, j.succ ≤ i →
        (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ β j.castSucc =
          (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ β j.succ

private def HasHomogSuffix (G : Partition1D M k Q) (i : Fin (k + 1)) (u : Fin (2 * M) → ℝ) :
    Prop :=
  ∃ β : Fin (k + 1) → Fin (2 * M) → ℝ,
    β i = u ∧ G.rightBdyBlock *ᵥ β (Fin.last k) = 0 ∧
      ∀ j : Fin k, i ≤ j.castSucc →
        (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ β j.castSucc =
          (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ β j.succ

private lemma fwd_mat_mulVec_eq_zero_iff {G : Partition1D M k Q} (C : Offline1DCache G)
    (hglob : IsUnit (globalMatrix1D G)) (i : Fin (k + 1)) (u : Fin (2 * M) → ℝ) :
    C.fwd.mat i *ᵥ u = 0 ↔ HasHomogPrefix G i u := by
  revert u
  refine Fin.induction (motive := fun idx ↦ ∀ u, C.fwd.mat idx *ᵥ u = 0 ↔ HasHomogPrefix G idx u)
    ?_ ?_ i
  · intro u
    rw [C.fwd.mat_zero]
    refine ⟨fun hu ↦ ⟨fun _ ↦ u, rfl, hu, fun j hj ↦ ?_⟩, ?_⟩
    · exfalso; simp at hj
    · rintro ⟨β, rfl, hL, _⟩; exact hL
  · intro j ih u
    have hinj : ∀ x : Fin (2 * M) → ℝ,
        (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ x = 0 →
        C.fwd.mat j.castSucc *ᵥ x = 0 → x = 0 := by
      intro x hAx hMx
      obtain ⟨β, hβx, hβL, hβInt⟩ := (ih x).mp hMx
      let γ : Fin (k + 1) → Fin (2 * M) → ℝ := fun q ↦ if q ≤ j.castSucc then β q else 0
      have hγ_sol : G.IsGlobalSolution 0 0 γ := by
        rw [G.isGlobalSolution_def]
        refine ⟨?_, fun r ↦ ?_, ?_⟩
        · have h0 : (0 : Fin (k + 1)) ≤ j.castSucc := Fin.zero_le _
          simpa [γ, h0] using hβL
        · by_cases hr_lt : r < j
          · have h1 : r.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hr_lt.le
            have h2 : r.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hr_lt
            simpa [γ, h1, h2] using hβInt r h2
          · by_cases hr_eq : r = j
            · subst hr_eq
              have h1 : r.castSucc ≤ r.castSucc := le_rfl
              have h2 : ¬ (r.succ ≤ r.castSucc) := by simp [Fin.le_def]
              simp only [γ, h1, h2, ↓reduceIte, Matrix.mulVec_zero, hβx, hAx]
            · have hj_lt : j < r := lt_of_le_of_ne (not_lt.mp hr_lt) (Ne.symm hr_eq)
              have h1 : ¬ (r.castSucc ≤ j.castSucc) := by
                simp only [Fin.le_def, Fin.val_castSucc]; rw [Fin.lt_def] at hj_lt; omega
              have h2 : ¬ (r.succ ≤ j.castSucc) := by
                simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
                rw [Fin.lt_def] at hj_lt; omega
              simp [γ, h1, h2]
        · have hlast : ¬ (Fin.last k ≤ j.castSucc) := not_le_of_gt (Fin.castSucc_lt_last j)
          simp [γ, hlast]
      have hγ0 := eq_zero_of_isGlobalSolution_zero_of_isUnit_globalMatrix1D hglob hγ_sol
      have hval : γ j.castSucc = 0 := by rw [hγ0]; rfl
      simpa [γ, hβx] using hval
    have helim := (C.fwd.qrStep j).elim_iff hinj
      ((G.basis j.succ).matrixAt (G.nodes j.succ.castSucc)) u 0
    rw [Matrix.mulVec_zero, neg_zero, ← C.fwd.mat_succ j] at helim
    rw [← helim]
    constructor
    · rintro ⟨x, hAx, hMx⟩
      obtain ⟨β, hβx, hβL, hβInt⟩ := (ih x).mp hMx
      let β' : Fin (k + 1) → Fin (2 * M) → ℝ := fun q ↦ if q = j.succ then u else β q
      refine ⟨β', by simp [β'], ?_, fun r hr ↦ ?_⟩
      · have h0ne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simpa [β', h0ne] using hβL
      · by_cases hrj : r = j
        · subst hrj
          have hne : r.castSucc ≠ r.succ := r.castSucc_lt_succ.ne
          simpa [β', hne, hβx] using hAx
        · have hr_lt : r < j := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hr) hrj
          have h1 : r.castSucc ≠ j.succ := fun h ↦ by
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_succ] at hv
            rw [Fin.lt_def] at hr_lt; omega
          have h2 : r.succ ≠ j.succ := Fin.succ_inj.not.mpr hrj
          simpa [β', h1, h2] using hβInt r (Fin.succ_le_castSucc_iff.mpr hr_lt)
    · rintro ⟨β', rfl, hβ'L, hβ'Int⟩
      refine ⟨β' j.castSucc, hβ'Int j le_rfl, (ih _).mpr ⟨β', rfl, hβ'L, fun r hr ↦ ?_⟩⟩
      exact hβ'Int r (hr.trans j.castSucc_lt_succ.le)

private lemma bwd_mat_mulVec_eq_zero_iff {G : Partition1D M k Q} (C : Offline1DCache G)
    (hglob : IsUnit (globalMatrix1D G)) (i : Fin (k + 1)) (u : Fin (2 * M) → ℝ) :
    C.bwd.mat i *ᵥ u = 0 ↔ HasHomogSuffix G i u := by
  revert u
  refine Fin.reverseInduction
    (motive := fun idx ↦ ∀ u, C.bwd.mat idx *ᵥ u = 0 ↔ HasHomogSuffix G idx u) ?_ ?_ i
  · intro u
    rw [C.bwd.mat_last]
    refine ⟨fun hu ↦ ⟨fun _ ↦ u, rfl, hu, fun j hj ↦ ?_⟩, ?_⟩
    · exfalso; exact not_le_of_gt (Fin.castSucc_lt_last j) hj
    · rintro ⟨β, rfl, hR, _⟩; exact hR
  · intro j ih u
    have hinj : ∀ x : Fin (2 * M) → ℝ,
        (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ x = 0 →
        C.bwd.mat j.succ *ᵥ x = 0 → x = 0 := by
      intro x hAx hMx
      obtain ⟨β, hβx, hβR, hβInt⟩ := (ih x).mp hMx
      let γ : Fin (k + 1) → Fin (2 * M) → ℝ := fun q ↦ if j.succ ≤ q then β q else 0
      have hγ_sol : G.IsGlobalSolution 0 0 γ := by
        rw [G.isGlobalSolution_def]
        refine ⟨?_, fun r ↦ ?_, ?_⟩
        · have h0 : ¬ (j.succ ≤ 0) := by simp
          simp [γ, h0]
        · by_cases hj_lt : j < r
          · have h1 : j.succ ≤ r.castSucc := Fin.succ_le_castSucc_iff.mpr hj_lt
            have h2 : j.succ ≤ r.succ := Fin.succ_le_succ_iff.mpr hj_lt.le
            simpa [γ, h1, h2] using hβInt r h1
          · by_cases hr_eq : r = j
            · subst hr_eq
              have h1 : ¬ (r.succ ≤ r.castSucc) := by simp [Fin.le_def]
              have h2 : r.succ ≤ r.succ := le_rfl
              simp only [γ, h1, h2, ↓reduceIte, Matrix.mulVec_zero, hβx, hAx]
            · have hr_lt : r < j := lt_of_le_of_ne (not_lt.mp hj_lt) hr_eq
              have h1 : ¬ (j.succ ≤ r.castSucc) := by
                simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
                rw [Fin.lt_def] at hr_lt; omega
              have h2 : ¬ (j.succ ≤ r.succ) := by
                simp only [Fin.le_def, Fin.val_succ]; rw [Fin.lt_def] at hr_lt; omega
              simp [γ, h1, h2]
        · have hlast : j.succ ≤ Fin.last k := Fin.le_last _
          simpa [γ, hlast] using hβR
      have hγ0 := eq_zero_of_isGlobalSolution_zero_of_isUnit_globalMatrix1D hglob hγ_sol
      have hval : γ j.succ = 0 := by rw [hγ0]; rfl
      simpa [γ, hβx] using hval
    have helim := (C.bwd.qrStep j).elim_iff hinj
      ((G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ)) u 0
    rw [Matrix.mulVec_zero, neg_zero, ← C.bwd.mat_castSucc j] at helim
    rw [← helim]
    constructor
    · rintro ⟨x, hAx, hMx⟩
      obtain ⟨β, hβx, hβR, hβInt⟩ := (ih x).mp hMx
      let β' : Fin (k + 1) → Fin (2 * M) → ℝ := fun q ↦ if q = j.castSucc then u else β q
      refine ⟨β', by simp [β'], ?_, fun r hr ↦ ?_⟩
      · have hlast_ne : Fin.last k ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
        simpa [β', hlast_ne] using hβR
      · by_cases hrj : r = j
        · subst hrj
          have hne : r.succ ≠ r.castSucc := r.castSucc_lt_succ.ne'
          simpa [β', hne, hβx] using hAx.symm
        · have hj_lt : j < r := lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.mp hr) (Ne.symm hrj)
          have h1 : r.castSucc ≠ j.castSucc := Fin.castSucc_inj.not.mpr hrj
          have h2 : r.succ ≠ j.castSucc := fun h ↦ by
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc] at hv
            rw [Fin.lt_def] at hj_lt; omega
          simpa [β', h1, h2] using hβInt r (Fin.succ_le_castSucc_iff.mpr hj_lt)
    · rintro ⟨β', rfl, hβ'R, hβ'Int⟩
      refine ⟨β' j.succ, (hβ'Int j le_rfl).symm, (ih _).mpr ⟨β', rfl, hβ'R, fun r hr ↦ ?_⟩⟩
      exact hβ'Int r (j.castSucc_lt_succ.le.trans hr)

/-- Automatic invertibility of every `2 * M × 2 * M` local matrix `M_i = [M_i^l; M_i^r]` from
nonsingularity of `globalMatrix1D G`: no separate local nonsingularity assumption is required. -/
theorem isUnit_localMat_of_isUnit_globalMatrix {G : Partition1D M k Q} (C : Offline1DCache G)
    (hglob : IsUnit (globalMatrix1D G)) (i : Fin (k + 1)) :
    IsUnit (C.localMat i) := by
  refine isUnit_of_mulVec_eq_zero fun u hu ↦ ?_
  obtain ⟨hLfwd, hRbwd⟩ := (C.localMat_mulVec_eq_zero_iff i u).mp hu
  obtain ⟨βL, hβL_i, hβL_0, hβL_int⟩ := (C.fwd_mat_mulVec_eq_zero_iff hglob i u).mp hLfwd
  obtain ⟨βR, hβR_i, hβR_last, hβR_int⟩ := (C.bwd_mat_mulVec_eq_zero_iff hglob i u).mp hRbwd
  let γ : Fin (k + 1) → Fin (2 * M) → ℝ := fun q ↦ if q ≤ i then βL q else βR q
  have hγL : ∀ q : Fin (k + 1), q ≤ i → γ q = βL q := fun q hq ↦ by simp [γ, hq]
  have hγR : ∀ q : Fin (k + 1), i ≤ q → γ q = βR q := fun q hq ↦ by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · simp only [γ, le_rfl, ↓reduceIte, hβL_i, hβR_i]
    · simp [γ, not_le_of_gt hlt]
  have hγ_sol : G.IsGlobalSolution 0 0 γ := by
    rw [G.isGlobalSolution_def]
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · rw [hγL 0 (Fin.zero_le i)]; exact hβL_0
    · by_cases hj : j.succ ≤ i
      · rw [hγL j.castSucc (j.castSucc_lt_succ.le.trans hj), hγL j.succ hj]
        exact hβL_int j hj
      · have hi_le : i ≤ j.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hj ⊢; omega
        rw [hγR j.castSucc hi_le, hγR j.succ (hi_le.trans j.castSucc_lt_succ.le)]
        exact hβR_int j hi_le
    · rw [hγR (Fin.last k) (Fin.le_last i)]; exact hβR_last
  have hγ0 := eq_zero_of_isGlobalSolution_zero_of_isUnit_globalMatrix1D hglob hγ_sol
  calc u = βL i := hβL_i.symm
    _ = γ i := (hγL i le_rfl).symm
    _ = 0 := by rw [hγ0]; rfl

/-- Exact Case I equivalence from global nonsingularity alone: whenever `globalMatrix1D G` is
nonsingular, solving the decoupled online PLU systems `(L_i U_i) α_i = P_i b_i` in parallel for
all cells `i` is equivalent to `G.IsGlobalSolution psiL psiR α`. -/
theorem plu_eq_iff_of_isUnit_global {G : Partition1D M k Q} (C : Offline1DCache G)
    (hglob : IsUnit (globalMatrix1D G)) (psiL psiR : Fin M → ℝ)
    (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (∀ i : Fin (k + 1),
      ((C.plu i).L * (C.plu i).U) *ᵥ α i = (C.plu i).P *ᵥ C.onlineRhs psiL psiR i) ↔
      G.IsGlobalSolution psiL psiR α := by
  constructor
  · intro hplu
    obtain ⟨α₀, hα₀, _⟩ := existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D hglob psiL psiR
    have hα_eq : α = α₀ := by
      ext i m
      have hloc_unit := C.isUnit_localMat_of_isUnit_globalMatrix hglob i
      have hdet : IsUnit (C.localMat i).det := (Matrix.isUnit_iff_isUnit_det _).mp hloc_unit
      have h1 : C.localMat i *ᵥ α i = C.onlineRhs psiL psiR i :=
        ((C.plu i).mulVec_eq_iff (α i) (C.onlineRhs psiL psiR i)).mpr (hplu i)
      have h2 : C.localMat i *ᵥ α₀ i = C.onlineRhs psiL psiR i :=
        ((C.plu i).mulVec_eq_iff (α₀ i) (C.onlineRhs psiL psiR i)).mpr
          (C.solvesGlobal_implies_plu hα₀ i)
      have hinv := congrArg (C.localMat i)⁻¹.mulVec (h1.trans h2.symm)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
      exact congrFun hinv m
    rwa [hα_eq]
  · intro hsol i
    exact C.solvesGlobal_implies_plu hsol i

/-- Unique solvability of the decoupled Case I online PLU systems whenever `globalMatrix1D G` is
nonsingular. -/
theorem existsUnique_plu_of_isUnit_global {G : Partition1D M k Q} (C : Offline1DCache G)
    (hglob : IsUnit (globalMatrix1D G)) (psiL psiR : Fin M → ℝ) :
    ∃! α : Fin (k + 1) → Fin (2 * M) → ℝ,
      ∀ i : Fin (k + 1),
        ((C.plu i).L * (C.plu i).U) *ᵥ α i = (C.plu i).P *ᵥ C.onlineRhs psiL psiR i := by
  simp_rw [C.plu_eq_iff_of_isUnit_global hglob psiL psiR]
  exact existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D hglob psiL psiR

/-- Unconditional Case I equivalence on physical partitions: under scattering consistency
`ε_i² σ_{a,i} ≤ σ_{T,i}`, unit quadrature weight sum `∑ ω_m = 1`, and mode linear independence,
solving the parallel online PLU systems `(L_i U_i) α_i = P_i b_i` is unconditionally equivalent to
`G.IsGlobalSolution psiL psiR α`. -/
theorem plu_eq_iff_of_physical {G : Partition1D M k Q} (C : Offline1DCache G)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (∀ i : Fin (k + 1),
      ((C.plu i).L * (C.plu i).U) *ᵥ α i = (C.plu i).P *ᵥ C.onlineRhs psiL psiR i) ↔
      G.IsGlobalSolution psiL psiR α :=
  C.plu_eq_iff_of_isUnit_global (isUnit_globalMatrix1D_of_physical G hscat hw hindep)
    psiL psiR α

end Offline1DCache

/-- Unconditional existence of a Case I `Offline1DCache G` for any `Partition1D M k Q`. -/
theorem exists_offline1DCache (G : Partition1D M k Q) : Nonempty (Offline1DCache G) := by
  obtain ⟨fwd⟩ := exists_forwardSweep1D G
  obtain ⟨bwd⟩ := exists_backwardSweep1D G
  exact ⟨⟨fwd, bwd, fun i ↦ Classical.choice (exists_pluFactor _)⟩⟩

end CaseI

/-! ### 5. Concrete Multi-Cell Heterogeneous Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Four grid nodes `0 < 1/4 < 3/4 < 1` partitioning `[0, 1]` into three non-uniform cells. -/
noncomputable def heterogeneous3CellNodes : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]

/-- Unfolding formula for `heterogeneous3CellNodes`. -/
theorem heterogeneous3CellNodes_def :
    heterogeneous3CellNodes = ![0, 1 / 4, 3 / 4, 1] := rfl

/-- Strict monotonicity of `heterogeneous3CellNodes`. -/
theorem strictMono_heterogeneous3CellNodes : StrictMono heterogeneous3CellNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [heterogeneous3CellNodes] at hij ⊢ <;> norm_num

/-- Three heterogeneous 1D cells on `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]` with discontinuous
optically thin-thick-thin rescaled mean free paths `ε = 1, 1/100, 1` and positive scattering and
absorption (`σ_T = 1`, `σ_a = 1/2`), modeling Section 5 Example 1 of `arXiv:2401.03147v1`. -/
noncomputable def heterogeneous3Cells : Fin 3 → Cell1D
  | ⟨0, _⟩ => ⟨0, 1 / 4, 1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | ⟨1, _⟩ =>
      ⟨1 / 4, 3 / 4, 1, 1 / 2, 1 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨3 / 4, 1, 1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Scattering consistency `ε_i² σ_{a,i} ≤ σ_{T,i}` on all three cells of `heterogeneous3Cells`. -/
theorem heterogeneous3Cells_scat (i : Fin 3) :
    (heterogeneous3Cells i).eps ^ 2 * (heterogeneous3Cells i).sigmaA ≤
      (heterogeneous3Cells i).sigmaT := by
  fin_cases i <;> norm_num [heterogeneous3Cells]

/-- Explicit 3-cell heterogeneous `Partition1D` on `[0, 1/4]`, `[1/4, 3/4]`, `[3/4, 1]` with
discontinuous rescaled mean free paths `ε = 1, 1/100, 1` and `2 * M`-ordinate Gauss–Legendre cell
bases (`1 ≤ M`). -/
noncomputable def heterogeneous3CellPartition1D {M : ℕ} (hM : 1 ≤ M) :
    Partition1D M 2 (gaussLegendre1D hM) where
  nodes := heterogeneous3CellNodes
  nodes_strictMono := strictMono_heterogeneous3CellNodes
  cells := heterogeneous3Cells
  cell_xL i := by fin_cases i <;> rfl
  cell_xR i := by fin_cases i <;> rfl
  basis i :=
    (exists_gaussLegendre1D_cellBasis hM (heterogeneous3Cells i)
      (heterogeneous3Cells_scat i)).choose

private lemma heterogeneous3CellPartition1D_modesLinearIndependent {M : ℕ} (hM : 1 ≤ M)
    (i : Fin 3) : ((heterogeneous3CellPartition1D hM).basis i).ModesLinearIndependent :=
  (exists_gaussLegendre1D_cellBasis hM (heterogeneous3Cells i)
    (heterogeneous3Cells_scat i)).choose_spec

/-- Joint intended-domain non-vacuity of the Case I fast solver on the 3-cell heterogeneous
thin-thick-thin partition `heterogeneous3CellPartition1D hM` (`ε = 1, 1/100, 1` across interfaces):
there exists an offline cache `C` for which `globalMatrix1D G` and every local matrix
`C.localMat i` are nonsingular, and for every inflow pair `(psiL, psiR)` there is a unique `α`
solving the parallel online PLU systems, coinciding with the unique global TFPM solution. -/
theorem heterogeneous3Cell_caseI_nonvacuous {M : ℕ} (hM : 1 ≤ M) :
    let G := heterogeneous3CellPartition1D hM
    (G.cells 0).eps ≠ (G.cells 1).eps ∧
    ∃ C : Offline1DCache G,
      IsUnit (globalMatrix1D G) ∧
      (∀ i : Fin 3, IsUnit (C.localMat i)) ∧
      ∀ psiL psiR : Fin M → ℝ,
        (∃! α : Fin 3 → Fin (2 * M) → ℝ,
          ∀ i : Fin 3, ((C.plu i).L * (C.plu i).U) *ᵥ α i =
            (C.plu i).P *ᵥ C.onlineRhs psiL psiR i) ∧
        ∀ α : Fin 3 → Fin (2 * M) → ℝ,
          (∀ i : Fin 3, ((C.plu i).L * (C.plu i).U) *ᵥ α i =
            (C.plu i).P *ᵥ C.onlineRhs psiL psiR i) ↔
            G.IsGlobalSolution psiL psiR α := by
  intro G
  have hdiscont : (G.cells 0).eps ≠ (G.cells 1).eps := by
    change (heterogeneous3Cells 0).eps ≠ (heterogeneous3Cells 1).eps
    norm_num [heterogeneous3Cells]
  have hglob : IsUnit (globalMatrix1D G) :=
    isUnit_globalMatrix1D_of_physical G heterogeneous3Cells_scat
      (gaussLegendre1D_sum_weights hM) (heterogeneous3CellPartition1D_modesLinearIndependent hM)
  obtain ⟨C⟩ := exists_offline1DCache G
  exact ⟨hdiscont, C, hglob, C.isUnit_localMat_of_isUnit_globalMatrix hglob, fun psiL psiR ↦
    ⟨C.existsUnique_plu_of_isUnit_global hglob psiL psiR,
      C.plu_eq_iff_of_isUnit_global hglob psiL psiR⟩⟩

end NonVacuityWitness

end Papers.arxiv_2401_03147
