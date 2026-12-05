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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2401_03147.Solver1DCaseI

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# 1D Complexity Bounds, Sub-Partition Transfer, and Case II Bidirectional Equivalence

Formalizes the 1D Remark 3.2 Householder QR flop-count identity and the Case II domain-decomposition
solver engine from Section 3.1–3.2 of `arXiv:2401.03147v1` (`main.tex`; the `\eqref{3.26}` assembled
reduced system lives in `Solver1DCaseIIMatrix.lean` and Remark 3.3–3.4 storage bounds / Example 1
live in `Example1D.lean`):

1. **1D Householder QR Flop-Count Identity** (`Remark 3.2`, `main.tex:662–664`):
   `householderRFlops`, `householderQFlops`, and `householderTotalFlops_1d` (`20 / 3 * M_paper^3`).
2. **Sub-partition & Bidirectional Subinterval Transfer**: contiguous sub-partitions
`Partition1D.subPartition`,
   parameter invariance `subPartition_invariant`, unconditional physical nonsingularity,
   `SubintervalTransfer1D` offline caches, and bidirectional boundary reconstruction lemmas.
3. **General `K`-Interval Case II Decomposition & Equivalence**:
   `CaseIIDecomp1D`, `ReducedOmegaCConditions`, `ExteriorPLUConditions`, exact bidirectional
   equivalence `caseII_online_iff_isGlobalSolution` / `caseII_online_iff_of_physical`, and
   unconditional unique solvability `existsUnique_caseII_of_physical`.

## Main declarations

- `Papers.arxiv_2401_03147.householderRFlops`, `householderQFlops`,
  `householderTotalFlops_1d`: Remark 3.2 Householder QR flop-count formulas.
- `Papers.arxiv_2401_03147.Partition1D.subPartition`,
  `isUnit_globalMatrix1D_subPartition_of_physical`, `subPartition_invariant`,
  `SubintervalTransfer1D`, `SubintervalTransfer1D.WOutL`, `SubintervalTransfer1D.HOutL`,
  `SubintervalTransfer1D.WOutR`, `SubintervalTransfer1D.HOutR`,
  `SubintervalTransfer1D.forward_transfer`, `SubintervalTransfer1D.backward_transfer`,
  `SubintervalTransfer1D.exterior_plu_recovery`, `SubintervalTransfer1D.forward_reconstruct`,
  `SubintervalTransfer1D.backward_reconstruct`, `exists_subintervalTransfer1D`.
- `Papers.arxiv_2401_03147.CaseIIDecomp1D`, `CaseIIDecomp1D.cEnd_mono`, `CaseIIDecomp1D.cEnd_le`,
  `CaseIIDecomp1D.LeftOmegaCCondition`, `CaseIIDecomp1D.RightOmegaCCondition`,
  `CaseIIDecomp1D.GapOmegaCCondition`, `CaseIIDecomp1D.ReducedOmegaCConditions`,
  `CaseIIDecomp1D.ExteriorPLUConditions`, `CaseIIDecomp1D.caseII_online_iff_isGlobalSolution`,
  `CaseIIDecomp1D.caseII_online_iff_of_physical`,
  `CaseIIDecomp1D.existsUnique_caseII_of_physical`, `exists_caseIIDecomp1D`.

## Source correspondence

- Section 3.1 Remark 3.2 (`main.tex:662–664`): `householderRFlops`, `householderQFlops`,
  `householderTotalFlops_1d`.
- Section 3.2 Case II (`\label{DII}`, `main.tex:749–888`): `Partition1D.subPartition`,
  `SubintervalTransfer1D`,
  `CaseIIDecomp1D`, `CaseIIDecomp1D.ReducedOmegaCConditions`,
  `CaseIIDecomp1D.ExteriorPLUConditions`, `CaseIIDecomp1D.caseII_online_iff_isGlobalSolution`,
  `CaseIIDecomp1D.existsUnique_caseII_of_physical`.

## Formalization Notes

None (index typos in the general `K`-interval summary `main.tex:857–881` and Remark 3.4 storage
`\frac KM^2` at `main.tex:891` are documented in `Solver1DCaseIIMatrix.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix

/-! ### 1. 1D Householder QR Complexity Identity (Remark 3.2) -/

section Complexity

/-- Householder QR `R`-factorization flop count `2 m n² - (2 / 3) n³` (`Remark 3.2`). -/
noncomputable def householderRFlops (m n : ℝ) : ℝ := 2 * m * n ^ 2 - (2 / 3) * n ^ 3

/-- Definitional unfolding of `householderRFlops`. -/
theorem householderRFlops_def (m n : ℝ) :
    householderRFlops m n = 2 * m * n ^ 2 - (2 / 3) * n ^ 3 := rfl

/-- Householder orthogonal factor `Q` flop count `4 m² n - 4 m n² + (4 / 3) n³` (`Remark 3.2`). -/
noncomputable def householderQFlops (m n : ℝ) : ℝ :=
  4 * m ^ 2 * n - 4 * m * n ^ 2 + (4 / 3) * n ^ 3

/-- Definitional unfolding of `householderQFlops`. -/
theorem householderQFlops_def (m n : ℝ) :
    householderQFlops m n = 4 * m ^ 2 * n - 4 * m * n ^ 2 + (4 / 3) * n ^ 3 := rfl

/-- Total Householder QR flop count `(20 / 3) M_paper³` for `(3 M_paper / 2) × M_paper`
(`Remark 3.2`, `main.tex:662–664`). -/
theorem householderTotalFlops_1d (M_paper : ℝ) :
    householderRFlops (3 * M_paper / 2) M_paper + householderQFlops (3 * M_paper / 2) M_paper =
      (20 / 3) * M_paper ^ 3 := by
  rw [householderRFlops_def, householderQFlops_def]; ring

end Complexity

/-! ### 2. Sub-Partition Invariance and Bidirectional Subinterval Transfer (Section 3.2) -/

section SubintervalTransfer

variable {M k : ℕ} {Q : Quad1D M}

/-- Contiguous fixed-parameter sub-partition of `m + 1` cells `[a, a + m]` inside `G`. -/
def Partition1D.subPartition (G : Partition1D M k Q) (a m : ℕ) (ham : a + m ≤ k) :
    Partition1D M m Q where
  nodes j := G.nodes ⟨a + j.val, by omega⟩
  nodes_strictMono j₁ j₂ hj := G.nodes_strictMono (by
    change a + j₁.val < a + j₂.val; exact Nat.add_lt_add_left (Fin.lt_def.mp hj) a)
  cells i := G.cells ⟨a + i.val, by omega⟩
  cell_xL i := G.cell_xL ⟨a + i.val, by omega⟩
  cell_xR i := G.cell_xR ⟨a + i.val, by omega⟩
  basis i := G.basis ⟨a + i.val, by omega⟩

private lemma subPartition_interface_congr {G : Partition1D M k Q}
    (α : Fin (k + 1) → Fin (2 * M) → ℝ)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < k) (hi₂ : i₁ + 1 = i₂)
    (h1 : i₁ < k + 1) (h2 : i₂ < k + 2) (h3 : i₂ < k + 1) :
    (G.basis ⟨i₁, h1⟩).matrixAt (G.nodes ⟨i₂, h2⟩) *ᵥ α ⟨i₁, h1⟩ =
      (G.basis ⟨i₂, h3⟩).matrixAt (G.nodes ⟨i₂, h2⟩) *ᵥ α ⟨i₂, h3⟩ := by
  subst hi₂; simpa using hInt ⟨i₁, hi₁⟩

private lemma subPartition_interface_sub {G : Partition1D M k Q} {a m : ℕ} (ham : a + m ≤ k)
    (α : Fin (k + 1) → Fin (2 * M) → ℝ)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ)
    (j : Fin m) :
    ((G.subPartition a m ham).basis j.castSucc).matrixAt
        ((G.subPartition a m ham).nodes j.castSucc.succ) *ᵥ α ⟨a + j.castSucc.val, by omega⟩ =
      ((G.subPartition a m ham).basis j.succ).matrixAt
        ((G.subPartition a m ham).nodes j.succ.castSucc) *ᵥ α ⟨a + j.succ.val, by omega⟩ :=
  subPartition_interface_congr α hInt (i₁ := a + j.val) (i₂ := a + j.val + 1) (by omega) rfl _ _ _

private lemma botMatrixAt_mulVec_congr {G : Partition1D M k Q} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    {i₀ i₁ i₂ : Fin (k + 1)} {n₁ n₂ : Fin (k + 2)} (h0 : i₀ = i₂) (hi : i₁ = i₂) (hn : n₁ = n₂) :
    (G.basis i₁).botMatrixAt (G.nodes n₁) *ᵥ α i₀ =
      (G.basis i₂).botMatrixAt (G.nodes n₂) *ᵥ α i₂ := by subst h0 hi hn; rfl

private lemma topMatrixAt_mulVec_congr {G : Partition1D M k Q} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    {i₀ i₁ i₂ : Fin (k + 1)} {n₁ n₂ : Fin (k + 2)} (h0 : i₀ = i₂) (hi : i₁ = i₂) (hn : n₁ = n₂) :
    (G.basis i₁).topMatrixAt (G.nodes n₁) *ᵥ α i₀ =
      (G.basis i₂).topMatrixAt (G.nodes n₂) *ᵥ α i₂ := by subst h0 hi hn; rfl

private lemma matAt_mulVec_congr {G : Partition1D M k Q} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    {i₁ i₂ i₃ i₄ : Fin (k + 1)} {n₁ n₂ : Fin (k + 2)} (hi : i₁ = i₂) (hn : n₁ = n₂)
    (hα : i₃ = i₄) :
    (G.basis i₁).matrixAt (G.nodes n₁) *ᵥ α i₃ =
      (G.basis i₂).matrixAt (G.nodes n₂) *ᵥ α i₄ := by subst hi hn hα; rfl

private lemma subPartition_leftBdy_mulVec (G : Partition1D M k Q) {a m : ℕ} {ham : a + m ≤ k}
    {α : Fin (k + 1) → Fin (2 * M) → ℝ} {i₀ i : Fin (k + 1)} {n : Fin (k + 2)}
    (hi₀ : i₀.val = a) (hi : i.val = a) (hn : n.val = a) :
    (G.subPartition a m ham).leftBdyBlock *ᵥ α i₀ = (G.basis i).botMatrixAt (G.nodes n) *ᵥ α i :=
  G.subPartition a m ham |>.leftBdyBlock_def ▸
    botMatrixAt_mulVec_congr (Fin.ext (hi₀.trans hi.symm)) (Fin.ext (by simp [hi]))
      (Fin.ext (by simp [hn]))

private lemma subPartition_rightBdy_mulVec (G : Partition1D M k Q) {a m : ℕ} {ham : a + m ≤ k}
    {α : Fin (k + 1) → Fin (2 * M) → ℝ} {i₀ i : Fin (k + 1)} {n : Fin (k + 2)}
    (hi₀ : i₀.val = a + m) (hi : i.val = a + m) (hn : n.val = a + m + 1) :
    (G.subPartition a m ham).rightBdyBlock *ᵥ α i₀ =
      (G.basis i).topMatrixAt (G.nodes n) *ᵥ α i :=
  G.subPartition a m ham |>.rightBdyBlock_def ▸
    topMatrixAt_mulVec_congr (Fin.ext (hi₀.trans hi.symm)) (Fin.ext (by simp [hi]))
      (Fin.ext (by simp [hn]; omega))

/-- Physical well-posedness inheritance on sub-partitions `[a, a + m]`. -/
theorem isUnit_globalMatrix1D_subPartition_of_physical (G : Partition1D M k Q) (a m : ℕ)
    (ham : a + m ≤ k)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m' : Fin (2 * M), Q.omega m' = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent) :
    IsUnit (globalMatrix1D (G.subPartition a m ham)) :=
  isUnit_globalMatrix1D_of_physical (G.subPartition a m ham)
    (fun i ↦ hscat ⟨a + i.val, by omega⟩) hw (fun i ↦ hindep ⟨a + i.val, by omega⟩)

/-- Offline parameter invariance (`main.tex:785–786, 849`): partitions sharing `nodes` and agreeing
on `cells` and `basis` on `[a, a + m]` yield identical sub-partitions. -/
theorem subPartition_invariant {G₁ G₂ : Partition1D M k Q} (a m : ℕ) (ham : a + m ≤ k)
    (hnodes : G₁.nodes = G₂.nodes)
    (hcells : ∀ i : Fin (m + 1), G₁.cells ⟨a + i.val, by omega⟩ = G₂.cells ⟨a + i.val, by omega⟩)
    (hbasis : ∀ i : Fin (m + 1), HEq (G₁.basis ⟨a + i.val, by omega⟩)
      (G₂.basis ⟨a + i.val, by omega⟩)) :
    G₁.subPartition a m ham = G₂.subPartition a m ham := by
  have hn : (G₁.subPartition a m ham).nodes = (G₂.subPartition a m ham).nodes :=
    funext fun j ↦ congrFun hnodes ⟨a + j.val, by omega⟩
  have hc : (G₁.subPartition a m ham).cells = (G₂.subPartition a m ham).cells :=
    funext fun i ↦ hcells i
  have hb : HEq (G₁.subPartition a m ham).basis (G₂.subPartition a m ham).basis := by
    refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
    obtain rfl : i₁ = i₂ := eq_of_heq hi
    exact hbasis i₁
  cases hG₁ : G₁.subPartition a m ham; cases hG₂ : G₂.subPartition a m ham
  rw [hG₁, hG₂] at hn hc hb; cases hn; cases hc; cases eq_of_heq hb; rfl

/-- Offline QR + PLU reduction of a fixed complement interval `[a, a + m]` (`\eqref{bc1l}`,
`\eqref{1dicnew}`, `\eqref{ic2l}`, `\eqref{ic2r}`). -/
structure SubintervalTransfer1D (G : Partition1D M k Q) (a m : ℕ) (ham : a + m ≤ k) where
  /-- Interior Case I offline cache on `[a, a + m]`. -/
  cache : Offline1DCache (G.subPartition a m ham)
  /-- Final forward QR elimination step at node `x_{a + m + 1}` when `a + m < k`. -/
  qrOutR : a + m < k → TwoBlockQRElim (((G.subPartition a m ham).basis (Fin.last m)).matrixAt
    ((G.subPartition a m ham).nodes (Fin.last (m + 1)))) (cache.fwd.mat (Fin.last m))
  /-- Final backward QR elimination step at node `x_a` when `0 < a`. -/
  qrOutL : 0 < a → TwoBlockQRElim
    (((G.subPartition a m ham).basis 0).matrixAt ((G.subPartition a m ham).nodes 0))
    (cache.bwd.mat 0)

namespace SubintervalTransfer1D

/-- Offline forward interface matrix `W_{out}^l` (`\eqref{bc1l}`, `\eqref{ic2l}`). -/
noncomputable def WOutL {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (h : a + m < k) :
    Matrix (Fin M) (Fin (2 * M)) ℝ := (T.qrOutR h).W

/-- Offline forward RHS transfer matrix `\hat H^l` (`\eqref{bc1l}`, `\eqref{ic2l}`). -/
noncomputable def HOutL {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (h : a + m < k) :
    Matrix (Fin M) (Fin M) ℝ := -(T.qrOutR h).Z * T.cache.fwd.HPrefix (Fin.last m)

/-- Offline backward interface matrix `W_{out}^r` (`\eqref{ic2r}`). -/
noncomputable def WOutR {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (h : 0 < a) :
    Matrix (Fin M) (Fin (2 * M)) ℝ := (T.qrOutL h).W

/-- Offline backward RHS transfer matrix `\hat H^r` (`\eqref{ic2r}`). -/
noncomputable def HOutR {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (h : 0 < a) :
    Matrix (Fin M) (Fin M) ℝ := -(T.qrOutL h).Z * T.cache.bwd.HSuffix 0

/-- Forward transfer across `[a, a + m]` (`\eqref{bc1l}` / `\eqref{ic2l}`). -/
theorem forward_transfer {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (h : a + m < k)
    {psiInL : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hInL : (G.subPartition a m ham).leftBdyBlock *ᵥ α ⟨a, by omega⟩ = psiInL)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) :
    (T.WOutL h * (G.basis ⟨a + m + 1, by omega⟩).matrixAt (G.nodes ⟨a + m + 1, by omega⟩)) *ᵥ
      α ⟨a + m + 1, by omega⟩ = T.HOutL h *ᵥ psiInL := by
  let sub := G.subPartition a m ham
  let αsub : Fin (m + 1) → Fin (2 * M) → ℝ := fun i ↦ α ⟨a + i.val, by omega⟩
  have hLsub : sub.leftBdyBlock *ᵥ αsub 0 = psiInL := by simpa [αsub, sub] using hInL
  have hlast := T.cache.fwd.mulVec_eq hLsub (subPartition_interface_sub ham α hInt) (Fin.last m)
  have hstep := subPartition_interface_congr α hInt (i₁ := a + m) (i₂ := a + m + 1) h rfl
    (by omega) (by omega) (by omega)
  have helim := (T.qrOutR h).elim_eq (le_refl (2 * M)) hstep hlast
  rw [WOutL, helim, T.cache.fwd.rhs_eq_HPrefix_mulVec psiInL (Fin.last m), HOutL,
    Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- Backward transfer across `[a, a + m]` (`\eqref{ic2r}`). -/
theorem backward_transfer {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (h : 0 < a)
    {psiInR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hInR : (G.subPartition a m ham).rightBdyBlock *ᵥ α ⟨a + m, by omega⟩ = psiInR)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) :
    (T.WOutR h * (G.basis ⟨a - 1, by omega⟩).matrixAt (G.nodes ⟨a, by omega⟩)) *ᵥ
      α ⟨a - 1, by omega⟩ = T.HOutR h *ᵥ psiInR := by
  let sub := G.subPartition a m ham
  let αsub : Fin (m + 1) → Fin (2 * M) → ℝ := fun i ↦ α ⟨a + i.val, by omega⟩
  have hRsub : sub.rightBdyBlock *ᵥ αsub (Fin.last m) = psiInR := by simpa [αsub, sub] using hInR
  have h0 := T.cache.bwd.mulVec_eq hRsub (subPartition_interface_sub ham α hInt) 0
  have hstep := (subPartition_interface_congr α hInt (i₁ := a - 1) (i₂ := a) (by omega)
    (by omega) (by omega) (by omega) (by omega)).symm
  have helim := (T.qrOutL h).elim_eq (le_refl (2 * M)) hstep h0
  rw [WOutR, helim, T.cache.bwd.rhs_eq_HSuffix_mulVec psiInR 0, HOutR,
    Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

/-- Online exterior Case I PLU recovery on `[a, a + m]` (`main.tex:871–884`). -/
theorem exterior_plu_recovery {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) {psiInL psiR : Fin M → ℝ}
    {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hInL : (G.subPartition a m ham).leftBdyBlock *ᵥ α ⟨a, by omega⟩ = psiInL)
    (hInR : (G.subPartition a m ham).rightBdyBlock *ᵥ α ⟨a + m, by omega⟩ = psiR)
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ)
    (i : Fin (m + 1)) :
    ((T.cache.plu i).L * (T.cache.plu i).U) *ᵥ α ⟨a + i.val, by omega⟩ =
      (T.cache.plu i).P *ᵥ T.cache.onlineRhs psiInL psiR i := by
  let sub := G.subPartition a m ham
  have hsol : sub.IsGlobalSolution psiInL psiR (fun idx ↦ α ⟨a + idx.val, by omega⟩) := by
    rw [sub.isGlobalSolution_def]
    exact ⟨by simpa [sub] using hInL, subPartition_interface_sub ham α hInt,
      by simpa [sub] using hInR⟩
  exact T.cache.solvesGlobal_implies_plu hsol i

private lemma eq_of_localMat_mulVec_eq {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    (idx : Fin (m + 1)) {u v : Fin (2 * M) → ℝ}
    (h : T.cache.localMat idx *ᵥ u = T.cache.localMat idx *ᵥ v) : u = v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (T.cache.isUnit_localMat_of_isUnit_globalMatrix hunit idx)
  have hinv := congrArg (T.cache.localMat idx)⁻¹.mulVec h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec, Matrix.one_mulVec] at hinv

private lemma ker_last_matrixAt_fwd {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    (u : Fin (2 * M) → ℝ)
    (hA : ((G.subPartition a m ham).basis (Fin.last m)).matrixAt
      ((G.subPartition a m ham).nodes (Fin.last (m + 1))) *ᵥ u = 0)
    (hF : T.cache.fwd.mat (Fin.last m) *ᵥ u = 0) : u = 0 := by
  let sub := G.subPartition a m ham
  have hB : T.cache.bwd.mat (Fin.last m) *ᵥ u = 0 := by
    rw [T.cache.bwd.mat_last, sub.rightBdyBlock_def]
    have hA0 : (sub.basis (Fin.last m)).matrixAt (sub.nodes (Fin.last (m + 1))) *ᵥ u =
        (sub.basis (Fin.last m)).matrixAt (sub.nodes (Fin.last (m + 1))) *ᵥ 0 :=
      hA.trans (Matrix.mulVec_zero _).symm
    exact (((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ u 0).mp hA0).1).trans (Matrix.mulVec_zero _)
  exact eq_of_localMat_mulVec_eq T hunit (Fin.last m)
    (((T.cache.localMat_mulVec_eq_zero_iff (Fin.last m) u).mpr ⟨hF, hB⟩).trans
      (Matrix.mulVec_zero _).symm)

private lemma ker_zero_matrixAt_bwd {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    (u : Fin (2 * M) → ℝ)
    (hA : ((G.subPartition a m ham).basis 0).matrixAt ((G.subPartition a m ham).nodes 0) *ᵥ u = 0)
    (hB : T.cache.bwd.mat 0 *ᵥ u = 0) : u = 0 := by
  let sub := G.subPartition a m ham
  have hF : T.cache.fwd.mat 0 *ᵥ u = 0 := by
    rw [T.cache.fwd.mat_zero, sub.leftBdyBlock_def]
    have hA0 : (sub.basis 0).matrixAt (sub.nodes 0) *ᵥ u =
        (sub.basis 0).matrixAt (sub.nodes 0) *ᵥ 0 := hA.trans (Matrix.mulVec_zero _).symm
    exact (((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ u 0).mp hA0).2).trans
      (Matrix.mulVec_zero _)
  exact eq_of_localMat_mulVec_eq T hunit 0
    (((T.cache.localMat_mulVec_eq_zero_iff 0 u).mpr ⟨hF, hB⟩).trans (Matrix.mulVec_zero _).symm)

/-- Bidirectional forward reconstruction: under nonsingular
`globalMatrix1D (G.subPartition a m ham)`, the online PLU systems plus
`WOutL * A_{a+m+1}(x_{a+m+1}) α_{a+m+1} = HOutL *ᵥ psiInL` force full `2 * M`-row interface
continuity at `x_{a + m + 1}`. -/
theorem forward_reconstruct {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hR : a + m < k)
    (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    {psiInL : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hplu : ∀ j : Fin (m + 1),
      ((T.cache.plu j).L * (T.cache.plu j).U) *ᵥ α ⟨a + j.val, by omega⟩ =
        (T.cache.plu j).P *ᵥ T.cache.onlineRhs psiInL
          ((G.basis ⟨a + m + 1, by omega⟩).topMatrixAt (G.nodes ⟨a + m + 1, by omega⟩) *ᵥ
            α ⟨a + m + 1, by omega⟩) j)
    (hred : (T.WOutL hR * (G.basis ⟨a + m + 1, by omega⟩).matrixAt
        (G.nodes ⟨a + m + 1, by omega⟩)) *ᵥ α ⟨a + m + 1, by omega⟩ = T.HOutL hR *ᵥ psiInL) :
    ((G.subPartition a m ham).basis (Fin.last m)).matrixAt
        ((G.subPartition a m ham).nodes (Fin.last (m + 1))) *ᵥ α ⟨a + m, by omega⟩ =
      (G.basis ⟨a + m + 1, by omega⟩).matrixAt (G.nodes ⟨a + m + 1, by omega⟩) *ᵥ
        α ⟨a + m + 1, by omega⟩ := by
  let sub := G.subPartition a m ham
  let psiInR := (G.basis ⟨a + m + 1, by omega⟩).topMatrixAt
    (G.nodes ⟨a + m + 1, by omega⟩) *ᵥ α ⟨a + m + 1, by omega⟩
  have hloc := ((T.cache.plu (Fin.last m)).mulVec_eq_iff _ _).mpr (hplu (Fin.last m))
  have hqr_rhs : ((T.qrOutR hR).W * (G.basis ⟨a + m + 1, by omega⟩).matrixAt
      (G.nodes ⟨a + m + 1, by omega⟩)) *ᵥ α ⟨a + m + 1, by omega⟩ =
      -((T.qrOutR hR).Z *ᵥ T.cache.fwd.rhs psiInL (Fin.last m)) := by
    rw [← WOutL, hred, T.cache.fwd.rhs_eq_HPrefix_mulVec, HOutL,
      Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  obtain ⟨u, huA, huF⟩ := ((T.qrOutR hR).elim_iff (T.ker_last_matrixAt_fwd hunit)
    ((G.basis ⟨a + m + 1, by omega⟩).matrixAt (G.nodes ⟨a + m + 1, by omega⟩))
    (α ⟨a + m + 1, by omega⟩) (T.cache.fwd.rhs psiInL (Fin.last m))).mpr hqr_rhs
  have huB : T.cache.bwd.mat (Fin.last m) *ᵥ u = T.cache.bwd.rhs psiInR (Fin.last m) := by
    rw [T.cache.bwd.mat_last, T.cache.bwd.rhs_last, sub.rightBdyBlock_def]
    exact ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ u _).mp huA).1
  have hu_eq : u = α ⟨a + m, by omega⟩ := eq_of_localMat_mulVec_eq T hunit (Fin.last m)
    (((T.cache.localMat_mulVec_eq_onlineRhs_iff psiInL psiInR (Fin.last m) u).mpr
      ⟨huF, huB⟩).trans hloc.symm)
  rwa [← hu_eq]

/-- Bidirectional backward reconstruction: symmetric dual of `forward_reconstruct` at `x_a`. -/
theorem backward_reconstruct {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hL : 0 < a)
    (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    {psiInR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hplu : ∀ j : Fin (m + 1),
      ((T.cache.plu j).L * (T.cache.plu j).U) *ᵥ α ⟨a + j.val, by omega⟩ =
        (T.cache.plu j).P *ᵥ T.cache.onlineRhs
          ((G.basis ⟨a - 1, by omega⟩).botMatrixAt (G.nodes ⟨a, by omega⟩) *ᵥ
            α ⟨a - 1, by omega⟩) psiInR j)
    (hred : (T.WOutR hL * (G.basis ⟨a - 1, by omega⟩).matrixAt (G.nodes ⟨a, by omega⟩)) *ᵥ
        α ⟨a - 1, by omega⟩ = T.HOutR hL *ᵥ psiInR) :
    ((G.subPartition a m ham).basis 0).matrixAt ((G.subPartition a m ham).nodes 0) *ᵥ
        α ⟨a, by omega⟩ =
      (G.basis ⟨a - 1, by omega⟩).matrixAt (G.nodes ⟨a, by omega⟩) *ᵥ α ⟨a - 1, by omega⟩ := by
  let sub := G.subPartition a m ham
  let psiInL := (G.basis ⟨a - 1, by omega⟩).botMatrixAt (G.nodes ⟨a, by omega⟩) *ᵥ
    α ⟨a - 1, by omega⟩
  have hloc : T.cache.localMat 0 *ᵥ α ⟨a, by omega⟩ = T.cache.onlineRhs psiInL psiInR 0 := by
    have hp := ((T.cache.plu 0).mulVec_eq_iff (α ⟨a + 0, by omega⟩)
      (T.cache.onlineRhs psiInL psiInR 0)).mpr (hplu 0)
    rwa [← T.cache.localMat_def] at hp
  have hqr_rhs : ((T.qrOutL hL).W * (G.basis ⟨a - 1, by omega⟩).matrixAt
      (G.nodes ⟨a, by omega⟩)) *ᵥ α ⟨a - 1, by omega⟩ =
      -((T.qrOutL hL).Z *ᵥ T.cache.bwd.rhs psiInR 0) := by
    rw [← WOutR, hred, T.cache.bwd.rhs_eq_HSuffix_mulVec, HOutR,
      Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  obtain ⟨u, huA, huB⟩ := ((T.qrOutL hL).elim_iff (T.ker_zero_matrixAt_bwd hunit)
    ((G.basis ⟨a - 1, by omega⟩).matrixAt (G.nodes ⟨a, by omega⟩))
    (α ⟨a - 1, by omega⟩) (T.cache.bwd.rhs psiInR 0)).mpr hqr_rhs
  have huF : T.cache.fwd.mat 0 *ᵥ u = T.cache.fwd.rhs psiInL 0 := by
    rw [T.cache.fwd.mat_zero, T.cache.fwd.rhs_zero, sub.leftBdyBlock_def]
    exact ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ u _).mp huA).2
  have hu_eq := eq_of_localMat_mulVec_eq T hunit 0
    (((T.cache.localMat_mulVec_eq_onlineRhs_iff psiInL psiInR 0 u).mpr ⟨huF, huB⟩).trans hloc.symm)
  rwa [← hu_eq]

end SubintervalTransfer1D

/-- Unconditional existence of `SubintervalTransfer1D G a m ham`. -/
theorem exists_subintervalTransfer1D (G : Partition1D M k Q) (a m : ℕ) (ham : a + m ≤ k) :
    Nonempty (SubintervalTransfer1D G a m ham) := by
  obtain ⟨cache⟩ := exists_offline1DCache (G.subPartition a m ham)
  exact ⟨⟨cache,
    fun _ ↦ Classical.choice (exists_twoBlockQRElim _ _),
    fun _ ↦ Classical.choice (exists_twoBlockQRElim _ _)⟩⟩

end SubintervalTransfer

/-! ### 3. General `K`-Interval Case II Decomposition and Bidirectional Equivalence -/

section CaseII

variable {M k : ℕ} {Q : Quad1D M}

private lemma monotone_cEnd_aux {K : ℕ} (cStart cEnd : Fin (K + 1) → ℕ)
    (hle : ∀ p, cStart p ≤ cEnd p) (hgap : ∀ p : Fin K, cEnd p.castSucc + 1 < cStart p.succ)
    {p q : Fin (K + 1)} (hpq : p ≤ q) : cEnd p ≤ cEnd q := by
  induction q using Fin.inductionOn with
  | zero => obtain rfl : p = 0 := Fin.ext (Nat.le_zero.mp hpq); exact le_rfl
  | succ q ih =>
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · have := ih (Fin.le_castSucc_iff.mpr hlt); have := hgap q; have := hle q.succ; omega

/-- General `(K + 1)`-interval Case II decomposition (`main.tex:835–888`) on `G : Partition1D M k Q`
with perturbed cell intervals `[cStart p, cEnd p]` (`p : Fin (K + 1)`). -/
structure CaseIIDecomp1D (G : Partition1D M k Q) (K : ℕ) where
  /-- First cell index of each perturbed interval `p : Fin (K + 1)`. -/
  cStart : Fin (K + 1) → ℕ
  /-- Last cell index of each perturbed interval `p : Fin (K + 1)`. -/
  cEnd : Fin (K + 1) → ℕ
  /-- Nonemptiness of each perturbed interval (`cStart p ≤ cEnd p`). -/
  cStart_le_cEnd : ∀ p, cStart p ≤ cEnd p
  /-- Strict gap of at least one fixed cell between consecutive perturbed intervals. -/
  gap_gt_one : ∀ p : Fin K, cEnd p.castSucc + 1 < cStart p.succ
  /-- Bound within `G` (`cEnd (Fin.last K) ≤ k`). -/
  cEnd_last_le : cEnd (Fin.last K) ≤ k
  /-- Offline transfer cache on `[0, cStart 0 - 1]` when `0 < cStart 0`. -/
  leftTransfer : (h : 0 < cStart 0) → SubintervalTransfer1D G 0 (cStart 0 - 1) (by
    have := cStart_le_cEnd 0
    have := monotone_cEnd_aux cStart cEnd cStart_le_cEnd gap_gt_one (Fin.zero_le (Fin.last K))
    omega)
  /-- Offline transfer caches on `[cEnd p + 1, cStart (p+1) - 1]`. -/
  gapTransfer : ∀ p : Fin K,
    SubintervalTransfer1D G (cEnd p.castSucc + 1) (cStart p.succ - cEnd p.castSucc - 2) (by
      have := gap_gt_one p; have := cStart_le_cEnd p.succ
      have := monotone_cEnd_aux cStart cEnd cStart_le_cEnd gap_gt_one (Fin.le_last p.succ)
      omega)
  /-- Offline transfer cache on `[cEnd (Fin.last K) + 1, k]` when `cEnd (Fin.last K) < k`. -/
  rightTransfer : (h : cEnd (Fin.last K) < k) →
    SubintervalTransfer1D G (cEnd (Fin.last K) + 1) (k - cEnd (Fin.last K) - 1) (by omega)

namespace CaseIIDecomp1D

/-- Monotonicity of `cEnd` across `Ω_C` intervals. -/
theorem cEnd_mono {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    {p q : Fin (K + 1)} (hpq : p ≤ q) : D.cEnd p ≤ D.cEnd q :=
  monotone_cEnd_aux D.cStart D.cEnd D.cStart_le_cEnd D.gap_gt_one hpq

/-- Bound `cEnd p ≤ k` for every perturbed interval `p : Fin (K + 1)`. -/
theorem cEnd_le {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K) (p : Fin (K + 1)) :
    D.cEnd p ≤ k := (D.cEnd_mono (Fin.le_last p)).trans D.cEnd_last_le

/-- Left-boundary condition of `Ω_C` (`\eqref{bc1l}`). -/
def LeftOmegaCCondition {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiL : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) : Prop :=
  if h0 : 0 < D.cStart 0 then
    have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
    ((D.leftTransfer h0).WOutL (by omega) *
      (G.basis ⟨D.cStart 0, by omega⟩).matrixAt (G.nodes ⟨D.cStart 0, by omega⟩)) *ᵥ
        α ⟨D.cStart 0, by omega⟩ = (D.leftTransfer h0).HOutL (by omega) *ᵥ psiL
  else G.leftBdyBlock *ᵥ α 0 = psiL

/-- Right-boundary condition of `Ω_C` at `cEnd (Fin.last K)`. -/
def RightOmegaCCondition {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) : Prop :=
  if hk : D.cEnd (Fin.last K) < k then
    ((D.rightTransfer hk).WOutR (by omega) *
      (G.basis ⟨D.cEnd (Fin.last K), by omega⟩).matrixAt
        (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩)) *ᵥ
        α ⟨D.cEnd (Fin.last K), by omega⟩ = (D.rightTransfer hk).HOutR (by omega) *ᵥ psiR
  else G.rightBdyBlock *ᵥ α (Fin.last k) = psiR

/-- Paired gap-coupling interface conditions (`\eqref{ic2r}`, `\eqref{ic2l}`) across gap `p`. -/
def GapOmegaCCondition {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (p : Fin K) (α : Fin (k + 1) → Fin (2 * M) → ℝ) : Prop :=
  let aL := D.cEnd p.castSucc; let aR := D.cStart p.succ
  have hgap := D.gap_gt_one p
  have haL : aL < k := by have := D.cEnd_le p.succ; have := D.cStart_le_cEnd p.succ; omega
  have haR : aR ≤ k := (D.cStart_le_cEnd p.succ).trans (D.cEnd_le p.succ)
  let T := D.gapTransfer p
  (T.WOutR (by omega) * (G.basis ⟨aL, by omega⟩).matrixAt (G.nodes ⟨aL + 1, by omega⟩)) *ᵥ
      α ⟨aL, by omega⟩ =
    T.HOutR (by omega) *ᵥ
      ((G.basis ⟨aR, by omega⟩).topMatrixAt (G.nodes ⟨aR, by omega⟩) *ᵥ α ⟨aR, by omega⟩) ∧
  (T.WOutL (by omega) * (G.basis ⟨aR, by omega⟩).matrixAt (G.nodes ⟨aR, by omega⟩)) *ᵥ
      α ⟨aR, by omega⟩ =
    T.HOutL (by omega) *ᵥ
      ((G.basis ⟨aL, by omega⟩).botMatrixAt (G.nodes ⟨aL + 1, by omega⟩) *ᵥ α ⟨aL, by omega⟩)

/-- Reduced `Ω_C` linear conditions (`\eqref{bc1l}`, `\eqref{ic2l}`, `\eqref{ic2r}`,
`\eqref{3.26}`). -/
def ReducedOmegaCConditions {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) : Prop :=
  D.LeftOmegaCCondition psiL α ∧
  (∀ p : Fin (K + 1), ∀ j : Fin k, D.cStart p ≤ j.val → j.val < D.cEnd p →
    (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) ∧
  (∀ p : Fin K, D.GapOmegaCCondition p α) ∧ D.RightOmegaCCondition psiR α

/-- Online exterior PLU systems (`main.tex:871–885`) on the left exterior, interior fixed gaps, and
right exterior sub-partitions. -/
def ExteriorPLUConditions {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) : Prop :=
  (∀ h0 : 0 < D.cStart 0, ∀ j : Fin (D.cStart 0 - 1 + 1),
    have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
    (((D.leftTransfer h0).cache.plu j).L * ((D.leftTransfer h0).cache.plu j).U) *ᵥ
      α ⟨j.val, by omega⟩ =
      ((D.leftTransfer h0).cache.plu j).P *ᵥ (D.leftTransfer h0).cache.onlineRhs psiL
        ((G.basis ⟨D.cStart 0, by omega⟩).topMatrixAt (G.nodes ⟨D.cStart 0, by omega⟩) *ᵥ
          α ⟨D.cStart 0, by omega⟩) j) ∧
  (∀ p : Fin K, ∀ j : Fin (D.cStart p.succ - D.cEnd p.castSucc - 2 + 1),
    have hgap := D.gap_gt_one p; have hce := D.cEnd_le p.succ
    have hcs := D.cStart_le_cEnd p.succ
    (((D.gapTransfer p).cache.plu j).L * ((D.gapTransfer p).cache.plu j).U) *ᵥ
      α ⟨D.cEnd p.castSucc + 1 + j.val, by omega⟩ =
      ((D.gapTransfer p).cache.plu j).P *ᵥ (D.gapTransfer p).cache.onlineRhs
        ((G.basis ⟨D.cEnd p.castSucc, by omega⟩).botMatrixAt
          (G.nodes ⟨D.cEnd p.castSucc + 1, by omega⟩) *ᵥ α ⟨D.cEnd p.castSucc, by omega⟩)
        ((G.basis ⟨D.cStart p.succ, by omega⟩).topMatrixAt
          (G.nodes ⟨D.cStart p.succ, by omega⟩) *ᵥ α ⟨D.cStart p.succ, by omega⟩) j) ∧
  (∀ hk : D.cEnd (Fin.last K) < k, ∀ j : Fin (k - D.cEnd (Fin.last K) - 1 + 1),
    (((D.rightTransfer hk).cache.plu j).L * ((D.rightTransfer hk).cache.plu j).U) *ᵥ
      α ⟨D.cEnd (Fin.last K) + 1 + j.val, by omega⟩ =
      ((D.rightTransfer hk).cache.plu j).P *ᵥ (D.rightTransfer hk).cache.onlineRhs
        ((G.basis ⟨D.cEnd (Fin.last K), by omega⟩).botMatrixAt
          (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩) *ᵥ α ⟨D.cEnd (Fin.last K), by omega⟩)
        psiR j)

/-- Unfolding formula for `LeftOmegaCCondition`. -/
theorem leftOmegaCCondition_def {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiL : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.LeftOmegaCCondition psiL α ↔
      if h0 : 0 < D.cStart 0 then
        have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
        ((D.leftTransfer h0).WOutL (by omega) *
          (G.basis ⟨D.cStart 0, by omega⟩).matrixAt (G.nodes ⟨D.cStart 0, by omega⟩)) *ᵥ
            α ⟨D.cStart 0, by omega⟩ = (D.leftTransfer h0).HOutL (by omega) *ᵥ psiL
      else G.leftBdyBlock *ᵥ α 0 = psiL := Iff.rfl

/-- Unfolding formula for `RightOmegaCCondition`. -/
theorem rightOmegaCCondition_def {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.RightOmegaCCondition psiR α ↔
      if hk : D.cEnd (Fin.last K) < k then
        ((D.rightTransfer hk).WOutR (by omega) *
          (G.basis ⟨D.cEnd (Fin.last K), by omega⟩).matrixAt
            (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩)) *ᵥ
            α ⟨D.cEnd (Fin.last K), by omega⟩ = (D.rightTransfer hk).HOutR (by omega) *ᵥ psiR
      else G.rightBdyBlock *ᵥ α (Fin.last k) = psiR := Iff.rfl

/-- Unfolding formula for `ReducedOmegaCConditions`. -/
theorem reducedOmegaCConditions_def {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.ReducedOmegaCConditions psiL psiR α ↔
      D.LeftOmegaCCondition psiL α ∧
      (∀ p : Fin (K + 1), ∀ j : Fin k, D.cStart p ≤ j.val → j.val < D.cEnd p →
        (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
          (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) ∧
      (∀ p : Fin K, D.GapOmegaCCondition p α) ∧
      D.RightOmegaCCondition psiR α := Iff.rfl

/-- Unfolding formula for `ExteriorPLUConditions`. -/
theorem exteriorPLUConditions_def {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.ExteriorPLUConditions psiL psiR α ↔
      (∀ h0 : 0 < D.cStart 0, ∀ j : Fin (D.cStart 0 - 1 + 1),
        have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
        (((D.leftTransfer h0).cache.plu j).L * ((D.leftTransfer h0).cache.plu j).U) *ᵥ
          α ⟨j.val, by omega⟩ =
          ((D.leftTransfer h0).cache.plu j).P *ᵥ (D.leftTransfer h0).cache.onlineRhs psiL
            ((G.basis ⟨D.cStart 0, by omega⟩).topMatrixAt (G.nodes ⟨D.cStart 0, by omega⟩) *ᵥ
              α ⟨D.cStart 0, by omega⟩) j) ∧
      (∀ p : Fin K, ∀ j : Fin (D.cStart p.succ - D.cEnd p.castSucc - 2 + 1),
        have hgap := D.gap_gt_one p; have hce := D.cEnd_le p.succ
        have hcs := D.cStart_le_cEnd p.succ
        (((D.gapTransfer p).cache.plu j).L * ((D.gapTransfer p).cache.plu j).U) *ᵥ
          α ⟨D.cEnd p.castSucc + 1 + j.val, by omega⟩ =
          ((D.gapTransfer p).cache.plu j).P *ᵥ (D.gapTransfer p).cache.onlineRhs
            ((G.basis ⟨D.cEnd p.castSucc, by omega⟩).botMatrixAt
              (G.nodes ⟨D.cEnd p.castSucc + 1, by omega⟩) *ᵥ α ⟨D.cEnd p.castSucc, by omega⟩)
            ((G.basis ⟨D.cStart p.succ, by omega⟩).topMatrixAt
              (G.nodes ⟨D.cStart p.succ, by omega⟩) *ᵥ α ⟨D.cStart p.succ, by omega⟩) j) ∧
      (∀ hk : D.cEnd (Fin.last K) < k, ∀ j : Fin (k - D.cEnd (Fin.last K) - 1 + 1),
        (((D.rightTransfer hk).cache.plu j).L * ((D.rightTransfer hk).cache.plu j).U) *ᵥ
          α ⟨D.cEnd (Fin.last K) + 1 + j.val, by omega⟩ =
          ((D.rightTransfer hk).cache.plu j).P *ᵥ (D.rightTransfer hk).cache.onlineRhs
            ((G.basis ⟨D.cEnd (Fin.last K), by omega⟩).botMatrixAt
              (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩) *ᵥ
              α ⟨D.cEnd (Fin.last K), by omega⟩) psiR j) := Iff.rfl

private lemma fin_arg_eq {P : Fin (k + 1) → Fin (k + 2) → Prop}
    {i₁ i₂ : Fin (k + 1)} {n₁ n₂ : Fin (k + 2)} (hi : i₁ = i₂) (hn : n₁ = n₂) :
    P i₁ n₁ → P i₂ n₂ := by subst hi hn; exact id

private lemma int_bot_at {G : Partition1D M k Q} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ)
    {c : ℕ} (hc : c < k) (hc1 : c + 1 < k + 1) (hn1 : c + 1 < k + 2) :
    (G.basis ⟨c + 1, hc1⟩).botMatrixAt (G.nodes ⟨c + 1, hn1⟩) *ᵥ α ⟨c + 1, hc1⟩ =
      (G.basis ⟨c, by omega⟩).botMatrixAt (G.nodes ⟨c + 1, hn1⟩) *ᵥ α ⟨c, by omega⟩ :=
  (((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mp (hInt ⟨c, hc⟩)).2).symm

private lemma int_top_at {G : Partition1D M k Q} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ)
    {c : ℕ} (hc0 : 0 < c) (hc : c ≤ k) (hm1 : c - 1 < k + 1) :
    (G.basis ⟨c - 1, hm1⟩).topMatrixAt (G.nodes ⟨c, by omega⟩) *ᵥ α ⟨c - 1, hm1⟩ =
      (G.basis ⟨c, by omega⟩).topMatrixAt (G.nodes ⟨c, by omega⟩) *ᵥ α ⟨c, by omega⟩ := by
  have hj := ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mp (hInt ⟨c - 1, by omega⟩)).1
  exact (topMatrixAt_mulVec_congr (Fin.ext rfl) (Fin.ext rfl)
    (Fin.ext (by simp; omega))).symm.trans (hj.trans
    (topMatrixAt_mulVec_congr (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
      (Fin.ext (by simp; omega))))

private lemma gap_inflows_eq {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hInt : ∀ j : Fin k, (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ) (p : Fin K) :
    let aL := D.cEnd p.castSucc; let aR := D.cStart p.succ
    have hgap := D.gap_gt_one p; have hce := D.cEnd_le p.succ; have hcs := D.cStart_le_cEnd p.succ
    (G.subPartition (aL + 1) (aR - aL - 2) (by omega)).leftBdyBlock *ᵥ α ⟨aL + 1, by omega⟩ =
      (G.basis ⟨aL, by omega⟩).botMatrixAt (G.nodes ⟨aL + 1, by omega⟩) *ᵥ α ⟨aL, by omega⟩ ∧
    (G.subPartition (aL + 1) (aR - aL - 2) (by omega)).rightBdyBlock *ᵥ
        α ⟨(aL + 1) + (aR - aL - 2), by omega⟩ =
      (G.basis ⟨aR, by omega⟩).topMatrixAt (G.nodes ⟨aR, by omega⟩) *ᵥ α ⟨aR, by omega⟩ := by
  intro aL aR hgap hce hcs
  have h1 := subPartition_leftBdy_mulVec G (a := aL + 1) (m := aR - aL - 2) (ham := by omega)
    (α := α) (i₀ := ⟨aL + 1, by omega⟩) (i := ⟨aL + 1, by omega⟩) (n := ⟨aL + 1, by omega⟩)
    rfl rfl rfl
  have h3 := subPartition_rightBdy_mulVec G (a := aL + 1) (m := aR - aL - 2) (ham := by omega)
    (α := α) (i₀ := ⟨(aL + 1) + (aR - aL - 2), by omega⟩) (i := ⟨aR - 1, by omega⟩)
    (n := ⟨aR, by omega⟩) (by simp) (by simp; omega) (by simp; omega)
  exact ⟨h1.trans (int_bot_at hInt (by omega) _ _),
    h3.trans (int_top_at hInt (c := aR) (by omega) (by omega) (by omega))⟩

private lemma isGlobalSolution_implies_caseII {G : Partition1D M k Q} {K : ℕ}
    (D : CaseIIDecomp1D G K) {psiL psiR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hsol : G.IsGlobalSolution psiL psiR α) :
    D.ReducedOmegaCConditions psiL psiR α ∧ D.ExteriorPLUConditions psiL psiR α := by
  rw [G.isGlobalSolution_def] at hsol
  have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
  refine ⟨⟨?_, fun _ _ _ _ ↦ hsol.2.1 _, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · by_cases h0 : 0 < D.cStart 0
    · simp only [LeftOmegaCCondition, h0, ↓reduceDIte]
      exact fin_arg_eq (P := fun i n ↦
          ((D.leftTransfer h0).WOutL (by omega) * (G.basis i).matrixAt (G.nodes n)) *ᵥ α i =
            (D.leftTransfer h0).HOutL (by omega) *ᵥ psiL)
        (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
        ((D.leftTransfer h0).forward_transfer (by omega) hsol.1 hsol.2.1)
    · simp only [LeftOmegaCCondition, h0, ↓reduceDIte]; exact hsol.1
  · intro p; dsimp only [GapOmegaCCondition]
    have := D.gap_gt_one p; have := D.cStart_le_cEnd p.succ; have := D.cEnd_le p.succ
    obtain ⟨hInL, hInR⟩ := D.gap_inflows_eq hsol.2.1 p
    let aL := D.cEnd p.castSucc; let aR := D.cStart p.succ
    exact ⟨fin_arg_eq (P := fun i n ↦
          ((D.gapTransfer p).WOutR (by omega) * (G.basis i).matrixAt (G.nodes n)) *ᵥ α i =
            (D.gapTransfer p).HOutR (by omega) *ᵥ ((G.basis ⟨aR, by omega⟩).topMatrixAt
              (G.nodes ⟨aR, by omega⟩) *ᵥ α ⟨aR, by omega⟩))
        (Fin.ext rfl) (Fin.ext rfl)
        ((D.gapTransfer p).backward_transfer (by omega) hInR hsol.2.1),
      fin_arg_eq (P := fun i n ↦
          ((D.gapTransfer p).WOutL (by omega) * (G.basis i).matrixAt (G.nodes n)) *ᵥ α i =
            (D.gapTransfer p).HOutL (by omega) *ᵥ ((G.basis ⟨aL, by omega⟩).botMatrixAt
              (G.nodes ⟨aL + 1, by omega⟩) *ᵥ α ⟨aL, by omega⟩))
        (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
        ((D.gapTransfer p).forward_transfer (by omega) hInL hsol.2.1)⟩
  · by_cases hk : D.cEnd (Fin.last K) < k
    · simp only [RightOmegaCCondition, hk, ↓reduceDIte]
      have hInR := (subPartition_rightBdy_mulVec G (a := D.cEnd (Fin.last K) + 1)
          (m := k - D.cEnd (Fin.last K) - 1) (ham := by omega)
          (i₀ := ⟨(D.cEnd (Fin.last K) + 1) + (k - D.cEnd (Fin.last K) - 1), by omega⟩)
          (i := Fin.last k) (n := Fin.last (k + 1)) (by simp) (by simp; omega)
          (by simp; omega)).trans hsol.2.2
      exact fin_arg_eq (P := fun i n ↦
          ((D.rightTransfer hk).WOutR (by omega) * (G.basis i).matrixAt (G.nodes n)) *ᵥ α i =
            (D.rightTransfer hk).HOutR (by omega) *ᵥ psiR)
        (Fin.ext rfl) (Fin.ext rfl)
        ((D.rightTransfer hk).backward_transfer (by omega) hInR hsol.2.1)
    · simp only [RightOmegaCCondition, hk, ↓reduceDIte]; exact hsol.2.2
  · intro h0 j
    have hInR := (subPartition_rightBdy_mulVec G (a := 0) (m := D.cStart 0 - 1) (ham := by omega)
        (i₀ := ⟨0 + (D.cStart 0 - 1), by omega⟩) (i := ⟨D.cStart 0 - 1, by omega⟩)
        (n := ⟨D.cStart 0, by omega⟩) (by simp) (by simp) (by simp; omega)).trans
      (int_top_at hsol.2.1 h0 hc0 _)
    simpa only [Nat.zero_add] using (D.leftTransfer h0).exterior_plu_recovery hsol.1 hInR hsol.2.1 j
  · intro p j; obtain ⟨hInL, hInR⟩ := D.gap_inflows_eq hsol.2.1 p
    exact (D.gapTransfer p).exterior_plu_recovery hInL hInR hsol.2.1 j
  · intro hk j
    have hInL := (subPartition_leftBdy_mulVec G (a := D.cEnd (Fin.last K) + 1)
        (m := k - D.cEnd (Fin.last K) - 1) (ham := by omega)
        (i₀ := ⟨D.cEnd (Fin.last K) + 1, by omega⟩)
        (i := ⟨D.cEnd (Fin.last K) + 1, by omega⟩) (n := ⟨D.cEnd (Fin.last K) + 1, by omega⟩)
        rfl rfl rfl).trans (int_bot_at hsol.2.1 hk _ _)
    have hInR := (subPartition_rightBdy_mulVec G (a := D.cEnd (Fin.last K) + 1)
        (m := k - D.cEnd (Fin.last K) - 1) (ham := by omega)
        (i₀ := ⟨(D.cEnd (Fin.last K) + 1) + (k - D.cEnd (Fin.last K) - 1), by omega⟩)
        (i := Fin.last k) (n := Fin.last (k + 1)) (by simp) (by simp; omega)
        (by simp; omega)).trans hsol.2.2
    exact (D.rightTransfer hk).exterior_plu_recovery hInL hInR hsol.2.1 j

private lemma sub_interface_to_global {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    {psiInL psiInR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hsol : (G.subPartition a m ham).IsGlobalSolution psiInL psiInR
      (fun idx ↦ α ⟨a + idx.val, by omega⟩))
    (j : Fin k) (hj1 : a ≤ j.val) (hj2 : j.val < a + m) :
    (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ := by
  let idx : Fin m := ⟨j.val - a, by omega⟩
  have hij := hsol.2.1 idx
  dsimp only [Partition1D.subPartition] at hij
  refine (matAt_mulVec_congr ?_ ?_ ?_).symm.trans (hij.trans (matAt_mulVec_congr ?_ ?_ ?_)) <;>
    exact Fin.ext (by simp [idx]; omega)

private lemma forward_reconstruct_at {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hR : a + m < k)
    (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    {psiInL : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ} (j : Fin k) (hj : j.val = a + m)
    {iR : Fin (k + 1)} {nR : Fin (k + 2)} (hiR : iR.val = a + m + 1) (hnR : nR.val = a + m + 1)
    (hplu : ∀ idx : Fin (m + 1),
      ((T.cache.plu idx).L * (T.cache.plu idx).U) *ᵥ α ⟨a + idx.val, by omega⟩ =
        (T.cache.plu idx).P *ᵥ T.cache.onlineRhs psiInL
          ((G.basis iR).topMatrixAt (G.nodes nR) *ᵥ α iR) idx)
    (hred : (T.WOutL hR * (G.basis iR).matrixAt (G.nodes nR)) *ᵥ α iR = T.HOutL hR *ᵥ psiInL) :
    (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ := by
  have eiR : iR = ⟨a + m + 1, by omega⟩ := Fin.ext hiR
  have enR : nR = ⟨a + m + 1, by omega⟩ := Fin.ext hnR
  have hrec := T.forward_reconstruct hR hunit (by rw [← eiR, ← enR]; exact hplu)
    (by rw [← eiR, ← enR]; exact hred)
  exact (matAt_mulVec_congr (Fin.ext (by simp [hj])) (Fin.ext (by simp [hj]; omega))
      (Fin.ext (by simp [hj]))).symm.trans
    (hrec.trans (matAt_mulVec_congr (Fin.ext (by simp [hj])) (Fin.ext (by simp [hj]))
      (Fin.ext (by simp [hj]))))

private lemma backward_reconstruct_at {G : Partition1D M k Q} {a m : ℕ} {ham : a + m ≤ k}
    (T : SubintervalTransfer1D G a m ham) (hL : 0 < a)
    (hunit : IsUnit (globalMatrix1D (G.subPartition a m ham)))
    {psiInR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ} (j : Fin k) (hj : j.val + 1 = a)
    {iL : Fin (k + 1)} {nL : Fin (k + 2)} (hiL : iL.val = a - 1) (hnL : nL.val = a)
    (hplu : ∀ idx : Fin (m + 1),
      ((T.cache.plu idx).L * (T.cache.plu idx).U) *ᵥ α ⟨a + idx.val, by omega⟩ =
        (T.cache.plu idx).P *ᵥ T.cache.onlineRhs
          ((G.basis iL).botMatrixAt (G.nodes nL) *ᵥ α iL) psiInR idx)
    (hred : (T.WOutR hL * (G.basis iL).matrixAt (G.nodes nL)) *ᵥ α iL = T.HOutR hL *ᵥ psiInR) :
    (G.basis j.castSucc).matrixAt (G.nodes j.castSucc.succ) *ᵥ α j.castSucc =
      (G.basis j.succ).matrixAt (G.nodes j.succ.castSucc) *ᵥ α j.succ := by
  have eiL : iL = ⟨a - 1, by omega⟩ := Fin.ext hiL
  have enL : nL = ⟨a, by omega⟩ := Fin.ext hnL
  have hrec := T.backward_reconstruct hL hunit (by rw [← eiL, ← enL]; exact hplu)
    (by rw [← eiL, ← enL]; exact hred)
  dsimp only [Partition1D.subPartition] at hrec
  refine (matAt_mulVec_congr ?_ ?_ ?_).symm.trans
      (hrec.symm.trans (matAt_mulVec_congr ?_ ?_ ?_)) <;>
    exact Fin.ext (by simp; omega)

private lemma caseII_implies_isGlobalSolution {G : Partition1D M k Q} {K : ℕ}
    (D : CaseIIDecomp1D G K)
    (hunitL : ∀ h0 : 0 < D.cStart 0,
      IsUnit (globalMatrix1D (G.subPartition 0 (D.cStart 0 - 1) (by
        have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega))))
    (hunitG : ∀ p : Fin K, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd p.castSucc + 1) (D.cStart p.succ - D.cEnd p.castSucc - 2) (by
        have := D.gap_gt_one p; have := D.cStart_le_cEnd p.succ; have := D.cEnd_le p.succ
        omega))))
    (hunitR : ∀ hk : D.cEnd (Fin.last K) < k, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd (Fin.last K) + 1) (k - D.cEnd (Fin.last K) - 1) (by omega))))
    {psiL psiR : Fin M → ℝ} {α : Fin (k + 1) → Fin (2 * M) → ℝ}
    (hred : D.ReducedOmegaCConditions psiL psiR α)
    (hext : D.ExteriorPLUConditions psiL psiR α) :
    G.IsGlobalSolution psiL psiR α := by
  rcases hred with ⟨hL0, hOmInt, hGaps, hRk⟩
  rcases hext with ⟨hPLU_L, hPLU_G, hPLU_R⟩
  have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
  rw [G.isGlobalSolution_def]
  refine ⟨?_, fun j ↦ ?_, ?_⟩
  · by_cases h0 : 0 < D.cStart 0
    · let psiInR := (G.basis ⟨D.cStart 0, by omega⟩).topMatrixAt
        (G.nodes ⟨D.cStart 0, by omega⟩) *ᵥ α ⟨D.cStart 0, by omega⟩
      have hsol := ((D.leftTransfer h0).cache.plu_eq_iff_of_isUnit_global (hunitL h0) psiL psiInR
        (fun idx ↦ α ⟨0 + idx.val, by omega⟩)).mp (fun idx ↦ by
          simpa only [Nat.zero_add] using hPLU_L h0 idx)
      exact (subPartition_leftBdy_mulVec G rfl rfl rfl).symm.trans hsol.1
    · simpa [LeftOmegaCCondition, h0] using hL0
  · by_cases h_lt0 : j.val < D.cStart 0
    · have h0 : 0 < D.cStart 0 := by omega
      let psiInR := (G.basis ⟨D.cStart 0, by omega⟩).topMatrixAt
        (G.nodes ⟨D.cStart 0, by omega⟩) *ᵥ α ⟨D.cStart 0, by omega⟩
      have hPLU_L' : ∀ idx : Fin (D.cStart 0 - 1 + 1),
          (((D.leftTransfer h0).cache.plu idx).L * ((D.leftTransfer h0).cache.plu idx).U) *ᵥ
            α ⟨0 + idx.val, by omega⟩ =
            ((D.leftTransfer h0).cache.plu idx).P *ᵥ
              (D.leftTransfer h0).cache.onlineRhs psiL psiInR idx := fun idx ↦ by
        simpa only [Nat.zero_add] using hPLU_L h0 idx
      by_cases hj_last : j.val + 1 < D.cStart 0
      · have hsol := ((D.leftTransfer h0).cache.plu_eq_iff_of_isUnit_global (hunitL h0) psiL psiInR
          (fun idx ↦ α ⟨0 + idx.val, by omega⟩)).mp hPLU_L'
        exact sub_interface_to_global hsol j (Nat.zero_le _) (by omega)
      · simp only [LeftOmegaCCondition, h0, ↓reduceDIte] at hL0
        exact forward_reconstruct_at (D.leftTransfer h0) (by omega) (hunitL h0) j (by omega)
          (by simp; omega) (by simp; omega) hPLU_L' hL0
    · by_cases h_gtLast : D.cEnd (Fin.last K) ≤ j.val
      · have hk : D.cEnd (Fin.last K) < k := by omega
        let psiInL := (G.basis ⟨D.cEnd (Fin.last K), by omega⟩).botMatrixAt
          (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩) *ᵥ α ⟨D.cEnd (Fin.last K), by omega⟩
        by_cases hj_eq : j.val = D.cEnd (Fin.last K)
        · simp only [RightOmegaCCondition, hk, ↓reduceDIte] at hRk
          exact backward_reconstruct_at (D.rightTransfer hk) (by omega) (hunitR hk) j
            (by omega) rfl rfl (hPLU_R hk) hRk
        · have hsol := ((D.rightTransfer hk).cache.plu_eq_iff_of_isUnit_global (hunitR hk) psiInL
            psiR (fun idx ↦ α ⟨D.cEnd (Fin.last K) + 1 + idx.val, by omega⟩)).mp (hPLU_R hk)
          exact sub_interface_to_global hsol j (by omega) (by omega)
      · let S := Finset.univ.filter fun p : Fin (K + 1) ↦ D.cStart p ≤ j.val
        have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
        let p := S.max' hS
        have hp_le : D.cStart p ≤ j.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hp_max : ∀ q : Fin (K + 1), p < q → j.val < D.cStart q := fun q hq ↦ by
          by_contra hle
          exact absurd (Finset.le_max' S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_lt.mp hle⟩)) (not_le_of_gt hq)
        by_cases hj_in : j.val < D.cEnd p
        · exact hOmInt p j hp_le hj_in
        · have hp_lt_last : p < Fin.last K := by
            by_contra hnl
            have hpeq : p = Fin.last K := le_antisymm (Fin.le_last p) (not_lt.mp hnl)
            rw [hpeq] at hj_in; omega
          let q : Fin K := ⟨p.val, hp_lt_last⟩
          have hpq : p = q.castSucc := Fin.ext rfl
          have h_lt_succ : j.val < D.cStart q.succ := hp_max q.succ (hpq ▸ q.castSucc_lt_succ)
          have hgap := D.gap_gt_one q
          have hce := D.cEnd_le q.succ; have hcs := D.cStart_le_cEnd q.succ
          let aL := D.cEnd q.castSucc; let aR := D.cStart q.succ
          rcases hGaps q with ⟨hGR, hGL⟩
          have hge_aL : aL ≤ j.val := by change D.cEnd q.castSucc ≤ j.val; rw [← hpq]; omega
          by_cases hj_L : j.val = aL
          · exact backward_reconstruct_at (D.gapTransfer q) (by omega) (hunitG q) j
              (by omega) rfl rfl (hPLU_G q) hGR
          · by_cases hj_R : j.val + 1 = aR
            · exact forward_reconstruct_at (D.gapTransfer q) (by omega) (hunitG q) j
                (by omega) (by simp; omega) (by simp; omega) (hPLU_G q) hGL
            · let psiInL := (G.basis ⟨aL, by omega⟩).botMatrixAt
                (G.nodes ⟨aL + 1, by omega⟩) *ᵥ α ⟨aL, by omega⟩
              let psiInR := (G.basis ⟨aR, by omega⟩).topMatrixAt
                (G.nodes ⟨aR, by omega⟩) *ᵥ α ⟨aR, by omega⟩
              have hsol := ((D.gapTransfer q).cache.plu_eq_iff_of_isUnit_global (hunitG q)
                psiInL psiInR (fun idx ↦ α ⟨aL + 1 + idx.val, by omega⟩)).mp (hPLU_G q)
              exact sub_interface_to_global hsol j (by omega) (by omega)
  · by_cases hk : D.cEnd (Fin.last K) < k
    · let psiInL := (G.basis ⟨D.cEnd (Fin.last K), by omega⟩).botMatrixAt
        (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩) *ᵥ α ⟨D.cEnd (Fin.last K), by omega⟩
      have hsol := ((D.rightTransfer hk).cache.plu_eq_iff_of_isUnit_global (hunitR hk) psiInL psiR
        (fun idx ↦ α ⟨D.cEnd (Fin.last K) + 1 + idx.val, by omega⟩)).mp (hPLU_R hk)
      exact (subPartition_rightBdy_mulVec G (a := D.cEnd (Fin.last K) + 1)
        (m := k - D.cEnd (Fin.last K) - 1) (ham := by omega)
        (i₀ := ⟨(D.cEnd (Fin.last K) + 1) + (k - D.cEnd (Fin.last K) - 1), by omega⟩)
        (i := Fin.last k) (n := Fin.last (k + 1)) (by simp) (by simp; omega)
        (by simp; omega)).symm.trans hsol.2.2
    · simpa [RightOmegaCCondition, hk] using hRk

/-- **Main Bidirectional Case II Equivalence** (`main.tex:802–889`): whenever every fixed complement
sub-partition has nonsingular `globalMatrix1D`, solving the reduced `Ω_C` system together with the
exterior online PLU systems is equivalent to `G.IsGlobalSolution psiL psiR α`. -/
theorem caseII_online_iff_isGlobalSolution {G : Partition1D M k Q} {K : ℕ}
    (D : CaseIIDecomp1D G K)
    (hunitL : ∀ h0 : 0 < D.cStart 0,
      IsUnit (globalMatrix1D (G.subPartition 0 (D.cStart 0 - 1) (by
        have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega))))
    (hunitG : ∀ p : Fin K, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd p.castSucc + 1) (D.cStart p.succ - D.cEnd p.castSucc - 2) (by
        have := D.gap_gt_one p; have := D.cStart_le_cEnd p.succ; have := D.cEnd_le p.succ
        omega))))
    (hunitR : ∀ hk : D.cEnd (Fin.last K) < k, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd (Fin.last K) + 1) (k - D.cEnd (Fin.last K) - 1) (by omega))))
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.ReducedOmegaCConditions psiL psiR α ∧ D.ExteriorPLUConditions psiL psiR α ↔
      G.IsGlobalSolution psiL psiR α :=
  ⟨fun ⟨hr, he⟩ ↦ D.caseII_implies_isGlobalSolution hunitL hunitG hunitR hr he,
   fun hsol ↦ D.isGlobalSolution_implies_caseII hsol⟩

/-- **Unconditional Bidirectional Case II Equivalence on Physical Partitions**. -/
theorem caseII_online_iff_of_physical {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.ReducedOmegaCConditions psiL psiR α ∧ D.ExteriorPLUConditions psiL psiR α ↔
      G.IsGlobalSolution psiL psiR α :=
  D.caseII_online_iff_isGlobalSolution
    (fun _ ↦ isUnit_globalMatrix1D_subPartition_of_physical G _ _ _ hscat hw hindep)
    (fun _ ↦ isUnit_globalMatrix1D_subPartition_of_physical G _ _ _ hscat hw hindep)
    (fun _ ↦ isUnit_globalMatrix1D_subPartition_of_physical G _ _ _ hscat hw hindep)
    psiL psiR α

/-- Unique solvability of the Case II online system on physical partitions. -/
theorem existsUnique_caseII_of_physical {G : Partition1D M k Q} {K : ℕ} (D : CaseIIDecomp1D G K)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent)
    (psiL psiR : Fin M → ℝ) :
    ∃! α : Fin (k + 1) → Fin (2 * M) → ℝ,
      D.ReducedOmegaCConditions psiL psiR α ∧ D.ExteriorPLUConditions psiL psiR α := by
  simp_rw [D.caseII_online_iff_of_physical hscat hw hindep psiL psiR]
  exact existsUnique_isGlobalSolution_of_physical G hscat hw hindep psiL psiR

end CaseIIDecomp1D

/-- Unconditional existence of `CaseIIDecomp1D G K` for any disjoint collection of `K + 1`
perturbed intervals `[cStart p, cEnd p]` inside `G`. -/
theorem exists_caseIIDecomp1D (G : Partition1D M k Q) (K : ℕ) (cStart cEnd : Fin (K + 1) → ℕ)
    (hle : ∀ p, cStart p ≤ cEnd p)
    (hgap : ∀ p : Fin K, cEnd p.castSucc + 1 < cStart p.succ)
    (hlast : cEnd (Fin.last K) ≤ k) : Nonempty (CaseIIDecomp1D G K) :=
  ⟨{ cStart := cStart, cEnd := cEnd, cStart_le_cEnd := hle, gap_gt_one := hgap,
     cEnd_last_le := hlast,
     leftTransfer := fun _ ↦ Classical.choice (exists_subintervalTransfer1D G _ _ _),
     gapTransfer := fun _ ↦ Classical.choice (exists_subintervalTransfer1D G _ _ _),
     rightTransfer := fun _ ↦ Classical.choice (exists_subintervalTransfer1D G _ _ _) }⟩

end CaseII

end Papers.arxiv_2401_03147
