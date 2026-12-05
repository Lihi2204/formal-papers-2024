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

public import Papers.arxiv_2401_03147.LayerSweeps2D
public import Papers.arxiv_2401_03147.Solver1DCaseII
public import Papers.arxiv_2401_03147.WellPosed2D

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Annular Domain Decomposition Sweeps, Case I Parallel Online Solver, and Complexity

Formalizes the 2D concentric annular domain decomposition local-system construction, Case I
offline/online transfer matrices and parallel online PLU solver, 2D Householder QR and Case I
computational complexity bounds, and the `6 × 6` (`K = 3`) heterogeneous multiscale annular
solver witness from Section 4.1–4.2 (`main.tex:1011–1051, 1136–1238, 1289–1325`) of
`arXiv:2401.03147v1` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_03147.annularDecomp2D_lInter`, `annularDecomp2D_lAMinus`,
  `annularDecomp2D_lAMinus_div_two`, `annularDecomp2D_lAPlus_div_two`,
  `annularDecomp2D_card_cellsInLayer_last`, `annularDecomp2D_lBeta_last`,
  `annularDecomp2D_lD_last`, `annularDecomp2D_lAMinus_last`, `annular_fwd_qr_rows_zero`,
  `annular_fwd_qr_rows_of_pos`, `annular_fwd_qr_rows`, `annular_bwd_qr_rows`.
- `Papers.arxiv_2401_03147.annularDecomp2D_rhsB_of_pos`, `annular_bwd_rhs_eq_zero`,
  `annular_fwd_rhs_succ_of_pos`, `ForwardSweep2D.annularHMinus`,
  `annular_fwd_rhs_eq_HMinus_mulVec`, `General2DCache.annularOnlineRhs`,
  `General2DCache.annularOnlineRhs_eq_localRhs`,
  `General2DCache.annularCaseI_plu_eq_iff_of_trivial_kernel`,
  `General2DCache.annularCaseI_plu_eq_iff_of_isAbsorbingSnOne`,
  `General2DCache.existsUnique_annularCaseI_of_isAbsorbingSnOne`.
- `Papers.arxiv_2401_03147.householderTotalFlops_2d_leading`, `annular_sweep_mul_leading`,
  `annular_householder_layer_approx`, `annularDecomp2D_householder_layer_approx`,
  `annular_sum_even_cubes`, `annular_localSystem_flops_approx`, `annular_sum_HMinus_entries`,
  `annular_sum_lBeta_sq`, `annular_sum_lD_mul_lBeta`, `annular_caseI_storage_exact`,
  `annular_caseI_storage_le_19`, `annular_caseI_total_flops_2d`, `annular_caseI_online_flops_2d`.
- `Papers.arxiv_2401_03147.figure3aMesh2D`, `figure3a_annular_caseI_nonvacuous`.

## Source correspondence
- Section 4.1 (`main.tex:1136–1228`): annular dimensions,
  sweep recurrences, block-reduced local systems, and `figure3aMesh2D`.
- Section 4.1–4.2 (`main.tex:1235–1237, 1292–1324`,
  Remarks 4.3 & 4.5): `ForwardSweep2D.annularHMinus`, `General2DCache.annularOnlineRhs`, Case I
  parallel online PLU equivalence, Remark 4.3 quartic QR / offline / online flop formulas, and
  Remark 4.5 storage bound.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2401_03147
open scoped BigOperators Matrix
open Finset

/-! ### 1. Annular Layer Dimensions, Core `2 × 2` Layer, and Stacked QR Row Counts -/
section AnnularDimensions

private lemma lInter_eq_lAPlus_castSucc {nx ny L : ℕ} (D : LayerDecomp2D nx ny L)
    (q : ℕ) (j : Fin L) : D.lInter q j = D.lAPlus q j.castSucc := by
  rw [D.lInter_eq_two_mul_lHalfInter, ← D.lAPlus_castSucc_div_two]
  exact Nat.mul_div_cancel' (D.even_lAPlus q j.castSucc)

/-- Full inter-layer interface row count between concentric annular layers `j` and `j + 1`. -/
theorem annularDecomp2D_lInter {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (j : Fin (K - 1)) :
    (annularDecomp2D hK).lInter q j = 4 * (2 * K - 2 - 2 * j.val) * (2 * q) := by
  rw [lInter_eq_lAPlus_castSucc, annularDecomp2D_lAPlus hK q j.castSucc, Fin.val_castSucc]

/-- On the outermost annular ring `s = 0`, the incoming interface row count vanishes. -/
theorem annularDecomp2D_lAMinus_zero {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (annularDecomp2D hK).lAMinus q 0 = 0 := (annularDecomp2D hK).lAMinus_zero q

/-- On interior annular layers `0 < s.val`, `lAMinus q s = 4 * (2 * K - 2 * s.val) * (2 * q)`. -/
theorem annularDecomp2D_lAMinus_of_pos {K : ℕ} (hK : 1 ≤ K) (q : ℕ) {s : Fin (K - 1 + 1)}
    (hs : 0 < s.val) : (annularDecomp2D hK).lAMinus q s = 4 * (2 * K - 2 * s.val) * (2 * q) := by
  let j : Fin (K - 1) := ⟨s.val - 1, by omega⟩
  rw [show s = j.succ from Fin.ext (by simp [j]; omega),
    ← (annularDecomp2D hK).proposition_4_1_inter_eq q j, annularDecomp2D_lAPlus hK q j.castSucc]
  exact congrArg (fun m ↦ 4 * m * (2 * q)) (by simp [j]; omega)

/-- Closed-form incoming interface row count `lAMinus q s` across all annular layers. -/
theorem annularDecomp2D_lAMinus {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (s : Fin (K - 1 + 1)) :
    (annularDecomp2D hK).lAMinus q s =
      if s.val = 0 then 0 else 4 * (2 * K - 2 * s.val) * (2 * q) := by
  split_ifs with hs0
  · rw [show s = 0 from Fin.ext hs0, annularDecomp2D_lAMinus_zero]
  · exact annularDecomp2D_lAMinus_of_pos hK q (Nat.pos_of_ne_zero hs0)

/-- Half-row count `lAMinus q s / 2 = 2 * (2 * K - 2 * s.val) * (2 * q)` of `M_s^-` (`0 < s`). -/
theorem annularDecomp2D_lAMinus_div_two {K : ℕ} (hK : 1 ≤ K) (q : ℕ) {s : Fin (K - 1 + 1)}
    (hs : 0 < s.val) :
    (annularDecomp2D hK).lAMinus q s / 2 = 2 * (2 * K - 2 * s.val) * (2 * q) := by
  rw [annularDecomp2D_lAMinus_of_pos hK q hs, show 4 * (2 * K - 2 * s.val) * (2 * q) =
    2 * (2 * (2 * K - 2 * s.val) * (2 * q)) by ring, Nat.mul_div_right _ (by decide)]

/-- Half-row count `lAPlus q s / 2 = 2 * (2 * K - 2 - 2 * s.val) * (2 * q)` of `M_s^+`. -/
theorem annularDecomp2D_lAPlus_div_two {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (s : Fin (K - 1 + 1)) :
    (annularDecomp2D hK).lAPlus q s / 2 = 2 * (2 * K - 2 - 2 * s.val) * (2 * q) := by
  rw [annularDecomp2D_lAPlus hK q s, show 4 * (2 * K - 2 - 2 * s.val) * (2 * q) =
    2 * (2 * (2 * K - 2 - 2 * s.val) * (2 * q)) by ring, Nat.mul_div_right _ (by decide)]

/-- The innermost core layer `Fin.last (K - 1)` of `annularDecomp2D` contains `4` cells. -/
theorem annularDecomp2D_card_cellsInLayer_last {K : ℕ} (hK : 1 ≤ K) :
    ((annularDecomp2D hK).cellsInLayer (Fin.last (K - 1))).card = 4 := by
  rw [annularDecomp2D_card_cellsInLayer hK (Fin.last (K - 1)), Fin.val_last]; omega

/-- Unknown vector length `lBeta q (Fin.last (K - 1)) = 8 * (2 * q)` on the `2 × 2` core layer. -/
theorem annularDecomp2D_lBeta_last {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (annularDecomp2D hK).lBeta q (Fin.last (K - 1)) = 8 * (2 * q) := by
  rw [annularDecomp2D_lBeta hK q (Fin.last (K - 1)), Fin.val_last,
    show 2 * K - 1 - 2 * (K - 1) = 1 by omega, mul_one]

/-- Intra-layer equation count `lD q (Fin.last (K - 1)) = 4 * (2 * q)` on the `2 × 2` core. -/
theorem annularDecomp2D_lD_last {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (annularDecomp2D hK).lD q (Fin.last (K - 1)) = 4 * (2 * q) := by
  rw [annularDecomp2D_lD hK q (Fin.last (K - 1)), Fin.val_last,
    show 2 * K - 1 - 2 * (K - 1) = 1 by omega, mul_one]

/-- Incoming interface equation count `lAMinus = 8 * (2 * q)` on the core layer when `2 ≤ K`. -/
theorem annularDecomp2D_lAMinus_last {K : ℕ} (hK2 : 2 ≤ K) (q : ℕ) (hK : 1 ≤ K := by omega) :
    (annularDecomp2D hK).lAMinus q (Fin.last (K - 1)) = 8 * (2 * q) := by
  rw [annularDecomp2D_lAMinus_of_pos hK q (by simp; omega), Fin.val_last,
    show 4 * (2 * K - 2 * (K - 1)) = 8 by omega]

/-- Reduced forward row count `lAMinus / 2 = 4 * (2 * q)` on the core layer when `2 ≤ K`. -/
theorem annularDecomp2D_lAMinus_div_two_last {K : ℕ} (hK2 : 2 ≤ K) (q : ℕ)
    (hK : 1 ≤ K := by omega) :
    (annularDecomp2D hK).lAMinus q (Fin.last (K - 1)) / 2 = 4 * (2 * q) := by
  rw [annularDecomp2D_lAMinus_div_two hK q (by simp; omega), Fin.val_last,
    show 2 * (2 * K - 2 * (K - 1)) = 4 by omega]

/-- Stacked four-block forward QR row count `(10 * (2 * K) - 12) * (2 * q)` at `j = ⟨0, _⟩`. -/
theorem annular_fwd_qr_rows_zero {K : ℕ} (hK2 : 2 ≤ K) (q : ℕ) (hK : 1 ≤ K := by omega) :
    let D := annularDecomp2D hK; let j0 : Fin (K - 1) := ⟨0, by omega⟩
    D.lB q j0.castSucc + D.lD q j0.castSucc + D.lInter q j0 + D.lAMinus q j0.castSucc / 2 =
      (10 * (2 * K) - 12) * (2 * q) := by
  intro D j0; have hj0 : j0.castSucc = (0 : Fin (K - 1 + 1)) := rfl
  rw [hj0, annularDecomp2D_lB_zero hK q, annularDecomp2D_lD hK q 0,
    annularDecomp2D_lInter hK q j0, D.lAMinus_zero q]
  simp only [Fin.val_zero, j0, Nat.zero_div, add_zero, ← add_mul]
  exact congrArg (· * (2 * q)) (by omega)

/-- Stacked four-block forward QR row count on interior annular layers `0 < j.val`. -/
theorem annular_fwd_qr_rows_of_pos {K : ℕ} (hK : 1 ≤ K) (q : ℕ) {j : Fin (K - 1)}
    (hj : 0 < j.val) : let D := annularDecomp2D hK
    D.lB q j.castSucc + D.lD q j.castSucc + D.lInter q j + D.lAMinus q j.castSucc / 2 =
      2 * (5 * (2 * K) + 4 - 10 * (j.val + 1)) * (2 * q) := by
  intro D; have hjc : 0 < j.castSucc.val := hj
  rw [annularDecomp2D_lB_of_pos hK q hjc, zero_add, annularDecomp2D_lD hK q j.castSucc,
    annularDecomp2D_lInter hK q j, annularDecomp2D_lAMinus_div_two hK q hjc, Fin.val_castSucc,
    ← add_mul, ← add_mul]
  exact congrArg (· * (2 * q)) (by have := j.isLt; omega)

/-- Unified stacked four-block forward QR row count across all `j : Fin (K - 1)`. -/
theorem annular_fwd_qr_rows {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (j : Fin (K - 1)) :
    let D := annularDecomp2D hK
    D.lB q j.castSucc + D.lD q j.castSucc + D.lInter q j + D.lAMinus q j.castSucc / 2 =
      2 * (5 * (2 * K) + 4 - 10 * (j.val + 1)) * (2 * q) := by
  intro D; by_cases hj0 : j.val = 0
  · have hK2 : 2 ≤ K := by have := j.isLt; omega
    rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, annular_fwd_qr_rows_zero hK2 q hK]
    exact congrArg (· * (2 * q)) (by simp; omega)
  · exact annular_fwd_qr_rows_of_pos hK q (Nat.pos_of_ne_zero hj0)

/-- Stacked four-block backward QR row count on annular layer `j.succ` for `j : Fin (K - 1)`. -/
theorem annular_bwd_qr_rows {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (j : Fin (K - 1)) :
    let D := annularDecomp2D hK
    D.lB q j.succ + D.lD q j.succ + D.lInter q j + D.lAPlus q j.succ / 2 =
      2 * (5 * (2 * K) + 6 - 10 * (j.val + 2)) * (2 * q) := by
  intro D; have hjs : 0 < j.succ.val := Nat.succ_pos j.val
  rw [annularDecomp2D_lB_of_pos hK q hjs, zero_add, annularDecomp2D_lD hK q j.succ,
    annularDecomp2D_lInter hK q j, annularDecomp2D_lAPlus_div_two hK q j.succ, Fin.val_succ,
    ← add_mul, ← add_mul]
  exact congrArg (· * (2 * q)) (by have := j.isLt; omega)

/-- Specialization of `annular_bwd_qr_rows` to `j = ⟨K - 2, _⟩`, giving `12 * (2 * q)` rows. -/
theorem annular_bwd_qr_rows_last {K : ℕ} (hK2 : 2 ≤ K) (q : ℕ) (hK : 1 ≤ K := by omega) :
    let D := annularDecomp2D hK; let jLast : Fin (K - 1) := ⟨K - 2, by omega⟩
    D.lB q jLast.succ + D.lD q jLast.succ + D.lInter q jLast + D.lAPlus q jLast.succ / 2 =
      12 * (2 * q) := by
  intro D jLast; rw [annular_bwd_qr_rows hK q jLast]
  exact congrArg (· * (2 * q)) (by simp [jLast]; omega)
end AnnularDimensions

/-! ### 2. Annular Sweeps, Offline Transfer Matrices `H_s^-`, and Case I Parallel Online Solver -/
section AnnularCaseISolver

/-- On every interior annular layer `0 < s.val`, `rhsB bdy s = 0`. -/
theorem annularDecomp2D_rhsB_of_pos {K q : ℕ} (hK : 1 ≤ K)
    (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1)) {s : Fin (K - 1 + 1)} (hs : 0 < s.val) :
    (annularDecomp2D hK).rhsB bdy s = 0 := by
  ext row; have := row.isLt; have := annularDecomp2D_lB_of_pos hK q hs; omega

/-- In concentric annular decomposition, `bwd.rhs bdy s = 0` across all layers `s`. -/
@[simp] theorem annular_bwd_rhs_eq_zero {K q : ℕ} {Q : BalancedQuad2D q} (hK : 1 ≤ K)
    {G : Mesh2D q (2 * K - 1) (2 * K - 1) Q} (bwd : BackwardSweep2D (annularDecomp2D hK) G)
    (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1)) (s : Fin (K - 1 + 1)) :
    bwd.rhs bdy s = 0 := by
  refine Fin.reverseInduction (bwd.rhs_last bdy) (fun j ih ↦ ?_) s
  rw [bwd.rhs_castSucc, annularDecomp2D_rhsB_of_pos hK bdy (Nat.succ_pos j.val), ih,
    Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, sub_zero]

/-- On interior annular layers (`0 < j.val`), `fwd.rhs bdy j.succ = -fwd.blockZ j *ᵥ rhs j`. -/
theorem annular_fwd_rhs_succ_of_pos {K q : ℕ} {Q : BalancedQuad2D q} (hK : 1 ≤ K)
    {G : Mesh2D q (2 * K - 1) (2 * K - 1) Q} (fwd : ForwardSweep2D (annularDecomp2D hK) G)
    (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1)) {j : Fin (K - 1)} (hj : 0 < j.val) :
    fwd.rhs bdy j.succ = -fwd.blockZ j *ᵥ fwd.rhs bdy j.castSucc := by
  rw [fwd.rhs_succ, annularDecomp2D_rhsB_of_pos hK bdy hj, Matrix.mulVec_zero, neg_zero, zero_sub,
    Matrix.neg_mulVec]

namespace ForwardSweep2D
section AnnularTransfer
variable {K q : ℕ} {Q : BalancedQuad2D q} {hK : 1 ≤ K}
  {G : Mesh2D q (2 * K - 1) (2 * K - 1) Q} (fwd : ForwardSweep2D (annularDecomp2D hK) G)

private noncomputable def annularHMinusStep (j : Fin (K - 1))
    (prev : Matrix (Fin ((annularDecomp2D hK).lAMinus q j.castSucc / 2))
      (Fin ((annularDecomp2D hK).lB q 0)) ℝ) :
    Matrix (Fin ((annularDecomp2D hK).lAMinus q j.succ / 2))
      (Fin ((annularDecomp2D hK).lB q 0)) ℝ :=
  if hj : j.val = 0 then (-fwd.blockX j).submatrix id
    (Fin.cast (congrArg ((annularDecomp2D hK).lB q) (Fin.ext (by simp [Fin.val_castSucc, hj]))))
  else -fwd.blockZ j * prev

/-- Offline boundary-to-layer transfer matrices `H_s^-` on `annularDecomp2D hK`. -/
noncomputable def annularHMinus : ∀ s : Fin (K - 1 + 1),
    Matrix (Fin ((annularDecomp2D hK).lAMinus q s / 2)) (Fin ((annularDecomp2D hK).lB q 0)) ℝ :=
  Fin.induction (motive := fun s ↦ Matrix (Fin ((annularDecomp2D hK).lAMinus q s / 2))
    (Fin ((annularDecomp2D hK).lB q 0)) ℝ) 0 (annularHMinusStep fwd)

/-- Unfolding formula for `ForwardSweep2D.annularHMinus`. -/
theorem annularHMinus_def : fwd.annularHMinus = Fin.induction (motive := fun s ↦
    Matrix (Fin ((annularDecomp2D hK).lAMinus q s / 2)) (Fin ((annularDecomp2D hK).lB q 0)) ℝ) 0
    fun j prev ↦ if hj : j.val = 0 then (-fwd.blockX j).submatrix id
      (Fin.cast (congrArg ((annularDecomp2D hK).lB q) (Fin.ext (by simp [Fin.val_castSucc, hj]))))
    else -fwd.blockZ j * prev := by rfl

@[simp, grind =] theorem annularHMinus_zero : fwd.annularHMinus 0 = 0 :=
  Fin.induction_zero (motive := fun s ↦ Matrix (Fin ((annularDecomp2D hK).lAMinus q s / 2))
    (Fin ((annularDecomp2D hK).lB q 0)) ℝ) 0 (annularHMinusStep fwd)

/-- Base non-empty transfer matrix `H_1^- = -X_0^-` at layer `s = ⟨1, _⟩` when `2 ≤ K`. -/
theorem annularHMinus_one (hK2 : 2 ≤ K) :
    fwd.annularHMinus ⟨1, by omega⟩ = -fwd.blockX ⟨0, by omega⟩ := by
  let j0 : Fin (K - 1) := ⟨0, by omega⟩
  have hstep := Fin.induction_succ (motive := fun s ↦ Matrix
    (Fin ((annularDecomp2D hK).lAMinus q s / 2)) (Fin ((annularDecomp2D hK).lB q 0)) ℝ) 0
    (annularHMinusStep fwd) j0
  ext r c; simpa [annularHMinus, annularHMinusStep, j0] using congrFun (congrFun hstep r) c

/-- Inductive recurrence `H_{j+1}^- = -Z_j^- * H_j^-` for `0 < j.val`. -/
theorem annularHMinus_succ_of_pos {j : Fin (K - 1)} (hj : 0 < j.val) :
    fwd.annularHMinus j.succ = -fwd.blockZ j * fwd.annularHMinus j.castSucc := by
  have hstep := Fin.induction_succ (motive := fun s ↦ Matrix
    (Fin ((annularDecomp2D hK).lAMinus q s / 2)) (Fin ((annularDecomp2D hK).lB q 0)) ℝ) 0
    (annularHMinusStep fwd) j
  refine hstep.trans ?_; dsimp only [annularHMinusStep, annularHMinus]; split_ifs with h0
  · exact absurd h0 hj.ne'
  · rfl
end AnnularTransfer
end ForwardSweep2D

/-- Closed-form Case I online propagation `b_s^- = H_s^- *ᵥ b_0^B` across all annular layers. -/
theorem annular_fwd_rhs_eq_HMinus_mulVec {K q : ℕ} {Q : BalancedQuad2D q} (hK : 1 ≤ K)
    {G : Mesh2D q (2 * K - 1) (2 * K - 1) Q} (fwd : ForwardSweep2D (annularDecomp2D hK) G)
    (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1)) (s : Fin (K - 1 + 1)) :
    fwd.rhs bdy s = fwd.annularHMinus s *ᵥ (annularDecomp2D hK).rhsB bdy 0 := by
  refine Fin.induction (by rw [fwd.rhs_zero, fwd.annularHMinus_zero, Matrix.zero_mulVec])
    (fun j ih ↦ ?_) s
  by_cases hj0 : j.val = 0
  · have hK2 : 2 ≤ K := by have := j.isLt; omega
    let j0 : Fin (K - 1) := ⟨0, by omega⟩
    have h0 : fwd.rhs bdy j0.castSucc = 0 := fwd.rhs_zero bdy
    rw [show j = j0 from Fin.ext hj0, fwd.rhs_succ, h0, Matrix.mulVec_zero, sub_zero]
    exact (Matrix.neg_mulVec _ (fwd.blockX j0)).symm.trans
      (congrArg (· *ᵥ (annularDecomp2D hK).rhsB bdy 0) (fwd.annularHMinus_one hK2).symm)
  · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
    rw [annular_fwd_rhs_succ_of_pos hK fwd bdy hj_pos, ih,
      fwd.annularHMinus_succ_of_pos hj_pos, Matrix.mulVec_mulVec]

namespace General2DCache
section AnnularCaseI
variable {K q : ℕ} {Q : BalancedQuad2D q} {hK : 1 ≤ K}
  {G : Mesh2D q (2 * K - 1) (2 * K - 1) Q} (C : General2DCache (annularDecomp2D hK) G)

/-- Case I parallel online local right-hand side vector assembled purely from `b₀`. -/
noncomputable def annularOnlineRhs (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ)
    (s : Fin (K - 1 + 1)) : Fin ((annularDecomp2D hK).lBeta q s) → ℝ :=
  if hs : s.val = 0 then (annularDecomp2D hK).assembleLocalVec s
    (b₀ ∘ Fin.cast (congrArg ((annularDecomp2D hK).lB q) (Fin.ext hs))) 0 0 0
  else (annularDecomp2D hK).assembleLocalVec s 0 0 (C.fwd.annularHMinus s *ᵥ b₀) 0

/-- Unfolding formula for `General2DCache.annularOnlineRhs`. -/
theorem annularOnlineRhs_def (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ)
    (s : Fin (K - 1 + 1)) : C.annularOnlineRhs b₀ s = if hs : s.val = 0 then
      (annularDecomp2D hK).assembleLocalVec s
        (b₀ ∘ Fin.cast (congrArg ((annularDecomp2D hK).lB q) (Fin.ext hs))) 0 0 0
    else (annularDecomp2D hK).assembleLocalVec s 0 0 (C.fwd.annularHMinus s *ᵥ b₀) 0 := by rfl

@[simp] theorem annularOnlineRhs_zero (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ) :
    C.annularOnlineRhs b₀ 0 = (annularDecomp2D hK).assembleLocalVec 0 b₀ 0 0 0 := by rfl

/-- On interior annular layers `0 < s.val`, `annularOnlineRhs` equals `[0; 0; H_s^- b₀; 0]`. -/
theorem annularOnlineRhs_of_pos (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ)
    {s : Fin (K - 1 + 1)} (hs : 0 < s.val) : C.annularOnlineRhs b₀ s =
      (annularDecomp2D hK).assembleLocalVec s 0 0 (C.fwd.annularHMinus s *ᵥ b₀) 0 := by
  rw [annularOnlineRhs_def]; split_ifs with h0
  · exact absurd h0 hs.ne'
  · rfl

/-- Agreement between `C.annularOnlineRhs` on `rhsB bdy 0` and `C.localRhs bdy s`. -/
theorem annularOnlineRhs_eq_localRhs (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1))
    (s : Fin (K - 1 + 1)) :
    C.annularOnlineRhs ((annularDecomp2D hK).rhsB bdy 0) s = C.localRhs bdy s := by
  rw [C.localRhs_def, annular_bwd_rhs_eq_zero hK C.bwd bdy s]
  by_cases hs0 : s.val = 0
  · obtain rfl : s = 0 := Fin.ext hs0; rw [C.annularOnlineRhs_zero, C.fwd.rhs_zero]
  · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
    rw [C.annularOnlineRhs_of_pos _ hs_pos, annularDecomp2D_rhsB_of_pos hK bdy hs_pos,
      annular_fwd_rhs_eq_HMinus_mulVec hK C.fwd bdy s]

/-- Three-block characterization of the outermost annular local system `M_0 u = b_0`. -/
theorem localMat_mulVec_eq_annularOnlineRhs_zero_iff
    (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ)
    (u : Fin ((annularDecomp2D hK).lBeta q 0) → ℝ) :
    C.localMat 0 *ᵥ u = C.annularOnlineRhs b₀ 0 ↔ (annularDecomp2D hK).matB G 0 *ᵥ u = b₀ ∧
      (annularDecomp2D hK).matD G 0 *ᵥ u = 0 ∧ C.bwd.mat 0 *ᵥ u = 0 := by
  rw [C.localMat_def, C.annularOnlineRhs_zero,
    (annularDecomp2D hK).assembleLocalMat_mulVec_eq_iff, C.fwd.mat_zero, Matrix.zero_mulVec]; simp

/-- Three-block characterization of interior annular local systems `M_s u = b_s` (`0 < s.val`). -/
theorem localMat_mulVec_eq_annularOnlineRhs_of_pos_iff
    (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ) {s : Fin (K - 1 + 1)} (hs : 0 < s.val)
    (u : Fin ((annularDecomp2D hK).lBeta q s) → ℝ) :
    C.localMat s *ᵥ u = C.annularOnlineRhs b₀ s ↔ (annularDecomp2D hK).matD G s *ᵥ u = 0 ∧
      C.fwd.mat s *ᵥ u = C.fwd.annularHMinus s *ᵥ b₀ ∧ C.bwd.mat s *ᵥ u = 0 := by
  have hB0 : (annularDecomp2D hK).matB G s *ᵥ u = 0 := by
    ext row; have := row.isLt; have := annularDecomp2D_lB_of_pos hK q hs; omega
  rw [C.localMat_def, C.annularOnlineRhs_of_pos b₀ hs,
    (annularDecomp2D hK).assembleLocalMat_mulVec_eq_iff, hB0]; simp

/-- Two-block characterization of the `2 × 2` core annular local system when `2 ≤ K`. -/
theorem localMat_mulVec_eq_annularOnlineRhs_last_iff (hK2 : 2 ≤ K)
    (b₀ : Fin ((annularDecomp2D hK).lB q 0) → ℝ)
    (u : Fin ((annularDecomp2D hK).lBeta q (Fin.last (K - 1))) → ℝ) :
    C.localMat (Fin.last (K - 1)) *ᵥ u = C.annularOnlineRhs b₀ (Fin.last (K - 1)) ↔
      (annularDecomp2D hK).matD G (Fin.last (K - 1)) *ᵥ u = 0 ∧
        C.fwd.mat (Fin.last (K - 1)) *ᵥ u = C.fwd.annularHMinus (Fin.last (K - 1)) *ᵥ b₀ := by
  rw [C.localMat_mulVec_eq_annularOnlineRhs_of_pos_iff b₀ (by simp; omega) u,
    C.bwd.mat_last, Matrix.zero_mulVec]; simp

/-- Equivalence between parallel Case I annular online PLU solves and `IsGlobalSolution`. -/
theorem annularCaseI_plu_eq_iff_of_trivial_kernel (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1))
    (β : ∀ s : Fin (K - 1 + 1), Fin ((annularDecomp2D hK).lBeta q s) → ℝ) :
    (∀ s : Fin (K - 1 + 1), ((C.plu s).L * (C.plu s).U) *ᵥ β s =
      (C.plu s).P *ᵥ C.annularOnlineRhs ((annularDecomp2D hK).rhsB bdy 0) s) ↔
      G.IsGlobalSolution bdy ((annularDecomp2D hK).unpackLayers β) := by
  simp_rw [C.annularOnlineRhs_eq_localRhs]; exact C.plu_eq_iff_of_trivial_kernel hker bdy β

/-- Unique solvability of the parallel Case I annular online PLU system under trivial kernel. -/
theorem existsUnique_annularCaseI_of_trivial_kernel (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (bdy : BoundaryInflow2D q (2 * K - 1) (2 * K - 1)) :
    ∃! β : ∀ s : Fin (K - 1 + 1), Fin ((annularDecomp2D hK).lBeta q s) → ℝ,
      ∀ s : Fin (K - 1 + 1), ((C.plu s).L * (C.plu s).U) *ᵥ β s =
        (C.plu s).P *ᵥ C.annularOnlineRhs ((annularDecomp2D hK).rhsB bdy 0) s := by
  simp_rw [C.annularOnlineRhs_eq_localRhs]; exact C.existsUnique_plu_of_trivial_kernel hker bdy
end AnnularCaseI

section AbsorbingSnOne
variable {K : ℕ} {hK : 1 ≤ K}
  {G : Mesh2D (1 * (1 + 1)) (2 * K - 1) (2 * K - 1) (snBalanced2D (N := 1) le_rfl)}
  (C : General2DCache (annularDecomp2D hK) G)

/-- Unconditional equivalence between parallel Case I annular PLU solves and `IsGlobalSolution`
on any absorbing four-direction (`N = 1`) 2D $S_N$ mesh. -/
theorem annularCaseI_plu_eq_iff_of_isAbsorbingSnOne (hG : G.IsAbsorbingSnOne)
    (bdy : BoundaryInflow2D (1 * (1 + 1)) (2 * K - 1) (2 * K - 1))
    (β : ∀ s : Fin (K - 1 + 1), Fin ((annularDecomp2D hK).lBeta (1 * (1 + 1)) s) → ℝ) :
    (∀ s : Fin (K - 1 + 1), ((C.plu s).L * (C.plu s).U) *ᵥ β s =
      (C.plu s).P *ᵥ C.annularOnlineRhs ((annularDecomp2D hK).rhsB bdy 0) s) ↔
      G.IsGlobalSolution bdy ((annularDecomp2D hK).unpackLayers β) :=
  C.annularCaseI_plu_eq_iff_of_trivial_kernel
    (G.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hG) bdy β

/-- Unconditional unique parallel solvability of the Case I annular online PLU system on any
absorbing four-direction (`N = 1`) 2D $S_N$ mesh `G.IsAbsorbingSnOne`. -/
theorem existsUnique_annularCaseI_of_isAbsorbingSnOne (hG : G.IsAbsorbingSnOne)
    (bdy : BoundaryInflow2D (1 * (1 + 1)) (2 * K - 1) (2 * K - 1)) :
    ∃! β : ∀ s : Fin (K - 1 + 1), Fin ((annularDecomp2D hK).lBeta (1 * (1 + 1)) s) → ℝ,
      ∀ s : Fin (K - 1 + 1), ((C.plu s).L * (C.plu s).U) *ᵥ β s =
        (C.plu s).P *ᵥ C.annularOnlineRhs ((annularDecomp2D hK).rhsB bdy 0) s :=
  C.existsUnique_annularCaseI_of_trivial_kernel
    (G.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hG) bdy
end AbsorbingSnOne
end General2DCache
end AnnularCaseISolver

/-! ### 3. 2D Householder QR and Annular Case I Complexity Asymptotics -/
section Complexity2D

/-- Leading-order 2D Householder QR (`R` plus `Q`) flop count `(6784 / 3) (I - 2 s)³ M³`. -/
theorem householderTotalFlops_2d_leading (I s M : ℝ) :
    householderRFlops (10 * (I - 2 * s) * M) (8 * (I - 2 * s) * M) +
      householderQFlops (10 * (I - 2 * s) * M) (8 * (I - 2 * s) * M) =
      (6784 / 3 : ℝ) * (I - 2 * s) ^ 3 * M ^ 3 := by
  rw [householderRFlops_def, householderQFlops_def]; ring

/-- Leading-order per-layer matrix multiplication scale `64 (I - 2 s)³ M³`. -/
theorem annular_sweep_mul_leading (I s M : ℝ) :
    (2 * (I - 2 * s) * M) * (4 * (I - 2 * s) * M) * (8 * (I - 2 * s) * M) =
      64 * (I - 2 * s) ^ 3 * M ^ 3 := by ring

/-- Per-layer quadratic remainder bounds comparing exact Householder QR (`R` plus `Q`) flop counts
at the annular `G_s^-` and `G_s^+` dimensions against `(6784 / 3) (I - 2 s)³ M³`. -/
theorem annular_householder_layer_approx (I s M : ℝ) (hs : 1 ≤ s) (hsI : 2 * s ≤ I) (hM : 0 ≤ M) :
    let mMinus := 2 * (5 * I + 4 - 10 * s) * M; let mPlus := 2 * (5 * I + 6 - 10 * s) * M
    let n := 8 * (I + 1 - 2 * s) * M; let lead := (6784 / 3 : ℝ) * (I - 2 * s) ^ 3 * M ^ 3
    |householderRFlops mMinus n + householderQFlops mMinus n - lead| ≤ 5760 * I ^ 2 * M ^ 3 ∧
      |householderRFlops mPlus n + householderQFlops mPlus n - lead| ≤ 7808 * I ^ 2 * M ^ 3 := by
  intro mMinus mPlus n lead; set u := I - 2 * s
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have huI : u + 2 ≤ I := by dsimp [u]; linarith
  have hu_sq : (u + 2) ^ 2 ≤ I ^ 2 := by nlinarith
  have hM3 : 0 ≤ M ^ 3 := by positivity
  have hdiffMinus : householderRFlops mMinus n + householderQFlops mMinus n - lead =
      (5760 * u ^ 2 + 4864 * u + 4096 / 3) * M ^ 3 := by
    dsimp [mMinus, n, lead, u]; rw [householderRFlops_def, householderQFlops_def]; ring
  have hdiffPlus : householderRFlops mPlus n + householderQFlops mPlus n - lead =
      (7808 * u ^ 2 + 8960 * u + 10240 / 3) * M ^ 3 := by
    dsimp [mPlus, n, lead, u]; rw [householderRFlops_def, householderQFlops_def]; ring
  refine ⟨?_, ?_⟩
  · rw [hdiffMinus, abs_of_nonneg (mul_nonneg (by positivity) hM3)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by nlinarith : _ ≤ 5760 * I ^ 2) hM3
  · rw [hdiffPlus, abs_of_nonneg (mul_nonneg (by positivity) hM3)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (by nlinarith : _ ≤ 7808 * I ^ 2) hM3

/-- Specialization of `annular_householder_layer_approx` to `annularDecomp2D hK` QR dimensions. -/
theorem annularDecomp2D_householder_layer_approx {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (j : Fin (K - 1)) :
    let D := annularDecomp2D hK
    let mFwd : ℝ := ((D.lB q j.castSucc + D.lD q j.castSucc + D.lInter q j +
      D.lAMinus q j.castSucc / 2 : ℕ) : ℝ)
    let mBwd : ℝ := ((D.lB q j.succ + D.lD q j.succ + D.lInter q j +
      D.lAPlus q j.succ / 2 : ℕ) : ℝ)
    |householderRFlops mFwd (D.lBeta q j.castSucc) +
        householderQFlops mFwd (D.lBeta q j.castSucc) -
        (6784 / 3 : ℝ) * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3 * (2 * (q : ℝ)) ^ 3| ≤
        5760 * (2 * (K : ℝ)) ^ 2 * (2 * (q : ℝ)) ^ 3 ∧
      |householderRFlops mBwd (D.lBeta q j.succ) +
        householderQFlops mBwd (D.lBeta q j.succ) -
        (6784 / 3 : ℝ) * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 2)) ^ 3 * (2 * (q : ℝ)) ^ 3| ≤
        7808 * (2 * (K : ℝ)) ^ 2 * (2 * (q : ℝ)) ^ 3 := by
  intro D mFwd mBwd; have hj := j.isLt; have hj0 := Nat.cast_nonneg (α := ℝ) j.val
  have hmFwd : mFwd = 2 * (5 * (2 * (K : ℝ)) + 4 - 10 * ((j.val : ℝ) + 1)) * (2 * (q : ℝ)) := by
    dsimp [mFwd, D]; rw [annular_fwd_qr_rows hK q j]
    push_cast [Nat.cast_sub (by omega : 10 * (j.val + 1) ≤ 5 * (2 * K) + 4)]; ring
  have hnFwd : (D.lBeta q j.castSucc : ℝ) =
      8 * (2 * (K : ℝ) + 1 - 2 * ((j.val : ℝ) + 1)) * (2 * (q : ℝ)) := by
    rw [annularDecomp2D_lBeta hK q j.castSucc, Fin.val_castSucc]
    push_cast [Nat.cast_sub (by omega : 2 * j.val ≤ 2 * K - 1),
      Nat.cast_sub (by omega : 1 ≤ 2 * K)]; ring
  have hmBwd : mBwd = 2 * (5 * (2 * (K : ℝ)) + 6 - 10 * ((j.val : ℝ) + 2)) * (2 * (q : ℝ)) := by
    dsimp [mBwd, D]; rw [annular_bwd_qr_rows hK q j]
    push_cast [Nat.cast_sub (by omega : 10 * (j.val + 2) ≤ 5 * (2 * K) + 6)]; ring
  have hnBwd : (D.lBeta q j.succ : ℝ) =
      8 * (2 * (K : ℝ) + 1 - 2 * ((j.val : ℝ) + 2)) * (2 * (q : ℝ)) := by
    rw [annularDecomp2D_lBeta hK q j.succ, Fin.val_succ]
    push_cast [Nat.cast_sub (by omega : 2 * (j.val + 1) ≤ 2 * K - 1),
      Nat.cast_sub (by omega : 1 ≤ 2 * K)]; ring
  have hjK2 : ((j.val : ℝ) + 2) ≤ (K : ℝ) := by exact_mod_cast (by omega : j.val + 2 ≤ K)
  rw [hmFwd, hnFwd, hmBwd, hnBwd]
  exact ⟨(annular_householder_layer_approx (2 * (K : ℝ)) ((j.val : ℝ) + 1) (2 * (q : ℝ))
      (by linarith) (by linarith) (by positivity)).1,
    (annular_householder_layer_approx (2 * (K : ℝ)) ((j.val : ℝ) + 2) (2 * (q : ℝ))
      (by linarith) (by linarith) (by positivity)).2⟩

private lemma sum_range_even_cubes (m : ℕ) :
    (∑ j ∈ Finset.range m, ((2 * ((m : ℝ) + 1)) - 2 * ((j : ℝ) + 1)) ^ 3) =
      2 * ((m : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
  rw [← Finset.sum_range_reflect]
  have hcongr : (∑ j ∈ Finset.range m,
      ((2 * ((m : ℝ) + 1)) - 2 * (((m - 1 - j : ℕ) : ℝ) + 1)) ^ 3) =
      ∑ j ∈ Finset.range m, (2 * ((j : ℝ) + 1)) ^ 3 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have h1 : ((m - 1 - j : ℕ) : ℝ) + ((j : ℝ) + 1) = (m : ℝ) := by exact_mod_cast (by omega)
    rw [show ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - (j : ℝ) by linarith]; ring
  rw [hcongr]; clear hcongr; induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Closed-form sum of even cubes `∑ j : Fin (K - 1), (2 K - 2 (j + 1))³ = 2 K² (K - 1)²`. -/
theorem annular_sum_even_cubes (K : ℕ) :
    (∑ j : Fin (K - 1), ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3) =
      2 * (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 := by
  cases K with
  | zero => rw [Nat.zero_sub, Fin.sum_univ_zero]; norm_num
  | succ m =>
    rw [Nat.add_sub_cancel,
      Fin.sum_univ_eq_sum_range (fun j ↦ ((2 * ((m + 1 : ℕ) : ℝ)) - 2 * ((j : ℝ) + 1)) ^ 3) m]
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using sum_range_even_cubes m

/-- Quartic annular local-system construction cost approximation (`1 ≤ K`, `0 ≤ M`). -/
theorem annular_localSystem_flops_approx {K : ℕ} {M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) :
    |(∑ j : Fin (K - 1),
        (2 * ((6784 / 3 : ℝ) * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3 * M ^ 3) +
          2 * (64 * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3 * M ^ 3))) -
      (1744 / 3 : ℝ) * (2 * (K : ℝ)) ^ 4 * M ^ 3| ≤
      (6976 / 3 : ℝ) * (2 * (K : ℝ)) ^ 3 * M ^ 3 := by
  have hsum : (∑ j : Fin (K - 1),
      (2 * ((6784 / 3 : ℝ) * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3 * M ^ 3) +
        2 * (64 * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3 * M ^ 3))) =
      (13952 / 3 : ℝ) * M ^ 3 *
        ∑ j : Fin (K - 1), ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, annular_sum_even_cubes K]
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hM3 : 0 ≤ M ^ 3 := by positivity
  have hdiff : (13952 / 3 : ℝ) * M ^ 3 * (2 * (K : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2) -
      (1744 / 3 : ℝ) * (2 * (K : ℝ)) ^ 4 * M ^ 3 =
      -((27904 / 3 : ℝ) * (K : ℝ) ^ 2 * (2 * (K : ℝ) - 1) * M ^ 3) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hM3)]
  have hgap : (6976 / 3 : ℝ) * (2 * (K : ℝ)) ^ 3 -
      (27904 / 3 : ℝ) * (K : ℝ) ^ 2 * (2 * (K : ℝ) - 1) =
      (27904 / 3 : ℝ) * (K : ℝ) ^ 2 := by ring
  exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (K : ℝ)]) hM3

private lemma sum_range_even_linear (m : ℕ) :
    (∑ j ∈ Finset.range m, ((2 * ((m : ℝ) + 1)) - 2 * ((j : ℝ) + 1))) =
      ((m : ℝ) + 1) * (m : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']; push_cast
    have hcongr : (∑ k ∈ Finset.range m, (2 * ((m : ℝ) + 1 + 1) - 2 * ((k : ℝ) + 1 + 1))) =
        ∑ k ∈ Finset.range m, (2 * ((m : ℝ) + 1) - 2 * ((k : ℝ) + 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, ih]; ring

/-- Entry count `∑ s, (lAMinus q s / 2) * lB q 0 = ((2 K)³ - 2 (2 K)²) (2 q)²` of `H_s^-`. -/
theorem annular_sum_HMinus_entries {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1),
      (((annularDecomp2D hK).lAMinus q s / 2 : ℕ) : ℝ) * ((annularDecomp2D hK).lB q 0 : ℝ)) =
      ((2 * (K : ℝ)) ^ 3 - 2 * (2 * (K : ℝ)) ^ 2) * (2 * (q : ℝ)) ^ 2 := by
  rw [Fin.sum_univ_succ, (annularDecomp2D hK).lAMinus_zero q, Nat.zero_div, Nat.cast_zero,
    zero_mul, zero_add]
  have hterm : ∀ j : Fin (K - 1),
      (((annularDecomp2D hK).lAMinus q j.succ / 2 : ℕ) : ℝ) *
        ((annularDecomp2D hK).lB q 0 : ℝ) =
      8 * (K : ℝ) * (2 * (q : ℝ)) ^ 2 * ((2 * (K : ℝ)) - 2 * ((j.val : ℝ) + 1)) := fun j ↦ by
    rw [annularDecomp2D_lAMinus_div_two hK q (Nat.succ_pos j.val), annularDecomp2D_lB_zero hK q,
      Fin.val_succ]
    push_cast [Nat.cast_sub (by have := j.isLt; omega : 2 * (j.val + 1) ≤ 2 * K)]; ring
  simp_rw [hterm, ← Finset.mul_sum]; clear hterm
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel,
    Fin.sum_univ_eq_sum_range (fun j ↦ (2 * ((m + 1 : ℕ) : ℝ)) - 2 * ((j : ℝ) + 1)) m]
  have hlin := sum_range_even_linear m; push_cast at hlin ⊢; rw [hlin]; ring

/-- Cubic upper bound `(2 K)³ (2 q)²` on the total number of entries across all `H_s^-` blocks. -/
theorem annular_sum_HMinus_entries_le {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1),
      (((annularDecomp2D hK).lAMinus q s / 2 : ℕ) : ℝ) * ((annularDecomp2D hK).lB q 0 : ℝ)) ≤
      (2 * (K : ℝ)) ^ 3 * (2 * (q : ℝ)) ^ 2 := by
  rw [annular_sum_HMinus_entries hK q]
  nlinarith [sq_nonneg (2 * (K : ℝ)), sq_nonneg (2 * (q : ℝ))]

private lemma sum_range_odd_sq (m : ℕ) :
    (∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) ^ 2) = (m : ℝ) * (4 * (m : ℝ) ^ 2 - 1) / 3 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Cubic formula `∑ s, (lBeta q s)² = (32 / 3) ((2 K)³ - 2 K) (2 q)²` across annular layers. -/
theorem annular_sum_lBeta_sq {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lBeta q s : ℝ) ^ 2) =
      (32 / 3 : ℝ) * ((2 * (K : ℝ)) ^ 3 - 2 * (K : ℝ)) * (2 * (q : ℝ)) ^ 2 := by
  have hterm : ∀ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lBeta q s : ℝ) ^ 2 =
      64 * (2 * (q : ℝ)) ^ 2 * (2 * ((K - 1 - s.val : ℕ) : ℝ) + 1) ^ 2 := fun s ↦ by
    rw [annularDecomp2D_lBeta hK q s,
      show 2 * K - 1 - 2 * s.val = 2 * (K - 1 - s.val) + 1 by have := s.isLt; omega]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]; clear hterm
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [show m + 1 - 1 = m from Nat.add_sub_cancel m 1,
    Fin.sum_univ_eq_sum_range (fun k ↦ (2 * ((m - k : ℕ) : ℝ) + 1) ^ 2) (m + 1),
    show (∑ k ∈ Finset.range (m + 1), (2 * ((m - k : ℕ) : ℝ) + 1) ^ 2) =
      ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1) ^ 2 from
      Finset.sum_range_reflect (fun k ↦ (2 * (k : ℝ) + 1) ^ 2) (m + 1),
    sum_range_odd_sq (m + 1)]
  push_cast; ring

/-- Cubic upper bound `(32 / 3) (2 K)³ (2 q)²` on the sum of squared local layer dimensions. -/
theorem annular_sum_lBeta_sq_le {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lBeta q s : ℝ) ^ 2) ≤
      (32 / 3 : ℝ) * (2 * (K : ℝ)) ^ 3 * (2 * (q : ℝ)) ^ 2 := by
  rw [annular_sum_lBeta_sq hK q]
  nlinarith [(by positivity : (0 : ℝ) ≤ 2 * (K : ℝ)), sq_nonneg (2 * (q : ℝ))]

/-- Sum of `D_s` matrix entry counts across all annular layers equals half of `∑ (lBeta q s)²`. -/
theorem annular_sum_lD_mul_lBeta {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lD q s : ℝ) *
      ((annularDecomp2D hK).lBeta q s : ℝ)) =
      (16 / 3 : ℝ) * ((2 * (K : ℝ)) ^ 3 - 2 * (K : ℝ)) * (2 * (q : ℝ)) ^ 2 := by
  have hterm (s : Fin (K - 1 + 1)) :
      ((annularDecomp2D hK).lD q s : ℝ) * ((annularDecomp2D hK).lBeta q s : ℝ) =
        (1 / 2 : ℝ) * ((annularDecomp2D hK).lBeta q s : ℝ) ^ 2 := by
    rw [annularDecomp2D_lD hK q s, annularDecomp2D_lBeta hK q s]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, annular_sum_lBeta_sq hK q]; ring

/-- Exact 2D annular Case I offline entry count for `(L_s, U_s)`, `D_s`, and `H_s^-`
(`main.tex:1313`) equals `(17 I³ - 2 I² - 16 I) Mbar²` where `I = 2 K` and `Mbar = 2 q`. -/
theorem annular_caseI_storage_exact {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lBeta q s : ℝ) ^ 2) +
      (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lD q s : ℝ) *
        ((annularDecomp2D hK).lBeta q s : ℝ)) +
      (∑ s : Fin (K - 1 + 1), (((annularDecomp2D hK).lAMinus q s / 2 : ℕ) : ℝ) *
        ((annularDecomp2D hK).lB q 0 : ℝ)) =
      (17 * (2 * (K : ℝ)) ^ 3 - 2 * (2 * (K : ℝ)) ^ 2 - 16 * (2 * (K : ℝ))) *
        (2 * (q : ℝ)) ^ 2 := by
  rw [annular_sum_lBeta_sq hK q, annular_sum_lD_mul_lBeta hK q, annular_sum_HMinus_entries hK q]
  ring

/-- Remark 4.5 (`main.tex:1323`) 2D Case I offline storage bound: the exact stored matrix entry
count for `(L_s, U_s)`, `D_s`, and `H_s^-` is bounded above by `17 I³ Mbar² ≤ 19 I³ Mbar²`. -/
theorem annular_caseI_storage_le_19 {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lBeta q s : ℝ) ^ 2) +
      (∑ s : Fin (K - 1 + 1), ((annularDecomp2D hK).lD q s : ℝ) *
        ((annularDecomp2D hK).lBeta q s : ℝ)) +
      (∑ s : Fin (K - 1 + 1), (((annularDecomp2D hK).lAMinus q s / 2 : ℕ) : ℝ) *
        ((annularDecomp2D hK).lB q 0 : ℝ)) ≤
      19 * (2 * (K : ℝ)) ^ 3 * (2 * (q : ℝ)) ^ 2 := by
  rw [annular_caseI_storage_exact hK q]
  have h1 : 17 * (2 * (K : ℝ)) ^ 3 - 2 * (2 * (K : ℝ)) ^ 2 - 16 * (2 * (K : ℝ)) ≤
      19 * (2 * (K : ℝ)) ^ 3 := by
    nlinarith [(by positivity : (0 : ℝ) ≤ (2 * (K : ℝ))), sq_nonneg (2 * (K : ℝ))]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- Leading-order 2D annular Case I total offline flop count (`Remark 4.3`,
`main.tex:1307, 1310–1311, 1323`): `(1744/3) I⁴ Mbar³` (QR sweeps and local system assembly) +
`(8/3) I⁴ Mbar³` (`H_s^-` transfer products) + `(16/3) I⁴ Mbar³` (PLU factorizations) =
`(1768/3) I⁴ Mbar³`. -/
theorem annular_caseI_total_flops_2d (I Mbar : ℝ) :
    (1744 / 3 : ℝ) * I ^ 4 * Mbar ^ 3 + (8 / 3 : ℝ) * I ^ 4 * Mbar ^ 3 +
      (16 / 3 : ℝ) * I ^ 4 * Mbar ^ 3 = (1768 / 3 : ℝ) * I ^ 4 * Mbar ^ 3 := by ring

/-- Leading-order 2D annular Case I online flop count (`Remark 4.3`,
`main.tex:1316, 1319, 1323`): `3 I³ Mbar²` (updating `b_s^-`) + `(8/3) I³ Mbar²` (PLU triangular
solves) = `(17/3) I³ Mbar²`. -/
theorem annular_caseI_online_flops_2d (I Mbar : ℝ) :
    3 * I ^ 3 * Mbar ^ 2 + (8 / 3 : ℝ) * I ^ 3 * Mbar ^ 2 =
      (17 / 3 : ℝ) * I ^ 3 * Mbar ^ 2 := by ring
end Complexity2D

/-! ### 4. Concrete `6 × 6` (`K = 3`) Heterogeneous Multiscale Annular Case I Witness -/
section WitnessFigure3a

private noncomputable def fig3aXNodes (i : Fin 7) : ℝ := (i.val : ℝ) + (i.val : ℝ) ^ 2 / 6
private lemma fig3aXNodes_strictMono : StrictMono fig3aXNodes := fun i j hij ↦ by
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; dsimp [fig3aXNodes]; nlinarith
private noncomputable def fig3aYNodes (j : Fin 7) : ℝ := (j.val : ℝ) + (j.val : ℝ) ^ 2 / 8
private lemma fig3aYNodes_strictMono : StrictMono fig3aYNodes := fun i j hij ↦ by
  have hij' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; dsimp [fig3aYNodes]; nlinarith

/-- Concrete non-uniform `6 × 6` (`K = 3`, `nx = ny = 5`) absorbing 2D $S_1$ mesh with graded
rectangular grid coordinates, spatially varying cross sections `0 < σ_a, σ_T`, and sharp
multiscale mean free path jump (`ε = 1` on outer rings vs `ε = 1 / 10000` on the `2 × 2` core). -/
noncomputable def figure3aMesh2D :
    Mesh2D (1 * (1 + 1)) 5 5 (snBalanced2D (N := 1) le_rfl) :=
  Mesh2D.mkSnOne fig3aXNodes fig3aXNodes_strictMono fig3aYNodes fig3aYNodes_strictMono
    (fun p ↦ 1 + ((p.1.val + p.2.val : ℕ) : ℝ) / 5)
    (fun p ↦ 1 / 2 + (p.1.val : ℝ) / 6 + (p.2.val : ℝ) / 10)
    (fun p ↦ if (ringIndex 3 (by decide) p).val = 2 then 1 / 10000 else 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by split_ifs <;> norm_num)

/-- End-to-end verification of the three-layer `6 × 6` (`K = 3`) concentric annular Case I solver
on `figure3aMesh2D`: confirms ring cell counts `20, 12, 4`, genuine kinetic/diffusive `ε` contrast
(`1` vs `1 / 10000`), `IsAbsorbingSnOne`, local matrix invertibility across all three layers, and
exact equivalence and unique parallel solvability of the Case I online PLU solver. -/
theorem figure3a_annular_caseI_nonvacuous :
    let D := annularDecomp2D (K := 3) (by decide)
    (D.cellsInLayer 0).card = 20 ∧ (D.cellsInLayer 1).card = 12 ∧ (D.cellsInLayer 2).card = 4 ∧
      (figure3aMesh2D.cells (0, 0)).eps = 1 ∧ (figure3aMesh2D.cells (2, 2)).eps = 1 / 10000 ∧
      figure3aMesh2D.IsAbsorbingSnOne ∧
      ∃ C : General2DCache D figure3aMesh2D, (∀ s : Fin 3, IsUnit (C.localMat s)) ∧
        (∀ bdy (β : ∀ s : Fin 3, Fin (D.lBeta (1 * (1 + 1)) s) → ℝ),
          (∀ s : Fin 3, ((C.plu s).L * (C.plu s).U) *ᵥ β s =
            (C.plu s).P *ᵥ C.annularOnlineRhs (D.rhsB bdy 0) s) ↔
            figure3aMesh2D.IsGlobalSolution bdy (D.unpackLayers β)) ∧
        (∀ bdy, ∃! β : ∀ s : Fin 3, Fin (D.lBeta (1 * (1 + 1)) s) → ℝ, ∀ s : Fin 3,
          ((C.plu s).L * (C.plu s).U) *ᵥ β s =
            (C.plu s).P *ᵥ C.annularOnlineRhs (D.rhsB bdy 0) s) := by
  intro D
  have hc0 : (D.cellsInLayer 0).card = 20 := by
    rw [annularDecomp2D_card_cellsInLayer (K := 3) (by decide) 0]; rfl
  have hc1 : (D.cellsInLayer 1).card = 12 := by
    rw [annularDecomp2D_card_cellsInLayer (K := 3) (by decide) 1]; rfl
  have hc2 : (D.cellsInLayer 2).card = 4 := by
    rw [annularDecomp2D_card_cellsInLayer (K := 3) (by decide) 2]; rfl
  have heps0 : (figure3aMesh2D.cells (0, 0)).eps = 1 := by
    have hr0 : (ringIndex 3 (by decide) (0, 0)).val ≠ 2 := by decide
    change (if (ringIndex 3 (by decide) (0, 0)).val = 2 then (1 / 10000 : ℝ) else 1) = 1
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hr0
  have heps2 : (figure3aMesh2D.cells (2, 2)).eps = 1 / 10000 := by
    have hr2 : (ringIndex 3 (by decide) (2, 2)).val = 2 := by decide
    change (if (ringIndex 3 (by decide) (2, 2)).val = 2 then (1 / 10000 : ℝ) else 1) = 1 / 10000
    exact ite_eq_left_iff.mpr fun h ↦ absurd hr2 h
  have hAbs : figure3aMesh2D.IsAbsorbingSnOne :=
    Mesh2D.mkSnOne_isAbsorbingSnOne _ _ _ _ _ _ _ _ _ _ fun _ ↦ by positivity
  obtain ⟨C⟩ := exists_general2DCache D figure3aMesh2D
  exact ⟨hc0, hc1, hc2, heps0, heps2, hAbs, C, C.isUnit_localMat_of_trivial_kernel
    (figure3aMesh2D.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hAbs),
    C.annularCaseI_plu_eq_iff_of_isAbsorbingSnOne hAbs,
    C.existsUnique_annularCaseI_of_isAbsorbingSnOne hAbs⟩
end WitnessFigure3a
end Papers.arxiv_2401_03147
