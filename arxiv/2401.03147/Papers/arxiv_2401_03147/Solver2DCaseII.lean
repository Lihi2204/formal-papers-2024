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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_03147.LayerSweeps2D
public import Papers.arxiv_2401_03147.WellPosed2D
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 2D Case II Offline/Online Solver, Swapped-Block Source Discrepancy, and Example 3

Formalizes the 2D Case II offline/online solver (`main.tex:1327–1402`) and Example 3 benchmark
(`main.tex:1587–1712`) for `arXiv:2401.03147v1` under standard Lean axioms.

## Source correspondence & errata
- Section 4.2 (`main.tex:1327–1402`, `\label{b1}`–`\label{bs}`) & Section 5.2 Ex. 3 (`1587–1712`).
- Section 4.2 (`main.tex:1367–1377`, `\eqref{bs}`, `arXiv:2401.03147v1`): `\eqref{bs}` swaps
  blocks 3 (`b_s^-`) and 4 (`b_s^+`) vs `M_s = [B_s; D_s; M_s^-; M_s^+]` (`\eqref{ass2d}`), with
  slips `F_{s,s'}^+` for `F_{s,s'}^-` (`1364`) and `0_{l_1^D}` for `0_{l_s^D}` (`1369`).
  `figure3bDecomp_lAMinus_ne_lAPlus` shows unequal row counts; `errata_2D_caseII_swapped_bs_false`
  proves on an absorbing `3 × 3` $S_1$ mesh (`errataBsDecomp_half_eq`) that the swapped RHS
  differs from `CaseIICache2D.onlineExtRhs` and admits no global solution. -/
@[expose] public section
namespace Papers.arxiv_2401_03147
open scoped BigOperators Matrix

/-! ### 1. Offline Backward Transfer Matrices `F_{s,s'}^+` and Closed-Form Expansion -/
private lemma submatrix_cast_mulVec_eq_iff {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    {M : Matrix (Fin m₂) (Fin n) ℝ} {x : Fin n → ℝ} {v : Fin m₂ → ℝ} :
    (M.submatrix (Fin.cast h) id) *ᵥ x = v ∘ Fin.cast h ↔ M *ᵥ x = v :=
  ⟨fun hm ↦ funext fun i ↦ by simpa [Matrix.mulVec] using congrFun hm (Fin.cast h.symm i),
   fun hm ↦ funext fun i ↦ by simpa [Matrix.mulVec] using congrFun hm (Fin.cast h i)⟩
private lemma submatrix_cast_mulVec_eq_zero_iff {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    {M : Matrix (Fin m₂) (Fin n) ℝ} {x : Fin n → ℝ} :
    (M.submatrix (Fin.cast h) id) *ᵥ x = 0 ↔ M *ᵥ x = 0 := submatrix_cast_mulVec_eq_iff h (v := 0)
private lemma eq_of_isUnit_mulVec_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    {u v : Fin n → ℝ} (h : M *ᵥ u = M *ᵥ v) : u = v := by
  have hi := congrArg M⁻¹.mulVec h; rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec,
    Matrix.one_mulVec] at hi

namespace BackwardSweep2D
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L} {G : Mesh2D q nx ny Q}
/-- Offline backward transfer matrices mapping boundary inflow on `s' > s` into `b_s^+`. -/
noncomputable def matFPlus (bwd : BackwardSweep2D D G) (s s' : Fin (L + 1)) :
    Matrix (Fin (D.lAPlus q s / 2)) (Fin (D.lB q s')) ℝ := Fin.reverseInduction
  (motive := fun t ↦ ∀ t', Matrix (Fin (D.lAPlus q t / 2)) (Fin (D.lB q t')) ℝ) (fun _ ↦ 0)
  (fun j ih t' ↦ if ht' : t' = j.succ then -(bwd.blockX j).submatrix id (Fin.cast
    (congrArg (D.lB q) ht')) else if j.succ < t' then -bwd.blockZ j * ih t' else 0) s s'
/-- When `s' ≤ s`, `bwd.matFPlus s s'` vanishes identically. -/
theorem matFPlus_of_le (bwd : BackwardSweep2D D G) {s s' : Fin (L + 1)} (hle : s' ≤ s) :
    bwd.matFPlus s s' = 0 := by
  revert hle; refine Fin.lastCases (fun _ ↦ by
    dsimp only [matFPlus]; rw [Fin.reverseInduction_last]) (fun j hle ↦ ?_) s
  have hlt := lt_of_le_of_lt hle j.castSucc_lt_succ; dsimp only [matFPlus]
  rw [Fin.reverseInduction_castSucc, dite_eq_right_of_eq_false (eq_false hlt.ne)]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hlt h).elim
/-- Adjacent backward transfer matrix identity `matFPlus j.castSucc j.succ = -blockX j`. -/
@[simp] theorem matFPlus_castSucc_succ (bwd : BackwardSweep2D D G) (j : Fin L) :
    bwd.matFPlus j.castSucc j.succ = -bwd.blockX j := by
  dsimp only [matFPlus]
  rw [Fin.reverseInduction_castSucc, dite_eq_left_of_eq_true (eq_true rfl)]; rfl
/-- Multi-step backward transfer recurrence for `j.succ < s'`. -/
theorem matFPlus_castSucc_of_lt (bwd : BackwardSweep2D D G) {j : Fin L} {s' : Fin (L + 1)}
    (hlt : j.succ < s') :
    bwd.matFPlus j.castSucc s' = -bwd.blockZ j * bwd.matFPlus j.succ s' := by
  dsimp only [matFPlus]; rw [Fin.reverseInduction_castSucc,
    dite_eq_right_of_eq_false (eq_false hlt.ne'), ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
/-- Closed-form expansion of `bwd.rhs bdy s` over exterior boundary inflow blocks `s' > s`. -/
theorem rhs_eq_sum_matFPlus (bwd : BackwardSweep2D D G) (bdy : BoundaryInflow2D q nx ny)
    (s : Fin (L + 1)) :
    bwd.rhs bdy s = ∑ s' ∈ Finset.univ.filter (s < ·), bwd.matFPlus s s' *ᵥ D.rhsB bdy s' := by
  refine Fin.reverseInduction (by rw [bwd.rhs_last]; exact (Finset.sum_eq_zero fun s' hs' ↦
    (not_lt_of_ge (Fin.le_last s') (Finset.mem_filter.mp hs').2).elim).symm) (fun j ih ↦ ?_) s
  have hflt : Finset.univ.filter (j.castSucc < ·) =
      insert j.succ (Finset.univ.filter (j.succ < ·)) := by
    ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have htail : (∑ s' ∈ Finset.univ.filter (j.succ < ·), bwd.matFPlus j.castSucc s' *ᵥ
      D.rhsB bdy s') = -(bwd.blockZ j *ᵥ ∑ s' ∈ Finset.univ.filter (j.succ < ·),
      bwd.matFPlus j.succ s' *ᵥ D.rhsB bdy s') := by
    rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    rw [bwd.matFPlus_castSucc_of_lt (Finset.mem_filter.mp hs').2]
    rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  rw [hflt, Finset.sum_insert (by simp), bwd.matFPlus_castSucc_succ, Matrix.neg_mulVec, htail,
    ← ih, bwd.rhs_castSucc, sub_eq_add_neg]
/-- Unfiltered full-layer sum form of `rhs_eq_sum_matFPlus`. -/
theorem rhs_eq_sum_univ_matFPlus (bwd : BackwardSweep2D D G) (bdy : BoundaryInflow2D q nx ny)
    (s : Fin (L + 1)) :
    bwd.rhs bdy s = ∑ s' : Fin (L + 1), bwd.matFPlus s s' *ᵥ D.rhsB bdy s' := by
  rw [bwd.rhs_eq_sum_matFPlus bdy s, Finset.sum_filter]; refine Finset.sum_congr rfl fun s' _ ↦
    if hlt : s < s' then ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    else by simp [hlt, bwd.matFPlus_of_le (not_lt.mp hlt)]
/-- Strict offline invariance of `matFPlus` when material parameters inside layer `0` vary. -/
@[simp] theorem transportAboveZero_matFPlus {G₂ : Mesh2D q nx ny Q} (bwd : BackwardSweep2D D G)
    (hx : G.xNodes = G₂.xNodes) (hy : G.yNodes = G₂.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G.cells p = G₂.cells p ∧ HEq (G.basis p) (G₂.basis p)) :
    (bwd.transportAboveZero hx hy hout).matFPlus = bwd.matFPlus := rfl
end BackwardSweep2D

/-! ### 2. Modified Case II Forward Sweep, Transfer Matrices, and Exterior Kernel -/
private lemma fin_ne_zero_induction {L : ℕ} (hL : 0 < L) {P : ∀ s : Fin (L + 1), s ≠ 0 → Prop}
    (hbase : P (⟨0, hL⟩ : Fin L).succ (Fin.succ_ne_zero _))
    (hstep : ∀ j : {j : Fin L // 0 < j.val},
      P j.1.castSucc (Fin.ne_of_gt (Fin.lt_def.mpr j.2)) → P j.1.succ (Fin.succ_ne_zero j.1)) :
    ∀ (s : Fin (L + 1)) (hs : s ≠ 0), P s hs := Fin.induction (fun hs ↦ (hs rfl).elim)
  fun j ih _ ↦ if hj : 0 < j.val then hstep ⟨j, hj⟩ (ih (Fin.ne_of_gt (Fin.lt_def.mpr hj)))
    else (Fin.ext (Nat.eq_zero_of_not_pos hj) : j = ⟨0, hL⟩) ▸ hbase
/-- Modified Case II forward 2D QR sweep on `D : LayerDecomp2D nx ny L` (`0 < L`). -/
structure CaseIIForwardSweep2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) (hL : 0 < L) where
  /-- Propagated forward constraint matrices of size `(lAMinus q s / 2) × lBeta q s`. -/
  mat : ∀ s : Fin (L + 1), Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ
  /-- Empty initial constraint on layer `0`. -/
  mat_zero : mat 0 = 0
  /-- Direct half-range incoming interface initialization on the first exterior layer. -/
  mat_one : mat (⟨0, hL⟩ : Fin L).succ =
    (D.matAInMinus G ⟨0, hL⟩).submatrix (Fin.cast (D.lAMinus_succ_div_two q ⟨0, hL⟩)) id
  /-- Four-block QR elimination step on exterior layers `0 < j`. -/
  qrStep : ∀ j : {j : Fin L // 0 < j.val}, FourBlockQRElim (D.matB G j.1.castSucc)
    (D.matD G j.1.castSucc) (D.matAPlus G j.1) (mat j.1.castSucc) (D.fwd_qr_hsize q j.1)
  /-- Forward matrix recurrence for exterior steps `0 < j`. -/
  mat_succ_of_pos : ∀ j : {j : Fin L // 0 < j.val}, mat j.1.succ =
    ((qrStep j).W * D.matAMinus G j.1).submatrix (Fin.cast (D.lAMinus_succ_div_two q j.1)) id
/-- Unconditional existence of a `CaseIIForwardSweep2D D G hL` for any `0 < L`. -/
theorem exists_caseIIForwardSweep2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q) (hL : 0 < L) :
    Nonempty (CaseIIForwardSweep2D D G hL) := by
  let cQR (j : Fin L) (mP) := Classical.choice (exists_fourBlockQRElim (D.matB G j.castSucc)
    (D.matD G j.castSucc) (D.matAPlus G j) mP (D.fwd_qr_hsize q j))
  let mat (s : Fin (L + 1)) : Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q s)) ℝ :=
    Fin.induction 0 (fun j mP ↦ if hj : 0 < j.val then
      ((cQR j mP).W * D.matAMinus G j).submatrix (Fin.cast (D.lAMinus_succ_div_two q j)) id
    else (D.matAInMinus G ⟨0, hL⟩).submatrix (Fin.cast ((D.lAMinus_succ_div_two q j).trans
      (congrArg (D.lHalfInter q) (Fin.ext (Nat.eq_zero_of_not_pos hj))))) (Fin.cast (congrArg
      (fun k : Fin L ↦ D.lBeta q k.succ) (Fin.ext (Nat.eq_zero_of_not_pos hj))))) s
  refine ⟨⟨mat, Fin.induction_zero _ _, ?_, fun j ↦ cQR j.1 (mat j.1.castSucc), fun j ↦ ?_⟩⟩ <;>
    dsimp only [mat] <;> rw [Fin.induction_succ]
  · rw [dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero 0))]; rfl
  · rw [dite_eq_left_of_eq_true (eq_true j.2)]

namespace CaseIIForwardSweep2D
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L}
  {G : Mesh2D q nx ny Q} {hL : 0 < L} (sw : CaseIIForwardSweep2D D G hL)
/-- Reindexed `X` block on exterior step `j` (`0 < j.1.val`). -/
noncomputable def blockX (j : {j : Fin L // 0 < j.val}) : Matrix (Fin (D.lAMinus q j.1.succ / 2))
    (Fin (D.lB q j.1.castSucc)) ℝ :=
  (sw.qrStep j).X.submatrix (Fin.cast (D.lAMinus_succ_div_two q j.1)) id
/-- Reindexed `Z` block on exterior step `j` (`0 < j.1.val`). -/
noncomputable def blockZ (j : {j : Fin L // 0 < j.val}) : Matrix (Fin (D.lAMinus q j.1.succ / 2))
    (Fin (D.lAMinus q j.1.castSucc / 2)) ℝ :=
  (sw.qrStep j).Z.submatrix (Fin.cast (D.lAMinus_succ_div_two q j.1)) id
/-- Propagated Case II forward right-hand sides initialized by `0` and `g₀`. -/
noncomputable def rhs (bdy : BoundaryInflow2D q nx ny) (g₀ : Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ)
    (s : Fin (L + 1)) : Fin (D.lAMinus q s / 2) → ℝ := Fin.induction 0 (fun j ih ↦
  if hj : 0 < j.val then -(sw.blockX ⟨j, hj⟩ *ᵥ D.rhsB bdy j.castSucc) - sw.blockZ ⟨j, hj⟩ *ᵥ ih
  else g₀ ∘ Fin.cast ((D.lAMinus_succ_div_two q j).trans
    (congrArg (D.lHalfInter q) (Fin.ext (Nat.eq_zero_of_not_pos hj))))) s
@[simp, grind =] theorem rhs_zero (bdy : BoundaryInflow2D q nx ny) (g₀) :
    sw.rhs bdy g₀ 0 = 0 := Fin.induction_zero _ _
@[grind =] theorem rhs_one (bdy : BoundaryInflow2D q nx ny) (g₀) :
    sw.rhs bdy g₀ (⟨0, hL⟩ : Fin L).succ = g₀ ∘ Fin.cast (D.lAMinus_succ_div_two q ⟨0, hL⟩) := by
  dsimp only [rhs]
  rw [Fin.induction_succ, dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero 0))]
@[simp, grind =] theorem rhs_succ_of_pos (bdy : BoundaryInflow2D q nx ny) (g₀)
    (j : {j : Fin L // 0 < j.val}) : sw.rhs bdy g₀ j.1.succ =
    -(sw.blockX j *ᵥ D.rhsB bdy j.1.castSucc) - sw.blockZ j *ᵥ sw.rhs bdy g₀ j.1.castSucc := by
  dsimp only [rhs]; rw [Fin.induction_succ, dite_eq_left_of_eq_true (eq_true j.2)]
@[simp] theorem rhs_zero_zero (s : Fin (L + 1)) : sw.rhs 0 0 s = 0 :=
  Fin.induction (sw.rhs_zero 0 0) (fun j ih ↦ if hj : 0 < j.val then by
    simp [sw.rhs_succ_of_pos 0 0 ⟨j, hj⟩, ih] else by
    obtain rfl : j = ⟨0, hL⟩ := Fin.ext (Nat.eq_zero_of_not_pos hj); rw [sw.rhs_one]; rfl) s
/-- Offline Case II forward transfer matrices (`0 < s'.val` and `s' < s`). -/
noncomputable def matFMinus (s s' : Fin (L + 1)) : Matrix (Fin (D.lAMinus q s / 2))
    (Fin (D.lB q s')) ℝ := Fin.induction (motive := fun t ↦ ∀ t', Matrix (Fin (D.lAMinus q t / 2))
  (Fin (D.lB q t')) ℝ) (fun _ ↦ 0) (fun j ih t' ↦ if hj : 0 < j.val then if ht' : t' = j.castSucc
  then -(sw.blockX ⟨j, hj⟩).submatrix id (Fin.cast (congrArg (D.lB q) ht'))
  else if 0 < t'.val ∧ t' < j.castSucc then -sw.blockZ ⟨j, hj⟩ * ih t' else 0 else 0) s s'
@[simp] theorem matFMinus_zero (s' : Fin (L + 1)) : sw.matFMinus 0 s' = 0 := rfl
theorem matFMinus_one (s' : Fin (L + 1)) :
    sw.matFMinus (⟨0, hL⟩ : Fin L).succ s' = 0 := by
  dsimp only [matFMinus]
  rw [Fin.induction_succ, dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero 0))]
/-- Outside the strict exterior window `0 < s'.val ∧ s' < s`, `matFMinus s s'` vanishes. -/
theorem matFMinus_of_not_bounds {s s' : Fin (L + 1)} (h : ¬ (0 < s'.val ∧ s' < s)) :
    sw.matFMinus s s' = 0 := by
  revert h; refine Fin.induction (fun _ ↦ sw.matFMinus_zero s') (fun j _ hnot ↦ ?_) s
  by_cases hj : 0 < j.val
  · have hne : s' ≠ j.castSucc := fun heq ↦ hnot ⟨heq ▸ hj, heq ▸ j.castSucc_lt_succ⟩
    dsimp only [matFMinus]; rw [Fin.induction_succ, dite_eq_left_of_eq_true (eq_true hj),
      dite_eq_right_of_eq_false (eq_false hne)]
    exact ite_eq_right_iff.mpr fun ⟨hp, hl⟩ ↦ (hnot ⟨hp, hl.trans j.castSucc_lt_succ⟩).elim
  · exact (Fin.ext (Nat.eq_zero_of_not_pos hj) : j = ⟨0, hL⟩) ▸ sw.matFMinus_one s'
/-- Adjacent exterior forward transfer identity `matFMinus j.1.succ j.1.castSucc = -blockX j`. -/
@[simp] theorem matFMinus_succ_castSucc_of_pos (j : {j : Fin L // 0 < j.val}) :
    sw.matFMinus j.1.succ j.1.castSucc = -sw.blockX j := by
  dsimp only [matFMinus]; rw [Fin.induction_succ, dite_eq_left_of_eq_true (eq_true j.2),
    dite_eq_left_of_eq_true (eq_true rfl)]; rfl
/-- Multi-step exterior forward transfer recurrence for `0 < s'.val` and `s' < j.1.castSucc`. -/
theorem matFMinus_succ_of_lt (j : {j : Fin L // 0 < j.val}) {s' : Fin (L + 1)} (hs'0 : 0 < s'.val)
    (hlt : s' < j.1.castSucc) :
    sw.matFMinus j.1.succ s' = -sw.blockZ j * sw.matFMinus j.1.castSucc s' := by
  dsimp only [matFMinus]; rw [Fin.induction_succ, dite_eq_left_of_eq_true (eq_true j.2),
    dite_eq_right_of_eq_false (eq_false hlt.ne), ite_eq_left_iff.mpr fun h ↦ (h ⟨hs'0, hlt⟩).elim]
/-- Offline-invariant core matrix propagating outgoing layer-`0` flux `g₀` into `b_s^-`. -/
noncomputable def matHCore (s : Fin (L + 1)) : Matrix (Fin (D.lAMinus q s / 2))
    (Fin (D.lHalfInter q ⟨0, hL⟩)) ℝ := Fin.induction 0 (fun j ih ↦ if hj : 0 < j.val then
  -sw.blockZ ⟨j, hj⟩ * ih else (1 : Matrix (Fin (D.lHalfInter q ⟨0, hL⟩))
    (Fin (D.lHalfInter q ⟨0, hL⟩)) ℝ).submatrix (Fin.cast ((D.lAMinus_succ_div_two q j).trans
      (congrArg (D.lHalfInter q) (Fin.ext (Nat.eq_zero_of_not_pos hj))))) id) s
@[simp] theorem matHCore_zero : sw.matHCore 0 = 0 := Fin.induction_zero _ _
theorem matHCore_one : sw.matHCore (⟨0, hL⟩ : Fin L).succ = (1 : Matrix
    (Fin (D.lHalfInter q ⟨0, hL⟩)) (Fin (D.lHalfInter q ⟨0, hL⟩)) ℝ).submatrix
      (Fin.cast (D.lAMinus_succ_div_two q ⟨0, hL⟩)) id := by
  dsimp only [matHCore]
  rw [Fin.induction_succ, dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero 0))]
@[simp] theorem matHCore_succ_of_pos (j : {j : Fin L // 0 < j.val}) :
    sw.matHCore j.1.succ = -sw.blockZ j * sw.matHCore j.1.castSucc := by
  dsimp only [matHCore]; rw [Fin.induction_succ, dite_eq_left_of_eq_true (eq_true j.2)]
/-- Coupled interface transfer matrix `matHCore s * matAOutPlus` mapping `β₀` into `b_s^-`. -/
noncomputable def matH (G' : Mesh2D q nx ny Q) (s : Fin (L + 1)) :
    Matrix (Fin (D.lAMinus q s / 2)) (Fin (D.lBeta q 0)) ℝ :=
  sw.matHCore s * D.matAOutPlus G' ⟨0, hL⟩
/-- Closed-form expansion of `sw.rhs bdy g₀ s` on exterior layers `s ≠ 0`. -/
theorem rhs_eq_sum_matFMinus_add_matHCore (bdy : BoundaryInflow2D q nx ny)
    (g₀ : Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ) {s : Fin (L + 1)} (hs : s ≠ 0) :
    sw.rhs bdy g₀ s = (∑ s' ∈ Finset.univ.filter (fun t : Fin (L + 1) ↦ 0 < t.val ∧ t < s),
      sw.matFMinus s s' *ᵥ D.rhsB bdy s') + sw.matHCore s *ᵥ g₀ := by
  refine fin_ne_zero_induction (P := fun t _ ↦ sw.rhs bdy g₀ t = (∑ s' ∈ Finset.univ.filter
    (fun r : Fin (L + 1) ↦ 0 < r.val ∧ r < t), sw.matFMinus t s' *ᵥ D.rhsB bdy s') +
    sw.matHCore t *ᵥ g₀) hL ?_ (fun j ih ↦ ?_) s hs
  · rw [Finset.filter_eq_empty_iff.mpr fun t _ ⟨_, hlt⟩ ↦ by change t.val < 1 at hlt; omega,
      Finset.sum_empty, zero_add, sw.rhs_one, sw.matHCore_one]
    ext r; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · let flt (b : Fin (L + 1)) := Finset.univ.filter (fun t : Fin (L + 1) ↦ 0 < t.val ∧ t < b)
    have hflt : flt j.1.succ = insert j.1.castSucc (flt j.1.castSucc) := by
      ext t; simp only [flt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; have := j.2; omega
    have htail : (∑ s' ∈ flt j.1.castSucc, sw.matFMinus j.1.succ s' *ᵥ D.rhsB bdy s') =
        -(sw.blockZ j *ᵥ ∑ s' ∈ flt j.1.castSucc, sw.matFMinus j.1.castSucc s' *ᵥ
          D.rhsB bdy s') := by
      rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s' h ↦ ?_
      rcases (Finset.mem_filter.mp h).2 with ⟨h0, hl⟩
      rw [sw.matFMinus_succ_of_lt j h0 hl, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    change sw.rhs bdy g₀ j.1.succ = (∑ s' ∈ flt j.1.succ, _) + _
    rw [sw.rhs_succ_of_pos bdy g₀ j, ih, Matrix.mulVec_add, hflt, Finset.sum_insert
      (by simp [flt]), sw.matFMinus_succ_castSucc_of_pos j, Matrix.neg_mulVec,
      sw.matHCore_succ_of_pos j, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec, htail]
    abel
/-- Closed-form expansion of `sw.rhs bdy (D.matAOutPlus G' ⟨0, hL⟩ *ᵥ β₀) s` for `s ≠ 0`. -/
theorem rhs_eq_sum_matFMinus_add_matH (G' : Mesh2D q nx ny Q) (bdy : BoundaryInflow2D q nx ny)
    (β₀ : Fin (D.lBeta q 0) → ℝ) {s : Fin (L + 1)} (hs : s ≠ 0) :
    sw.rhs bdy (D.matAOutPlus G' ⟨0, hL⟩ *ᵥ β₀) s = (∑ s' ∈ Finset.univ.filter
      (fun t : Fin (L + 1) ↦ 0 < t.val ∧ t < s), sw.matFMinus s s' *ᵥ D.rhsB bdy s') +
      sw.matH G' s *ᵥ β₀ :=
  (sw.rhs_eq_sum_matFMinus_add_matHCore bdy _ hs).trans <|
    congrArg _ (Matrix.mulVec_mulVec β₀ (sw.matHCore s) (D.matAOutPlus G' ⟨0, hL⟩))
/-- Soundness of `CaseIIForwardSweep2D` on any solution of `D.IsExteriorSolution`. -/
theorem mulVec_eq_of_isExteriorSolution {bdy : BoundaryInflow2D q nx ny}
    {g₀ : Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ} {β : D.ExteriorVec q}
    (hsol : D.IsExteriorSolution G hL (fun s ↦ D.rhsB bdy s.1) g₀ β)
    (s : {s : Fin (L + 1) // s ≠ 0}) : sw.mat s.1 *ᵥ β s = sw.rhs bdy g₀ s.1 := by
  rcases hsol with ⟨hB, hD, _, hA⟩
  refine fin_ne_zero_induction (P := fun t ht ↦ sw.mat t *ᵥ β ⟨t, ht⟩ = sw.rhs bdy g₀ t)
    hL ?_ (fun j ih ↦ ?_) s.1 s.2
  · rwa [sw.mat_one, sw.rhs_one, submatrix_cast_mulVec_eq_iff (D.lAMinus_succ_div_two q ⟨0, hL⟩)]
  · rw [sw.mat_succ_of_pos j, sw.rhs_succ_of_pos bdy g₀ j]; dsimp only [blockX, blockZ]
    have hbd : j.1.castSucc ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr j.2)
    rw [show -((sw.qrStep j).X.submatrix (Fin.cast (D.lAMinus_succ_div_two q j.1)) id *ᵥ
        D.rhsB bdy j.1.castSucc) - (sw.qrStep j).Z.submatrix (Fin.cast _) id *ᵥ
        sw.rhs bdy g₀ j.1.castSucc = (-((sw.qrStep j).X *ᵥ D.rhsB bdy j.1.castSucc) -
        (sw.qrStep j).Z *ᵥ sw.rhs bdy g₀ j.1.castSucc) ∘ Fin.cast _ from rfl,
      submatrix_cast_mulVec_eq_iff (D.lAMinus_succ_div_two q j.1), (sw.qrStep j).elim_eq
        (D.fwd_qr_top_eq_lBeta q j.1).symm.le (hB ⟨j.1.castSucc, hbd⟩)
        (hD ⟨j.1.castSucc, hbd⟩) (hA j) ih, neg_add_rev, sub_eq_add_neg]; abel
/-- Soundness of `CaseIIForwardSweep2D` on any global 2D TFPM solution `G.IsGlobalSolution`. -/
theorem mulVec_eq_of_isGlobalSolution {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α)
    (s : Fin (L + 1)) :
    sw.mat s *ᵥ D.packLayer α s = sw.rhs bdy (D.matAOutPlus G ⟨0, hL⟩ *ᵥ D.packLayer α 0) s :=
  (eq_or_ne s 0).elim (fun hs ↦ by subst hs; rw [sw.mat_zero, sw.rhs_zero, Matrix.zero_mulVec])
    fun hs ↦ sw.mulVec_eq_of_isExteriorSolution
      (D.isExteriorSolution_of_isGlobalSolution G hL hsol) ⟨s, hs⟩
end CaseIIForwardSweep2D

private def ExtHomogPrefix {nx ny L q : ℕ} {Q : BalancedQuad2D q} (D : LayerDecomp2D nx ny L)
    (G : Mesh2D q nx ny Q) (hL : 0 < L) (s : Fin (L + 1)) (u : Fin (D.lBeta q s) → ℝ) : Prop :=
  ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
    β s = u ∧ D.matAInMinus G ⟨0, hL⟩ *ᵥ β (⟨0, hL⟩ : Fin L).succ = 0 ∧
    (∀ t : Fin (L + 1), 0 < t.val → t < s → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
    ∀ r : {r : Fin L // 0 < r.val}, r.1.succ ≤ s →
      D.matAPlus G r.1 *ᵥ β r.1.castSucc = D.matAMinus G r.1 *ᵥ β r.1.succ
private lemma isExteriorSolution_splice {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    {D : LayerDecomp2D nx ny L} {G : Mesh2D q nx ny Q} {hL : 0 < L}
    {s : {s : Fin (L + 1) // s ≠ 0}} {u : Fin (D.lBeta q s.1) → ℝ}
    (hBu : D.matB G s.1 *ᵥ u = 0) (hDu : D.matD G s.1 *ᵥ u = 0)
    {βL βR : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ} (hLs : βL s.1 = u)
    (hL0 : D.matAInMinus G ⟨0, hL⟩ *ᵥ βL (⟨0, hL⟩ : Fin L).succ = 0)
    (hLBD : ∀ t, 0 < t.val → t < s.1 → D.matB G t *ᵥ βL t = 0 ∧ D.matD G t *ᵥ βL t = 0)
    (hLA : ∀ r : {r : Fin L // 0 < r.val}, r.1.succ ≤ s.1 →
      D.matAPlus G r.1 *ᵥ βL r.1.castSucc = D.matAMinus G r.1 *ᵥ βL r.1.succ)
    (hRs : βR s.1 = u) (hRBD : ∀ t, s.1 < t → D.matB G t *ᵥ βR t = 0 ∧ D.matD G t *ᵥ βR t = 0)
    (hRA : ∀ j : Fin L, s.1 ≤ j.castSucc →
      D.matAPlus G j *ᵥ βR j.castSucc = D.matAMinus G j *ᵥ βR j.succ) :
    ∃ γ : D.ExteriorVec q, γ s = u ∧ D.IsExteriorSolution G hL 0 0 γ := by
  let γ : D.ExteriorVec q := fun t ↦ if t.1 ≤ s.1 then βL t.1 else βR t.1
  have hγL (t : {t : Fin (L + 1) // t ≠ 0}) (ht : t.1 ≤ s.1) : γ t = βL t.1 :=
    ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  have hγR (t : {t : Fin (L + 1) // t ≠ 0}) (ht : s.1 ≤ t.1) : γ t = βR t.1 := by
    dsimp only [γ]; split_ifs with h <;> [rw [le_antisymm h ht, hLs, hRs]; rfl]
  refine ⟨γ, (hγL s le_rfl).trans hLs, fun t ↦ ?_, fun t ↦ ?_,
    by rw [hγL ⟨(⟨0, hL⟩ : Fin L).succ, Fin.succ_ne_zero _⟩
        (Fin.le_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ s.2 (Fin.ext h0)))]; exact hL0,
    fun j ↦ if hj : j.1.succ ≤ s.1 then by
      rw [hγL _ (j.1.castSucc_lt_succ.le.trans hj), hγL _ hj]; exact hLA j hj
    else by have hle := Fin.le_castSucc_iff.mpr (not_le.mp hj); rw [hγR _ hle,
      hγR _ (hle.trans j.1.castSucc_lt_succ.le)]; exact hRA j.1 hle⟩ <;>
  · rcases lt_trichotomy t.1 s.1 with hlt | heq | hgt
    · rw [hγL t hlt.le]; first
      | exact (hLBD t.1 (Nat.pos_of_ne_zero fun h0 ↦ t.2 (Fin.ext h0)) hlt).1
      | exact (hLBD t.1 (Nat.pos_of_ne_zero fun h0 ↦ t.2 (Fin.ext h0)) hlt).2
    · rw [hγL t heq.le]
      have ht_eq : t = s := Subtype.ext heq
      subst ht_eq; rwa [hLs]
    · rw [hγR t hgt.le]; first | exact (hRBD t.1 hgt).1 | exact (hRBD t.1 hgt).2

namespace CaseIIForwardSweep2D
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L}
  {G : Mesh2D q nx ny Q} {hL : 0 < L} (sw : CaseIIForwardSweep2D D G hL)
/-- Homogeneous kernel characterization of `sw.mat s *ᵥ u = 0` on exterior layers `s ≠ 0`. -/
theorem mat_mulVec_eq_zero_iff_of_exterior_trivial_kernel
    (hext : ∀ β, D.IsExteriorSolution G hL 0 0 β → β = 0) {s : Fin (L + 1)} (hs : s ≠ 0)
    (u : Fin (D.lBeta q s) → ℝ) : sw.mat s *ᵥ u = 0 ↔
    ∃ β : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ,
      β s = u ∧ D.matAInMinus G ⟨0, hL⟩ *ᵥ β (⟨0, hL⟩ : Fin L).succ = 0 ∧
      (∀ t : Fin (L + 1), 0 < t.val → t < s → D.matB G t *ᵥ β t = 0 ∧ D.matD G t *ᵥ β t = 0) ∧
      ∀ r : {r : Fin L // 0 < r.val}, r.1.succ ≤ s →
        D.matAPlus G r.1 *ᵥ β r.1.castSucc = D.matAMinus G r.1 *ᵥ β r.1.succ := by
  change sw.mat s *ᵥ u = 0 ↔ ExtHomogPrefix D G hL s u; revert u
  refine fin_ne_zero_induction (P := fun s _ ↦ ∀ u, sw.mat s *ᵥ u = 0 ↔ ExtHomogPrefix D G hL s u)
    hL ?_ (fun j ih u ↦ ?_) s hs
  · intro u; rw [sw.mat_one, submatrix_cast_mulVec_eq_zero_iff (D.lAMinus_succ_div_two q ⟨0, hL⟩)]
    refine ⟨fun hu ↦ ⟨Function.update (0 : ∀ t, Fin (D.lBeta q t) → ℝ) (⟨0, hL⟩ : Fin L).succ u,
      by simp, by simpa using hu,
      fun t _ hlt ↦ by change t.val < 1 at hlt; omega,
      fun r hr ↦ by change r.1.val + 1 ≤ 1 at hr; have := r.2; omega⟩,
      fun ⟨β, hβu, hA0, _, _⟩ ↦ hβu ▸ hA0⟩
  · have hinj (x) (hBx : D.matB G j.1.castSucc *ᵥ x = 0) (hDx : D.matD G j.1.castSucc *ᵥ x = 0)
        (hAx : D.matAPlus G j.1 *ᵥ x = 0) (hMx : sw.mat j.1.castSucc *ᵥ x = 0) : x = 0 := by
      obtain ⟨β, hβx, hβ0, hβBD, hβA⟩ := (ih x).mp hMx
      let βR : ∀ t : Fin (L + 1), Fin (D.lBeta q t) → ℝ := Function.update 0 j.1.castSucc x
      obtain ⟨γ, hγx, hγ_sol⟩ := isExteriorSolution_splice
        (s := ⟨j.1.castSucc, Fin.ne_of_gt (Fin.lt_def.mpr j.2)⟩) hBx hDx hβx hβ0 hβBD hβA
        (Function.update_self _ _ _)
        (fun t ht ↦ by dsimp only [βR]; rw [Function.update_of_ne ht.ne']
                       exact ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩)
        fun r hr ↦ by
          dsimp only [βR]; rw [Function.update_of_ne (lt_of_le_of_lt hr r.castSucc_lt_succ).ne']
          rcases eq_or_lt_of_le hr with heq | hlt
          · rw [← Fin.castSucc_inj.mp heq, Function.update_self, hAx]
            exact (Matrix.mulVec_zero _).symm
          · rw [Function.update_of_ne hlt.ne']; simp
      exact hγx.symm.trans (congrFun (hext γ hγ_sol) _)
    have helim := (sw.qrStep j).elim_iff (D.fwd_qr_top_eq_lBeta q j.1) hinj (D.matAMinus G j.1) u
      0 0
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, neg_zero,
      ← submatrix_cast_mulVec_eq_zero_iff (D.lAMinus_succ_div_two q j.1),
      ← sw.mat_succ_of_pos j] at helim
    rw [← helim]; refine ⟨?_, fun ⟨β', hβ'u, hβ'0, hβ'BD, hβ'A⟩ ↦ ?_⟩
    · rintro ⟨x, hBx, hDx, hAx, hMx⟩; obtain ⟨β, hβx, hβ0, hβBD, hβA⟩ := (ih x).mp hMx
      refine ⟨Function.update β j.1.succ u, Function.update_self j.1.succ u β,
        by rwa [Function.update_of_ne fun e ↦ j.2.ne (congrArg Fin.val (Fin.succ_inj.mp e))],
        fun t ht0 ht ↦ ?_, fun ⟨r, hr_pos⟩ hr ↦ ?_⟩
      · rw [Function.update_of_ne ht.ne]; exact (eq_or_lt_of_le (Fin.le_castSucc_iff.mpr ht)).elim
          (fun heq ↦ heq ▸ hβx ▸ ⟨hBx, hDx⟩) (hβBD t ht0)
      · rcases eq_or_lt_of_le (Fin.succ_le_succ_iff.mp hr) with rfl | hlt
        · rw [Function.update_self, Function.update_of_ne j.1.castSucc_lt_succ.ne, hβx]; exact hAx
        · rw [Function.update_of_ne (r.castSucc_lt_succ.trans <| Fin.succ_lt_succ_iff.mpr hlt).ne,
            Function.update_of_ne (Fin.succ_lt_succ_iff.mpr hlt).ne]
          exact hβA ⟨r, hr_pos⟩ (Fin.succ_le_castSucc_iff.mpr hlt)
    · subst hβ'u; have hj_lt := j.1.castSucc_lt_succ
      exact ⟨β' j.1.castSucc, (hβ'BD j.1.castSucc j.2 hj_lt).1, (hβ'BD j.1.castSucc j.2 hj_lt).2,
        hβ'A j le_rfl, (ih _).mpr ⟨β', rfl, hβ'0, fun t ht0 ht ↦ hβ'BD t ht0 (ht.trans hj_lt),
          fun r hr ↦ hβ'A r (hr.trans hj_lt.le)⟩⟩

variable {G₂ : Mesh2D q nx ny Q} (hx : G.xNodes = G₂.xNodes) (hy : G.yNodes = G₂.yNodes)
  (hout : ∀ p, D.layerOf p ≠ 0 → G.cells p = G₂.cells p ∧ HEq (G.basis p) (G₂.basis p))
/-- Transport `sw` onto `G₂` whenever `G` and `G₂` share nodes and agree outside layer `0`. -/
noncomputable def transportAboveZero : CaseIIForwardSweep2D D G₂ hL :=
  let hinv := D.caseII_layerMatrices_invariant hx hy hout
  { mat := sw.mat, mat_zero := sw.mat_zero, mat_one := by rw [sw.mat_one, (hinv.2.1 ⟨0, hL⟩).2],
    qrStep := fun j ↦ (sw.qrStep j).castBlocks
      (hinv.1 j.1.castSucc (Fin.ne_of_gt (Fin.lt_def.mpr j.2))).1
      (hinv.1 j.1.castSucc (Fin.ne_of_gt (Fin.lt_def.mpr j.2))).2 (hinv.2.2 j.1 j.2) rfl,
    mat_succ_of_pos := fun j ↦ by rw [sw.mat_succ_of_pos j, ← (hinv.2.1 j.1).1]; rfl }
@[simp] theorem transportAboveZero_mat : (sw.transportAboveZero hx hy hout).mat = sw.mat := rfl
@[simp] theorem transportAboveZero_matFMinus :
    (sw.transportAboveZero hx hy hout).matFMinus = sw.matFMinus := rfl
@[simp] theorem transportAboveZero_matHCore :
    (sw.transportAboveZero hx hy hout).matHCore = sw.matHCore := rfl
@[simp] theorem transportAboveZero_rhs : (sw.transportAboveZero hx hy hout).rhs = sw.rhs := rfl
/-- Exterior invariance of `CaseIIForwardSweep2D` when parameters inside layer `0` vary. -/
theorem invariance_above_zero {G₂ : Mesh2D q nx ny Q} (hx : G.xNodes = G₂.xNodes)
    (hy : G.yNodes = G₂.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G.cells p = G₂.cells p ∧ HEq (G.basis p) (G₂.basis p)) :
    ∃ sw₂ : CaseIIForwardSweep2D D G₂ hL, sw₂.mat = sw.mat ∧ sw₂.matFMinus = sw.matFMinus ∧
      sw₂.matHCore = sw.matHCore ∧ sw₂.rhs = sw.rhs ∧ ∀ j : {j : Fin L // 0 < j.val},
        (sw₂.qrStep j).X = (sw.qrStep j).X ∧ (sw₂.qrStep j).Y = (sw.qrStep j).Y ∧
          (sw₂.qrStep j).W = (sw.qrStep j).W ∧ (sw₂.qrStep j).Z = (sw.qrStep j).Z :=
  ⟨sw.transportAboveZero hx hy hout, rfl, rfl, rfl, rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
end CaseIIForwardSweep2D

/-! ### 3. Case II Offline/Online Cache, Automatic Nonsingularity, and Exact Equivalence -/
/-- Offline/online cache for the 2D Case II solver on a reference exterior mesh `G₀`. -/
structure CaseIICache2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G₀ : Mesh2D q nx ny Q) (hL : 0 < L) where
  /-- Modified Case II forward QR sweep initialized on the first exterior layer. -/
  fwd : CaseIIForwardSweep2D D G₀ hL
  /-- Offline backward QR sweep propagating reduced constraints down to layer `0`. -/
  bwd : BackwardSweep2D D G₀
  /-- Offline PLU factorizations of the invariant exterior local matrices (`s ≠ 0`). -/
  pluExt : ∀ s : {s : Fin (L + 1) // s ≠ 0},
    PLUFactor (D.assembleLocalMat G₀ s.1 (fwd.mat s.1) (bwd.mat s.1))
/-- Unconditional existence of `CaseIICache2D D G₀ hL` for any `0 < L`. -/
theorem exists_caseIICache2D {nx ny L q : ℕ} {Q : BalancedQuad2D q}
    (D : LayerDecomp2D nx ny L) (G₀ : Mesh2D q nx ny Q) (hL : 0 < L) :
    Nonempty (CaseIICache2D D G₀ hL) := by
  obtain ⟨fwd⟩ := exists_caseIIForwardSweep2D D G₀ hL; obtain ⟨bwd⟩ := exists_backwardSweep2D D G₀
  exact ⟨⟨fwd, bwd, fun _ ↦ Classical.choice (exists_pluFactor _)⟩⟩

namespace CaseIICache2D
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} {D : LayerDecomp2D nx ny L}
  {G₀ : Mesh2D q nx ny Q} {hL : 0 < L} (C : CaseIICache2D D G₀ hL)
/-- Online square local matrix inside layer `0` for an online mesh `G`. -/
noncomputable def onlineLayerZeroMat (G : Mesh2D q nx ny Q) :
    Matrix (Fin (D.lBeta q 0)) (Fin (D.lBeta q 0)) ℝ := D.assembleLocalMat G 0 0
  (((C.bwd.qrStep ⟨0, hL⟩).W * D.matAPlus G ⟨0, hL⟩).submatrix
    (Fin.cast (D.lAPlus_castSucc_div_two q ⟨0, hL⟩)) id)
/-- Online right-hand side on layer `0` assembled from `rhsB bdy 0` and `matFPlus 0`. -/
noncomputable def onlineLayerZeroRhs (bdy : BoundaryInflow2D q nx ny) : Fin (D.lBeta q 0) → ℝ :=
  D.assembleLocalVec 0 (D.rhsB bdy 0) 0 0
    (∑ s' ∈ Finset.univ.filter (0 < ·), C.bwd.matFPlus 0 s' *ᵥ D.rhsB bdy s')
/-- Repaired online right-hand side on exterior layers `s ≠ 0` (forward block 3, backward 4). -/
noncomputable def onlineExtRhs (G : Mesh2D q nx ny Q) (bdy : BoundaryInflow2D q nx ny)
    (β₀ : Fin (D.lBeta q 0) → ℝ) (s : {s : Fin (L + 1) // s ≠ 0}) : Fin (D.lBeta q s.1) → ℝ :=
  D.assembleLocalVec s.1 (D.rhsB bdy s.1) 0
    ((∑ s' ∈ Finset.univ.filter (fun t : Fin (L + 1) ↦ 0 < t.val ∧ t < s.1),
      C.fwd.matFMinus s.1 s' *ᵥ D.rhsB bdy s') +
      C.fwd.matHCore s.1 *ᵥ (D.matAOutPlus G ⟨0, hL⟩ *ᵥ β₀))
    (∑ s' ∈ Finset.univ.filter (s.1 < ·), C.bwd.matFPlus s.1 s' *ᵥ D.rhsB bdy s')
/-- Purely offline nonsingularity of every exterior assembled local matrix (`s ≠ 0`). -/
theorem isUnit_extLocalMat_of_exterior_trivial_kernel
    (hext : ∀ β, D.IsExteriorSolution G₀ hL 0 0 β → β = 0) (s : {s : Fin (L + 1) // s ≠ 0}) :
    IsUnit (D.assembleLocalMat G₀ s.1 (C.fwd.mat s.1) (C.bwd.mat s.1)) := by
  refine isUnit_of_mulVec_eq_zero fun u hu ↦ ?_
  obtain ⟨hBu, hDu, hFu, hBwdu⟩ :=
    (D.assembleLocalMat_mulVec_eq_zero_iff G₀ s.1 (C.fwd.mat s.1) (C.bwd.mat s.1) u).mp hu
  obtain ⟨βL, hβLs, hβL0, hβLBD, hβLA⟩ :=
    (C.fwd.mat_mulVec_eq_zero_iff_of_exterior_trivial_kernel hext s.2 u).mp hFu
  obtain ⟨βR, hβRs, hβRBD, hβRA⟩ :=
    (C.bwd.mat_mulVec_eq_zero_iff_of_exterior_trivial_kernel hL hext s.1 u).mp hBwdu
  obtain ⟨γ, hγs, hγ_sol⟩ :=
    isExteriorSolution_splice hBu hDu hβLs hβL0 hβLBD hβLA hβRs hβRBD hβRA
  exact hγs.symm.trans (congrFun (hext γ hγ_sol) s)
/-- Automatic nonsingularity of `C.onlineLayerZeroMat G` under global homogeneous uniqueness. -/
theorem isUnit_onlineLayerZeroMat_of_trivial_kernel (G : Mesh2D q nx ny Q)
    (hx : G₀.xNodes = G.xNodes) (hy : G₀.yNodes = G.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0) : IsUnit (C.onlineLayerZeroMat G) := by
  let bwdG := C.bwd.transportAboveZero hx hy hout; obtain ⟨fwdG⟩ := exists_forwardSweep2D D G
  let cacheG : General2DCache D G := ⟨fwdG, bwdG, fun _ ↦ Classical.choice (exists_pluFactor _)⟩
  have hloc : C.onlineLayerZeroMat G = cacheG.localMat 0 := by
    dsimp only [onlineLayerZeroMat]; rw [cacheG.localMat_def, fwdG.mat_zero,
      show bwdG.mat 0 = _ from bwdG.mat_castSucc ⟨0, hL⟩]; rfl
  exact hloc ▸ cacheG.isUnit_localMat_of_trivial_kernel hker 0

private lemma solves_extLocalMat_of_isGlobalSolution (G : Mesh2D q nx ny Q)
    (hx : G₀.xNodes = G.xNodes) (hy : G₀.yNodes = G.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    {bdy : BoundaryInflow2D q nx ny} {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ}
    (hsol : G.IsGlobalSolution bdy α) (s : {s : Fin (L + 1) // s ≠ 0}) :
    D.assembleLocalMat G₀ s.1 (C.fwd.mat s.1) (C.bwd.mat s.1) *ᵥ D.packLayer α s.1 =
      C.onlineExtRhs G bdy (D.packLayer α 0) s := by
  obtain ⟨hB, hD, _⟩ := (D.isGlobalSolution_iff_layerEquations G bdy α).mp hsol
  have hinv := D.caseII_layerMatrices_invariant hx hy hout
  have hfwd := (C.fwd.transportAboveZero hx hy hout).mulVec_eq_of_isGlobalSolution hsol s.1
  have hbwd := (C.bwd.transportAboveZero hx hy hout).mulVec_eq hsol s.1
  rw [C.fwd.transportAboveZero_mat, C.fwd.transportAboveZero_rhs] at hfwd
  rw [C.bwd.transportAboveZero_mat_of_ne_zero hx hy hout s.2,
    C.bwd.transportAboveZero_rhs] at hbwd
  dsimp only [onlineExtRhs]; rw [← C.fwd.rhs_eq_sum_matFMinus_add_matHCore bdy _ s.2,
    ← C.bwd.rhs_eq_sum_matFPlus bdy s.1, D.assembleLocalMat_mulVec_eq_iff]
  exact ⟨(hinv.1 s.1 s.2).1 ▸ hB s.1, (hinv.1 s.1 s.2).2 ▸ hD s.1, hfwd, hbwd⟩
/-- Bidirectional equivalence between the Case II online algorithm and `G.IsGlobalSolution`. -/
theorem caseII_online_iff_isGlobalSolution (G : Mesh2D q nx ny Q)
    (hx : G₀.xNodes = G.xNodes) (hy : G₀.yNodes = G.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (hext : ∀ β, D.IsExteriorSolution G₀ hL 0 0 β → β = 0) (bdy : BoundaryInflow2D q nx ny)
    (β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ) :
    (C.onlineLayerZeroMat G *ᵥ β 0 = C.onlineLayerZeroRhs bdy ∧
      ∀ s : {s : Fin (L + 1) // s ≠ 0}, ((C.pluExt s).L * (C.pluExt s).U) *ᵥ β s.1 =
        (C.pluExt s).P *ᵥ C.onlineExtRhs G bdy (β 0) s) ↔
      G.IsGlobalSolution bdy (D.unpackLayers β) := by
  have hsol0 {α} (hs : G.IsGlobalSolution bdy α) :
      C.onlineLayerZeroMat G *ᵥ D.packLayer α 0 = C.onlineLayerZeroRhs bdy := by
    let bwdG := C.bwd.transportAboveZero hx hy hout; let z : Fin L := ⟨0, hL⟩
    obtain ⟨hB, hD, _⟩ := (D.isGlobalSolution_iff_layerEquations G bdy α).mp hs
    dsimp only [onlineLayerZeroMat, onlineLayerZeroRhs]
    rw [D.assembleLocalMat_mulVec_eq_iff]; refine ⟨hB 0, hD 0, Matrix.zero_mulVec _, ?_⟩
    change (((bwdG.qrStep z).W * D.matAPlus G z).submatrix (Fin.cast
      (D.lAPlus_castSucc_div_two q z)) id) *ᵥ D.packLayer α z.castSucc = _
    rw [← bwdG.mat_castSucc z, bwdG.mulVec_eq hs z.castSucc]
    exact (congrFun (C.bwd.transportAboveZero_rhs hx hy hout bdy) 0).trans
      (C.bwd.rhs_eq_sum_matFPlus bdy 0)
  refine ⟨fun ⟨hβ0, hplu⟩ ↦ ?_, fun hsol ↦ ⟨by simpa [D.packLayer_unpackLayers] using hsol0 hsol,
    fun s ↦ by
      simpa [D.packLayer_unpackLayers] using ((C.pluExt s).mulVec_eq_iff _ _).mp
        (C.solves_extLocalMat_of_isGlobalSolution G hx hy hout hsol s)⟩⟩
  obtain ⟨α, hα, _⟩ := G.existsUnique_isGlobalSolution_of_trivial_kernel hker bdy
  have h0_eq := eq_of_isUnit_mulVec_eq (C.isUnit_onlineLayerZeroMat_of_trivial_kernel G hx hy hout
    hker) (hβ0.trans (hsol0 hα).symm)
  have hβ_eq : β = D.packLayer α := funext fun s ↦ if hs : s = 0 then hs ▸ h0_eq else
    eq_of_isUnit_mulVec_eq (C.isUnit_extLocalMat_of_exterior_trivial_kernel hext ⟨s, hs⟩)
      ((h0_eq ▸ ((C.pluExt ⟨s, hs⟩).mulVec_eq_iff _ _).mpr (hplu ⟨s, hs⟩)).trans
        (C.solves_extLocalMat_of_isGlobalSolution G hx hy hout hα ⟨s, hs⟩).symm)
  rwa [hβ_eq, D.unpackLayers_packLayer]
/-- Unique solvability of the Case II online system under global and exterior uniqueness. -/
theorem existsUnique_caseII_online_of_trivial_kernel (G : Mesh2D q nx ny Q)
    (hx : G₀.xNodes = G.xNodes) (hy : G₀.yNodes = G.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0)
    (hext : ∀ β, D.IsExteriorSolution G₀ hL 0 0 β → β = 0) (bdy : BoundaryInflow2D q nx ny) :
    ∃! β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ,
      C.onlineLayerZeroMat G *ᵥ β 0 = C.onlineLayerZeroRhs bdy ∧
      ∀ s : {s : Fin (L + 1) // s ≠ 0}, ((C.pluExt s).L * (C.pluExt s).U) *ᵥ β s.1 =
        (C.pluExt s).P *ᵥ C.onlineExtRhs G bdy (β 0) s := by
  simp_rw [C.caseII_online_iff_isGlobalSolution G hx hy hout hker hext bdy]
  obtain ⟨α, hα, huniq⟩ := G.existsUnique_isGlobalSolution_of_trivial_kernel hker bdy
  exact ⟨D.packLayer α, by dsimp; rwa [D.unpackLayers_packLayer],
    fun β hβ ↦ by rw [← huniq (D.unpackLayers β) hβ, D.packLayer_unpackLayers]⟩

section AbsorbingSnOne
private lemma absorbing_pair_of_hout {nx ny L : ℕ} {D : LayerDecomp2D nx ny L}
    {G₀ G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} (hL : 0 < L)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    (hG : G.IsAbsorbingSnOne) :
    (∀ α, G.IsGlobalSolution 0 α → α = 0) ∧ (∀ β, D.IsExteriorSolution G₀ hL 0 0 β → β = 0) :=
  ⟨G.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hG,
   D.isExteriorSolution_zero_eq_zero_of_absorbing_exterior G₀ hL fun p hp ↦ by
     obtain ⟨hC, hB⟩ := hout p hp; have hb := hG.2 p; refine ⟨hC ▸ hG.1 p, ?_⟩
     generalize G₀.cells p = C₁, G.cells p = C₂, G₀.basis p = B₁, G.basis p = B₂ at hC hB hb
     subst hC; cases hB; exact hb⟩
variable {nx ny L : ℕ} {D : LayerDecomp2D nx ny L}
  {G₀ : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)} {hL : 0 < L}
  (C : CaseIICache2D D G₀ hL)
/-- Unconditional Case II online equivalence on any absorbing `N = 1` 2D $S_N$ mesh `G`. -/
theorem caseII_online_iff_of_absorbing
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) (hx : G₀.xNodes = G.xNodes)
    (hy : G₀.yNodes = G.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    (hG : G.IsAbsorbingSnOne) (bdy : BoundaryInflow2D (1 * (1 + 1)) nx ny)
    (β : ∀ s : Fin (L + 1), Fin (D.lBeta (1 * (1 + 1)) s) → ℝ) :
    (C.onlineLayerZeroMat G *ᵥ β 0 = C.onlineLayerZeroRhs bdy ∧
      ∀ s : {s : Fin (L + 1) // s ≠ 0}, ((C.pluExt s).L * (C.pluExt s).U) *ᵥ β s.1 =
        (C.pluExt s).P *ᵥ C.onlineExtRhs G bdy (β 0) s) ↔
      G.IsGlobalSolution bdy (D.unpackLayers β) :=
  let h := absorbing_pair_of_hout hL hout hG
  C.caseII_online_iff_isGlobalSolution G hx hy hout h.1 h.2 bdy β
/-- Unconditional unique solvability of the Case II online system on absorbing `N = 1` meshes. -/
theorem existsUnique_caseII_online_of_absorbing
    (G : Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl)) (hx : G₀.xNodes = G.xNodes)
    (hy : G₀.yNodes = G.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₀.cells p = G.cells p ∧ HEq (G₀.basis p) (G.basis p))
    (hG : G.IsAbsorbingSnOne) (bdy : BoundaryInflow2D (1 * (1 + 1)) nx ny) :
    ∃! β : ∀ s : Fin (L + 1), Fin (D.lBeta (1 * (1 + 1)) s) → ℝ,
      C.onlineLayerZeroMat G *ᵥ β 0 = C.onlineLayerZeroRhs bdy ∧
      ∀ s : {s : Fin (L + 1) // s ≠ 0}, ((C.pluExt s).L * (C.pluExt s).U) *ᵥ β s.1 =
        (C.pluExt s).P *ᵥ C.onlineExtRhs G bdy (β 0) s :=
  let h := absorbing_pair_of_hout hL hout hG
  C.existsUnique_caseII_online_of_trivial_kernel G hx hy hout h.1 h.2 bdy
end AbsorbingSnOne
end CaseIICache2D

/-! ### 4. Source Discrepancy Counterexample for Swapped Blocks in Printed `\eqref{bs}` -/
/-- On `figure3bDecomp`, layer `1` has unequal half-interface row counts (`8 ≠ 12`). -/
theorem figure3bDecomp_lAMinus_ne_lAPlus :
    figure3bDecomp.lAMinus 1 1 / 2 ≠ figure3bDecomp.lAPlus 1 1 / 2 := by decide
/-- Symmetric three-layer decomposition of the `3 × 3` grid (`{(0,0),(2,2)}`, ring, `{(1,1)}`). -/
def errataBsDecomp : LayerDecomp2D 2 2 2 where
  layerOf p := if p = (0, 0) ∨ p = (2, 2) then 0 else if p = (1, 1) then 2 else 1
  layer_surj s := by fin_cases s <;>
    first | exact ⟨(0, 0), by decide⟩ | exact ⟨(1, 0), by decide⟩ | exact ⟨(1, 1), by decide⟩
  adj_tridiag := by decide
/-- On `errataBsDecomp`, layer `1` has equal incoming and outgoing half-interface row counts. -/
theorem errataBsDecomp_half_eq : errataBsDecomp.lAMinus (1 * (1 + 1)) 1 / 2 =
    errataBsDecomp.lAPlus (1 * (1 + 1)) 1 / 2 := by decide
/-- Uniform absorbing `3 × 3` 2D $S_1$ mesh on `[0, 3] × [0, 3]` (`σ_T = 1, σ_a = 1/2, ε = 1`). -/
noncomputable def errataBsMesh : Mesh2D (1 * (1 + 1)) 2 2 (snBalanced2D (N := 1) le_rfl) :=
  Mesh2D.uniformSnOne 2 2 (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
/-- `errataBsMesh` satisfies `Mesh2D.IsAbsorbingSnOne`. -/
theorem errataBsMesh_isAbsorbingSnOne : errataBsMesh.IsAbsorbingSnOne :=
  Mesh2D.uniformSnOne_isAbsorbingSnOne _ _ _ _ _ _ fun _ ↦ by norm_num
/-- Cellwise coefficient family on `errataBsMesh` reconstructing `exp(-√3 x) * ![1, 0, 0, -1]`. -/
noncomputable def errataBsExactCoeff (p : Fin 3 × Fin 3) (k : Fin 8) : ℝ :=
  if k = 0 then Real.exp (-Real.sqrt 3 * (p.1.val : ℝ)) else 0
private lemma errataBsMesh_eval_exactCoeff (p : Fin 3 × Fin 3) (x y : ℝ) (m : Fin 4) :
    (errataBsMesh.basis p).eval (errataBsExactCoeff p) x y m =
      Real.exp (-Real.sqrt 3 * x) * (![1, 0, 0, -1] m) := by
  let C := errataBsMesh.cells p
  have hm0 : (snBalanced2D_one_cellBasis C).modes 0 = Mode2D.expX (-Real.sqrt 3 * C.sigmaT)
      ![1, 0, 0, -1] := by
    change (@ite (Fin 8 → Mode2D 4) (C.sigmaA = 0) (Classical.propDecidable _) _ _) 0 = _
    split_ifs <;> rfl
  have hneg : -Real.sqrt 3 * (1 : ℝ) < 0 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  change (snBalanced2D_one_cellBasis C).eval (errataBsExactCoeff p) x y m = _
  rw [CellBasis2D.eval_apply]; simp only [errataBsExactCoeff, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hm0, show C.sigmaT = 1 from rfl,
    Mode2D.eval_expX, ite_eq_left_iff.mpr fun h ↦ (h hneg).elim,
    show C.xL = (p.1.val : ℝ) from rfl, show C.eps = 1 from rfl, div_one, ← mul_assoc,
    ← Real.exp_add]; congr 2; ring
/-- Boundary inflow data on `errataBsMesh` induced by the global eigenmode. -/
noncomputable def errataBsInflow : BoundaryInflow2D (1 * (1 + 1)) 2 2 :=
  let M := errataBsMesh; let α := errataBsExactCoeff
  { psiL := fun j ↦ posCMatrixAt _ (M.basis (0, j)) (M.xNodes 0) (M.cells (0, j)).midY *ᵥ α (0, j)
    psiR := fun j ↦ negCMatrixAt _ (M.basis (2, j)) (M.xNodes 3) (M.cells (2, j)).midY *ᵥ α (2, j)
    psiB := fun i ↦ posSMatrixAt _ (M.basis (i, 0)) (M.cells (i, 0)).midX (M.yNodes 0) *ᵥ α (i, 0)
    psiT := fun i ↦
      negSMatrixAt _ (M.basis (i, 2)) (M.cells (i, 2)).midX (M.yNodes 3) *ᵥ α (i, 2) }
/-- `errataBsExactCoeff` is the exact global TFPM solution on `errataBsMesh`. -/
theorem errataBsExactCoeff_isGlobalSolution :
    errataBsMesh.IsGlobalSolution errataBsInflow errataBsExactCoeff := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    ext m <;> first
    | (change (errataBsMesh.basis _).eval _ (errataBsMesh.xNodes i.castSucc.succ) _ m =
        (errataBsMesh.basis _).eval _ (errataBsMesh.xNodes i.succ.castSucc) _ m
       rw [show errataBsMesh.xNodes i.castSucc.succ = errataBsMesh.xNodes i.succ.castSucc
         from rfl, errataBsMesh_eval_exactCoeff, errataBsMesh_eval_exactCoeff])
    | (change (errataBsMesh.basis _).eval _ _ (errataBsMesh.yNodes j.castSucc.succ) m =
        (errataBsMesh.basis _).eval _ _ (errataBsMesh.yNodes j.succ.castSucc) m
       rw [errataBsMesh_eval_exactCoeff, errataBsMesh_eval_exactCoeff]; rfl)
/-- Swapped right-hand side vector on layer `1` via `errataBsDecomp_half_eq`. -/
noncomputable def printedSwappedExtRhs (C : CaseIICache2D errataBsDecomp errataBsMesh (by decide))
    (bdy : BoundaryInflow2D (1 * (1 + 1)) 2 2)
    (β₀ : Fin (errataBsDecomp.lBeta (1 * (1 + 1)) 0) → ℝ) :
    Fin (errataBsDecomp.lBeta (1 * (1 + 1)) 1) → ℝ :=
  errataBsDecomp.assembleLocalVec 1 (errataBsDecomp.rhsB bdy 1) 0
    ((∑ s' ∈ Finset.univ.filter ((1 : Fin 3) < ·),
      C.bwd.matFPlus 1 s' *ᵥ errataBsDecomp.rhsB bdy s') ∘ Fin.cast errataBsDecomp_half_eq)
    (((∑ s' ∈ Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val ∧ t < 1),
      C.fwd.matFMinus 1 s' *ᵥ errataBsDecomp.rhsB bdy s') +
      C.fwd.matH errataBsMesh 1 *ᵥ β₀) ∘ Fin.cast errataBsDecomp_half_eq.symm)
private lemma errataBs_fwd_one_ne_zero
    (C : CaseIICache2D errataBsDecomp errataBsMesh (by decide)) :
    (∑ s' ∈ Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val ∧ t < 1),
      C.fwd.matFMinus 1 s' *ᵥ errataBsDecomp.rhsB errataBsInflow s') +
      C.fwd.matHCore 1 *ᵥ (errataBsDecomp.matAOutPlus errataBsMesh ⟨0, by decide⟩ *ᵥ
        errataBsDecomp.packLayer errataBsExactCoeff 0) ≠ 0 := by
  let D0 := errataBsDecomp; let M := errataBsMesh; let α := errataBsExactCoeff
  let Q1 := snBalanced2D (N := 1) le_rfl
  rw [← C.fwd.rhs_eq_sum_matFMinus_add_matHCore errataBsInflow _ (by decide : (1 : Fin 3) ≠ 0)]
  change C.fwd.rhs errataBsInflow _ (⟨0, by decide⟩ : Fin 2).succ ≠ 0; rw [C.fwd.rhs_one]
  intro hzero; let eSub : D0.interEdges 0 := ⟨((0, 0), .right), by decide⟩
  let row0 := D0.halfInterRowEquiv 2 0 (eSub, (0 : Fin 2))
  have hval0 : (D0.matAOutPlus M 0 *ᵥ D0.packLayer α 0) row0 = 0 :=
    congrFun hzero (Fin.cast (D0.lAMinus_succ_div_two 2 0).symm row0)
  have heval : (D0.matAOutPlus M 0 *ᵥ D0.packLayer α 0) row0 = (M.basis (0, 0)).eval (α (0, 0))
      (M.sideMidX (0, 0) .right) (M.sideMidY (0, 0) .right) (Q1.posCIdx 0) := by
    have hdot {p : D0.cellsInLayer 0} (w : Fin 8 → ℝ) (β : Fin (D0.lBeta 2 0) → ℝ) :
        dotProduct (D0.cellBlockRow 0 p w) β = dotProduct w (D0.extractCell β p) := by
      simp only [dotProduct]; rw [← (D0.betaEquiv 2 0).sum_comp, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun p' _ ↦ show (∑ k, D0.cellBlockRow (q := 2) 0 p w
        (D0.betaEquiv 2 0 (p', k)) * β (D0.betaEquiv 2 0 (p', k))) = if p' = p then
        ∑ k, w k * D0.extractCell β p k else 0 from by
        have hc (k : Fin 8) : D0.cellBlockRow (q := 2) 0 p w (D0.betaEquiv 2 0 (p', k)) =
            if p' = p then w k else 0 := by
          change (let pk := (D0.betaEquiv 2 0).symm (D0.betaEquiv 2 0 (p', k))
            if pk.1 = p then w pk.2 else 0) = _; rw [Equiv.symm_apply_apply]
        simp_rw [hc]; split_ifs with h <;> [subst h; simp]; rfl).trans (by simp)
    change dotProduct (D0.matAOutPlus M 0 row0) _ = _
    rw [show D0.matAOutPlus M 0 row0 = D0.cellBlockRow 0 (D0.interCurrCell eSub)
        (posCMatrixAt Q1 (M.basis (0, 0)) (M.sideMidX (0, 0) .right)
          (M.sideMidY (0, 0) .right) 0) from by
        ext c; change (let ar := (D0.halfInterRowEquiv 2 0).symm row0
          D0.cellBlockRow 0 (D0.interCurrCell ar.1) _) c = _
        dsimp only [row0]; rw [Equiv.symm_apply_apply]; rfl, hdot, D0.extractCell_packLayer]
    exact posCMatrixAt_mulVec_apply Q1 (M.basis (0, 0)) _ _ (α (0, 0)) 0
  rw [heval, errataBsMesh_eval_exactCoeff] at hval0
  have hvec0 := (mul_eq_zero.mp hval0).resolve_left (Real.exp_pos _).ne'
  have hc_pos := Q1.c_posCIdx_pos 0
  rw [show Q1.c (Q1.posCIdx 0) = (sn2D (N := 1) le_rfl).c ((Q1.posCIdx 0).cast
    (mul_assoc 2 1 (1 + 1)).symm) by simp [Q1, snBalanced2D_toQuad2D], show (Q1.posCIdx 0).cast
    (mul_assoc 2 1 (1 + 1)).symm = Q1.posCIdx 0 from rfl, sn2D_one_c] at hc_pos
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  generalize Q1.posCIdx 0 = idx at hvec0 hc_pos
  fin_cases idx <;> simp at hvec0 hc_pos <;> linarith
/-- Counterexample to swapped block order on `(errataBsDecomp, errataBsMesh, errataBsInflow)`. -/
theorem errata_2D_caseII_swapped_bs_false
    (C : CaseIICache2D errataBsDecomp errataBsMesh (by decide)) :
    let βExact := errataBsDecomp.packLayer errataBsExactCoeff
    let s1 : {s : Fin 3 // s ≠ 0} := ⟨1, by decide⟩
    let M1 := errataBsDecomp.assembleLocalMat errataBsMesh 1 (C.fwd.mat 1) (C.bwd.mat 1)
    printedSwappedExtRhs C errataBsInflow (βExact 0) ≠
      C.onlineExtRhs errataBsMesh errataBsInflow (βExact 0) s1 ∧
    M1 *ᵥ βExact 1 ≠ printedSwappedExtRhs C errataBsInflow (βExact 0) ∧
    ∀ β : ∀ s : Fin 3, Fin (errataBsDecomp.lBeta (1 * (1 + 1)) s) → ℝ,
      M1 *ᵥ β 1 = printedSwappedExtRhs C errataBsInflow (β 0) →
        ¬ errataBsMesh.IsGlobalSolution errataBsInflow (errataBsDecomp.unpackLayers β) := by
  intro βExact s1 M1
  have hbwd0 : (∑ s' ∈ Finset.univ.filter ((1 : Fin 3) < ·),
      C.bwd.matFPlus 1 s' *ᵥ errataBsDecomp.rhsB errataBsInflow s') = 0 := by
    have hbdy2 : errataBsDecomp.lB (1 * (1 + 1)) 2 = 0 := by decide
    rw [← C.bwd.rhs_eq_sum_matFPlus errataBsInflow 1]
    change C.bwd.rhs errataBsInflow (1 : Fin 2).castSucc = 0
    rw [C.bwd.rhs_castSucc errataBsInflow 1, show errataBsDecomp.rhsB _ (1 : Fin 2).succ = 0 from
      funext fun r ↦ Fin.elim0 (Fin.cast hbdy2 r),
      show C.bwd.rhs errataBsInflow (1 : Fin 2).succ = 0 from C.bwd.rhs_last _]; simp
  have hneq : printedSwappedExtRhs C errataBsInflow (βExact 0) ≠
      C.onlineExtRhs errataBsMesh errataBsInflow (βExact 0) s1 := fun heq ↦
    errataBs_fwd_one_ne_zero C (by
      have h3 := (errataBsDecomp.assembleLocalVec_eq_iff.mp heq).2.2.1
      rwa [hbwd0, eq_comm] at h3)
  have hfail : M1 *ᵥ βExact 1 ≠ printedSwappedExtRhs C errataBsInflow (βExact 0) :=
    (C.solves_extLocalMat_of_isGlobalSolution errataBsMesh rfl rfl (fun _ _ ↦ ⟨rfl, HEq.rfl⟩)
      errataBsExactCoeff_isGlobalSolution s1) ▸ hneq.symm
  refine ⟨hneq, hfail, fun β hβ_print hsol ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := errataBsMesh.existsUnique_isGlobalSolution_of_isAbsorbingSnOne
    errataBsMesh_isAbsorbingSnOne errataBsInflow
  exact hfail ((show β = βExact by rw [← errataBsDecomp.packLayer_unpackLayers β,
    (huniq _ hsol).trans (huniq _ errataBsExactCoeff_isGlobalSolution).symm]) ▸ hβ_print)

/-! ### 5. Section 5.2 Example 3 Concrete Multiscale Benchmark Witness -/
/-- Exact 2D rectangular cell average on `[xL, xR] × [yB, yT]`. -/
noncomputable def cellAvg2D (xL xR yB yT : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in xL..xR, ∫ y in yB..yT, f x y) / ((xR - xL) * (yT - yB))
private lemma cellAvg2D_sep {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT) (c : ℝ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    cellAvg2D xL xR yB yT (fun x y ↦ c + x ^ k + y ^ k) =
      c + (xR ^ (k + 1) - xL ^ (k + 1)) / ((k + 1 : ℕ) * (xR - xL)) +
        (yT ^ (k + 1) - yB ^ (k + 1)) / ((k + 1 : ℕ) * (yT - yB)) := by
  have hi : IntervalIntegrable (fun y : ℝ ↦ y ^ k) MeasureTheory.volume yB yT :=
    intervalIntegral.intervalIntegrable_pow k
  have inner_eq (x : ℝ) : (∫ y in yB..yT, (c + x ^ k + y ^ k)) =
      (yT - yB) * (c + x ^ k) + (yT ^ (k + 1) - yB ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
      integral_pow, smul_eq_mul]; norm_cast
  have hix : IntervalIntegrable (fun x : ℝ ↦ x ^ k) MeasureTheory.volume xL xR :=
    intervalIntegral.intervalIntegrable_pow k
  dsimp only [cellAvg2D]; simp_rw [inner_eq]; rw [intervalIntegral.integral_add
    ((intervalIntegrable_const.add hix).const_mul (yT - yB)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hix,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rcases hk with rfl | rfl <;>
    field_simp [(sub_pos.mpr hx).ne', (sub_pos.mpr hy).ne', hk0] <;> ring
/-- Closed-form cell average of a planar linear profile `c + x + y` on `[xL, xR] × [yB, yT]`. -/
theorem cellAvg2D_linear {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT) (c : ℝ) :
    cellAvg2D xL xR yB yT (fun x y ↦ c + x + y) = c + (xL + xR) / 2 + (yB + yT) / 2 := by
  have h := cellAvg2D_sep hx hy c (Or.inl rfl); simp only [pow_one] at h
  rw [h]; field_simp [(sub_pos.mpr hx).ne', (sub_pos.mpr hy).ne']; ring
/-- Closed-form cell average of a separable quadratic profile `c + x^2 + y^2`. -/
theorem cellAvg2D_quad {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT) (c : ℝ) :
    cellAvg2D xL xR yB yT (fun x y ↦ c + x ^ 2 + y ^ 2) =
      c + (xL ^ 2 + xL * xR + xR ^ 2) / 3 + (yB ^ 2 + yB * yT + yT ^ 2) / 3 := by
  have h := cellAvg2D_sep hx hy c (Or.inr rfl); rw [h]
  field_simp [(sub_pos.mpr hx).ne', (sub_pos.mpr hy).ne']; ring
/-- Four optically thin seed cells `{(2, 2), (2, 7), (7, 2), (7, 7)}` on the `10 × 10` mesh. -/
def example3Seeds : Finset (Fin 10 × Fin 10) := {((2 : Fin 10), (2 : Fin 10)),
  ((2 : Fin 10), (7 : Fin 10)), ((7 : Fin 10), (2 : Fin 10)), ((7 : Fin 10), (7 : Fin 10))}
/-- Nonemptiness of `example3Seeds`. -/
theorem example3Seeds_nonempty : example3Seeds.Nonempty := ⟨(2, 2), by simp [example3Seeds]⟩
/-- Strict positivity `0 < maxLayer example3Seeds` proved via `(0, 0) ∉ example3Seeds`. -/
theorem example3_maxLayer_pos : 0 < maxLayer example3Seeds example3Seeds_nonempty := by
  have hne := mt (cellDist_eq_zero_iff example3Seeds_nonempty).mp
    (by simp [example3Seeds] : ((0 : Fin 10), (0 : Fin 10)) ∉ example3Seeds)
  have hle := cellDist_le_maxLayer example3Seeds example3Seeds_nonempty (0, 0); omega
/-- Multi-layer BFS domain decomposition on the `10 × 10` grid seeded at `example3Seeds`. -/
def example3Decomp : LayerDecomp2D 9 9 (maxLayer example3Seeds example3Seeds_nonempty) :=
  bfsLayerDecomp2D 9 9 example3Seeds example3Seeds_nonempty
private lemma example3Bg_pos (p : Fin 10 × Fin 10) :
    0 < cellAvg2D ((p.1.val : ℝ) / 10) (((p.1.val + 1 : ℕ) : ℝ) / 10) ((p.2.val : ℝ) / 10)
      (((p.2.val + 1 : ℕ) : ℝ) / 10) (fun x y ↦ 1 / 5 + x + y) ∧
    0 < cellAvg2D ((p.1.val : ℝ) / 10) (((p.1.val + 1 : ℕ) : ℝ) / 10) ((p.2.val : ℝ) / 10)
      (((p.2.val + 1 : ℕ) : ℝ) / 10) (fun x y ↦ 1 / 10 + x ^ 2 + y ^ 2) := by
  have hlt (k : ℕ) : (k : ℝ) / 10 < ((k + 1 : ℕ) : ℝ) / 10 :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) (by norm_num)
  rw [cellAvg2D_linear (hlt _) (hlt _), cellAvg2D_quad (hlt _) (hlt _)]
  exact ⟨by positivity, by positivity⟩
/-- Uniform `10 × 10` multiscale 2D $S_1$ mesh on `[0, 1] × [0, 1]` for Example 3. -/
noncomputable def example3Mesh (sigmaTC sigmaAC epsC : ℝ) (hTC : 0 < sigmaTC) (hAC : 0 < sigmaAC)
    (hepsC : 0 < epsC) : Mesh2D (1 * (1 + 1)) 9 9 (snBalanced2D (N := 1) le_rfl) :=
  let avg (f : ℝ → ℝ → ℝ) (p : Fin 10 × Fin 10) := cellAvg2D ((p.1.val : ℝ) / 10)
    (((p.1.val + 1 : ℕ) : ℝ) / 10) ((p.2.val : ℝ) / 10) (((p.2.val + 1 : ℕ) : ℝ) / 10) f
  let hmono : ∀ i j : Fin 11, i < j → (i.val : ℝ) / 10 < (j.val : ℝ) / 10 :=
    fun _ _ h ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  Mesh2D.mkSnOne (fun i ↦ (i.val : ℝ) / 10) hmono (fun j ↦ (j.val : ℝ) / 10) hmono
    (fun p ↦ if p ∈ example3Seeds then sigmaTC else avg (fun x y ↦ 1 / 5 + x + y) p)
    (fun p ↦ if p ∈ example3Seeds then sigmaAC else avg (fun x y ↦ 1 / 10 + x ^ 2 + y ^ 2) p)
    (fun p ↦ if p ∈ example3Seeds then epsC else 1 / 10000)
    (fun p ↦ by split_ifs <;> [exact hTC; exact (example3Bg_pos p).1])
    (fun p ↦ by split_ifs <;> [exact hAC.le; exact (example3Bg_pos p).2.le])
    (fun p ↦ by split_ifs <;> [exact hepsC; norm_num])
/-- Every `example3Mesh` with `0 < sigmaAC` satisfies `Mesh2D.IsAbsorbingSnOne`. -/
theorem example3Mesh_isAbsorbingSnOne {sigmaTC sigmaAC epsC : ℝ}
    (hTC : 0 < sigmaTC) (hAC : 0 < sigmaAC) (hepsC : 0 < epsC) :
    (example3Mesh sigmaTC sigmaAC epsC hTC hAC hepsC).IsAbsorbingSnOne :=
  Mesh2D.mkSnOne_isAbsorbingSnOne _ _ _ _ _ _ _ _ _ _ fun p ↦ by
    split_ifs <;> [exact hAC; exact (example3Bg_pos p).2]
/-- Anisotropic cosine-weighted exterior boundary inflow `(c_m, -c_m, s_m, -s_m)` on `Q`. -/
def example3Inflow {q : ℕ} (Q : BalancedQuad2D q) (nx ny : ℕ) : BoundaryInflow2D q nx ny where
  psiL := fun _ r ↦ Q.c (Q.posCIdx r); psiR := fun _ r ↦ -Q.c (Q.negCIdx r)
  psiB := fun _ r ↦ Q.s (Q.posSIdx r); psiT := fun _ r ↦ -Q.s (Q.negSIdx r)
/-- Strict positivity of all four inflow components of `example3Inflow`. -/
theorem example3Inflow_pos {q : ℕ} (Q : BalancedQuad2D q) (nx ny : ℕ) :
    (∀ j r, 0 < (example3Inflow Q nx ny).psiL j r) ∧
    (∀ j r, 0 < (example3Inflow Q nx ny).psiR j r) ∧
    (∀ i r, 0 < (example3Inflow Q nx ny).psiB i r) ∧
    (∀ i r, 0 < (example3Inflow Q nx ny).psiT i r) :=
  ⟨fun _ r ↦ Q.c_posCIdx_pos r, fun _ r ↦ neg_pos.mpr (Q.c_negCIdx_neg r),
   fun _ r ↦ Q.s_posSIdx_pos r, fun _ r ↦ neg_pos.mpr (Q.s_negSIdx_neg r)⟩
/-- Joint multiscale Case II non-vacuity on the `10 × 10` four-inclusion benchmark. -/
theorem example3_caseII_nonvacuous :
    let G₀ := example3Mesh 1 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    let G₁ := example3Mesh 2 (1 / 4) (1 / 10) (by norm_num) (by norm_num) (by norm_num)
    let bdy := example3Inflow (snBalanced2D (N := 1) le_rfl) 9 9
    G₀.IsAbsorbingSnOne ∧ G₁.IsAbsorbingSnOne ∧
    (∀ p, example3Decomp.layerOf p ≠ 0 →
      G₀.cells p = G₁.cells p ∧ HEq (G₀.basis p) (G₁.basis p)) ∧
    Nonempty (CaseIICache2D example3Decomp G₀ example3_maxLayer_pos) ∧
    ∀ C : CaseIICache2D example3Decomp G₀ example3_maxLayer_pos,
      (∀ s : {s // s ≠ 0},
        IsUnit (example3Decomp.assembleLocalMat G₀ s.1 (C.fwd.mat s.1) (C.bwd.mat s.1))) ∧
      IsUnit (C.onlineLayerZeroMat G₀) ∧ IsUnit (C.onlineLayerZeroMat G₁) ∧
      (∃! α, G₀.IsGlobalSolution bdy α) ∧ (∃! α, G₁.IsGlobalSolution bdy α) ∧
      (∃! β : ∀ s, Fin (example3Decomp.lBeta 2 s) → ℝ,
        C.onlineLayerZeroMat G₀ *ᵥ β 0 = C.onlineLayerZeroRhs bdy ∧
        ∀ s : {s // s ≠ 0}, ((C.pluExt s).L * (C.pluExt s).U) *ᵥ β s.1 =
          (C.pluExt s).P *ᵥ C.onlineExtRhs G₀ bdy (β 0) s) ∧
      (∃! β : ∀ s, Fin (example3Decomp.lBeta 2 s) → ℝ,
        C.onlineLayerZeroMat G₁ *ᵥ β 0 = C.onlineLayerZeroRhs bdy ∧
        ∀ s : {s // s ≠ 0}, ((C.pluExt s).L * (C.pluExt s).U) *ᵥ β s.1 =
          (C.pluExt s).P *ᵥ C.onlineExtRhs G₁ bdy (β 0) s) := by
  intro G₀ G₁ bdy
  have hG₀ := example3Mesh_isAbsorbingSnOne (sigmaTC := 1) (sigmaAC := 1 / 2) (epsC := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hG₁ := example3Mesh_isAbsorbingSnOne (sigmaTC := 2) (sigmaAC := 1 / 4) (epsC := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hout (p : Fin 10 × Fin 10) (hp : example3Decomp.layerOf p ≠ 0) :
      G₀.cells p = G₁.cells p ∧ HEq (G₀.basis p) (G₁.basis p) := by
    have hnot : p ∉ example3Seeds := by rwa [← bfsLayerDecomp2D_cellsInLayer_zero example3Seeds
      example3Seeds_nonempty, LayerDecomp2D.mem_cellsInLayer]
    have hite {a b c : ℝ} : (if p ∈ example3Seeds then a else c) =
        if p ∈ example3Seeds then b else c := (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim).trans
      (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim).symm
    have hcell : G₀.cells p = G₁.cells p := by ext <;> first | rfl | exact hite
    refine ⟨hcell, ?_⟩; change HEq (snBalanced2D_one_cellBasis (G₀.cells p))
      (snBalanced2D_one_cellBasis (G₁.cells p)); rw [hcell]
  have hout₀ : ∀ p, example3Decomp.layerOf p ≠ 0 →
      G₀.cells p = G₀.cells p ∧ HEq (G₀.basis p) (G₀.basis p) := fun _ _ ↦ ⟨rfl, HEq.rfl⟩
  exact ⟨hG₀, hG₁, hout, exists_caseIICache2D example3Decomp G₀ example3_maxLayer_pos, fun C ↦
    ⟨C.isUnit_extLocalMat_of_exterior_trivial_kernel
        (example3Decomp.isExteriorSolution_zero_eq_zero_of_isAbsorbingSnOne example3_maxLayer_pos
          hG₀),
      C.isUnit_onlineLayerZeroMat_of_trivial_kernel G₀ rfl rfl hout₀
        (G₀.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hG₀),
      C.isUnit_onlineLayerZeroMat_of_trivial_kernel G₁ rfl rfl hout
        (G₁.isGlobalSolution_zero_eq_zero_of_isAbsorbingSnOne hG₁),
      G₀.existsUnique_isGlobalSolution_of_isAbsorbingSnOne hG₀ bdy,
      G₁.existsUnique_isGlobalSolution_of_isAbsorbingSnOne hG₁ bdy,
      C.existsUnique_caseII_online_of_absorbing G₀ rfl rfl hout₀ hG₀ bdy,
      C.existsUnique_caseII_online_of_absorbing G₁ rfl rfl hout hG₁ bdy⟩⟩
end Papers.arxiv_2401_03147
