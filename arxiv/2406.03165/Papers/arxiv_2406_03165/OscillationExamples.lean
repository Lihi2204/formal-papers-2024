module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Yu, Yair Censor, Guojie Luo,
   "Floorplanning with I/O assignment via feasibility-seeking and superiorization methods",
   arXiv:2406.03165 (v1), https://arxiv.org/abs/2406.03165, DOI:
   https://doi.org/10.1109/TCAD.2024.3408106.. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03165.PieceProjection

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Three-Module Oscillation and Stuck-Convergence Examples (`n3` and `n3v`)

Formalizes Appendix A Examples `n3` and `n3v` of
`arXiv:2406.03165v1` under standard Lean axioms. Main declarations: `n3Floorplan`, `n3Init`,
`n3AreaStuck`, `n3Feasible`, `n3AreaOrder`, `n3PosOrder`, `isWellPosed_n3Floorplan`,
`n3_feasibility_and_infeasibility`, `n3_pair_projections`, `relaxedSweepSet_n3_areaOrder`,
`relaxedSweepSet_n3_posOrder`, `n3_traj_mem_pair_and_infeasible`, `n3vFloorplan`, `n3vInit`,
`n3vFeasible`, `n3vAreaOrder`, `n3vStuckX2`, `n3vStuck`, `isWellPosed_n3vFloorplan`,
`n3vFeasible_mem_basicFeasibleSet`, `n3vStuckX2_eval_values`,
`n3vStuck_not_mem_basicFeasibleSet`, `n3v_areaSweep_closed_form`, `n3v_tendsto_stuck_of_Ioc`,
`n3vOsc030`, `n3vOsc033`, `n3vOsc303`, `n3vOsc300`, `n3vOscSet`,
`n3vOscSet_disjoint_basicFeasibleSet`, `n3v_clampedSweepSet_oscSet_table`,
`n3v_clampedSweepSet_subset_oscSet`, `n3v_clampedSweep_traj_mem_oscSet`,
`n3v_clamped_areaOrder_hits_oscSet`, and `n3v_unclamped_exits_box`. Source correspondence:
`tcad.tex` (`\label{eg:n3}`,
`fig/3-cell-oscillation`, `fig/change-of-x-cell2.pdf`, `fig/3-cell-oscillation-varying-lambda`,
`fig/n3v-oscillation.pdf`). Source discrepancies: None.
-/

namespace Papers.arxiv_2406_03165

open Filter Metric Set Topology

public section

/-! ### Three-module scan-order example (`n3`) -/

/-- Three-module floorplanning instance `n3` with widths `[3, 4, 5]`, heights `[3, 4, 5]`,
and die `(W, H) = (11, 11)`. -/
@[expose] def n3Floorplan : Floorplan where
  numModules := 3; numIO := 0; dieWidth := 11; dieHeight := 11
  width := ![3, 4, 5]; height := ![3, 4, 5]

/-- Positivity of `n3Floorplan.numModules` enabling `Fin` numerals. -/
instance instNeZeroN3NumModules : NeZero n3Floorplan.numModules := ⟨by decide⟩

@[simp] private theorem n3_numModules_ne_one : n3Floorplan.numModules ≠ 1 := by decide
@[simp] private theorem n3_mod_one : 1 % n3Floorplan.numModules = 1 := rfl
@[simp] private theorem n3_mod_two : 2 % n3Floorplan.numModules = 2 := rfl
@[simp] private theorem n3Floorplan_dieWidth : n3Floorplan.dieWidth = 11 := rfl
@[simp] private theorem n3Floorplan_dieHeight : n3Floorplan.dieHeight = 11 := rfl
@[simp] private theorem n3Floorplan_numIO : n3Floorplan.numIO = 0 := rfl
@[simp] private theorem n3Floorplan_width (i : Fin n3Floorplan.numModules) :
    n3Floorplan.width i = (![3, 4, 5] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ := rfl
@[simp] private theorem n3Floorplan_height (i : Fin n3Floorplan.numModules) :
    n3Floorplan.height i = (![3, 4, 5] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ := rfl
private theorem fin3_val_eq {n : ℕ} (h : n < 3) (h' : n < n3Floorplan.numModules) :
    (⟨(⟨n, h'⟩ : Fin n3Floorplan.numModules).1, h'⟩ : Fin 3) = ⟨n, h⟩ := rfl

private theorem n3_coord_ext {z₁ z₂ : CoordSpace n3Floorplan.totalDim}
    (h0 : xMod n3Floorplan z₁ 0 = xMod n3Floorplan z₂ 0 ∧
        yMod n3Floorplan z₁ 0 = yMod n3Floorplan z₂ 0)
    (h1 : xMod n3Floorplan z₁ 1 = xMod n3Floorplan z₂ 1 ∧
        yMod n3Floorplan z₁ 1 = yMod n3Floorplan z₂ 1)
    (h2 : xMod n3Floorplan z₁ 2 = xMod n3Floorplan z₂ 2 ∧
        yMod n3Floorplan z₁ 2 = yMod n3Floorplan z₂ 2) : z₁ = z₂ :=
  coordSpace_ext_of_numIO_zero rfl
    (fun r ↦ by fin_cases r; exacts [h0.1, h1.1, h2.1])
    (fun r ↦ by fin_cases r; exacts [h0.2, h1.2, h2.2])

/-- Initial configuration `z^0 = (0, 2, 6, 4, 2, 0)` of `n3`. -/
noncomputable def n3Init : CoordSpace n3Floorplan.totalDim := mkCoord ![0, 2, 6] ![4, 2, 0]
theorem n3Init_def : n3Init = mkCoord ![0, 2, 6] ![4, 2, 0] := by rfl

/-- Area-order stuck configuration `(0, 3, 6, 4, 2, 0)` of `n3`. -/
noncomputable def n3AreaStuck : CoordSpace n3Floorplan.totalDim := mkCoord ![0, 3, 6] ![4, 2, 0]
theorem n3AreaStuck_def : n3AreaStuck = mkCoord ![0, 3, 6] ![4, 2, 0] := by rfl

/-- Explicit feasible placement for `n3`. -/
noncomputable def n3Feasible : CoordSpace n3Floorplan.totalDim := mkCoord ![0, 3, 0] ![0, 0, 4]
theorem n3Feasible_def : n3Feasible = mkCoord ![0, 3, 0] ![0, 0, 4] := by rfl

@[simp] private theorem xMod_n3Init (i : Fin n3Floorplan.numModules) :
    xMod n3Floorplan n3Init i = (![0, 2, 6] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  xMod_mkCoord n3Floorplan ![0, 2, 6] ![4, 2, 0] i
@[simp] private theorem yMod_n3Init (i : Fin n3Floorplan.numModules) :
    yMod n3Floorplan n3Init i = (![4, 2, 0] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  yMod_mkCoord n3Floorplan ![0, 2, 6] ![4, 2, 0] i
@[simp] private theorem xMod_n3AreaStuck (i : Fin n3Floorplan.numModules) :
    xMod n3Floorplan n3AreaStuck i = (![0, 3, 6] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  xMod_mkCoord n3Floorplan ![0, 3, 6] ![4, 2, 0] i
@[simp] private theorem yMod_n3AreaStuck (i : Fin n3Floorplan.numModules) :
    yMod n3Floorplan n3AreaStuck i = (![4, 2, 0] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  yMod_mkCoord n3Floorplan ![0, 3, 6] ![4, 2, 0] i
@[simp] private theorem xMod_n3Feasible (i : Fin n3Floorplan.numModules) :
    xMod n3Floorplan n3Feasible i = (![0, 3, 0] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  xMod_mkCoord n3Floorplan ![0, 3, 0] ![0, 0, 4] i
@[simp] private theorem yMod_n3Feasible (i : Fin n3Floorplan.numModules) :
    yMod n3Floorplan n3Feasible i = (![0, 0, 4] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  yMod_mkCoord n3Floorplan ![0, 3, 0] ![0, 0, 4] i

/-- Area-order pair scan list `[(1, 2), (0, 2), (0, 1)]` (applying `P_{12} P_{13} P_{23}`). -/
def n3AreaOrder : List (PairIdx n3Floorplan.numModules) :=
  [⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩]
theorem n3AreaOrder_def :
    n3AreaOrder = [⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩] := by rfl

/-- Position-order pair scan list `[(0, 1), (0, 2), (1, 2)]` (applying `P_{23} P_{13} P_{12}`). -/
def n3PosOrder : List (PairIdx n3Floorplan.numModules) :=
  [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩]
theorem n3PosOrder_def :
    n3PosOrder = [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] := by rfl

private theorem n3_all_pairs (p : PairIdx n3Floorplan.numModules) : p ∈ n3PosOrder := by
  rw [n3PosOrder_def]; revert p; decide

/-- `n3Floorplan` is well-posed. -/
theorem isWellPosed_n3Floorplan : n3Floorplan.IsWellPosed := by
  rw [Floorplan.isWellPosed_iff]
  refine ⟨⟨by simp, by simp, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩ <;>
    (fin_cases i <;> simp <;> norm_num)

/-- `n3Feasible` is feasible, and `n3Init` and `n3AreaStuck` are distinct infeasible states. -/
theorem n3_feasibility_and_infeasibility :
    n3Feasible ∈ basicFeasibleSet n3Floorplan ∧ n3Init ∉ basicFeasibleSet n3Floorplan ∧
      n3AreaStuck ∉ basicFeasibleSet n3Floorplan ∧ n3Init ≠ n3AreaStuck := by
  refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [basicFeasibleSet_def, mem_iInter]; intro idx
    have hall : ∀ p ∈ n3PosOrder, n3Feasible ∈ pairConstraintSet n3Floorplan p.1.1 p.1.2 := by
      rw [n3PosOrder_def]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        mem_pairConstraintSet_iff]
      exact ⟨⟨.L, by simp; norm_num⟩, ⟨.B, by simp; norm_num⟩, ⟨.B, by simp; norm_num⟩⟩
    exact hall idx (n3_all_pairs idx)
  · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp ((mem_basicFeasibleSet_iff.mp h) 0 1 (by decide))
    cases k <;> (simp at hk; norm_num at hk)
  · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp ((mem_basicFeasibleSet_iff.mp h) 1 2 (by decide))
    cases k <;> (simp at hk; norm_num at hk)
  · have h1 := congrArg (fun z ↦ xMod n3Floorplan z 1) h; simp at h1

/-- Exact single-pair metric projections for `n3` on `{n3Init, n3AreaStuck}`. -/
theorem n3_pair_projections :
    metricProjSet (pairConstraintSet n3Floorplan 0 1) n3Init = {n3AreaStuck} ∧
    metricProjSet (pairConstraintSet n3Floorplan 0 1) n3AreaStuck = {n3AreaStuck} ∧
    metricProjSet (pairConstraintSet n3Floorplan 0 2) n3Init = {n3Init} ∧
    metricProjSet (pairConstraintSet n3Floorplan 0 2) n3AreaStuck = {n3AreaStuck} ∧
    metricProjSet (pairConstraintSet n3Floorplan 1 2) n3Init = {n3Init} ∧
    metricProjSet (pairConstraintSet n3Floorplan 1 2) n3AreaStuck = {n3Init} := by
  classical
  refine ⟨?_,
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩),
    ?_⟩ <;> {
    refine unique_metricProjSet_pairConstraintSet isWellPosed_n3Floorplan (by decide) (k := .L)
      (by simp; norm_num) ?_ fun k' hk' _ ↦ ?_
    · refine n3_coord_ext ?_ ?_ ?_ <;>
        simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def] <;> norm_num
    · cases k' <;> first | exact absurd rfl hk' |
        (simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def];
          norm_num) }

/-- Area-order scanning (`P_{12} P_{13} P_{23}`) maps `n3Init` to `{n3AreaStuck}` in one sweep and
fixes `n3AreaStuck` on every subsequent sweep. -/
theorem relaxedSweepSet_n3_areaOrder :
    relaxedSweepSet n3Floorplan 1 n3AreaOrder n3Init = {n3AreaStuck} ∧
      relaxedSweepSet n3Floorplan 1 n3AreaOrder n3AreaStuck = {n3AreaStuck} := by
  obtain ⟨h01i, h01s, h02i, _, h12i, h12s⟩ := n3_pair_projections
  constructor <;> simp only [n3AreaOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil,
    relaxedProjSet_one, h12i, h12s, h02i, h01i, mem_singleton_iff, iUnion_iUnion_eq_left]

/-- Position-order scanning (`P_{23} P_{13} P_{12}`) leaves `n3Init` unchanged on every sweep. -/
theorem relaxedSweepSet_n3_posOrder :
    relaxedSweepSet n3Floorplan 1 n3PosOrder n3Init = {n3Init} := by
  obtain ⟨h01i, _, _, h02s, _, h12s⟩ := n3_pair_projections
  simp only [n3PosOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil, relaxedProjSet_one,
    h01i, h02s, h12s, mem_singleton_iff, iUnion_iUnion_eq_left]

/-- Under any arbitrary/random schedule `t : ℕ → PairIdx n3Floorplan.numModules` at `λ = 1`,
trajectories starting at `n3Init` oscillate strictly inside `{n3Init, n3AreaStuck}` and never
reach feasibility. -/
theorem n3_traj_mem_pair_and_infeasible (t : ℕ → PairIdx n3Floorplan.numModules)
    {z : ℕ → CoordSpace n3Floorplan.totalDim} (hz0 : z 0 = n3Init)
    (htraj : IsSequentialMapTraj
      (fun p : PairIdx n3Floorplan.numModules ↦ pairConstraintSet n3Floorplan p.1.1 p.1.2)
      (fun _ ↦ 1) t z) :
    (∀ n, z n = n3Init ∨ z n = n3AreaStuck) ∧
      (∀ n, t n = ⟨(0, 1), by decide⟩ → z (n + 1) = n3AreaStuck) ∧
      (∀ n, t n = ⟨(1, 2), by decide⟩ → z (n + 1) = n3Init) ∧
      (∀ n, z n ∉ basicFeasibleSet n3Floorplan) := by
  obtain ⟨h01i, h01s, h02i, h02s, h12i, h12s⟩ := n3_pair_projections
  rw [isSequentialMapTraj_iff] at htraj
  have hmem : ∀ n, z n = n3Init ∨ z n = n3AreaStuck := by
    intro n; induction n with
    | zero => exact Or.inl hz0
    | succ k ih =>
      have hk := htraj k; rw [relaxedProjSet_one] at hk
      have htk := n3_all_pairs (t k); rw [n3PosOrder_def] at htk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
      rcases htk with htk | htk | htk <;> rcases ih with h | h <;> rw [htk, h] at hk <;>
        simp only [h01i, h01s, h02i, h02s, h12i, h12s, mem_singleton_iff] at hk <;> simp [hk]
  refine ⟨hmem, fun n htn ↦ ?_, fun n htn ↦ ?_, fun n hn ↦ ?_⟩
  · rcases hmem n with h | h <;> simpa [htn, h, relaxedProjSet_one, h01i, h01s] using htraj n
  · rcases hmem n with h | h <;> simpa [htn, h, relaxedProjSet_one, h12i, h12s] using htraj n
  · rcases hmem n with h | h
    · exact n3_feasibility_and_infeasibility.2.1 (h ▸ hn)
    · exact n3_feasibility_and_infeasibility.2.2.1 (h ▸ hn)

/-! ### Three-module varying-relaxation example (`n3v`) -/

/-- Three-module floorplanning instance `n3v` with widths `[2, 2, 2]`, heights `[3, 4, 5]`,
and die `(W, H) = (5, 11)`. -/
@[expose] def n3vFloorplan : Floorplan where
  numModules := 3; numIO := 0; dieWidth := 5; dieHeight := 11
  width := ![2, 2, 2]; height := ![3, 4, 5]

/-- Positivity of `n3vFloorplan.numModules` enabling `Fin` numerals. -/
instance instNeZeroN3vNumModules : NeZero n3vFloorplan.numModules := ⟨by decide⟩

@[simp] private theorem n3v_numModules_ne_one : n3vFloorplan.numModules ≠ 1 := by decide
@[simp] private theorem n3v_mod_one : 1 % n3vFloorplan.numModules = 1 := rfl
@[simp] private theorem n3v_mod_two : 2 % n3vFloorplan.numModules = 2 := rfl
@[simp] private theorem n3vFloorplan_dieWidth : n3vFloorplan.dieWidth = 5 := rfl
@[simp] private theorem n3vFloorplan_dieHeight : n3vFloorplan.dieHeight = 11 := rfl
@[simp] private theorem n3vFloorplan_numIO : n3vFloorplan.numIO = 0 := rfl
@[simp] private theorem n3vFloorplan_width (i : Fin n3vFloorplan.numModules) :
    n3vFloorplan.width i = 2 := by change (![2, 2, 2] : Fin 3 → ℝ) i = 2; fin_cases i <;> rfl
@[simp] private theorem n3vFloorplan_height (i : Fin n3vFloorplan.numModules) :
    n3vFloorplan.height i = (![3, 4, 5] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ := rfl
@[simp] private theorem fin3v_val_zero : (⟨(0 : Fin n3vFloorplan.numModules).1,
    (0 : Fin n3vFloorplan.numModules).isLt⟩ : Fin 3) = 0 := rfl
@[simp] private theorem fin3v_val_one : (⟨(1 : Fin n3vFloorplan.numModules).1,
    (1 : Fin n3vFloorplan.numModules).isLt⟩ : Fin 3) = 1 := rfl
@[simp] private theorem fin3v_val_two :
    (⟨2, (2 : Fin n3vFloorplan.numModules).isLt⟩ : Fin 3) = 2 := rfl

private theorem n3v_coord_ext {z₁ z₂ : CoordSpace n3vFloorplan.totalDim}
    (h0 : xMod n3vFloorplan z₁ 0 = xMod n3vFloorplan z₂ 0 ∧
        yMod n3vFloorplan z₁ 0 = yMod n3vFloorplan z₂ 0)
    (h1 : xMod n3vFloorplan z₁ 1 = xMod n3vFloorplan z₂ 1 ∧
        yMod n3vFloorplan z₁ 1 = yMod n3vFloorplan z₂ 1)
    (h2 : xMod n3vFloorplan z₁ 2 = xMod n3vFloorplan z₂ 2 ∧
        yMod n3vFloorplan z₁ 2 = yMod n3vFloorplan z₂ 2) : z₁ = z₂ :=
  coordSpace_ext_of_numIO_zero rfl
    (fun r ↦ by fin_cases r; exacts [h0.1, h1.1, h2.1])
    (fun r ↦ by fin_cases r; exacts [h0.2, h1.2, h2.2])

private noncomputable def n3vState (x₀ x₁ x₂ : ℝ) : CoordSpace n3vFloorplan.totalDim :=
  mkCoord ![x₀, x₁, x₂] ![2, 1, 0]

@[simp] private theorem xMod_n3vState (x₀ x₁ x₂ : ℝ) (i : Fin n3vFloorplan.numModules) :
    xMod n3vFloorplan (n3vState x₀ x₁ x₂) i = (![x₀, x₁, x₂] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  xMod_mkCoord n3vFloorplan ![x₀, x₁, x₂] ![2, 1, 0] i
@[simp] private theorem yMod_n3vState (x₀ x₁ x₂ : ℝ) (i : Fin n3vFloorplan.numModules) :
    yMod n3vFloorplan (n3vState x₀ x₁ x₂) i = (![2, 1, 0] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  yMod_mkCoord n3vFloorplan ![x₀, x₁, x₂] ![2, 1, 0] i

private theorem n3vState_combo (lam a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    n3vState a₀ a₁ a₂ + lam • (n3vState b₀ b₁ b₂ - n3vState a₀ a₁ a₂) =
      n3vState ((1 - lam) * a₀ + lam * b₀) ((1 - lam) * a₁ + lam * b₁)
        ((1 - lam) * a₂ + lam * b₂) :=
  n3v_coord_ext ⟨by simp, by simp; ring⟩ ⟨by simp, by simp⟩ ⟨by simp, by simp⟩

private theorem clampToDie_n3vState (x₀ x₁ x₂ : ℝ) :
    clampToDie n3vFloorplan (n3vState x₀ x₁ x₂) =
      n3vState (clampBox 3 x₀) (clampBox 3 x₁) (clampBox 3 x₂) :=
  n3v_coord_ext (by simp [clampBox_def]; norm_num) (by simp [clampBox_def]; norm_num)
    (by simp [clampBox_def]; norm_num)

/-- Initial configuration `z^0 = (0, 1, 3, 2, 1, 0)` of `n3v`. -/
noncomputable def n3vInit : CoordSpace n3vFloorplan.totalDim := mkCoord ![0, 1, 3] ![2, 1, 0]
theorem n3vInit_def : n3vInit = mkCoord ![0, 1, 3] ![2, 1, 0] := by rfl

/-- Explicit feasible placement `(0, 0, 2, 0, 3, 0)` for `n3v`. -/
noncomputable def n3vFeasible : CoordSpace n3vFloorplan.totalDim := mkCoord ![0, 0, 2] ![0, 3, 0]
theorem n3vFeasible_def : n3vFeasible = mkCoord ![0, 0, 2] ![0, 3, 0] := by rfl

@[simp] private theorem xMod_n3vFeasible (i : Fin n3vFloorplan.numModules) :
    xMod n3vFloorplan n3vFeasible i = (![0, 0, 2] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  xMod_mkCoord n3vFloorplan ![0, 0, 2] ![0, 3, 0] i
@[simp] private theorem yMod_n3vFeasible (i : Fin n3vFloorplan.numModules) :
    yMod n3vFloorplan n3vFeasible i = (![0, 3, 0] : Fin 3 → ℝ) ⟨i.1, i.isLt⟩ :=
  yMod_mkCoord n3vFloorplan ![0, 0, 2] ![0, 3, 0] i

/-- Area-order pair scan list `[(1, 2), (0, 2), (0, 1)]` for `n3v` (areas `[6, 8, 10]`). -/
def n3vAreaOrder : List (PairIdx n3vFloorplan.numModules) :=
  [⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩]
theorem n3vAreaOrder_def :
    n3vAreaOrder = [⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩] := by rfl

private theorem n3v_all_pairs (p : PairIdx n3vFloorplan.numModules) : p ∈ n3vAreaOrder := by
  rw [n3vAreaOrder_def]; revert p; decide

/-- Closed-form limiting `x`-coordinate `x_2(λ) = (3 - λ) / (2 - λ)` of module `1` in `n3v`
for constant relaxation `λ ∈ (0, 3/2]`. -/
noncomputable def n3vStuckX2 (lam : ℝ) : ℝ := (3 - lam) / (2 - lam)
theorem n3vStuckX2_def (lam : ℝ) : n3vStuckX2 lam = (3 - lam) / (2 - lam) := by rfl

/-- Limiting stuck configuration `z(λ) = (0, x_2(λ), 3, 2, 1, 0)` of `n3v` for `λ ∈ (0, 3/2]`. -/
noncomputable def n3vStuck (lam : ℝ) : CoordSpace n3vFloorplan.totalDim :=
  mkCoord ![0, n3vStuckX2 lam, 3] ![2, 1, 0]
theorem n3vStuck_def (lam : ℝ) : n3vStuck lam = mkCoord ![0, n3vStuckX2 lam, 3] ![2, 1, 0] := by rfl

/-- `n3vFloorplan` is well-posed. -/
theorem isWellPosed_n3vFloorplan : n3vFloorplan.IsWellPosed := by
  rw [Floorplan.isWellPosed_iff]
  refine ⟨⟨by simp, by simp, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩ <;>
    (fin_cases i <;> simp <;> norm_num)

/-- `n3vFeasible` belongs to `basicFeasibleSet n3vFloorplan`. -/
theorem n3vFeasible_mem_basicFeasibleSet : n3vFeasible ∈ basicFeasibleSet n3vFloorplan := by
  rw [basicFeasibleSet_def, mem_iInter]; intro idx
  have hall : ∀ p ∈ n3vAreaOrder, n3vFeasible ∈ pairConstraintSet n3vFloorplan p.1.1 p.1.2 := by
    rw [n3vAreaOrder_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      mem_pairConstraintSet_iff]
    exact ⟨⟨.L, by simp; norm_num⟩, ⟨.L, by simp; norm_num⟩, ⟨.B, by simp; norm_num⟩⟩
  exact hall idx (n3v_all_pairs idx)

/-- Representative values of `n3vStuckX2` highlighted in `fig/change-of-x-cell2.pdf` and
`fig/3-cell-oscillation-varying-lambda`: `x_2(0.1) = 29/19`, `x_2(1) = 2`, `x_2(1.5) = 3`. -/
theorem n3vStuckX2_eval_values :
    n3vStuckX2 (1 / 10) = 29 / 19 ∧ n3vStuckX2 1 = 2 ∧ n3vStuckX2 (3 / 2) = 3 := by
  simp only [n3vStuckX2_def]; norm_num

private theorem n3vStuckX2_bounds {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2)) :
    3 / 2 < n3vStuckX2 lam ∧ n3vStuckX2 lam ≤ 3 := by
  rw [n3vStuckX2_def]; have hden : 0 < 2 - lam := by linarith [hlam.2]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith [hlam.1]),
    (div_le_iff₀ hden).mpr (by linarith [hlam.2])⟩

private theorem n3vState_infeasible_pair {i j : Fin n3vFloorplan.numModules} (hij : i < j)
    {x₀ x₁ x₂ : ℝ} (h1 : xMod n3vFloorplan (n3vState x₀ x₁ x₂) i <
      xMod n3vFloorplan (n3vState x₀ x₁ x₂) j + 2)
    (h2 : xMod n3vFloorplan (n3vState x₀ x₁ x₂) j <
      xMod n3vFloorplan (n3vState x₀ x₁ x₂) i + 2) :
    n3vState x₀ x₁ x₂ ∉ basicFeasibleSet n3vFloorplan := by
  intro h; obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp ((mem_basicFeasibleSet_iff.mp h) i j hij)
  have hmem := n3v_all_pairs ⟨(i, j), hij⟩; rw [n3vAreaOrder_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff, Prod.ext_iff] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases k <;>
    simp at hk h1 h2 <;> linarith

/-- For every `λ ∈ (0, 3/2]`, the limiting point `n3vStuck λ` is infeasible (`x_2(λ) ∈ (3/2, 3]`
causes modules `1` and `2` to overlap in both directions). -/
theorem n3vStuck_not_mem_basicFeasibleSet {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2)) :
    n3vStuck lam ∉ basicFeasibleSet n3vFloorplan :=
  n3vState_infeasible_pair (i := 1) (j := 2) (by decide)
    (by simp; linarith [(n3vStuckX2_bounds hlam).2])
    (by simp; linarith [(n3vStuckX2_bounds hlam).1])

/-! ### Closed-form area-order contraction and stuck convergence for `λ ∈ (0, 3/2]` -/

private theorem n3v_err_BA_ge_five {i j : Fin n3vFloorplan.numModules} (hij : i < j)
    (x₀ x₁ x₂ : ℝ) {k : RelPos} (hk : k = .B ∨ k = .A) :
    5 ≤ pairPieceErrSq n3vFloorplan i j k (n3vState x₀ x₁ x₂) := by
  have hmem := n3v_all_pairs ⟨(i, j), hij⟩; rw [n3vAreaOrder_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff, Prod.ext_iff] at hmem
  have hy : 5 ≤ (yMod n3vFloorplan (n3vState x₀ x₁ x₂) i -
      (projPairY n3vFloorplan i j k (n3vState x₀ x₁ x₂)).1) ^ 2 +
      (yMod n3vFloorplan (n3vState x₀ x₁ x₂) j -
      (projPairY n3vFloorplan i j k (n3vState x₀ x₁ x₂)).2) ^ 2 := by
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk with rfl | rfl <;>
      (simp [projPairY_def, projGapPair_def, clampBox_def]; norm_num)
  rw [pairPieceErrSq_def]; dsimp only
  linarith [sq_nonneg (xMod n3vFloorplan (n3vState x₀ x₁ x₂) i -
      (projPairX n3vFloorplan i j k (n3vState x₀ x₁ x₂)).1),
    sq_nonneg (xMod n3vFloorplan (n3vState x₀ x₁ x₂) j -
      (projPairX n3vFloorplan i j k (n3vState x₀ x₁ x₂)).2)]

private theorem n3v_projGap_hi {a b : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3) (hb0 : 0 ≤ b) (hb3 : b ≤ 3)
    (hab : 4 ≤ a + b) : projGapPair (5 - 2) (5 - 2) 2 a b = (1, 3) := by
  rw [projGapPair_def, show (5 - 2 : ℝ) = 3 by norm_num, clampBox_eq_self ha0 ha3,
    clampBox_eq_self hb0 hb3]
  dsimp only; by_cases h : a + 2 ≤ b
  · rw [ite_eq_left h]; ext <;> dsimp only <;> linarith
  · rw [ite_eq_right h]; have hm : min (3 : ℝ) (3 - 2) = 1 := by norm_num
    have hu : clampBox (min (3 : ℝ) (3 - 2)) ((a + b - 2) / 2) = 1 := by
      rw [hm]; exact clampBox_eq_top (by norm_num) (by linarith)
    rw [hu]; norm_num

private theorem n3v_projGap_lo {a b : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3) (hb0 : 0 ≤ b) (hb3 : b ≤ 3)
    (hab : a + b ≤ 2) (hlt : b < a + 2) : projGapPair (5 - 2) (5 - 2) 2 a b = (0, 2) := by
  rw [projGapPair_eq_of_gt (by rw [show (5 - 2 : ℝ) = 3 by norm_num,
    clampBox_eq_self ha0 ha3, clampBox_eq_self hb0 hb3]; linarith)]
  have hm : min (5 - 2 : ℝ) (5 - 2 - 2) = 1 := by norm_num
  have hu : clampBox (min (5 - 2) (5 - 2 - 2)) ((a + b - 2) / 2) = 0 :=
    clampBox_eq_zero (by rw [hm]; norm_num) (by linarith)
  rw [hu]; norm_num

private theorem n3v_proj_unique_LR {i j : Fin n3vFloorplan.numModules} (hij : i < j)
    {x₀ x₁ x₂ a b c : ℝ}
    (hp : projPairPiece n3vFloorplan i j .L (n3vState x₀ x₁ x₂) = n3vState a b c)
    (hlt : pairPieceErrSq n3vFloorplan i j .L (n3vState x₀ x₁ x₂) <
      pairPieceErrSq n3vFloorplan i j .R (n3vState x₀ x₁ x₂))
    (h5 : pairPieceErrSq n3vFloorplan i j .L (n3vState x₀ x₁ x₂) < 5) :
    metricProjSet (pairConstraintSet n3vFloorplan i j) (n3vState x₀ x₁ x₂) =
      {n3vState a b c} := by
  classical
  refine unique_metricProjSet_pairConstraintSet isWellPosed_n3vFloorplan (ne_of_lt hij)
    (k := .L) (by simp; norm_num) hp fun k' hk' _ ↦ ?_
  cases k' <;> first | exact absurd rfl hk' | exact hlt |
    exact h5.trans_le (n3v_err_BA_ge_five hij x₀ x₁ x₂ (by simp))

private theorem n3v_proj_12_of_Ico {x₂ : ℝ} (hx1 : 1 ≤ x₂) (hx3 : x₂ < 3) :
    metricProjSet (pairConstraintSet n3vFloorplan 1 2) (n3vState 0 x₂ 3) = {n3vState 0 1 3} := by
  have hgL := n3v_projGap_hi (by linarith) hx3.le (by norm_num) le_rfl (by linarith)
  have hgR := n3v_projGap_hi (by norm_num) le_rfl (by linarith) hx3.le (by linarith)
  refine n3v_proj_unique_LR (i := 1) (j := 2) (by decide) ?_ ?_ ?_
  · refine n3v_coord_ext ?_ ?_ ?_ <;>
      simp [projPairX_def, projPairY_def, hgL, clampBox_def] <;> norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, hgL, hgR, clampBox_def]
    norm_num; nlinarith
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, hgL, clampBox_def]; norm_num; nlinarith

private theorem n3v_proj_02_fixed (u : ℝ) :
    metricProjSet (pairConstraintSet n3vFloorplan 0 2) (n3vState 0 u 3) = {n3vState 0 u 3} :=
  metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩)

private theorem n3v_proj_01_of_Ioo {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    metricProjSet (pairConstraintSet n3vFloorplan 0 1) (n3vState 0 u 3) = {n3vState 0 2 3} := by
  have hgL := n3v_projGap_lo le_rfl (by norm_num) hu0.le (by linarith) (by linarith) (by linarith)
  have hgR := n3v_projGap_lo hu0.le (by linarith) le_rfl (by norm_num) (by linarith) (by linarith)
  refine n3v_proj_unique_LR (i := 0) (j := 1) (by decide) ?_ ?_ ?_
  · refine n3v_coord_ext ?_ ?_ ?_ <;>
      simp [projPairX_def, projPairY_def, hgL, clampBox_def] <;> norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, hgL, hgR, clampBox_def]
    norm_num; nlinarith
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, hgL, clampBox_def]; norm_num; nlinarith

/-- Closed-form area-order sweep update for `n3v` on `x₂ ∈ [1, 3)` whenever `x₂ ≤ n3vStuckX2 λ`
and `λ ∈ (0, 3/2]`. -/
theorem n3v_areaSweep_closed_form {lam x₂ : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2))
    (hx : x₂ ∈ Ico (1 : ℝ) 3) (hle : x₂ ≤ n3vStuckX2 lam) :
    relaxedSweepSet n3vFloorplan lam n3vAreaOrder (mkCoord ![0, x₂, 3] ![2, 1, 0]) =
      {mkCoord ![0, (1 - lam) ^ 2 * x₂ + lam * (3 - lam), 3] ![2, 1, 0]} := by
  change relaxedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 0 x₂ 3) =
    {n3vState 0 ((1 - lam) ^ 2 * x₂ + lam * (3 - lam)) 3}
  have hpos : 0 < (1 - lam) * x₂ + lam := by
    rcases le_or_gt lam 1 with hl1 | hl1 <;> nlinarith [hlam.1, hlam.2, hx.1, hx.2]
  have hu2 : (1 - lam) * x₂ + lam < 2 := by
    rcases le_or_gt lam 1 with hl1 | hl1
    · rw [n3vStuckX2_def, le_div_iff₀ (by linarith [hlam.2])] at hle
      nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (show 0 ≤ (3 - lam) - x₂ * (2 - lam) by linarith)]
    · nlinarith [hx.1]
  have h1 := relaxedProjSet_of_singleton (lam := lam) (n3v_proj_12_of_Ico hx.1 hx.2)
  rw [n3vState_combo, show (1 - lam) * 0 + lam * 0 = 0 by ring,
    show (1 - lam) * x₂ + lam * 1 = (1 - lam) * x₂ + lam by ring,
    show (1 - lam) * 3 + lam * 3 = 3 by ring] at h1
  have h2 := relaxedProjSet_of_singleton (lam := lam) (n3v_proj_02_fixed ((1 - lam) * x₂ + lam))
  rw [sub_self, smul_zero, add_zero] at h2
  have h3 := relaxedProjSet_of_singleton (lam := lam) (n3v_proj_01_of_Ioo hpos hu2)
  rw [n3vState_combo, show (1 - lam) * 0 + lam * 0 = 0 by ring,
    show (1 - lam) * ((1 - lam) * x₂ + lam) + lam * 2 =
      (1 - lam) ^ 2 * x₂ + lam * (3 - lam) by ring,
    show (1 - lam) * 3 + lam * 3 = 3 by ring] at h3
  simp only [n3vAreaOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil,
    h1, h2, h3, mem_singleton_iff, iUnion_iUnion_eq_left]

/-- Exact sweep iterate formula and geometric convergence to the infeasible point `n3vStuck λ`
for every `λ ∈ (0, 3/2]` and every area-order trajectory starting at `n3vInit`. -/
theorem n3v_tendsto_stuck_of_Ioc {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) (3 / 2))
    {t : ℕ → PairIdx n3vFloorplan.numModules}
    (ht : ∀ k (j : Fin n3vAreaOrder.length),
      t (k * n3vAreaOrder.length + j.1) = n3vAreaOrder[j.1])
    {z : ℕ → CoordSpace n3vFloorplan.totalDim} (hz0 : z 0 = n3vInit)
    (htraj : IsSequentialMapTraj
      (fun p : PairIdx n3vFloorplan.numModules ↦ pairConstraintSet n3vFloorplan p.1.1 p.1.2)
      (fun _ ↦ lam) t z) :
    (∀ k : ℕ, z (3 * k) =
        mkCoord ![0, n3vStuckX2 lam - (1 - lam) ^ (2 * k) / (2 - lam), 3] ![2, 1, 0]) ∧
      Tendsto (fun k ↦ z (3 * k)) atTop (𝓝 (n3vStuck lam)) ∧
      n3vStuck lam ∉ basicFeasibleSet n3vFloorplan := by
  have hden : 0 < 2 - lam := by linarith [hlam.2]
  have hden_ne : 2 - lam ≠ 0 := ne_of_gt hden
  have hsq_lt : (1 - lam) ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
  have hiter : ∀ k : ℕ, z (3 * k) =
      n3vState 0 (n3vStuckX2 lam - (1 - lam) ^ (2 * k) / (2 - lam)) 3 := by
    intro k; induction k with
    | zero =>
      rw [Nat.mul_zero, hz0]
      change n3vState 0 1 3 = n3vState 0 (n3vStuckX2 lam - (1 - lam) ^ (2 * 0) / (2 - lam)) 3
      congr 1; simp only [n3vStuckX2_def, Nat.mul_zero, pow_zero]; field_simp [hden_ne]; ring
    | succ m ih =>
      have hstep := mem_relaxedSweepSet_of_traj ht htraj m
      have hlen : n3vAreaOrder.length = 3 := rfl
      rw [hlen, show m * 3 = 3 * m by omega, show (m + 1) * 3 = 3 * (m + 1) by omega, ih] at hstep
      set xm := n3vStuckX2 lam - (1 - lam) ^ (2 * m) / (2 - lam)
      have hpow_le : (1 - lam) ^ (2 * m) ≤ 1 := pow_mul (1 - lam) 2 m ▸
        pow_le_one₀ (sq_nonneg _) hsq_lt.le
      have hpow_nn : 0 ≤ (1 - lam) ^ (2 * m) := pow_mul (1 - lam) 2 m ▸
        pow_nonneg (sq_nonneg _) _
      have hxm_ge1 : 1 ≤ xm := by
        have hle := div_le_div_of_nonneg_right hpow_le hden.le
        simp only [xm, n3vStuckX2_def]
        rw [show (3 - lam) / (2 - lam) = 1 + 1 / (2 - lam) by field_simp [hden_ne]; ring]; linarith
      have hxm_le : xm ≤ n3vStuckX2 lam := sub_le_self _ (div_nonneg hpow_nn hden.le)
      have hxm_lt3 : xm < 3 := by
        rcases eq_or_ne lam 1 with rfl | hne1
        · exact lt_of_le_of_lt hxm_le (by simp [n3vStuckX2_def]; norm_num)
        · have hp : 0 < (1 - lam) ^ (2 * m) := by
            rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne1.symm)) m
          linarith [(n3vStuckX2_bounds hlam).2, div_pos hp hden]
      have hclosed := n3v_areaSweep_closed_form hlam ⟨hxm_ge1, hxm_lt3⟩ hxm_le
      change relaxedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 0 xm 3) =
        {n3vState 0 ((1 - lam) ^ 2 * xm + lam * (3 - lam)) 3} at hclosed
      rw [hclosed, mem_singleton_iff] at hstep; rw [hstep]; congr 1
      simp only [xm, n3vStuckX2_def, Nat.mul_succ, pow_add]; field_simp [hden_ne]; ring
  refine ⟨hiter, ?_, n3vStuck_not_mem_basicFeasibleSet hlam⟩
  have hlim_x : Tendsto (fun k : ℕ ↦ n3vStuckX2 lam - (1 - lam) ^ (2 * k) / (2 - lam))
      atTop (𝓝 (n3vStuckX2 lam)) := by
    have hdiv : Tendsto (fun k : ℕ ↦ ((1 - lam) ^ 2) ^ k / (2 - lam)) atTop (𝓝 (0 / (2 - lam))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq_lt).div_const (2 - lam)
    simp only [zero_div, ← pow_mul] at hdiv; simpa using tendsto_const_nhds.sub hdiv
  rw [Metric.tendsto_atTop] at hlim_x ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hlim_x ε hε; refine ⟨N, fun k hk ↦ ?_⟩
  have hdist_sq : dist (z (3 * k)) (n3vStuck lam) ^ 2 =
      ((n3vStuckX2 lam - (1 - lam) ^ (2 * k) / (2 - lam)) - n3vStuckX2 lam) ^ 2 := by
    rw [hiter k, n3vStuck_def]
    change dist (n3vState 0 (n3vStuckX2 lam - (1 - lam) ^ (2 * k) / (2 - lam)) 3)
      (n3vState 0 (n3vStuckX2 lam) 3) ^ 2 = _
    rw [dist_sq_eq_sum n3vFloorplan]
    have hio : ∀ g : Fin n3vFloorplan.numIO → ℝ, (∑ p, g p) = 0 :=
      fun _ ↦ Finset.sum_eq_zero fun p _ ↦ Fin.elim0 p
    have hs3 : ∀ f : Fin n3vFloorplan.numModules → ℝ, (∑ i, f i) = f 0 + f 1 + f 2 :=
      fun f ↦ Fin.sum_univ_three (fun i : Fin 3 ↦ f ⟨i.1, i.2⟩)
    rw [hio, hio, hs3, hs3]; simp
  rw [← Real.sqrt_sq dist_nonneg, hdist_sq, Real.sqrt_sq_eq_abs, ← Real.dist_eq]; exact hN k hk

/-! ### Four-state boundary-clamped oscillation and unclamped exit for `λ ∈ (3/2, 2]` -/

/-- First 4-state over-relaxed oscillation vertex `(0, 3, 0, 2, 1, 0)` of `n3v`. -/
noncomputable def n3vOsc030 : CoordSpace n3vFloorplan.totalDim := mkCoord ![0, 3, 0] ![2, 1, 0]
theorem n3vOsc030_def : n3vOsc030 = mkCoord ![0, 3, 0] ![2, 1, 0] := by rfl
/-- Second 4-state over-relaxed oscillation vertex `(0, 3, 3, 2, 1, 0)` of `n3v`. -/
noncomputable def n3vOsc033 : CoordSpace n3vFloorplan.totalDim := mkCoord ![0, 3, 3] ![2, 1, 0]
theorem n3vOsc033_def : n3vOsc033 = mkCoord ![0, 3, 3] ![2, 1, 0] := by rfl
/-- Third 4-state over-relaxed oscillation vertex `(3, 0, 3, 2, 1, 0)` of `n3v`. -/
noncomputable def n3vOsc303 : CoordSpace n3vFloorplan.totalDim := mkCoord ![3, 0, 3] ![2, 1, 0]
theorem n3vOsc303_def : n3vOsc303 = mkCoord ![3, 0, 3] ![2, 1, 0] := by rfl
/-- Fourth 4-state over-relaxed oscillation vertex `(3, 0, 0, 2, 1, 0)` of `n3v`. -/
noncomputable def n3vOsc300 : CoordSpace n3vFloorplan.totalDim := mkCoord ![3, 0, 0] ![2, 1, 0]
theorem n3vOsc300_def : n3vOsc300 = mkCoord ![3, 0, 0] ![2, 1, 0] := by rfl
/-- The 4-state boundary-clamped oscillation set (`fig/n3v-oscillation.pdf`) for `λ ∈ (3/2, 2]`. -/
noncomputable def n3vOscSet : Set (CoordSpace n3vFloorplan.totalDim) :=
  {n3vOsc030, n3vOsc033, n3vOsc303, n3vOsc300}
theorem n3vOscSet_def : n3vOscSet = {n3vOsc030, n3vOsc033, n3vOsc303, n3vOsc300} := by rfl
@[simp, grind =] theorem mem_n3vOscSet_iff {z : CoordSpace n3vFloorplan.totalDim} :
    z ∈ n3vOscSet ↔ z = n3vOsc030 ∨ z = n3vOsc033 ∨ z = n3vOsc303 ∨ z = n3vOsc300 := by
  simp [n3vOscSet_def]

/-- Every state in `n3vOscSet` is infeasible for `n3vFloorplan`. -/
theorem n3vOscSet_disjoint_basicFeasibleSet {z : CoordSpace n3vFloorplan.totalDim}
    (hz : z ∈ n3vOscSet) : z ∉ basicFeasibleSet n3vFloorplan := by
  rcases mem_n3vOscSet_iff.mp hz with rfl | rfl | rfl | rfl
  · exact n3vState_infeasible_pair (i := 0) (j := 2) (by decide) (by simp) (by simp)
  · exact n3vState_infeasible_pair (i := 1) (j := 2) (by decide) (by simp) (by simp)
  · exact n3vState_infeasible_pair (i := 0) (j := 2) (by decide) (by simp) (by simp)
  · exact n3vState_infeasible_pair (i := 1) (j := 2) (by decide) (by simp) (by simp)

private theorem n3v_tie_LR {i j : Fin n3vFloorplan.numModules} (hij : i < j)
    {x₀ x₁ x₂ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hpL : projPairPiece n3vFloorplan i j .L (n3vState x₀ x₁ x₂) = n3vState a₁ b₁ c₁)
    (hpR : projPairPiece n3vFloorplan i j .R (n3vState x₀ x₁ x₂) = n3vState a₂ b₂ c₂)
    (heL : pairPieceErrSq n3vFloorplan i j .L (n3vState x₀ x₁ x₂) = 4)
    (heR : pairPieceErrSq n3vFloorplan i j .R (n3vState x₀ x₁ x₂) = 4) :
    metricProjSet (pairConstraintSet n3vFloorplan i j) (n3vState x₀ x₁ x₂) =
      {n3vState a₁ b₁ c₁, n3vState a₂ b₂ c₂} := by
  classical
  refine tie_metricProjSet_pairConstraintSet isWellPosed_n3vFloorplan (ne_of_lt hij)
    (k₁ := .L) (k₂ := .R) (by simp; norm_num) (by simp; norm_num) hpL hpR (by rw [heL, heR])
    fun k' h1 h2 _ ↦ ?_
  cases k' <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
    (rw [heL]; exact lt_of_lt_of_le (by norm_num) (n3v_err_BA_ge_five hij x₀ x₁ x₂ (by simp)))

private theorem n3v_osc_pair_ties :
    metricProjSet (pairConstraintSet n3vFloorplan 0 1) (n3vState 0 0 3) =
      {n3vState 0 2 3, n3vState 2 0 3} ∧
    metricProjSet (pairConstraintSet n3vFloorplan 0 1) (n3vState 3 3 0) =
      {n3vState 1 3 0, n3vState 3 1 0} ∧
    metricProjSet (pairConstraintSet n3vFloorplan 0 2) (n3vState 0 3 0) =
      {n3vState 0 3 2, n3vState 2 3 0} ∧
    metricProjSet (pairConstraintSet n3vFloorplan 0 2) (n3vState 3 0 3) =
      {n3vState 1 0 3, n3vState 3 0 1} ∧
    metricProjSet (pairConstraintSet n3vFloorplan 1 2) (n3vState 3 0 0) =
      {n3vState 3 0 2, n3vState 3 2 0} ∧
    metricProjSet (pairConstraintSet n3vFloorplan 1 2) (n3vState 0 3 3) =
      {n3vState 0 1 3, n3vState 0 3 1} := by
  refine ⟨n3v_tie_LR (by decide) ?_ ?_ ?_ ?_, n3v_tie_LR (by decide) ?_ ?_ ?_ ?_,
    n3v_tie_LR (by decide) ?_ ?_ ?_ ?_, n3v_tie_LR (by decide) ?_ ?_ ?_ ?_,
    n3v_tie_LR (by decide) ?_ ?_ ?_ ?_, n3v_tie_LR (by decide) ?_ ?_ ?_ ?_⟩ <;>
    first
    | (refine n3v_coord_ext ?_ ?_ ?_ <;>
        simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def] <;> norm_num)
    | (simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def];
        norm_num)

private theorem n3v_cf (i j : Fin n3vFloorplan.numModules) (k : RelPos) (lam x₀ x₁ x₂ : ℝ)
    (h0 : 0 ≤ x₀ ∧ x₀ ≤ 3) (h1 : 0 ≤ x₁ ∧ x₁ ≤ 3) (h2 : 0 ≤ x₂ ∧ x₂ ≤ 3)
    (hm : n3vState x₀ x₁ x₂ ∈ pairConstraintPiece n3vFloorplan i j k) :
    clampedRelaxedProjSet n3vFloorplan i j lam (n3vState x₀ x₁ x₂) = {n3vState x₀ x₁ x₂} := by
  rw [clampedRelaxedProjSet_def, relaxedProjSet_of_singleton (metricProjSet_eq_singleton_self_of_mem
    (mem_pairConstraintSet_iff.mpr ⟨k, hm⟩)), sub_self, smul_zero, add_zero, image_singleton,
    clampToDie_n3vState, clampBox_eq_self h0.1 h0.2, clampBox_eq_self h1.1 h1.2,
    clampBox_eq_self h2.1 h2.2]

private theorem n3v_clamp_2 {lam : ℝ} (hl : 3 / 2 < lam) :
    clampBox 3 ((1 - lam) * 0 + lam * 0) = 0 ∧ clampBox 3 ((1 - lam) * 3 + lam * 3) = 3 ∧
      clampBox 3 ((1 - lam) * 0 + lam * 2) = 3 ∧ clampBox 3 ((1 - lam) * 3 + lam * 1) = 0 :=
  ⟨by simpa using clampBox_eq_self le_rfl (by norm_num : (0 : ℝ) ≤ 3),
   by rw [show (1 - lam) * 3 + lam * 3 = 3 by ring]; exact clampBox_eq_self (by norm_num) le_rfl,
   clampBox_eq_top (by norm_num) (by linarith), clampBox_eq_zero (by norm_num) (by linarith)⟩

private theorem n3v_ct {i j : Fin n3vFloorplan.numModules} {lam a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂
    w₀ w₁ w₂ v₀ v₁ v₂ : ℝ} (htie : metricProjSet (pairConstraintSet n3vFloorplan i j)
      (n3vState a₀ a₁ a₂) = {n3vState b₀ b₁ b₂, n3vState c₀ c₁ c₂})
    (hw : clampToDie n3vFloorplan (n3vState a₀ a₁ a₂ + lam •
        (n3vState b₀ b₁ b₂ - n3vState a₀ a₁ a₂)) = n3vState w₀ w₁ w₂)
    (hv : clampToDie n3vFloorplan (n3vState a₀ a₁ a₂ + lam •
        (n3vState c₀ c₁ c₂ - n3vState a₀ a₁ a₂)) = n3vState v₀ v₁ v₂) :
    clampedRelaxedProjSet n3vFloorplan i j lam (n3vState a₀ a₁ a₂) =
      {n3vState w₀ w₁ w₂, n3vState v₀ v₁ v₂} := by
  rw [clampedRelaxedProjSet_def, relaxedProjSet_of_pair htie, image_insert_eq, image_singleton,
    hw, hv]

private theorem clampedSweepSet_3 (lam : ℝ) (z : CoordSpace n3vFloorplan.totalDim) :
    clampedSweepSet n3vFloorplan lam n3vAreaOrder z =
      ⋃ u ∈ clampedRelaxedProjSet n3vFloorplan 1 2 lam z,
      ⋃ v ∈ clampedRelaxedProjSet n3vFloorplan 0 2 lam u,
        clampedRelaxedProjSet n3vFloorplan 0 1 lam v := by
  simp only [n3vAreaOrder_def, clampedSweepSet_cons, clampedSweepSet_nil, biUnion_of_singleton]

/-- Exact 1-sweep boundary-clamped area-order transition sets on `n3vOscSet` for every
`λ ∈ (3/2, 2]`, matching `fig/n3v-oscillation.pdf`. -/
theorem n3v_clampedSweepSet_oscSet_table {lam : ℝ} (hlam : lam ∈ Ioc (3 / 2 : ℝ) 2) :
    clampedSweepSet n3vFloorplan lam n3vAreaOrder n3vOsc030 =
      {n3vOsc033, n3vOsc030, n3vOsc300} ∧
    clampedSweepSet n3vFloorplan lam n3vAreaOrder n3vOsc033 = n3vOscSet ∧
    clampedSweepSet n3vFloorplan lam n3vAreaOrder n3vOsc303 =
      {n3vOsc033, n3vOsc303, n3vOsc300} ∧
    clampedSweepSet n3vFloorplan lam n3vAreaOrder n3vOsc300 = n3vOscSet := by
  obtain ⟨ht01_00, ht01_33, ht02_00, ht02_33, ht12_00, ht12_33⟩ := n3v_osc_pair_ties
  obtain ⟨hc0, hc3, hup, hdn⟩ := n3v_clamp_2 hlam.1
  have hb : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 3 := by norm_num
  have hc : (0 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 3 := by norm_num
  have hf1 := n3v_cf 1 2 .R lam 0 3 0 hb hc hb (by simp; norm_num)
  have hf2 := n3v_cf 1 2 .L lam 3 0 3 hc hb hc (by simp; norm_num)
  have hf3 := n3v_cf 0 2 .L lam 0 0 3 hb hb hc (by simp; norm_num)
  have hf5 := n3v_cf 0 2 .R lam 3 3 0 hc hc hb (by simp; norm_num)
  have hf6 := n3v_cf 0 1 .L lam 0 3 3 hb hc hc (by simp; norm_num)
  have hf7 := n3v_cf 0 1 .R lam 3 0 0 hc hb hb (by simp; norm_num)
  have hp1 := n3v_ct ht01_00 (by rw [n3vState_combo, clampToDie_n3vState, hc0, hup, hc3])
    (by rw [n3vState_combo, clampToDie_n3vState, hup, hc0, hc3])
  have hp2 := n3v_ct ht01_33 (by rw [n3vState_combo, clampToDie_n3vState, hdn, hc3, hc0])
    (by rw [n3vState_combo, clampToDie_n3vState, hc3, hdn, hc0])
  have hp3 := n3v_ct ht02_00 (by rw [n3vState_combo, clampToDie_n3vState, hc0, hc3, hup])
    (by rw [n3vState_combo, clampToDie_n3vState, hup, hc3, hc0])
  have hp4 := n3v_ct ht02_33 (by rw [n3vState_combo, clampToDie_n3vState, hdn, hc0, hc3])
    (by rw [n3vState_combo, clampToDie_n3vState, hc3, hc0, hdn])
  have hp5 := n3v_ct ht12_00 (by rw [n3vState_combo, clampToDie_n3vState, hc3, hc0, hup])
    (by rw [n3vState_combo, clampToDie_n3vState, hc3, hup, hc0])
  have hp6 := n3v_ct ht12_33 (by rw [n3vState_combo, clampToDie_n3vState, hc0, hdn, hc3])
    (by rw [n3vState_combo, clampToDie_n3vState, hc0, hc3, hdn])
  change clampedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 0 3 0) =
      {n3vState 0 3 3, n3vState 0 3 0, n3vState 3 0 0} ∧
    clampedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 0 3 3) =
      {n3vState 0 3 0, n3vState 0 3 3, n3vState 3 0 3, n3vState 3 0 0} ∧
    clampedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 3 0 3) =
      {n3vState 0 3 3, n3vState 3 0 3, n3vState 3 0 0} ∧
    clampedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 3 0 0) =
      {n3vState 0 3 0, n3vState 0 3 3, n3vState 3 0 3, n3vState 3 0 0}
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [clampedSweepSet_3]; simp only [hf1, hf2, hp5, hp6, mem_insert_iff, mem_singleton_iff,
      iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, hf3, hf5, hp3, hp4];
      simp only [hf6, hf7, hp1, hp2]; ext z; simp; tauto)

/-- Sweep-level invariance of `n3vOscSet` under boundary-clamped area-order sweeps for every
`λ ∈ (3/2, 2]`. -/
theorem n3v_clampedSweepSet_subset_oscSet {lam : ℝ} (hlam : lam ∈ Ioc (3 / 2 : ℝ) 2)
    {z : CoordSpace n3vFloorplan.totalDim} (hz : z ∈ n3vOscSet) :
    clampedSweepSet n3vFloorplan lam n3vAreaOrder z ⊆ n3vOscSet := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := n3v_clampedSweepSet_oscSet_table hlam
  rcases mem_n3vOscSet_iff.mp hz with rfl | rfl | rfl | rfl
  · rw [ht1]; intro w hw; simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · rw [ht2]
  · rw [ht3]; intro w hw; simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · rw [ht4]

/-- Any boundary-clamped area-order sweep trajectory that enters `n3vOscSet` remains in `n3vOscSet`
at every subsequent sweep (`3 * d`) and stays strictly infeasible. -/
theorem n3v_clampedSweep_traj_mem_oscSet {lam : ℝ} (hlam : lam ∈ Ioc (3 / 2 : ℝ) 2)
    {t : ℕ → PairIdx n3vFloorplan.numModules}
    (ht : ∀ k (j : Fin n3vAreaOrder.length), t (k * n3vAreaOrder.length + j.1) = n3vAreaOrder[j.1])
    {z : ℕ → CoordSpace n3vFloorplan.totalDim}
    (htraj : IsClampedSequentialMapTraj n3vFloorplan (fun _ ↦ lam) t z)
    {K : ℕ} (hK : z (3 * K) ∈ n3vOscSet) (d : ℕ) :
    z (3 * (K + d)) ∈ n3vOscSet ∧ z (3 * (K + d)) ∉ basicFeasibleSet n3vFloorplan := by
  have hstay : z (3 * (K + d)) ∈ n3vOscSet := by
    induction d with
    | zero => simpa using hK
    | succ d ih =>
      have hs := mem_clampedSweepSet_of_traj ht htraj (K + d)
      have hlen : n3vAreaOrder.length = 3 := rfl
      rw [hlen, show (K + d + 1) * 3 = 3 * (K + (d + 1)) by omega,
        show (K + d) * 3 = 3 * (K + d) by omega] at hs
      exact n3v_clampedSweepSet_subset_oscSet hlam ih hs
  exact ⟨hstay, n3vOscSet_disjoint_basicFeasibleSet hstay⟩

private theorem n3v_clampedSweep_from_Ico {lam x₂ : ℝ} (hlam : lam ∈ Ioc (3 / 2 : ℝ) 2)
    (hx : x₂ ∈ Ico (1 : ℝ) 3) :
    (0 < (1 - lam) * x₂ + lam ∧
      clampedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 0 x₂ 3) =
        {n3vState 0 (min ((1 - lam) ^ 2 * x₂ + lam * (3 - lam)) 3) 3}) ∨
    ((1 - lam) * x₂ + lam ≤ 0 ∧
      clampedSweepSet n3vFloorplan lam n3vAreaOrder (n3vState 0 x₂ 3) =
        {n3vOsc033, n3vOsc303}) := by
  obtain ⟨hc0, hc3, hup, _⟩ := n3v_clamp_2 hlam.1
  set u := (1 - lam) * x₂ + lam
  have hu_lt2 : u < 2 := by simp only [u]; nlinarith [hx.1, hlam.1]
  rcases lt_or_ge 0 u with hu_pos | hu_le0
  · refine Or.inl ⟨hu_pos, ?_⟩
    have hcu : clampBox 3 u = u := clampBox_eq_self hu_pos.le (by linarith)
    have hs1 : clampedRelaxedProjSet n3vFloorplan 1 2 lam (n3vState 0 x₂ 3) = {n3vState 0 u 3} := by
      rw [clampedRelaxedProjSet_def, relaxedProjSet_of_singleton (n3v_proj_12_of_Ico hx.1 hx.2),
        image_singleton, n3vState_combo, clampToDie_n3vState, hc0, hc3,
        show (1 - lam) * x₂ + lam * 1 = u by simp [u], hcu]
    have hs2 := n3v_cf 0 2 .L lam 0 u 3 (by norm_num) ⟨hu_pos.le, by linarith⟩ (by norm_num)
      (by simp; norm_num)
    set xn := (1 - lam) ^ 2 * x₂ + lam * (3 - lam)
    have hxn : 0 ≤ xn := by
      rw [show xn = (1 - lam) * u + lam * 2 by simp [xn, u]; ring]; nlinarith [hlam.1, hlam.2]
    have hs3 : clampedRelaxedProjSet n3vFloorplan 0 1 lam (n3vState 0 u 3) =
        {n3vState 0 (min xn 3) 3} := by
      rw [clampedRelaxedProjSet_def, relaxedProjSet_of_singleton (n3v_proj_01_of_Ioo hu_pos hu_lt2),
        image_singleton, n3vState_combo, clampToDie_n3vState, hc0, hc3,
        show (1 - lam) * u + lam * 2 = xn by simp [xn, u]; ring, clampBox_def, max_eq_left hxn]
    simp only [clampedSweepSet_3, hs1, hs2, hs3, mem_singleton_iff, iUnion_iUnion_eq_left]
  · refine Or.inr ⟨hu_le0, ?_⟩
    have hs1 : clampedRelaxedProjSet n3vFloorplan 1 2 lam (n3vState 0 x₂ 3) = {n3vState 0 0 3} := by
      rw [clampedRelaxedProjSet_def, relaxedProjSet_of_singleton (n3v_proj_12_of_Ico hx.1 hx.2),
        image_singleton, n3vState_combo, clampToDie_n3vState, hc0, hc3,
        show (1 - lam) * x₂ + lam * 1 = u by simp [u], clampBox_eq_zero (by norm_num) hu_le0]
    have hs2 := n3v_cf 0 2 .L lam 0 0 3 (by norm_num) (by norm_num) (by norm_num)
      (by simp; norm_num)
    have hs3 : clampedRelaxedProjSet n3vFloorplan 0 1 lam (n3vState 0 0 3) =
        {n3vOsc033, n3vOsc303} :=
      n3v_ct n3v_osc_pair_ties.1
        (by rw [n3vState_combo, clampToDie_n3vState, hc0, hup, hc3])
        (by rw [n3vState_combo, clampToDie_n3vState, hup, hc0, hc3])
    simp only [clampedSweepSet_3, hs1, hs2, hs3, mem_singleton_iff, iUnion_iUnion_eq_left]

/-- Finite-time entry and permanent trapping in `n3vOscSet` for `λ ∈ (3/2, 2]`:
at `λ = 2`, 1 clamped area-order sweep from `n3vInit` yields `{n3vOsc033}`; and for
every `λ ∈ (3/2, 2]`, every boundary-clamped area-order trajectory starting at `n3vInit` enters
`n3vOscSet` after finitely many sweeps and remains infeasible at every subsequent sweep. -/
theorem n3v_clamped_areaOrder_hits_oscSet :
    clampedSweepSet n3vFloorplan 2 n3vAreaOrder n3vInit = {n3vOsc033} ∧
      ∀ {lam : ℝ}, lam ∈ Ioc (3 / 2 : ℝ) 2 →
        ∀ {t : ℕ → PairIdx n3vFloorplan.numModules},
          (∀ k (j : Fin n3vAreaOrder.length),
            t (k * n3vAreaOrder.length + j.1) = n3vAreaOrder[j.1]) →
          ∀ {z : ℕ → CoordSpace n3vFloorplan.totalDim}, z 0 = n3vInit →
            IsClampedSequentialMapTraj n3vFloorplan (fun _ ↦ lam) t z →
              ∃ K : ℕ, ∀ k ≥ K,
                z (3 * k) ∈ n3vOscSet ∧ z (3 * k) ∉ basicFeasibleSet n3vFloorplan := by
  refine ⟨?_, fun {lam} hlam {t} ht {z} hz0 htraj ↦ ?_⟩
  · change clampedSweepSet n3vFloorplan 2 n3vAreaOrder (n3vState 0 1 3) = {n3vOsc033}
    rcases n3v_clampedSweep_from_Ico (lam := 2) (x₂ := 1) ⟨by norm_num, le_rfl⟩
      ⟨le_rfl, by norm_num⟩ with ⟨_, hsw⟩ | ⟨hle0, _⟩
    · rw [hsw]; norm_num; rfl
    · exfalso; linarith
  · have hstep : ∀ m : ℕ, z (3 * (m + 1)) ∈
        clampedSweepSet n3vFloorplan lam n3vAreaOrder (z (3 * m)) := fun m ↦ by
      have hs := mem_clampedSweepSet_of_traj ht htraj m
      have hlen : n3vAreaOrder.length = 3 := rfl
      rw [hlen, show (m + 1) * 3 = 3 * (m + 1) by omega, show m * 3 = 3 * m by omega] at hs
      exact hs
    suffices hhit : ∃ K : ℕ, z (3 * K) ∈ n3vOscSet by
      obtain ⟨K, hK⟩ := hhit; refine ⟨K, fun k hk ↦ ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact n3v_clampedSweep_traj_mem_oscSet hlam ht htraj hK d
    by_contra hno; push Not at hno
    set δ := lam * (2 * lam - 3)
    have hδ : 0 < δ := mul_pos (by linarith [hlam.1]) (by linarith [hlam.1])
    have htrack : ∀ k : ℕ, ∃ xk ∈ Ico (1 : ℝ) 3,
        z (3 * k) = n3vState 0 xk 3 ∧ 1 + (k : ℝ) * δ ≤ xk := by
      intro k; induction k with
      | zero => exact ⟨1, ⟨le_rfl, by norm_num⟩, by rw [Nat.mul_zero, hz0]; rfl, by norm_num⟩
      | succ m ih =>
        obtain ⟨xm, hxm, hzm, hlb⟩ := ih
        have hs := hstep m; rw [hzm] at hs
        rcases n3v_clampedSweep_from_Ico hlam hxm with ⟨_, hsw⟩ | ⟨_, hsw⟩
        · rw [hsw, mem_singleton_iff] at hs
          set xn := (1 - lam) ^ 2 * xm + lam * (3 - lam)
          rcases le_or_gt 3 xn with hge3 | hlt3
          · rw [min_eq_right hge3] at hs
            exact absurd (hs ▸ mem_n3vOscSet_iff.mpr (Or.inr (Or.inl rfl))) (hno (m + 1))
          · rw [min_eq_left hlt3.le] at hs
            have hid : xn - xm - δ = lam * (2 - lam) * (3 - xm) := by simp [xn, δ]; ring
            have hnn : 0 ≤ lam * (2 - lam) * (3 - xm) :=
              mul_nonneg (mul_nonneg (by linarith [hlam.1]) (by linarith [hlam.2]))
                (by linarith [hxm.2])
            refine ⟨xn, ⟨by simp only [xn]; nlinarith [hlam.1, hlam.2, hxm.1], hlt3⟩, hs, ?_⟩
            rw [Nat.cast_succ]; linarith
        · rw [hsw] at hs; rcases hs with hs | hs
          · exact absurd (hs ▸ mem_n3vOscSet_iff.mpr (Or.inr (Or.inl rfl))) (hno (m + 1))
          · exact absurd (hs ▸ mem_n3vOscSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) (hno (m + 1))
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
    obtain ⟨xK, hxK, _, hlb⟩ := htrack K
    linarith [hxK.2, (div_lt_iff₀ hδ).mp hK]

/-- Without outer die-boundary clamping, over-relaxation `λ ∈ (3/2, 2]` from `n3vOsc033`
(`∈ pairBoundarySet n3vFloorplan 1 2`) pushes a relaxed projection iterate strictly outside the
die-boundary box `pairBoundarySet n3vFloorplan 1 2` (`x = 3 - 2λ < 0`). -/
theorem n3v_unclamped_exits_box {lam : ℝ} (hlam : lam ∈ Ioc (3 / 2 : ℝ) 2) :
    n3vOsc033 ∈ pairBoundarySet n3vFloorplan 1 2 ∧
      ∃ w ∈ relaxedProjSet (pairConstraintSet n3vFloorplan 1 2) lam n3vOsc033,
        w ∉ pairBoundarySet n3vFloorplan 1 2 := by
  refine ⟨?_, n3vState 0 ((1 - lam) * 3 + lam * 1) 3, ?_, ?_⟩
  · change n3vState 0 3 3 ∈ pairBoundarySet n3vFloorplan 1 2
    rw [mem_pairBoundarySet_iff, mem_boundaryXSet_iff, mem_boundaryYSet_iff,
      mem_boundaryXSet_iff, mem_boundaryYSet_iff]; simp; norm_num
  · change n3vState 0 ((1 - lam) * 3 + lam * 1) 3 ∈
      relaxedProjSet (pairConstraintSet n3vFloorplan 1 2) lam (n3vState 0 3 3)
    rw [relaxedProjSet_of_pair n3v_osc_pair_ties.2.2.2.2.2, mem_insert_iff]
    refine Or.inl ?_; rw [n3vState_combo]
    simp only [show (1 - lam) * 0 + lam * 0 = 0 by ring, show (1 - lam) * 3 + lam * 3 = 3 by ring]
  · intro hmem; rw [mem_pairBoundarySet_iff, mem_boundaryXSet_iff] at hmem
    have h0 := hmem.1.1; simp only [xMod_n3vState, fin3v_val_one] at h0
    change 0 ≤ (1 - lam) * 3 + lam * 1 at h0; linarith [hlam.1]

end
end Papers.arxiv_2406_03165

