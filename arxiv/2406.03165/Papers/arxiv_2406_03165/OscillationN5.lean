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
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Five-Module Zero-Whitespace Oscillation Example (`eg:n5`)

Formalizes the 5-module zero-whitespace floorplanning instance `n5` (`\label{eg:n5}` and
`fig/5-cell-oscillations.pdf` in `arXiv:2406.03165v1`, Appendix A) under standard Lean axioms.

## Main declarations

* `n5Floorplan`, `n5BadInit`, `n5GoodInit`, `n5Feasible`, `n5PosOrder`, `n5OscillationSet`,
  `n5OscillationStates`: the `3 × 3` zero-whitespace instance, initializations, feasible pinwheel
  solution, position-order scan list, and 12-state oscillation cycle.
* `isWellPosed_n5Floorplan`, `n5_sum_module_areas_eq_die_area`, `n5Feasible_mem_basicFeasibleSet`,
  `n5BadInit_mem_oscillationSet`, `n5OscillationSet_ncard_eq_twelve`,
  `n5OscillationSet_disjoint_basicFeasibleSet`: structural and cardinality properties of `n5`.
* `n5_metricProjSet_subset_oscillationSet`, `n5_arbitrary_traj_mem_oscillationSet`,
  `n5_oscillationSet_reachable_from_badInit`: closure of the 12-state set under arbitrary pairwise
  projections and reachability of all 12 oscillation states from `n5BadInit`.
* `n5_goodInit_one_step_feasible`: single-step feasibility from `n5GoodInit` via `(2, 3)` and via
  one full position-order sweep `n5PosOrder`.

## Source correspondence

* `\label{eg:n5}` (`Appendix A`, `tcad.tex` lines 1162-1178 & `fig/5-cell-oscillations.pdf`):
  `n5Floorplan`, `n5BadInit`, `n5GoodInit`, `n5OscillationSet`,
  `n5_arbitrary_traj_mem_oscillationSet`, `n5_oscillationSet_reachable_from_badInit`,
  `n5_goodInit_one_step_feasible`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2406_03165

open Metric Set

public section

/-! ### Instance definitions and 12-state parameterization -/

/-- Five-module zero-whitespace floorplanning instance `n5` with widths `[1, 2, 1, 2, 1]`,
heights `[1, 1, 2, 1, 2]`, and die `(W, H) = (3, 3)`. -/
@[expose] def n5Floorplan : Floorplan where
  numModules := 5
  numIO := 0
  dieWidth := 3
  dieHeight := 3
  width := ![1, 2, 1, 2, 1]
  height := ![1, 1, 2, 1, 2]

/-- Positivity of `n5Floorplan.numModules` enabling `Fin` numerals. -/
instance instNeZeroN5NumModules : NeZero n5Floorplan.numModules := ⟨by decide⟩

private def toFin5 (i : Fin n5Floorplan.numModules) : Fin 5 := ⟨i.1, i.isLt⟩

@[simp] private theorem toFin5_zero : toFin5 0 = 0 := rfl
@[simp] private theorem toFin5_one : toFin5 1 = 1 := rfl
@[simp] private theorem toFin5_two : toFin5 2 = 2 := rfl
@[simp] private theorem toFin5_three : toFin5 3 = 3 := rfl
@[simp] private theorem toFin5_four : toFin5 4 = 4 := rfl

@[simp] private theorem n5Floorplan_numModules_ne_one : n5Floorplan.numModules ≠ 1 := by decide
@[simp] private theorem n5Floorplan_dieWidth : n5Floorplan.dieWidth = 3 := rfl
@[simp] private theorem n5Floorplan_dieHeight : n5Floorplan.dieHeight = 3 := rfl
@[simp] private theorem n5Floorplan_width (i : Fin n5Floorplan.numModules) :
    n5Floorplan.width i = (![1, 2, 1, 2, 1] : Fin 5 → ℝ) (toFin5 i) := rfl
@[simp] private theorem n5Floorplan_height (i : Fin n5Floorplan.numModules) :
    n5Floorplan.height i = (![1, 1, 2, 1, 2] : Fin 5 → ℝ) (toFin5 i) := rfl

private theorem n5_coord_ext {z₁ z₂ : CoordSpace n5Floorplan.totalDim}
    (h : ∀ r ∈ ([0, 1, 2, 3, 4] : List (Fin n5Floorplan.numModules)),
      xMod n5Floorplan z₁ r = xMod n5Floorplan z₂ r ∧
        yMod n5Floorplan z₁ r = yMod n5Floorplan z₂ r) :
    z₁ = z₂ := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  refine coordSpace_ext_of_numIO_zero rfl (fun r ↦ ?_) (fun r ↦ ?_)
  · fin_cases r; exacts [h0.1, h1.1, h2.1, h3.1, h4.1]
  · fin_cases r; exacts [h0.2, h1.2, h2.2, h3.2, h4.2]

/-- Bad initial configuration `z^0 = (2, 1, 1, 1, 0, 1, 2, 0, 0, 1)` for `n5`. -/
noncomputable def n5BadInit : CoordSpace n5Floorplan.totalDim :=
  mkCoord ![2, 1, 1, 1, 0] ![1, 2, 0, 0, 1]

theorem n5BadInit_def : n5BadInit = mkCoord ![2, 1, 1, 1, 0] ![1, 2, 0, 0, 1] := by rfl

@[simp] private theorem xMod_n5BadInit (i : Fin n5Floorplan.numModules) :
    xMod n5Floorplan n5BadInit i = (![2, 1, 1, 1, 0] : Fin 5 → ℝ) (toFin5 i) :=
  xMod_mkCoord n5Floorplan ![2, 1, 1, 1, 0] ![1, 2, 0, 0, 1] i

@[simp] private theorem yMod_n5BadInit (i : Fin n5Floorplan.numModules) :
    yMod n5Floorplan n5BadInit i = (![1, 2, 0, 0, 1] : Fin 5 → ℝ) (toFin5 i) :=
  yMod_mkCoord n5Floorplan ![2, 1, 1, 1, 0] ![1, 2, 0, 0, 1] i

/-- Good initial configuration `z~^0 = (1, 1, 3/2, 1/2, 0, 1, 2, 0, 0, 1)` for `n5`. -/
noncomputable def n5GoodInit : CoordSpace n5Floorplan.totalDim :=
  mkCoord ![1, 1, 3 / 2, 1 / 2, 0] ![1, 2, 0, 0, 1]

theorem n5GoodInit_def : n5GoodInit = mkCoord ![1, 1, 3 / 2, 1 / 2, 0] ![1, 2, 0, 0, 1] := by rfl

@[simp] private theorem xMod_n5GoodInit (i : Fin n5Floorplan.numModules) :
    xMod n5Floorplan n5GoodInit i = (![1, 1, 3 / 2, 1 / 2, 0] : Fin 5 → ℝ) (toFin5 i) :=
  xMod_mkCoord n5Floorplan ![1, 1, 3 / 2, 1 / 2, 0] ![1, 2, 0, 0, 1] i

@[simp] private theorem yMod_n5GoodInit (i : Fin n5Floorplan.numModules) :
    yMod n5Floorplan n5GoodInit i = (![1, 2, 0, 0, 1] : Fin 5 → ℝ) (toFin5 i) :=
  yMod_mkCoord n5Floorplan ![1, 1, 3 / 2, 1 / 2, 0] ![1, 2, 0, 0, 1] i

/-- Feasible pinwheel placement `(1, 1, 2, 0, 0, 1, 2, 0, 0, 1)` for `n5`. -/
noncomputable def n5Feasible : CoordSpace n5Floorplan.totalDim :=
  mkCoord ![1, 1, 2, 0, 0] ![1, 2, 0, 0, 1]

theorem n5Feasible_def : n5Feasible = mkCoord ![1, 1, 2, 0, 0] ![1, 2, 0, 0, 1] := by rfl

@[simp] private theorem xMod_n5Feasible (i : Fin n5Floorplan.numModules) :
    xMod n5Floorplan n5Feasible i = (![1, 1, 2, 0, 0] : Fin 5 → ℝ) (toFin5 i) :=
  xMod_mkCoord n5Floorplan ![1, 1, 2, 0, 0] ![1, 2, 0, 0, 1] i

@[simp] private theorem yMod_n5Feasible (i : Fin n5Floorplan.numModules) :
    yMod n5Floorplan n5Feasible i = (![1, 2, 0, 0, 1] : Fin 5 → ℝ) (toFin5 i) :=
  yMod_mkCoord n5Floorplan ![1, 1, 2, 0, 0] ![1, 2, 0, 0, 1] i

/-- Full 10-pair sweep ordered by non-descending module positions `[4, 3, 0, 1, 2]` at
`n5GoodInit`. -/
def n5PosOrder : List (PairIdx 5) :=
  [ ⟨(3, 4), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(2, 4), by decide⟩,
    ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 1), by decide⟩,
    ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩ ]

theorem n5PosOrder_def :
    n5PosOrder =
      [ ⟨(3, 4), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(2, 4), by decide⟩,
        ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 1), by decide⟩,
        ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩ ] := by rfl

/-- `n5PosOrder` visits every one of the 10 pairs in `PairIdx 5` exactly once. -/
theorem n5PosOrder_complete :
    n5PosOrder.length = 10 ∧ n5PosOrder.Nodup ∧ ∀ p : PairIdx 5, p ∈ n5PosOrder := by
  rw [n5PosOrder_def]
  exact ⟨rfl, by decide, by decide⟩

/-- Parameterized coordinate vector in the `n5` oscillation family with modules `0, 1, 3` fixed
and `(x_2, x_4, y_2, y_4)` variable. -/
noncomputable def n5State (x₂ x₄ y₂ y₄ : ℝ) : CoordSpace n5Floorplan.totalDim :=
  mkCoord ![2, 1, x₂, 1, x₄] ![1, 2, y₂, 0, y₄]

theorem n5State_def (x₂ x₄ y₂ y₄ : ℝ) :
    n5State x₂ x₄ y₂ y₄ = mkCoord ![2, 1, x₂, 1, x₄] ![1, 2, y₂, 0, y₄] := by rfl

@[simp] private theorem xMod_n5State (x₂ x₄ y₂ y₄ : ℝ) (i : Fin n5Floorplan.numModules) :
    xMod n5Floorplan (n5State x₂ x₄ y₂ y₄) i = (![2, 1, x₂, 1, x₄] : Fin 5 → ℝ) (toFin5 i) :=
  xMod_mkCoord n5Floorplan ![2, 1, x₂, 1, x₄] ![1, 2, y₂, 0, y₄] i

@[simp] private theorem yMod_n5State (x₂ x₄ y₂ y₄ : ℝ) (i : Fin n5Floorplan.numModules) :
    yMod n5Floorplan (n5State x₂ x₄ y₂ y₄) i = (![1, 2, y₂, 0, y₄] : Fin 5 → ℝ) (toFin5 i) :=
  yMod_mkCoord n5Floorplan ![2, 1, x₂, 1, x₄] ![1, 2, y₂, 0, y₄] i

private theorem n5State_inj {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h : n5State a₁ a₂ a₃ a₄ = n5State b₁ b₂ b₃ b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ :=
  ⟨by simpa using congrArg (xMod n5Floorplan · 2) h,
   by simpa using congrArg (xMod n5Floorplan · 4) h,
   by simpa using congrArg (yMod n5Floorplan · 2) h,
   by simpa using congrArg (yMod n5Floorplan · 4) h⟩

/-- The 12-state oscillation invariant set for `n5`. -/
def n5OscillationSet : Set (CoordSpace n5Floorplan.totalDim) :=
  {z | xMod n5Floorplan z 0 = 2 ∧ xMod n5Floorplan z 1 = 1 ∧ xMod n5Floorplan z 3 = 1 ∧
    yMod n5Floorplan z 0 = 1 ∧ yMod n5Floorplan z 1 = 2 ∧ yMod n5Floorplan z 3 = 0 ∧
    (xMod n5Floorplan z 2 = 0 ∨ xMod n5Floorplan z 2 = 1) ∧
    (xMod n5Floorplan z 4 = 0 ∨ xMod n5Floorplan z 4 = 1) ∧
    ¬ (xMod n5Floorplan z 2 = 1 ∧ xMod n5Floorplan z 4 = 1) ∧
    (yMod n5Floorplan z 2 = 0 ∨ yMod n5Floorplan z 2 = 1) ∧
    (yMod n5Floorplan z 4 = 0 ∨ yMod n5Floorplan z 4 = 1)}

theorem n5OscillationSet_def :
    n5OscillationSet =
      {z | xMod n5Floorplan z 0 = 2 ∧ xMod n5Floorplan z 1 = 1 ∧ xMod n5Floorplan z 3 = 1 ∧
        yMod n5Floorplan z 0 = 1 ∧ yMod n5Floorplan z 1 = 2 ∧ yMod n5Floorplan z 3 = 0 ∧
        (xMod n5Floorplan z 2 = 0 ∨ xMod n5Floorplan z 2 = 1) ∧
        (xMod n5Floorplan z 4 = 0 ∨ xMod n5Floorplan z 4 = 1) ∧
        ¬ (xMod n5Floorplan z 2 = 1 ∧ xMod n5Floorplan z 4 = 1) ∧
        (yMod n5Floorplan z 2 = 0 ∨ yMod n5Floorplan z 2 = 1) ∧
        (yMod n5Floorplan z 4 = 0 ∨ yMod n5Floorplan z 4 = 1)} := by rfl

@[simp, grind =] theorem mem_n5OscillationSet_iff {z : CoordSpace n5Floorplan.totalDim} :
    z ∈ n5OscillationSet ↔
      xMod n5Floorplan z 0 = 2 ∧ xMod n5Floorplan z 1 = 1 ∧ xMod n5Floorplan z 3 = 1 ∧
      yMod n5Floorplan z 0 = 1 ∧ yMod n5Floorplan z 1 = 2 ∧ yMod n5Floorplan z 3 = 0 ∧
      (xMod n5Floorplan z 2 = 0 ∨ xMod n5Floorplan z 2 = 1) ∧
      (xMod n5Floorplan z 4 = 0 ∨ xMod n5Floorplan z 4 = 1) ∧
      ¬ (xMod n5Floorplan z 2 = 1 ∧ xMod n5Floorplan z 4 = 1) ∧
      (yMod n5Floorplan z 2 = 0 ∨ yMod n5Floorplan z 2 = 1) ∧
      (yMod n5Floorplan z 4 = 0 ∨ yMod n5Floorplan z 4 = 1) := Iff.rfl

private def n5OscillationCodes : List (ℤ × ℤ × ℤ × ℤ) :=
  [ (1, 0, 0, 1), (0, 0, 0, 1), (0, 1, 0, 1), (0, 1, 0, 0),
    (0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0), (0, 0, 1, 0),
    (0, 1, 1, 0), (0, 1, 1, 1), (0, 0, 1, 1), (1, 0, 1, 1) ]

/-- Explicit 12-state cycle ordering of `n5OscillationSet` starting at `n5BadInit`. -/
noncomputable def n5OscillationStates : List (CoordSpace n5Floorplan.totalDim) :=
  n5OscillationCodes.map fun c ↦ n5State c.1 c.2.1 c.2.2.1 c.2.2.2

theorem n5OscillationStates_def :
    n5OscillationStates =
      [ n5State 1 0 0 1, n5State 0 0 0 1, n5State 0 1 0 1, n5State 0 1 0 0,
        n5State 0 0 0 0, n5State 1 0 0 0, n5State 1 0 1 0, n5State 0 0 1 0,
        n5State 0 1 1 0, n5State 0 1 1 1, n5State 0 0 1 1, n5State 1 0 1 1 ] := by
  change ([(1, 0, 0, 1), (0, 0, 0, 1), (0, 1, 0, 1), (0, 1, 0, 0),
    (0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0), (0, 0, 1, 0),
    (0, 1, 1, 0), (0, 1, 1, 1), (0, 0, 1, 1), (1, 0, 1, 1)] :
      List (ℤ × ℤ × ℤ × ℤ)).map (fun c ↦ n5State c.1 c.2.1 c.2.2.1 c.2.2.2) = _
  simp

/-! ### Well-posedness, zero whitespace, feasibility, and 12-state cardinality -/

/-- `n5Floorplan` is well-posed. -/
theorem isWellPosed_n5Floorplan : n5Floorplan.IsWellPosed := by
  rw [Floorplan.isWellPosed_iff]
  have hw : ∀ i ∈ ([0, 1, 2, 3, 4] : List (Fin n5Floorplan.numModules)),
      0 < n5Floorplan.width i ∧ 0 < n5Floorplan.height i ∧
        n5Floorplan.width i ≤ n5Floorplan.dieWidth ∧
        n5Floorplan.height i ≤ n5Floorplan.dieHeight := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp; norm_num
  have h0 := hw 0 (by decide); have h1 := hw 1 (by decide); have h2 := hw 2 (by decide)
  have h3 := hw 3 (by decide); have h4 := hw 4 (by decide)
  refine ⟨⟨by simp, by simp, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · fin_cases i; exacts [h0.1, h1.1, h2.1, h3.1, h4.1]
  · fin_cases i; exacts [h0.2.1, h1.2.1, h2.2.1, h3.2.1, h4.2.1]
  · fin_cases i; exacts [h0.2.2, h1.2.2, h2.2.2, h3.2.2, h4.2.2]

/-- The five modules of `n5` pack the `3 × 3` die with zero whitespace. -/
theorem n5_sum_module_areas_eq_die_area :
    (∑ i : Fin 5, n5Floorplan.width i * n5Floorplan.height i) =
      n5Floorplan.dieWidth * n5Floorplan.dieHeight := by
  rw [Fin.sum_univ_five]
  change (![1, 2, 1, 2, 1] : Fin 5 → ℝ) 0 * (![1, 1, 2, 1, 2] : Fin 5 → ℝ) 0 +
      (![1, 2, 1, 2, 1] : Fin 5 → ℝ) 1 * (![1, 1, 2, 1, 2] : Fin 5 → ℝ) 1 +
      (![1, 2, 1, 2, 1] : Fin 5 → ℝ) 2 * (![1, 1, 2, 1, 2] : Fin 5 → ℝ) 2 +
      (![1, 2, 1, 2, 1] : Fin 5 → ℝ) 3 * (![1, 1, 2, 1, 2] : Fin 5 → ℝ) 3 +
      (![1, 2, 1, 2, 1] : Fin 5 → ℝ) 4 * (![1, 1, 2, 1, 2] : Fin 5 → ℝ) 4 = 3 * 3
  simp
  norm_num

/-- `n5Feasible` belongs to `basicFeasibleSet n5Floorplan`. -/
theorem n5Feasible_mem_basicFeasibleSet : n5Feasible ∈ basicFeasibleSet n5Floorplan := by
  rw [basicFeasibleSet_def, mem_iInter]
  have hall : ∀ p ∈ (n5PosOrder : List (PairIdx n5Floorplan.numModules)),
      n5Feasible ∈ pairConstraintSet n5Floorplan p.1.1 p.1.2 := by
    change ∀ p ∈ ([⟨(3, 4), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 4), by decide⟩,
      ⟨(2, 4), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩,
      ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] :
        List (PairIdx n5Floorplan.numModules)),
      n5Feasible ∈ pairConstraintSet n5Floorplan p.1.1 p.1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      mem_pairConstraintSet_iff]
    refine ⟨⟨.B, by simp; norm_num⟩, ⟨.R, by simp; norm_num⟩, ⟨.R, by simp; norm_num⟩,
      ⟨.R, by simp; norm_num⟩, ⟨.A, by simp; norm_num⟩, ⟨.A, by simp; norm_num⟩,
      ⟨.R, by simp; norm_num⟩, ⟨.B, by simp; norm_num⟩, ⟨.L, by simp; norm_num⟩,
      ⟨.A, by simp; norm_num⟩⟩
  exact fun idx ↦ hall idx (n5PosOrder_complete.2.2 idx)

/-- `n5BadInit` belongs to `n5OscillationSet`. -/
theorem n5BadInit_mem_oscillationSet : n5BadInit ∈ n5OscillationSet := by
  simp

private theorem n5State_mem_oscillationSet {x₂ x₄ y₂ y₄ : ℝ}
    (hx₂ : x₂ = 0 ∨ x₂ = 1) (hx₄ : x₄ = 0 ∨ x₄ = 1) (hnot : ¬ (x₂ = 1 ∧ x₄ = 1))
    (hy₂ : y₂ = 0 ∨ y₂ = 1) (hy₄ : y₄ = 0 ∨ y₄ = 1) :
    n5State x₂ x₄ y₂ y₄ ∈ n5OscillationSet := by
  rw [mem_n5OscillationSet_iff]
  simp [hx₂, hx₄, hnot, hy₂, hy₄]

private theorem eq_n5State_of_mem {z : CoordSpace n5Floorplan.totalDim}
    (hz : z ∈ n5OscillationSet) :
    z = n5State (xMod n5Floorplan z 2) (xMod n5Floorplan z 4)
      (yMod n5Floorplan z 2) (yMod n5Floorplan z 4) := by
  rw [mem_n5OscillationSet_iff] at hz
  obtain ⟨hx0, hx1, hx3, hy0, hy1, hy3, -⟩ := hz
  refine n5_coord_ext ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  simp [hx0, hx1, hx3, hy0, hy1, hy3]

private theorem n5OscillationStates_nodup : n5OscillationStates.Nodup := by
  have hinj : Function.Injective (fun c : ℤ × ℤ × ℤ × ℤ ↦
      n5State (c.1 : ℝ) c.2.1 c.2.2.1 c.2.2.2) := by
    intro ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩ h
    obtain ⟨h1, h2, h3, h4⟩ := n5State_inj h
    simp only [Int.cast_inj] at h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  exact (by decide : n5OscillationCodes.Nodup).map hinj

/-- Every element of `n5OscillationSet` is listed in `n5OscillationStates` and vice versa. -/
theorem mem_n5OscillationSet_iff_mem_states {z : CoordSpace n5Floorplan.totalDim} :
    z ∈ n5OscillationSet ↔ z ∈ n5OscillationStates := by
  constructor
  · intro hz
    have hst := eq_n5State_of_mem hz
    rw [mem_n5OscillationSet_iff] at hz
    obtain ⟨_, _, _, _, _, _, hx₂, hx₄, hnot, hy₂, hy₄⟩ := hz
    rw [hst]
    rcases hx₂ with h1 | h1 <;> rcases hx₄ with h2 | h2 <;>
      rcases hy₂ with h3 | h3 <;> rcases hy₄ with h4 | h4
    all_goals try (exfalso; exact hnot ⟨h1, h2⟩)
    all_goals rw [h1, h2, h3, h4, n5OscillationStates_def]; simp
  · intro hz
    rw [n5OscillationStates_def] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact n5State_mem_oscillationSet (by simp) (by simp) (by norm_num) (by simp) (by simp)

/-- `n5OscillationSet` has exact cardinality `12`. -/
theorem n5OscillationSet_ncard_eq_twelve : n5OscillationSet.ncard = 12 := by
  classical
  have hset : (n5OscillationStates.toFinset : Set (CoordSpace n5Floorplan.totalDim)) =
      n5OscillationSet := by
    ext z
    rw [Finset.mem_coe, List.mem_toFinset, mem_n5OscillationSet_iff_mem_states]
  rw [← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup n5OscillationStates_nodup,
    n5OscillationStates_def]
  rfl

/-- Every point of `n5OscillationSet` fails at least one pairwise legality constraint and hence
lies outside `basicFeasibleSet n5Floorplan`. -/
theorem n5OscillationSet_disjoint_basicFeasibleSet :
    ∀ z ∈ n5OscillationSet, z ∉ basicFeasibleSet n5Floorplan := by
  intro z hz hfeas
  rw [mem_n5OscillationSet_iff] at hz
  obtain ⟨_, hx1, hx3, _, hy1, hy3, hx₂, hx₄, _, hy₂, hy₄⟩ := hz
  rw [mem_basicFeasibleSet_iff] at hfeas
  rcases hx₂ with hx2 | hx2
  · rcases hx₄ with hx4 | hx4
    · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp (hfeas 2 4 (by decide))
      have h02 : 0 ≤ yMod n5Floorplan z 2 := by rcases hy₂ with h | h <;> linarith
      have h12 : yMod n5Floorplan z 2 ≤ 1 := by rcases hy₂ with h | h <;> linarith
      have h04 : 0 ≤ yMod n5Floorplan z 4 := by rcases hy₄ with h | h <;> linarith
      have h14 : yMod n5Floorplan z 4 ≤ 1 := by rcases hy₄ with h | h <;> linarith
      cases k <;> simp [hx2, hx4] at hk <;> linarith
    · rcases hy₄ with hy4 | hy4
      · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp (hfeas 3 4 (by decide))
        cases k <;> simp [hx3, hx4, hy3, hy4] at hk <;> linarith
      · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp (hfeas 1 4 (by decide))
        cases k <;> simp [hx1, hx4, hy1, hy4] at hk <;> linarith
  · rcases hy₂ with hy2 | hy2
    · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp (hfeas 2 3 (by decide))
      cases k <;> simp [hx2, hx3, hy2, hy3] at hk <;> linarith
    · obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp (hfeas 1 2 (by decide))
      cases k <;> simp [hx1, hx2, hy1, hy2] at hk <;> linarith

/-! ### Exact pairwise projections on `n5OscillationSet` -/

private theorem n5_proj_12_active (x₄ y₄ : ℝ) :
    metricProjSet (pairConstraintSet n5Floorplan 1 2) (n5State 1 x₄ 1 y₄) =
      { n5State 0 x₄ 1 y₄, n5State 1 x₄ 0 y₄ } := by
  refine tie_metricProjSet_pairConstraintSet isWellPosed_n5Floorplan (by decide)
    (k₁ := .R) (k₂ := .A) (by simp; norm_num) (by simp; norm_num) ?_ ?_ ?_ ?_
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · intro k' hkR hkA _
    cases k'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · exact absurd rfl hkR
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · exact absurd rfl hkA

private theorem n5_proj_14_active (x₂ y₂ : ℝ) :
    metricProjSet (pairConstraintSet n5Floorplan 1 4) (n5State x₂ 1 y₂ 1) =
      { n5State x₂ 0 y₂ 1, n5State x₂ 1 y₂ 0 } := by
  refine tie_metricProjSet_pairConstraintSet isWellPosed_n5Floorplan (by decide)
    (k₁ := .R) (k₂ := .A) (by simp; norm_num) (by simp; norm_num) ?_ ?_ ?_ ?_
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · intro k' hkR hkA _
    cases k'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · exact absurd rfl hkR
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · exact absurd rfl hkA

private theorem n5_proj_23_active (x₄ y₄ : ℝ) :
    metricProjSet (pairConstraintSet n5Floorplan 2 3) (n5State 1 x₄ 0 y₄) =
      { n5State 0 x₄ 0 y₄, n5State 1 x₄ 1 y₄ } := by
  refine tie_metricProjSet_pairConstraintSet isWellPosed_n5Floorplan (by decide)
    (k₁ := .L) (k₂ := .A) (by simp; norm_num) (by simp; norm_num) ?_ ?_ ?_ ?_
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · intro k' hkL hkA _
    cases k'
    · exact absurd rfl hkL
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · exact absurd rfl hkA

private theorem n5_proj_34_active (x₂ y₂ : ℝ) :
    metricProjSet (pairConstraintSet n5Floorplan 3 4) (n5State x₂ 1 y₂ 0) =
      { n5State x₂ 0 y₂ 0, n5State x₂ 1 y₂ 1 } := by
  refine tie_metricProjSet_pairConstraintSet isWellPosed_n5Floorplan (by decide)
    (k₁ := .R) (k₂ := .B) (by simp; norm_num) (by simp; norm_num) ?_ ?_ ?_ ?_
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · refine n5_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · intro k' hkR hkB _
    cases k'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · exact absurd rfl hkR
    · exact absurd rfl hkB
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num

private theorem n5_proj_24_active {y₂ y₄ : ℝ}
    (hy₂ : y₂ = 0 ∨ y₂ = 1) (hy₄ : y₄ = 0 ∨ y₄ = 1) :
    metricProjSet (pairConstraintSet n5Floorplan 2 4) (n5State 0 0 y₂ y₄) =
      { n5State 0 1 y₂ y₄, n5State 1 0 y₂ y₄ } := by
  rcases hy₂ with rfl | rfl <;> rcases hy₄ with rfl | rfl <;> {
    refine tie_metricProjSet_pairConstraintSet isWellPosed_n5Floorplan (by decide)
      (k₁ := .L) (k₂ := .R) (by simp; norm_num) (by simp; norm_num) ?_ ?_ ?_ ?_
    · refine n5_coord_ext ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · refine n5_coord_ext ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · intro k' hkL hkR hfeas
      cases k'
      · exact absurd rfl hkL
      · exact absurd rfl hkR
      · simp at hfeas; norm_num at hfeas
      · simp at hfeas; norm_num at hfeas }

/-- Every single-pair metric projection of any point in `n5OscillationSet` stays inside
`n5OscillationSet`. -/
theorem n5_metricProjSet_subset_oscillationSet (z : CoordSpace n5Floorplan.totalDim)
    (hz : z ∈ n5OscillationSet) (p : PairIdx 5) :
    metricProjSet (pairConstraintSet n5Floorplan p.1.1 p.1.2) z ⊆ n5OscillationSet := by
  have hall : ∀ q ∈ (n5PosOrder : List (PairIdx n5Floorplan.numModules)),
      metricProjSet (pairConstraintSet n5Floorplan q.1.1 q.1.2) z ⊆ n5OscillationSet := by
    have hst := eq_n5State_of_mem hz
    have hz' := hz
    rw [mem_n5OscillationSet_iff] at hz
    obtain ⟨_, _, _, _, _, _, hx₂, hx₄, hnot, hy₂, hy₄⟩ := hz
    change ∀ q ∈ ([⟨(3, 4), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 4), by decide⟩,
      ⟨(2, 4), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩,
      ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] :
        List (PairIdx n5Floorplan.numModules)),
      metricProjSet (pairConstraintSet n5Floorplan q.1.1 q.1.2) z ⊆ n5OscillationSet
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (3, 4)
      rcases hx₄ with hx4 | hx4
      · have hm : z ∈ pairConstraintSet n5Floorplan 3 4 := by
          rw [hst, hx4, mem_pairConstraintSet_iff]
          rcases hy₄ with h | h <;> (rw [h]; exact ⟨.R, by simp; norm_num⟩)
        rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
      · rcases hy₄ with hy4 | hy4
        · have hx2 : xMod n5Floorplan z 2 = 0 := hx₂.resolve_right fun h ↦ hnot ⟨h, hx4⟩
          rw [hst, hx4, hy4, n5_proj_34_active]
          rintro w (rfl | rfl)
          · exact n5State_mem_oscillationSet hx₂ (Or.inl rfl) (by simp [hx2]) hy₂ (Or.inl rfl)
          · exact n5State_mem_oscillationSet hx₂ (Or.inr rfl) (by simp [hx2]) hy₂ (Or.inr rfl)
        · have hm : z ∈ pairConstraintSet n5Floorplan 3 4 := by
            rw [hst, hx4, hy4, mem_pairConstraintSet_iff]; exact ⟨.B, by simp; norm_num⟩
          rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (0, 4)
      have hm : z ∈ pairConstraintSet n5Floorplan 0 4 := by
        rw [hst, mem_pairConstraintSet_iff]
        rcases hx₄ with h1 | h1 <;> rcases hy₄ with h2 | h2 <;>
          (rw [h1, h2]; exact ⟨.R, by simp; norm_num⟩)
      rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (1, 4)
      rcases hx₄ with hx4 | hx4
      · have hm : z ∈ pairConstraintSet n5Floorplan 1 4 := by
          rw [hst, hx4, mem_pairConstraintSet_iff]
          rcases hy₄ with h | h <;> (rw [h]; exact ⟨.R, by simp; norm_num⟩)
        rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
      · rcases hy₄ with hy4 | hy4
        · have hm : z ∈ pairConstraintSet n5Floorplan 1 4 := by
            rw [hst, hx4, hy4, mem_pairConstraintSet_iff]; exact ⟨.A, by simp; norm_num⟩
          rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
        · have hx2 : xMod n5Floorplan z 2 = 0 := hx₂.resolve_right fun h ↦ hnot ⟨h, hx4⟩
          rw [hst, hx4, hy4, n5_proj_14_active]
          rintro w (rfl | rfl)
          · exact n5State_mem_oscillationSet hx₂ (Or.inl rfl) (by simp [hx2]) hy₂ (Or.inr rfl)
          · exact n5State_mem_oscillationSet hx₂ (Or.inr rfl) (by simp [hx2]) hy₂ (Or.inl rfl)
    · -- (2, 4)
      rcases hx₂ with hx2 | hx2
      · rcases hx₄ with hx4 | hx4
        · rw [hst, hx2, hx4, n5_proj_24_active hy₂ hy₄]
          rintro w (rfl | rfl)
          · exact n5State_mem_oscillationSet (Or.inl rfl) (Or.inr rfl) (by norm_num) hy₂ hy₄
          · exact n5State_mem_oscillationSet (Or.inr rfl) (Or.inl rfl) (by norm_num) hy₂ hy₄
        · have hm : z ∈ pairConstraintSet n5Floorplan 2 4 := by
            rw [hst, hx2, hx4, mem_pairConstraintSet_iff]
            rcases hy₂ with h1 | h1 <;> rcases hy₄ with h2 | h2 <;>
              (rw [h1, h2]; exact ⟨.L, by simp; norm_num⟩)
          rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
      · have hx4 : xMod n5Floorplan z 4 = 0 := hx₄.resolve_right fun h ↦ hnot ⟨hx2, h⟩
        have hm : z ∈ pairConstraintSet n5Floorplan 2 4 := by
          rw [hst, hx2, hx4, mem_pairConstraintSet_iff]
          rcases hy₂ with h1 | h1 <;> rcases hy₄ with h2 | h2 <;>
            (rw [h1, h2]; exact ⟨.R, by simp; norm_num⟩)
        rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (0, 3)
      have hm : z ∈ pairConstraintSet n5Floorplan 0 3 := by
        rw [hst, mem_pairConstraintSet_iff]; exact ⟨.A, by simp; norm_num⟩
      rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (1, 3)
      have hm : z ∈ pairConstraintSet n5Floorplan 1 3 := by
        rw [hst, mem_pairConstraintSet_iff]; exact ⟨.A, by simp; norm_num⟩
      rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (2, 3)
      rcases hx₂ with hx2 | hx2
      · have hm : z ∈ pairConstraintSet n5Floorplan 2 3 := by
          rw [hst, hx2, mem_pairConstraintSet_iff]
          rcases hy₂ with h | h <;> (rw [h]; exact ⟨.L, by simp; norm_num⟩)
        rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
      · rcases hy₂ with hy2 | hy2
        · have hx4 : xMod n5Floorplan z 4 = 0 := hx₄.resolve_right fun h ↦ hnot ⟨hx2, h⟩
          rw [hst, hx2, hy2, n5_proj_23_active]
          rintro w (rfl | rfl)
          · exact n5State_mem_oscillationSet (Or.inl rfl) hx₄ (by simp [hx4]) (Or.inl rfl) hy₄
          · exact n5State_mem_oscillationSet (Or.inr rfl) hx₄ (by simp [hx4]) (Or.inr rfl) hy₄
        · have hm : z ∈ pairConstraintSet n5Floorplan 2 3 := by
            rw [hst, hx2, hy2, mem_pairConstraintSet_iff]; exact ⟨.A, by simp; norm_num⟩
          rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (0, 1)
      have hm : z ∈ pairConstraintSet n5Floorplan 0 1 := by
        rw [hst, mem_pairConstraintSet_iff]; exact ⟨.B, by simp; norm_num⟩
      rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (0, 2)
      have hm : z ∈ pairConstraintSet n5Floorplan 0 2 := by
        rw [hst, mem_pairConstraintSet_iff]
        rcases hx₂ with h1 | h1 <;> rcases hy₂ with h2 | h2 <;>
          (rw [h1, h2]; exact ⟨.R, by simp; norm_num⟩)
      rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
    · -- (1, 2)
      rcases hx₂ with hx2 | hx2
      · have hm : z ∈ pairConstraintSet n5Floorplan 1 2 := by
          rw [hst, hx2, mem_pairConstraintSet_iff]
          rcases hy₂ with h | h <;> (rw [h]; exact ⟨.R, by simp; norm_num⟩)
        rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
      · rcases hy₂ with hy2 | hy2
        · have hm : z ∈ pairConstraintSet n5Floorplan 1 2 := by
            rw [hst, hx2, hy2, mem_pairConstraintSet_iff]; exact ⟨.A, by simp; norm_num⟩
          rw [metricProjSet_eq_singleton_self_of_mem hm]; exact singleton_subset_iff.mpr hz'
        · have hx4 : xMod n5Floorplan z 4 = 0 := hx₄.resolve_right fun h ↦ hnot ⟨hx2, h⟩
          rw [hst, hx2, hy2, n5_proj_12_active]
          rintro w (rfl | rfl)
          · exact n5State_mem_oscillationSet (Or.inl rfl) hx₄ (by simp [hx4]) (Or.inr rfl) hy₄
          · exact n5State_mem_oscillationSet (Or.inr rfl) hx₄ (by simp [hx4]) (Or.inl rfl) hy₄
  exact hall p (n5PosOrder_complete.2.2 p)

/-- For any pair schedule `t : ℕ → PairIdx 5`, any unrelaxed MAP trajectory starting at
`n5BadInit` remains in `n5OscillationSet` and never reaches `basicFeasibleSet n5Floorplan`. -/
theorem n5_arbitrary_traj_mem_oscillationSet (t : ℕ → PairIdx 5)
    {z : ℕ → CoordSpace n5Floorplan.totalDim} (hz0 : z 0 = n5BadInit)
    (htraj : IsSequentialMapTraj
      (fun p : PairIdx 5 ↦ pairConstraintSet n5Floorplan p.1.1 p.1.2) (fun _ ↦ 1) t z)
    (n : ℕ) :
    z n ∈ n5OscillationSet ∧ z n ∉ basicFeasibleSet n5Floorplan := by
  have hmem : ∀ m, z m ∈ n5OscillationSet := by
    intro m
    induction m with
    | zero => exact hz0 ▸ n5BadInit_mem_oscillationSet
    | succ k ih =>
      have hk := (isSequentialMapTraj_iff.mp htraj) k
      rw [relaxedProjSet_one] at hk
      exact n5_metricProjSet_subset_oscillationSet (z k) ih (t k) hk
  exact ⟨hmem n, n5OscillationSet_disjoint_basicFeasibleSet (z n) (hmem n)⟩

/-! ### Reachability of all 12 oscillation states and 1-step good-init feasibility -/

private theorem n5_cycle_step_mem {p : PairIdx n5Floorplan.numModules}
    {v z w : CoordSpace n5Floorplan.totalDim}
    {ps : List (PairIdx n5Floorplan.numModules)}
    (hz : z ∈ relaxedSweepSet n5Floorplan 1 ps v)
    (hw : w ∈ metricProjSet (pairConstraintSet n5Floorplan p.1.1 p.1.2) z) :
    w ∈ relaxedSweepSet n5Floorplan 1 (ps ++ [p]) v := by
  induction ps generalizing v z w with
  | nil =>
    rw [List.nil_append, relaxedSweepSet_cons]
    rw [relaxedSweepSet_nil, mem_singleton_iff] at hz
    subst hz
    rw [mem_iUnion₂]
    refine ⟨w, ?_, by rw [relaxedSweepSet_nil]; exact mem_singleton w⟩
    rwa [relaxedProjSet_one]
  | cons q qs ih =>
    rw [List.cons_append, relaxedSweepSet_cons, mem_iUnion₂]
    rw [relaxedSweepSet_cons, mem_iUnion₂] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    exact ⟨u, hu, ih hzu hw⟩

private theorem n5_next_reachable {z : CoordSpace n5Floorplan.totalDim}
    (w : CoordSpace n5Floorplan.totalDim)
    (hz : ∃ ps : List (PairIdx n5Floorplan.numModules),
      z ∈ relaxedSweepSet n5Floorplan 1 ps n5BadInit)
    (p : PairIdx n5Floorplan.numModules)
    (hw : w ∈ metricProjSet (pairConstraintSet n5Floorplan p.1.1 p.1.2) z) :
    ∃ ps : List (PairIdx n5Floorplan.numModules),
      w ∈ relaxedSweepSet n5Floorplan 1 ps n5BadInit :=
  let ⟨ps, hps⟩ := hz; ⟨ps ++ [p], n5_cycle_step_mem hps hw⟩

/-- Every state in `n5OscillationSet` is reachable from `n5BadInit` by a finite sequence of
pairwise metric projections. -/
theorem n5_oscillationSet_reachable_from_badInit :
    ∀ w ∈ n5OscillationSet,
      ∃ ps : List (PairIdx 5), w ∈ relaxedSweepSet n5Floorplan 1 ps n5BadInit := by
  have hs0 : ∃ ps, n5State 1 0 0 1 ∈ relaxedSweepSet n5Floorplan 1 ps n5BadInit :=
    ⟨[], by rw [relaxedSweepSet_nil, mem_singleton_iff, n5State_def, n5BadInit_def]⟩
  have hs1 := n5_next_reachable (n5State 0 0 0 1) hs0 ⟨(2, 3), by decide⟩
    (by rw [n5_proj_23_active]; simp)
  have hs2 := n5_next_reachable (n5State 0 1 0 1) hs1 ⟨(2, 4), by decide⟩
    (by rw [n5_proj_24_active (Or.inl rfl) (Or.inr rfl)]; simp)
  have hs3 := n5_next_reachable (n5State 0 1 0 0) hs2 ⟨(1, 4), by decide⟩
    (by rw [n5_proj_14_active]; simp)
  have hs4 := n5_next_reachable (n5State 0 0 0 0) hs3 ⟨(3, 4), by decide⟩
    (by rw [n5_proj_34_active]; simp)
  have hs5 := n5_next_reachable (n5State 1 0 0 0) hs4 ⟨(2, 4), by decide⟩
    (by rw [n5_proj_24_active (Or.inl rfl) (Or.inl rfl)]; simp)
  have hs6 := n5_next_reachable (n5State 1 0 1 0) hs5 ⟨(2, 3), by decide⟩
    (by rw [n5_proj_23_active]; simp)
  have hs7 := n5_next_reachable (n5State 0 0 1 0) hs6 ⟨(1, 2), by decide⟩
    (by rw [n5_proj_12_active]; simp)
  have hs8 := n5_next_reachable (n5State 0 1 1 0) hs7 ⟨(2, 4), by decide⟩
    (by rw [n5_proj_24_active (Or.inr rfl) (Or.inl rfl)]; simp)
  have hs9 := n5_next_reachable (n5State 0 1 1 1) hs8 ⟨(3, 4), by decide⟩
    (by rw [n5_proj_34_active]; simp)
  have hs10 := n5_next_reachable (n5State 0 0 1 1) hs9 ⟨(1, 4), by decide⟩
    (by rw [n5_proj_14_active]; simp)
  have hs11 := n5_next_reachable (n5State 1 0 1 1) hs10 ⟨(2, 4), by decide⟩
    (by rw [n5_proj_24_active (Or.inr rfl) (Or.inr rfl)]; simp)
  intro w hw
  rw [mem_n5OscillationSet_iff_mem_states, n5OscillationStates_def] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11]

/-- From `n5GoodInit`, projecting `(2, 3)` immediately yields `{n5Feasible}`, and one full
position-order sweep `n5PosOrder` maps `n5GoodInit` to `{n5Feasible}`. -/
theorem n5_goodInit_one_step_feasible :
    metricProjSet (pairConstraintSet n5Floorplan 2 3) n5GoodInit = {n5Feasible} ∧
      relaxedSweepSet n5Floorplan 1 n5PosOrder n5GoodInit = {n5Feasible} := by
  have h23 : metricProjSet (pairConstraintSet n5Floorplan 2 3) n5GoodInit = {n5Feasible} := by
    refine unique_metricProjSet_pairConstraintSet isWellPosed_n5Floorplan (by decide) (k := .R)
      (by simp; norm_num) ?_ fun k' hk' _ ↦ ?_
    · refine n5_coord_ext ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · cases k' <;> first | exact absurd rfl hk' |
        (simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def];
          norm_num)
  refine ⟨h23, ?_⟩
  have hg34 : metricProjSet (pairConstraintSet n5Floorplan 3 4) n5GoodInit = {n5GoodInit} :=
    metricProjSet_eq_singleton_self_of_mem
      (mem_pairConstraintSet_iff.mpr ⟨.B, by simp; norm_num⟩)
  have hg04 : metricProjSet (pairConstraintSet n5Floorplan 0 4) n5GoodInit = {n5GoodInit} :=
    metricProjSet_eq_singleton_self_of_mem
      (mem_pairConstraintSet_iff.mpr ⟨.R, by simp; norm_num⟩)
  have hg14 : metricProjSet (pairConstraintSet n5Floorplan 1 4) n5GoodInit = {n5GoodInit} :=
    metricProjSet_eq_singleton_self_of_mem
      (mem_pairConstraintSet_iff.mpr ⟨.R, by simp; norm_num⟩)
  have hg24 : metricProjSet (pairConstraintSet n5Floorplan 2 4) n5GoodInit = {n5GoodInit} :=
    metricProjSet_eq_singleton_self_of_mem
      (mem_pairConstraintSet_iff.mpr ⟨.R, by simp; norm_num⟩)
  have hg03 : metricProjSet (pairConstraintSet n5Floorplan 0 3) n5GoodInit = {n5GoodInit} :=
    metricProjSet_eq_singleton_self_of_mem
      (mem_pairConstraintSet_iff.mpr ⟨.A, by simp; norm_num⟩)
  have hg13 : metricProjSet (pairConstraintSet n5Floorplan 1 3) n5GoodInit = {n5GoodInit} :=
    metricProjSet_eq_singleton_self_of_mem
      (mem_pairConstraintSet_iff.mpr ⟨.A, by simp; norm_num⟩)
  have hf01 : metricProjSet (pairConstraintSet n5Floorplan 0 1) n5Feasible = {n5Feasible} :=
    metricProjSet_eq_singleton_self_of_mem
      ((mem_basicFeasibleSet_iff.mp n5Feasible_mem_basicFeasibleSet) 0 1 (by decide))
  have hf02 : metricProjSet (pairConstraintSet n5Floorplan 0 2) n5Feasible = {n5Feasible} :=
    metricProjSet_eq_singleton_self_of_mem
      ((mem_basicFeasibleSet_iff.mp n5Feasible_mem_basicFeasibleSet) 0 2 (by decide))
  have hf12 : metricProjSet (pairConstraintSet n5Floorplan 1 2) n5Feasible = {n5Feasible} :=
    metricProjSet_eq_singleton_self_of_mem
      ((mem_basicFeasibleSet_iff.mp n5Feasible_mem_basicFeasibleSet) 1 2 (by decide))
  change relaxedSweepSet n5Floorplan 1
    ([⟨(3, 4), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(2, 4), by decide⟩,
      ⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 1), by decide⟩,
      ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] : List (PairIdx n5Floorplan.numModules))
    n5GoodInit = {n5Feasible}
  simp only [relaxedSweepSet_cons, relaxedSweepSet_nil, relaxedProjSet_one]
  rw [hg34, biUnion_singleton, hg04, biUnion_singleton, hg14, biUnion_singleton,
    hg24, biUnion_singleton, hg03, biUnion_singleton, hg13, biUnion_singleton,
    h23, biUnion_singleton, hf01, biUnion_singleton, hf02, biUnion_singleton,
    hf12, biUnion_singleton]

end
end Papers.arxiv_2406_03165
