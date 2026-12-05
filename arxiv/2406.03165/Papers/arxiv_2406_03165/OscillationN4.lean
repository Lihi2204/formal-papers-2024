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
# Four-Module Deadlock Oscillation Example (`n4`)

Formalizes Example `n4` (`\label{eg:n4}`, Sec. IV-B and `fig/dead-lock-{0,1,2}.pdf`) of
`arXiv:2406.03165v1` under standard Lean axioms.

## Main declarations

* `n4Floorplan`, `n4LHS`, `n4RHS`, `n4Mid`, `n4UpperA`, `n4UpperB`, `n4Feasible`:
  4-module instance (`w = [4, 8, 6, 4]`, `h = [4, 4, 4, 4]`, `(W, H) = (8, 12)`), deadlock states,
  intermediate projection states, and a feasible layout.
* `n4_yMod_zero_eq_yMod_three_of_feasible`: every feasible layout satisfies `y_0 = y_3`.
* `relaxedSweepSet_n4_bottomLeft`, `relaxedSweepSet_n4_lex`: exact 1-sweep `{n4LHS, n4RHS}`
  oscillation at `λ = 1` under both bottom-left-to-upper-right and lexicographic scanning.
* `n4TrapSet`, `n4TrapSet_initial_and_dist_sq`, `n4_relaxedProjSet_subset_trapSet`,
  `n4_traj_mem_trapSet`: arbitrary-order `[0, 1]`-relaxation trapping at squared distance `≥ 32`
  from feasibility (sharp repair of `tcad.tex:492-493`).
* `n4LexSchedule`, `n4_overrelax_lex_escapes_and_converges`: Case-1 counterexample refuting the
  over-broad arbitrary-`λ` claim in `tcad.tex:492-493` (`λ = 8 / 5 ∈ (0, 2)` under `n4LexOrder`
  from `n4LHS` exits `n4TrapSet`, flips module `3` below `1` and `2`, and converges to
  `n4Feasible`).

## Source correspondence

Anchored to `tcad.tex` (`\label{eg:n4}`, `fig/dead-lock-0.pdf`,
`fig/dead-lock-1.pdf`, `fig/dead-lock-2.pdf`).

## Formalization Notes

See `README.md#formalization-notes` §2 (`tcad.tex`, lines 492–493): `n4` oscillation/separation
holds universally for
`λ_n ∈ [0, 1]` (`n4_traj_mem_trapSet`) but fails for over-relaxation `λ ∈ (1, 2)` (disproved at
`λ = 8 / 5` by `n4_overrelax_lex_escapes_and_converges`).
-/

namespace Papers.arxiv_2406_03165

open Filter Metric Set Topology

public section

/-! ### Four-module instance `n4` and figure-faithful configurations -/

/-- Four-module floorplanning instance `n4` with widths `[4, 8, 6, 4]`, heights `[4, 4, 4, 4]`,
and die `(W, H) = (8, 12)`. -/
@[expose] def n4Floorplan : Floorplan where
  numModules := 4
  numIO := 0
  dieWidth := 8
  dieHeight := 12
  width := ![4, 8, 6, 4]
  height := ![4, 4, 4, 4]

/-- Positivity of `n4Floorplan.numModules` enabling `Fin` numerals. -/
instance instNeZeroN4NumModules : NeZero n4Floorplan.numModules := ⟨by decide⟩

private def toFin4 (i : Fin n4Floorplan.numModules) : Fin 4 := ⟨i.1, i.isLt⟩

@[simp] private theorem toFin4_zero : toFin4 0 = 0 := rfl
@[simp] private theorem toFin4_one : toFin4 1 = 1 := rfl
@[simp] private theorem toFin4_two : toFin4 2 = 2 := rfl
@[simp] private theorem toFin4_three : toFin4 3 = 3 := rfl
@[simp] private theorem toFin4_mk (n : ℕ) (h : n < n4Floorplan.numModules) :
    toFin4 ⟨n, h⟩ = ⟨n, h⟩ := rfl

@[simp] private theorem n4_numModules_ne_one : n4Floorplan.numModules ≠ 1 := by decide
@[simp] private theorem n4_mod_one : 1 % n4Floorplan.numModules = 1 := rfl
@[simp] private theorem n4_mod_two : 2 % n4Floorplan.numModules = 2 := rfl
@[simp] private theorem n4_mod_three : 3 % n4Floorplan.numModules = 3 := rfl
@[simp] private theorem n4Floorplan_dieWidth : n4Floorplan.dieWidth = 8 := rfl
@[simp] private theorem n4Floorplan_dieHeight : n4Floorplan.dieHeight = 12 := rfl
@[simp] private theorem n4Floorplan_numIO : n4Floorplan.numIO = 0 := rfl
@[simp] private theorem n4Floorplan_width (i : Fin n4Floorplan.numModules) :
    n4Floorplan.width i = (![4, 8, 6, 4] : Fin 4 → ℝ) (toFin4 i) := rfl
@[simp] private theorem n4Floorplan_height (i : Fin n4Floorplan.numModules) :
    n4Floorplan.height i = 4 := by
  change (![4, 4, 4, 4] : Fin 4 → ℝ) i = 4
  fin_cases i <;> rfl

private theorem n4_coord_ext {z₁ z₂ : CoordSpace n4Floorplan.totalDim}
    (h : ∀ r ∈ ([0, 1, 2, 3] : List (Fin n4Floorplan.numModules)),
      xMod n4Floorplan z₁ r = xMod n4Floorplan z₂ r ∧
        yMod n4Floorplan z₁ r = yMod n4Floorplan z₂ r) :
    z₁ = z₂ := by
  have h0 := h 0 (by simp); have h1 := h 1 (by simp)
  have h2 := h 2 (by simp); have h3 := h 3 (by simp)
  refine coordSpace_ext_of_numIO_zero rfl (fun r ↦ ?_) (fun r ↦ ?_)
  · fin_cases r; exacts [h0.1, h1.1, h2.1, h3.1]
  · fin_cases r; exacts [h0.2, h1.2, h2.2, h3.2]

/-- Left-hand-side deadlock configuration of `n4`: `x = [0, 0, 0, 4]`, `y = [0, 2, 4, 8]`. -/
noncomputable def n4LHS : CoordSpace n4Floorplan.totalDim := mkCoord ![0, 0, 0, 4] ![0, 2, 4, 8]

theorem n4LHS_def : n4LHS = mkCoord ![0, 0, 0, 4] ![0, 2, 4, 8] := by rfl

/-- Right-hand-side deadlock configuration of `n4`: `x = [0, 0, 0, 4]`, `y = [0, 4, 2, 8]`. -/
noncomputable def n4RHS : CoordSpace n4Floorplan.totalDim := mkCoord ![0, 0, 0, 4] ![0, 4, 2, 8]

theorem n4RHS_def : n4RHS = mkCoord ![0, 0, 0, 4] ![0, 4, 2, 8] := by rfl

/-- Intermediate stacked configuration `y = [0, 4, 4, 8]` after projecting `(0, 1)` or `(0, 2)`. -/
noncomputable def n4Mid : CoordSpace n4Floorplan.totalDim := mkCoord ![0, 0, 0, 4] ![0, 4, 4, 8]

theorem n4Mid_def : n4Mid = mkCoord ![0, 0, 0, 4] ![0, 4, 4, 8] := by rfl

/-- Case-1 intermediate state `y = [0, 6, 2, 8]` after `P_{23}` (`fig/dead-lock-1.pdf`). -/
noncomputable def n4UpperA : CoordSpace n4Floorplan.totalDim := mkCoord ![0, 0, 0, 4] ![0, 6, 2, 8]

theorem n4UpperA_def : n4UpperA = mkCoord ![0, 0, 0, 4] ![0, 6, 2, 8] := by rfl

/-- Case-2 intermediate state `y = [0, 2, 6, 8]` after `P_{23}` (`fig/dead-lock-2.pdf`). -/
noncomputable def n4UpperB : CoordSpace n4Floorplan.totalDim := mkCoord ![0, 0, 0, 4] ![0, 2, 6, 8]

theorem n4UpperB_def : n4UpperB = mkCoord ![0, 0, 0, 4] ![0, 2, 6, 8] := by rfl

/-- Explicit feasible placement for `n4`: modules `0` and `3` side-by-side at `y = 0`. -/
noncomputable def n4Feasible : CoordSpace n4Floorplan.totalDim :=
  mkCoord ![0, 0, 0, 4] ![0, 4, 8, 0]

theorem n4Feasible_def : n4Feasible = mkCoord ![0, 0, 0, 4] ![0, 4, 8, 0] := by rfl

@[simp] private theorem xMod_n4LHS (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan n4LHS i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 2, 4, 8] i
@[simp] private theorem yMod_n4LHS (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan n4LHS i = (![0, 2, 4, 8] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 2, 4, 8] i
@[simp] private theorem xMod_n4RHS (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan n4RHS i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 4, 2, 8] i
@[simp] private theorem yMod_n4RHS (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan n4RHS i = (![0, 4, 2, 8] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 4, 2, 8] i
@[simp] private theorem xMod_n4Mid (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan n4Mid i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 4, 4, 8] i
@[simp] private theorem yMod_n4Mid (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan n4Mid i = (![0, 4, 4, 8] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 4, 4, 8] i
@[simp] private theorem xMod_n4UpperA (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan n4UpperA i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 6, 2, 8] i
@[simp] private theorem yMod_n4UpperA (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan n4UpperA i = (![0, 6, 2, 8] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 6, 2, 8] i
@[simp] private theorem xMod_n4UpperB (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan n4UpperB i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 2, 6, 8] i
@[simp] private theorem yMod_n4UpperB (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan n4UpperB i = (![0, 2, 6, 8] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 2, 6, 8] i
@[simp] private theorem xMod_n4Feasible (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan n4Feasible i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 4, 8, 0] i
@[simp] private theorem yMod_n4Feasible (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan n4Feasible i = (![0, 4, 8, 0] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![0, 4, 8, 0] i

/-- Bottom-left-to-upper-right pair scan order at `n4RHS`:
`(0, 2), (0, 1), (0, 3), (1, 2), (2, 3), (1, 3)`. -/
def n4BottomLeftOrder : List (PairIdx n4Floorplan.numModules) :=
  [⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 3), by decide⟩,
   ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(1, 3), by decide⟩]

theorem n4BottomLeftOrder_def : n4BottomLeftOrder =
    [⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 3), by decide⟩,
     ⟨(1, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(1, 3), by decide⟩] := by rfl

/-- Lexicographic pair scan order matching `fig/dead-lock-{1,2}.pdf`:
`(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)`. -/
def n4LexOrder : List (PairIdx n4Floorplan.numModules) :=
  [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
   ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

theorem n4LexOrder_def : n4LexOrder =
    [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
     ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩] := by rfl

/-- Invariant vertical-order trap set for `n4` containing `n4LHS` and `n4RHS`. -/
def n4TrapSet : Set (CoordSpace n4Floorplan.totalDim) :=
  {z | (∀ i, xMod n4Floorplan z i = (![0, 0, 0, 4] : Fin 4 → ℝ) i) ∧
    yMod n4Floorplan z 0 = 0 ∧ yMod n4Floorplan z 3 = 8 ∧
    0 < yMod n4Floorplan z 1 ∧ yMod n4Floorplan z 1 < 8 ∧
    0 < yMod n4Floorplan z 2 ∧ yMod n4Floorplan z 2 < 8 ∧
    4 < yMod n4Floorplan z 1 + yMod n4Floorplan z 2 ∧
    yMod n4Floorplan z 1 + yMod n4Floorplan z 2 < 12}

theorem n4TrapSet_def : n4TrapSet =
    {z | (∀ i, xMod n4Floorplan z i = (![0, 0, 0, 4] : Fin 4 → ℝ) i) ∧
      yMod n4Floorplan z 0 = 0 ∧ yMod n4Floorplan z 3 = 8 ∧
      0 < yMod n4Floorplan z 1 ∧ yMod n4Floorplan z 1 < 8 ∧
      0 < yMod n4Floorplan z 2 ∧ yMod n4Floorplan z 2 < 8 ∧
      4 < yMod n4Floorplan z 1 + yMod n4Floorplan z 2 ∧
      yMod n4Floorplan z 1 + yMod n4Floorplan z 2 < 12} := by rfl

@[simp, grind =] theorem mem_n4TrapSet_iff {z : CoordSpace n4Floorplan.totalDim} :
    z ∈ n4TrapSet ↔
      (∀ i, xMod n4Floorplan z i = (![0, 0, 0, 4] : Fin 4 → ℝ) i) ∧
      yMod n4Floorplan z 0 = 0 ∧ yMod n4Floorplan z 3 = 8 ∧
      0 < yMod n4Floorplan z 1 ∧ yMod n4Floorplan z 1 < 8 ∧
      0 < yMod n4Floorplan z 2 ∧ yMod n4Floorplan z 2 < 8 ∧
      4 < yMod n4Floorplan z 1 + yMod n4Floorplan z 2 ∧
      yMod n4Floorplan z 1 + yMod n4Floorplan z 2 < 12 := Iff.rfl

private theorem n4_all_pairs (p : PairIdx n4Floorplan.numModules) : p ∈ n4LexOrder := by
  rw [n4LexOrder_def]
  revert p; decide

/-! ### Well-posedness, feasibility, and side-by-side necessity -/

/-- `n4Floorplan` is well-posed. -/
theorem isWellPosed_n4Floorplan : n4Floorplan.IsWellPosed := by
  rw [Floorplan.isWellPosed_iff]
  have hw : ∀ i ∈ ([0, 1, 2, 3] : List (Fin n4Floorplan.numModules)),
      0 < n4Floorplan.width i ∧ 0 < n4Floorplan.height i ∧
        n4Floorplan.width i ≤ n4Floorplan.dieWidth ∧
        n4Floorplan.height i ≤ n4Floorplan.dieHeight := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp; norm_num
  refine ⟨⟨by simp, by simp, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> [exact (hw 0 (by simp)).1; exact (hw 1 (by simp)).1;
      exact (hw 2 (by simp)).1; exact (hw 3 (by simp)).1]
  · fin_cases i <;> [exact (hw 0 (by simp)).2.1; exact (hw 1 (by simp)).2.1;
      exact (hw 2 (by simp)).2.1; exact (hw 3 (by simp)).2.1]
  · fin_cases i <;> [exact (hw 0 (by simp)).2.2; exact (hw 1 (by simp)).2.2;
      exact (hw 2 (by simp)).2.2; exact (hw 3 (by simp)).2.2]

/-- `n4Feasible` belongs to `basicFeasibleSet n4Floorplan`. -/
theorem n4Feasible_mem_basicFeasibleSet : n4Feasible ∈ basicFeasibleSet n4Floorplan := by
  rw [basicFeasibleSet_def, mem_iInter]
  have hall : ∀ p ∈ n4LexOrder, n4Feasible ∈ pairConstraintSet n4Floorplan p.1.1 p.1.2 := by
    rw [n4LexOrder_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      mem_pairConstraintSet_iff]
    refine ⟨⟨.B, by simp; norm_num⟩, ⟨.B, by simp; norm_num⟩, ⟨.L, by simp; norm_num⟩,
      ⟨.B, by simp; norm_num⟩, ⟨.A, by simp; norm_num⟩, ⟨.A, by simp; norm_num⟩⟩
  exact fun idx ↦ hall idx (n4_all_pairs idx)

/-- The feasible set of `n4Floorplan` is nonempty. -/
theorem nonempty_basicFeasibleSet_n4Floorplan : (basicFeasibleSet n4Floorplan).Nonempty :=
  ⟨n4Feasible, n4Feasible_mem_basicFeasibleSet⟩

/-- `n4LHS` and `n4RHS` are distinct configurations. -/
theorem n4LHS_ne_n4RHS : n4LHS ≠ n4RHS := by
  intro h; have h1 := congrArg (fun z ↦ yMod n4Floorplan z 1) h; simp at h1

/-- Except for pair `(0, 3)`, every pair of modules in `n4` has empty `.L` and `.R` pieces. -/
theorem n4_pairConstraintPiece_horizontal_empty (p : PairIdx n4Floorplan.numModules)
    (hp : p ≠ ⟨(0, 3), by decide⟩) :
    pairConstraintPiece n4Floorplan p.1.1 p.1.2 .L = ∅ ∧
      pairConstraintPiece n4Floorplan p.1.1 p.1.2 .R = ∅ := by
  have hmem := n4_all_pairs p; rw [n4LexOrder_def] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairConstraintPiece_eq_empty_of_width_gt (by simp)
  · exact pairConstraintPiece_eq_empty_of_width_gt (by simp; norm_num)
  · exact absurd rfl hp
  · exact pairConstraintPiece_eq_empty_of_width_gt (by simp)
  · exact pairConstraintPiece_eq_empty_of_width_gt (by simp)
  · exact pairConstraintPiece_eq_empty_of_width_gt (by simp; norm_num)

private theorem sum_eq_twelve_of_sep {a b c : ℝ} (ha0 : 0 ≤ a) (ha8 : a ≤ 8) (hb0 : 0 ≤ b)
    (hb8 : b ≤ 8) (hc0 : 0 ≤ c) (hc8 : c ≤ 8) (hab : a + 4 ≤ b ∨ b + 4 ≤ a)
    (hac : a + 4 ≤ c ∨ c + 4 ≤ a) (hbc : b + 4 ≤ c ∨ c + 4 ≤ b) :
    a + b + c = 12 := by
  rcases hab with hab | hab <;> rcases hac with hac | hac <;> rcases hbc with hbc | hbc <;> linarith

/-- Structural side-by-side necessity for `n4`: in every feasible floorplan of `n4Floorplan`,
modules `0` and `3` must occupy the exact same vertical coordinate `y_0 = y_3`. -/
theorem n4_yMod_zero_eq_yMod_three_of_feasible {z : CoordSpace n4Floorplan.totalDim}
    (hz : z ∈ basicFeasibleSet n4Floorplan) :
    yMod n4Floorplan z 0 = yMod n4Floorplan z 3 := by
  rw [mem_basicFeasibleSet_iff] at hz
  have hsep : ∀ {i j : Fin n4Floorplan.numModules}, i < j → (i, j) ≠ (0, 3) →
      (0 ≤ yMod n4Floorplan z i ∧ yMod n4Floorplan z i ≤ 8) ∧
      (0 ≤ yMod n4Floorplan z j ∧ yMod n4Floorplan z j ≤ 8) ∧
      (yMod n4Floorplan z i + 4 ≤ yMod n4Floorplan z j ∨
        yMod n4Floorplan z j + 4 ≤ yMod n4Floorplan z i) := by
    intro i j hij hne
    obtain ⟨k, hk⟩ := mem_pairConstraintSet_iff.mp (hz i j hij)
    have hemp := n4_pairConstraintPiece_horizontal_empty ⟨(i, j), hij⟩
      (by intro h; exact hne (by simpa using congrArg Subtype.val h))
    cases k
    · rw [hemp.1] at hk; exact hk.elim
    · rw [hemp.2] at hk; exact hk.elim
    · simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
        mem_boundaryYSet_iff, n4Floorplan_height, n4Floorplan_dieHeight] at hk
      exact ⟨⟨hk.2.2.1.1, by linarith [hk.2.2.1.2]⟩, ⟨hk.2.2.2.2.1, by linarith [hk.2.2.2.2.2]⟩,
        Or.inl hk.1⟩
    · simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
        mem_boundaryYSet_iff, n4Floorplan_height, n4Floorplan_dieHeight] at hk
      exact ⟨⟨hk.2.2.1.1, by linarith [hk.2.2.1.2]⟩, ⟨hk.2.2.2.2.1, by linarith [hk.2.2.2.2.2]⟩,
        Or.inr hk.1⟩
  have h01 := hsep (i := 0) (j := 1) (by decide) (by decide)
  have h02 := hsep (i := 0) (j := 2) (by decide) (by decide)
  have h12 := hsep (i := 1) (j := 2) (by decide) (by decide)
  have h13 := hsep (i := 1) (j := 3) (by decide) (by decide)
  have h23 := hsep (i := 2) (j := 3) (by decide) (by decide)
  linarith [sum_eq_twelve_of_sep h01.1.1 h01.1.2 h01.2.1.1 h01.2.1.2 h02.2.1.1 h02.2.1.2
      h01.2.2 h02.2.2 h12.2.2,
    sum_eq_twelve_of_sep h12.1.1 h12.1.2 h12.2.1.1 h12.2.1.2 h13.2.1.1 h13.2.1.2
      h12.2.2 h13.2.2 h23.2.2]

/-- Neither `n4LHS` nor `n4RHS` belongs to `basicFeasibleSet n4Floorplan`. -/
theorem n4LHS_and_n4RHS_not_mem_basicFeasibleSet :
    n4LHS ∉ basicFeasibleSet n4Floorplan ∧ n4RHS ∉ basicFeasibleSet n4Floorplan := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := n4_yMod_zero_eq_yMod_three_of_feasible h; simp at heq
  · have heq := n4_yMod_zero_eq_yMod_three_of_feasible h; simp at heq

/-! ### Exact 1-sweep `{n4LHS, n4RHS}` oscillation at `λ = 1` -/

private theorem n4_unique_step {i j : Fin n4Floorplan.numModules} (hij : i ≠ j)
    {z w : CoordSpace n4Floorplan.totalDim} (hw : projPairPiece n4Floorplan i j .B z = w)
    (herr : ∀ k' : RelPos, k' ≠ .B → pieceFeasible n4Floorplan i j k' →
      pairPieceErrSq n4Floorplan i j .B z < pairPieceErrSq n4Floorplan i j k' z) :
    metricProjSet (pairConstraintSet n4Floorplan i j) z = {w} :=
  unique_metricProjSet_pairConstraintSet isWellPosed_n4Floorplan hij (by simp; norm_num) hw herr

private theorem n4_active_steps :
    metricProjSet (pairConstraintSet n4Floorplan 0 1) n4LHS = {n4Mid} ∧
    metricProjSet (pairConstraintSet n4Floorplan 0 2) n4RHS = {n4Mid} ∧
    metricProjSet (pairConstraintSet n4Floorplan 1 2) n4Mid = {n4UpperB, n4UpperA} ∧
    metricProjSet (pairConstraintSet n4Floorplan 1 3) n4UpperA = {n4RHS} ∧
    metricProjSet (pairConstraintSet n4Floorplan 2 3) n4UpperB = {n4LHS} := by
  classical
  refine ⟨n4_unique_step (by decide) ?_ ?_, n4_unique_step (by decide) ?_ ?_,
    tie_metricProjSet_pairConstraintSet isWellPosed_n4Floorplan (by decide) (k₁ := .B) (k₂ := .A)
      (by simp; norm_num) (by simp; norm_num) ?_ ?_ ?_ ?_,
    n4_unique_step (by decide) ?_ ?_, n4_unique_step (by decide) ?_ ?_⟩
  · refine n4_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]; norm_num
  · intro k' hk' hfeas; cases k'
    · exfalso; simp at hfeas; norm_num at hfeas
    · exfalso; simp at hfeas; norm_num at hfeas
    · exact absurd rfl hk'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]; norm_num
  · intro k' hk' hfeas; cases k'
    · exfalso; simp at hfeas; norm_num at hfeas
    · exfalso; simp at hfeas; norm_num at hfeas
    · exact absurd rfl hk'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]; norm_num
  · refine n4_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]; norm_num
  · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
    norm_num
  · intro k' hk1 hk2 hfeas; cases k'
    · exfalso; simp at hfeas; norm_num at hfeas
    · exfalso; simp at hfeas; norm_num at hfeas
    · exact absurd rfl hk1
    · exact absurd rfl hk2
  · refine n4_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]; norm_num
  · intro k' hk' hfeas; cases k'
    · exfalso; simp at hfeas; norm_num at hfeas
    · exfalso; simp at hfeas; norm_num at hfeas
    · exact absurd rfl hk'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_coord_ext ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]; norm_num
  · intro k' hk' hfeas; cases k'
    · exfalso; simp at hfeas; norm_num at hfeas
    · exfalso; simp at hfeas; norm_num at hfeas
    · exact absurd rfl hk'
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num

private theorem n4_fixed_steps :
    metricProjSet (pairConstraintSet n4Floorplan 0 2) n4LHS = {n4LHS} ∧
    metricProjSet (pairConstraintSet n4Floorplan 0 2) n4Mid = {n4Mid} ∧
    metricProjSet (pairConstraintSet n4Floorplan 0 1) n4RHS = {n4RHS} ∧
    metricProjSet (pairConstraintSet n4Floorplan 0 1) n4Mid = {n4Mid} ∧
    metricProjSet (pairConstraintSet n4Floorplan 0 3) n4Mid = {n4Mid} ∧
    metricProjSet (pairConstraintSet n4Floorplan 1 3) n4UpperB = {n4UpperB} ∧
    metricProjSet (pairConstraintSet n4Floorplan 1 3) n4LHS = {n4LHS} ∧
    metricProjSet (pairConstraintSet n4Floorplan 2 3) n4RHS = {n4RHS} ∧
    metricProjSet (pairConstraintSet n4Floorplan 2 3) n4UpperA = {n4UpperA} := by
  refine ⟨metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.L, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩),
    metricProjSet_eq_singleton_self_of_mem (mem_pairConstraintSet_iff.mpr
      ⟨.B, by simp; norm_num⟩)⟩

/-- Exact 1-sweep oscillation of `n4` at `λ = 1` under bottom-left-to-upper-right scanning:
from either `n4LHS` or `n4RHS`, the post-sweep reachable set is `{n4LHS, n4RHS}`. -/
theorem relaxedSweepSet_n4_bottomLeft :
    relaxedSweepSet n4Floorplan 1 n4BottomLeftOrder n4LHS = {n4LHS, n4RHS} ∧
      relaxedSweepSet n4Floorplan 1 n4BottomLeftOrder n4RHS = {n4LHS, n4RHS} := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := n4_active_steps
  obtain ⟨h1, _, _, h4, h5, _, h7, _, h9⟩ := n4_fixed_steps
  constructor
  · simp only [n4BottomLeftOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil,
      relaxedProjSet_one, ha1, ha3, ha4, ha5, h1, h5, h7, h9,
      mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
    ext z; simp [or_comm]
  · simp only [n4BottomLeftOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil,
      relaxedProjSet_one, ha2, ha3, ha4, ha5, h4, h5, h7, h9,
      mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
    ext z; simp [or_comm]

/-- Exact 1-sweep oscillation of `n4` at `λ = 1` under lexicographic scanning (`fig/dead-lock-1/2`):
from either `n4LHS` or `n4RHS`, the post-sweep reachable set is `{n4LHS, n4RHS}`. -/
theorem relaxedSweepSet_n4_lex :
    relaxedSweepSet n4Floorplan 1 n4LexOrder n4LHS = {n4LHS, n4RHS} ∧
      relaxedSweepSet n4Floorplan 1 n4LexOrder n4RHS = {n4LHS, n4RHS} := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := n4_active_steps
  obtain ⟨_, h2, h3, _, h5, h6, _, h8, _⟩ := n4_fixed_steps
  constructor
  · simp only [n4LexOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil, relaxedProjSet_one,
      ha1, ha3, ha4, ha5, h2, h5, h6, h8,
      mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
    ext z; simp [or_comm]
  · simp only [n4LexOrder_def, relaxedSweepSet_cons, relaxedSweepSet_nil, relaxedProjSet_one,
      ha2, ha3, ha4, ha5, h3, h5, h6, h8,
      mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
    ext z; simp [or_comm]

/-! ### Arbitrary scan-order and `[0, 1]`-relaxation trapping in `n4TrapSet` -/

/-- Both `n4LHS` and `n4RHS` lie in `n4TrapSet`, and every point of `n4TrapSet` has squared
Euclidean distance at least `32` from every feasible floorplan of `n4Floorplan`. -/
theorem n4TrapSet_initial_and_dist_sq :
    n4LHS ∈ n4TrapSet ∧ n4RHS ∈ n4TrapSet ∧
      ∀ z ∈ n4TrapSet, ∀ z_feas ∈ basicFeasibleSet n4Floorplan, 32 ≤ dist z z_feas ^ 2 := by
  refine ⟨?_, ?_, fun z hz zf hzf ↦ ?_⟩
  · rw [mem_n4TrapSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> rfl, by simp; norm_num⟩
  · rw [mem_n4TrapSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> rfl, by simp; norm_num⟩
  · rw [mem_n4TrapSet_iff] at hz
    have hyeq := n4_yMod_zero_eq_yMod_three_of_feasible hzf
    rw [dist_sq_eq_sum]
    have hx0 : 0 ≤ ∑ i : Fin n4Floorplan.numModules,
        (xMod n4Floorplan z i - xMod n4Floorplan zf i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hxio0 : 0 ≤ ∑ p : Fin n4Floorplan.numIO,
        (xIO n4Floorplan z p - xIO n4Floorplan zf p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hyio0 : 0 ≤ ∑ p : Fin n4Floorplan.numIO,
        (yIO n4Floorplan z p - yIO n4Floorplan zf p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hysum : (yMod n4Floorplan z 0 - yMod n4Floorplan zf 0) ^ 2 +
        (yMod n4Floorplan z 3 - yMod n4Floorplan zf 3) ^ 2 ≤
        ∑ i : Fin n4Floorplan.numModules, (yMod n4Floorplan z i - yMod n4Floorplan zf i) ^ 2 := by
      have h4 : (∑ i : Fin n4Floorplan.numModules,
          (yMod n4Floorplan z i - yMod n4Floorplan zf i) ^ 2) =
          (yMod n4Floorplan z 0 - yMod n4Floorplan zf 0) ^ 2 +
          (yMod n4Floorplan z 1 - yMod n4Floorplan zf 1) ^ 2 +
          (yMod n4Floorplan z 2 - yMod n4Floorplan zf 2) ^ 2 +
          (yMod n4Floorplan z 3 - yMod n4Floorplan zf 3) ^ 2 :=
        Fin.sum_univ_four _
      rw [h4]
      nlinarith [sq_nonneg (yMod n4Floorplan z 1 - yMod n4Floorplan zf 1),
        sq_nonneg (yMod n4Floorplan z 2 - yMod n4Floorplan zf 2)]
    rw [hz.2.1, hz.2.2.1, hyeq] at hysum
    nlinarith [sq_nonneg (yMod n4Floorplan zf 3 - 4)]

private theorem n4_trap_x_vals {z : CoordSpace n4Floorplan.totalDim}
    (hx : ∀ i, xMod n4Floorplan z i = (![0, 0, 0, 4] : Fin 4 → ℝ) i) :
    xMod n4Floorplan z 0 = 0 ∧ xMod n4Floorplan z 1 = 0 ∧
      xMod n4Floorplan z 2 = 0 ∧ xMod n4Floorplan z 3 = 4 :=
  ⟨hx 0, hx 1, hx 2, hx 3⟩

private theorem n4_proj_bottom_y {j : Fin n4Floorplan.numModules} (hj : j = 1 ∨ j = 2)
    {z c : CoordSpace n4Floorplan.totalDim} (hz : z ∈ n4TrapSet)
    (hc : c ∈ metricProjSet (pairConstraintSet n4Floorplan 0 j) z) :
    yMod n4Floorplan c 0 = 0 ∧ yMod n4Floorplan c 3 = 8 ∧
      (∀ r : Fin n4Floorplan.numModules, r ≠ j → yMod n4Floorplan c r = yMod n4Floorplan z r) ∧
      yMod n4Floorplan c j = max (yMod n4Floorplan z j) 4 := by
  classical
  obtain ⟨hx, hy0, hy3, hy10, hy18, hy20, hy28, _, _⟩ := mem_n4TrapSet_iff.mp hz
  obtain ⟨hx0, hx1, hx2, _⟩ := n4_trap_x_vals hx
  have hyj : 0 < yMod n4Floorplan z j ∧ yMod n4Floorplan z j < 8 := by
    rcases hj with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have h0j : (0 : Fin n4Floorplan.numModules) ≠ j := by rcases hj with rfl | rfl <;> decide
  have h3j : (3 : Fin n4Floorplan.numModules) ≠ j := by rcases hj with rfl | rfl <;> decide
  rcases le_or_gt 4 (yMod n4Floorplan z j) with hge | hlt
  · have hzmem : z ∈ pairConstraintSet n4Floorplan 0 j := mem_pairConstraintSet_iff.mpr ⟨.B, by
      rcases hj with rfl | rfl <;>
        (simp [hx0, hx1, hx2, hy0, hy10.le, hy20.le, hge]; norm_num; linarith [hy18, hy28])⟩
    rw [metricProjSet_eq_singleton_self_of_mem hzmem, mem_singleton_iff] at hc
    subst hc
    exact ⟨hy0, hy3, fun _ _ ↦ rfl, (max_eq_left hge).symm⟩
  · have hfeasB : pieceFeasible n4Floorplan 0 j .B := by simp; norm_num
    obtain ⟨k, hk, rfl, hmin⟩ := (mem_metricProjSet_pairConstraintSet_iff
      isWellPosed_n4Floorplan h0j ⟨.B, hfeasB⟩).mp hc
    have hkB : k = .B := by
      cases k
      · exfalso; rcases hj with rfl | rfl <;> (simp at hk; norm_num at hk)
      · exfalso; rcases hj with rfl | rfl <;> (simp at hk; norm_num at hk)
      · rfl
      · exfalso; have hle := hmin .B hfeasB
        simp only [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def,
          hy0, n4Floorplan_dieHeight, n4Floorplan_height, Prod.fst_swap, Prod.snd_swap] at hle
        rw [max_eq_left hyj.1.le, min_eq_left (by linarith : yMod n4Floorplan z j ≤ 12 - 4),
          show min (max (0 : ℝ) 0) (12 - 4) = 0 by norm_num,
          max_eq_right (by linarith : (yMod n4Floorplan z j + 0 - 4) / 2 ≤ 0),
          max_eq_right (by linarith : (0 + yMod n4Floorplan z j - 4) / 2 ≤ 0)] at hle
        norm_num at hle
        split_ifs at hle <;> nlinarith [hyj.1]
    subst hkB
    have hyc : projPairY n4Floorplan 0 j .B z = (0, 4) := by
      simp only [projPairY_def, projGapPair_def, clampBox_def, hy0, n4Floorplan_dieHeight,
        n4Floorplan_height]
      rw [max_eq_left hyj.1.le, min_eq_left (by linarith : yMod n4Floorplan z j ≤ 12 - 4),
        show min (max (0 : ℝ) 0) (12 - 4) = 0 by norm_num,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
        max_eq_right (by linarith)]
      norm_num
    refine ⟨?_, ?_, fun r hrj ↦ ?_, ?_⟩
    · rw [yMod_projPairPiece, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hyc]
    · rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h3j), hy3]
    · by_cases hr0 : r = 0
      · subst hr0; rw [yMod_projPairPiece, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hyc, hy0]
      · rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hrj)]
    · rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h h0j.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hyc, max_eq_right hlt.le]

private theorem n4_proj_top_y {i : Fin n4Floorplan.numModules} (hi : i = 1 ∨ i = 2)
    {z c : CoordSpace n4Floorplan.totalDim} (hz : z ∈ n4TrapSet)
    (hc : c ∈ metricProjSet (pairConstraintSet n4Floorplan i 3) z) :
    yMod n4Floorplan c 0 = 0 ∧ yMod n4Floorplan c 3 = 8 ∧
      (∀ r : Fin n4Floorplan.numModules, r ≠ i → yMod n4Floorplan c r = yMod n4Floorplan z r) ∧
      yMod n4Floorplan c i = min (yMod n4Floorplan z i) 4 := by
  classical
  obtain ⟨hx, hy0, hy3, hy10, hy18, hy20, hy28, _, _⟩ := mem_n4TrapSet_iff.mp hz
  obtain ⟨_, hx1, hx2, hx3⟩ := n4_trap_x_vals hx
  have hyi : 0 < yMod n4Floorplan z i ∧ yMod n4Floorplan z i < 8 := by
    rcases hi with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hi0 : (0 : Fin n4Floorplan.numModules) ≠ i := by rcases hi with rfl | rfl <;> decide
  have hi3 : i ≠ (3 : Fin n4Floorplan.numModules) := by rcases hi with rfl | rfl <;> decide
  rcases le_or_gt (yMod n4Floorplan z i) 4 with hle | hgt
  · have hzmem : z ∈ pairConstraintSet n4Floorplan i 3 := mem_pairConstraintSet_iff.mpr ⟨.B, by
      rw [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
        mem_boundaryXSet_iff, mem_boundaryYSet_iff, mem_boundaryXSet_iff, mem_boundaryYSet_iff]
      rcases hi with rfl | rfl
      · exact ⟨by simp [hy3]; linarith, ⟨by simp [hx1], by simp [hx1]⟩,
          ⟨hyi.1.le, by simp; linarith [hyi.2]⟩, ⟨by simp [hx3], by simp [hx3]; norm_num⟩,
          ⟨by simp [hy3], by simp [hy3]; norm_num⟩⟩
      · exact ⟨by simp [hy3]; linarith, ⟨by simp [hx2], by simp [hx2]; norm_num⟩,
          ⟨hyi.1.le, by simp; linarith [hyi.2]⟩, ⟨by simp [hx3], by simp [hx3]; norm_num⟩,
          ⟨by simp [hy3], by simp [hy3]; norm_num⟩⟩⟩
    rw [metricProjSet_eq_singleton_self_of_mem hzmem, mem_singleton_iff] at hc
    subst hc
    exact ⟨hy0, hy3, fun _ _ ↦ rfl, (min_eq_left hle).symm⟩
  · have hfeasB : pieceFeasible n4Floorplan i 3 .B := by simp; norm_num
    obtain ⟨k, hk, rfl, hmin⟩ := (mem_metricProjSet_pairConstraintSet_iff
      isWellPosed_n4Floorplan hi3 ⟨.B, hfeasB⟩).mp hc
    have hkB : k = .B := by
      cases k
      · exfalso; rcases hi with rfl | rfl <;> (simp at hk; norm_num at hk)
      · exfalso; rcases hi with rfl | rfl <;> (simp at hk; norm_num at hk)
      · rfl
      · exfalso; have hle := hmin .B hfeasB
        simp only [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def,
          hy3, n4Floorplan_dieHeight, n4Floorplan_height, Prod.fst_swap, Prod.snd_swap] at hle
        have hm : min (12 - (4 : ℝ)) (12 - 4 - 4) = 4 := by norm_num
        have hc8 : min (max (8 : ℝ) 0) (12 - 4) = 8 := by norm_num
        rw [max_eq_left hyi.1.le, min_eq_left (by linarith : yMod n4Floorplan z i ≤ 12 - 4),
          hc8, hm,
          max_eq_left (by linarith : 0 ≤ (yMod n4Floorplan z i + 8 - 4) / 2),
          max_eq_left (by linarith : 0 ≤ (8 + yMod n4Floorplan z i - 4) / 2),
          min_eq_right (by linarith : 4 ≤ (yMod n4Floorplan z i + 8 - 4) / 2),
          min_eq_right (by linarith : 4 ≤ (8 + yMod n4Floorplan z i - 4) / 2)] at hle
        split_ifs at hle <;> nlinarith [hyi.2]
    subst hkB
    have hyc : projPairY n4Floorplan i 3 .B z = (4, 8) := by
      simp only [projPairY_def, projGapPair_def, clampBox_def, hy3, n4Floorplan_dieHeight,
        n4Floorplan_height]
      rw [max_eq_left hyi.1.le, min_eq_left (by linarith : yMod n4Floorplan z i ≤ 12 - 4),
        show min (max (8 : ℝ) 0) (12 - 4) = 8 by norm_num,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
        max_eq_left (by linarith), min_eq_right (by norm_num; linarith)]
      norm_num
    refine ⟨?_, ?_, fun r hri ↦ ?_, ?_⟩
    · rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hy0]
    · rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h hi3.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hyc]
    · by_cases hr3 : r = 3
      · subst hr3
        rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h hi3.symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hyc, hy3]
      · rw [yMod_projPairPiece, ite_eq_right_iff.mpr (fun h ↦ absurd h hri),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hr3)]
    · rw [yMod_projPairPiece, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hyc, min_eq_right hgt.le]

private theorem convex_lt_right {a b u lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (ha : a < u) (hb : b < u) : (1 - lam) * a + lam * b < u := by
  rcases eq_or_lt_of_le hl0 with rfl | hpos
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr ha.le),
      mul_pos hpos (sub_pos.mpr hb)]

private theorem convex_gt_left {a b l lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (ha : l < a) (hb : l < b) : l < (1 - lam) * a + lam * b := by
  rcases eq_or_lt_of_le hl0 with rfl | hpos
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr ha.le),
      mul_pos hpos (sub_pos.mpr hb)]

/-- Single-step invariance of `n4TrapSet` under any pair `p : PairIdx n4Floorplan.numModules`
and any `λ ∈ [0, 1]`. -/
theorem n4_relaxedProjSet_subset_trapSet (p : PairIdx n4Floorplan.numModules) {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) {z : CoordSpace n4Floorplan.totalDim} (hz : z ∈ n4TrapSet) :
    relaxedProjSet (pairConstraintSet n4Floorplan p.1.1 p.1.2) lam z ⊆ n4TrapSet := by
  classical
  intro w hw; obtain ⟨c, hc, rfl⟩ := mem_relaxedProjSet_iff.mp hw
  obtain ⟨hx, hy0, hy3, hy10, hy18, hy20, hy28, hsum4, hsum12⟩ := mem_n4TrapSet_iff.mp hz
  obtain ⟨hx0, _, _, hx3⟩ := n4_trap_x_vals hx
  have hxc : ∀ r : Fin n4Floorplan.numModules,
      xMod n4Floorplan c r = (![0, 0, 0, 4] : Fin 4 → ℝ) r := by
    by_cases hp03 : p = ⟨(0, 3), by decide⟩
    · subst hp03
      have hzmem : z ∈ pairConstraintSet n4Floorplan 0 3 :=
        mem_pairConstraintSet_iff.mpr ⟨.L, by simp [hx0, hx3, hy0, hy3]; norm_num⟩
      rw [metricProjSet_eq_singleton_self_of_mem hzmem, mem_singleton_iff] at hc; exact hc ▸ hx
    · have hij : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have hfeasB : pieceFeasible n4Floorplan p.1.1 p.1.2 .B := by simp; norm_num
      obtain ⟨k, hk, rfl, -⟩ :=
        (mem_metricProjSet_pairConstraintSet_iff isWellPosed_n4Floorplan hij ⟨.B, hfeasB⟩).mp hc
      have hemp := n4_pairConstraintPiece_horizontal_empty p hp03
      have hmem := projPairPiece_mem_pairConstraintPiece isWellPosed_n4Floorplan hij hk z
      have hkBA : k = .B ∨ k = .A := by
        cases k
        · rw [hemp.1] at hmem; exact hmem.elim
        · rw [hemp.2] at hmem; exact hmem.elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hclamp_mem : ∀ r ∈ ([0, 1, 2, 3] : List (Fin n4Floorplan.numModules)),
          clampBox (n4Floorplan.dieWidth - n4Floorplan.width r) (xMod n4Floorplan z r) =
            xMod n4Floorplan z r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        simp [hx 0, hx 1, hx 2, hx 3, clampBox_def]; norm_num
      have hclamp : ∀ r : Fin n4Floorplan.numModules,
          clampBox (n4Floorplan.dieWidth - n4Floorplan.width r) (xMod n4Floorplan z r) =
            xMod n4Floorplan z r := fun r ↦ by
        fin_cases r <;> [exact hclamp_mem 0 (by simp); exact hclamp_mem 1 (by simp);
          exact hclamp_mem 2 (by simp); exact hclamp_mem 3 (by simp)]
      intro r; rw [xMod_projPairPiece]
      rcases hkBA with rfl | rfl
      · rw [projPairX_def]; dsimp only; rw [hclamp, hclamp]
        split_ifs with h1 h2; exacts [h1 ▸ hx _, h2 ▸ hx _, hx r]
      · rw [projPairX_def]; dsimp only; rw [hclamp, hclamp]
        split_ifs with h1 h2; exacts [h1 ▸ hx _, h2 ▸ hx _, hx r]
  have hx_combo : ∀ r : Fin n4Floorplan.numModules,
      xMod n4Floorplan (z + lam • (c - z)) r = (![0, 0, 0, 4] : Fin 4 → ℝ) r :=
    fun r ↦ by rw [xMod_affineCombo]; simp only [hx r, hxc r]; ring
  suffices hcy : c ∈ n4TrapSet by
    obtain ⟨-, hcy0, hcy3, hcy10, hcy18, hcy20, hcy28, hcsum4, hcsum12⟩ := mem_n4TrapSet_iff.mp hcy
    refine mem_n4TrapSet_iff.mpr ⟨hx_combo, ?_, ?_,
      by simpa [yMod_affineCombo] using convex_gt_left hlam.1 hlam.2 hy10 hcy10,
      by simpa [yMod_affineCombo] using convex_lt_right hlam.1 hlam.2 hy18 hcy18,
      by simpa [yMod_affineCombo] using convex_gt_left hlam.1 hlam.2 hy20 hcy20,
      by simpa [yMod_affineCombo] using convex_lt_right hlam.1 hlam.2 hy28 hcy28, ?_, ?_⟩
    · simp only [yMod_affineCombo, hy0, hcy0]; ring
    · simp only [yMod_affineCombo, hy3, hcy3]; ring
    · simp only [yMod_affineCombo]; linarith [convex_gt_left hlam.1 hlam.2 hsum4 hcsum4]
    · simp only [yMod_affineCombo]; linarith [convex_lt_right hlam.1 hlam.2 hsum12 hcsum12]
  have hp_mem := n4_all_pairs p; rw [n4LexOrder_def] at hp_mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hc0, hc3, hother, hcj⟩ := n4_proj_bottom_y (Or.inl rfl) hz hc
    have hc2 := hother 2 (by decide)
    refine mem_n4TrapSet_iff.mpr ⟨hxc, hc0, hc3, by linarith [le_max_left (yMod n4Floorplan z 1) 4],
      hcj ▸ max_lt hy18 (by norm_num), hc2 ▸ hy20, hc2 ▸ hy28,
      by linarith [le_max_left (yMod n4Floorplan z 1) 4], ?_⟩
    rw [hcj, hc2]; rcases le_total (yMod n4Floorplan z 1) 4 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · obtain ⟨hc0, hc3, hother, hcj⟩ := n4_proj_bottom_y (Or.inr rfl) hz hc
    have hc1 := hother 1 (by decide)
    refine mem_n4TrapSet_iff.mpr ⟨hxc, hc0, hc3, hc1 ▸ hy10, hc1 ▸ hy18,
      by linarith [le_max_left (yMod n4Floorplan z 2) 4], hcj ▸ max_lt hy28 (by norm_num),
      by linarith [le_max_left (yMod n4Floorplan z 2) 4], ?_⟩
    rw [hc1, hcj]; rcases le_total (yMod n4Floorplan z 2) 4 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · have hzmem : z ∈ pairConstraintSet n4Floorplan 0 3 :=
      mem_pairConstraintSet_iff.mpr ⟨.L, by simp [hx0, hx3, hy0, hy3]; norm_num⟩
    rw [metricProjSet_eq_singleton_self_of_mem hzmem, mem_singleton_iff] at hc; exact hc ▸ hz
  · obtain ⟨k, hk, rfl, -⟩ := (mem_metricProjSet_pairConstraintSet_iff
      isWellPosed_n4Floorplan (by decide) ⟨.B, by simp; norm_num⟩).mp hc
    have h01 : (0 : Fin n4Floorplan.numModules) ≠ 1 := by decide
    have h02 : (0 : Fin n4Floorplan.numModules) ≠ 2 := by decide
    have h31 : (3 : Fin n4Floorplan.numModules) ≠ 1 := by decide
    have h32 : (3 : Fin n4Floorplan.numModules) ≠ 2 := by decide
    have h21 : (2 : Fin n4Floorplan.numModules) ≠ 1 := by decide
    cases k
    · exfalso; simp at hk; norm_num at hk
    · exfalso; simp at hk; norm_num at hk
    · refine mem_n4TrapSet_iff.mpr ⟨hxc, ?_⟩
      simp only [yMod_projPairPiece, projPairY_def, projGapPair_def, clampBox_def,
        n4Floorplan_dieHeight, n4Floorplan_height, ite_eq_right_iff.mpr (absurd · h01),
        ite_eq_right_iff.mpr (absurd · h02), ite_eq_right_iff.mpr (absurd · h31),
        ite_eq_right_iff.mpr (absurd · h32), ite_eq_right_iff.mpr (absurd · h21), ↓reduceIte]
      rw [max_eq_left hy10.le, min_eq_left (by linarith : yMod n4Floorplan z 1 ≤ 12 - 4),
        max_eq_left hy20.le, min_eq_left (by linarith : yMod n4Floorplan z 2 ≤ 12 - 4)]
      split_ifs with hsep
      · exact ⟨hy0, hy3, hy10, hy18, hy20, hy28, hsum4, hsum12⟩
      · rw [max_eq_left (by linarith), min_eq_left (by norm_num; linarith)]
        exact ⟨hy0, hy3, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith⟩
    · refine mem_n4TrapSet_iff.mpr ⟨hxc, ?_⟩
      simp only [yMod_projPairPiece, projPairY_def, projGapPair_def, clampBox_def,
        n4Floorplan_dieHeight, n4Floorplan_height, Prod.fst_swap, Prod.snd_swap,
        ite_eq_right_iff.mpr (absurd · h01), ite_eq_right_iff.mpr (absurd · h02),
        ite_eq_right_iff.mpr (absurd · h31), ite_eq_right_iff.mpr (absurd · h32),
        ite_eq_right_iff.mpr (absurd · h21), ↓reduceIte]
      rw [max_eq_left hy10.le, min_eq_left (by linarith : yMod n4Floorplan z 1 ≤ 12 - 4),
        max_eq_left hy20.le, min_eq_left (by linarith : yMod n4Floorplan z 2 ≤ 12 - 4)]
      split_ifs with hsep
      · exact ⟨hy0, hy3, hy10, hy18, hy20, hy28, hsum4, hsum12⟩
      · rw [max_eq_left (by linarith), min_eq_left (by norm_num; linarith)]
        exact ⟨hy0, hy3, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith⟩
  · obtain ⟨hc0, hc3, hother, hci⟩ := n4_proj_top_y (Or.inl rfl) hz hc
    have hc2 := hother 2 (by decide)
    refine mem_n4TrapSet_iff.mpr ⟨hxc, hc0, hc3, hci ▸ lt_min hy10 (by norm_num),
      by linarith [min_le_left (yMod n4Floorplan z 1) 4], hc2 ▸ hy20, hc2 ▸ hy28, ?_,
      by linarith [min_le_left (yMod n4Floorplan z 1) 4]⟩
    rw [hci, hc2]; rcases le_total (yMod n4Floorplan z 1) 4 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · obtain ⟨hc0, hc3, hother, hci⟩ := n4_proj_top_y (Or.inr rfl) hz hc
    have hc1 := hother 1 (by decide)
    refine mem_n4TrapSet_iff.mpr ⟨hxc, hc0, hc3, hc1 ▸ hy10, hc1 ▸ hy18,
      hci ▸ lt_min hy20 (by norm_num), by linarith [min_le_left (yMod n4Floorplan z 2) 4], ?_,
      by linarith [min_le_left (yMod n4Floorplan z 2) 4]⟩
    rw [hc1, hci]; rcases le_total (yMod n4Floorplan z 2) 4 with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

/-- Scan-order and relaxation invariance for `n4`: for any relaxation sequence `lam : ℕ → ℝ` in
`[0, 1]` and any pair schedule `t : ℕ → PairIdx n4Floorplan.numModules`, every trajectory starting
in `{n4LHS, n4RHS}` stays in `n4TrapSet` at squared distance `≥ 32` from
`basicFeasibleSet n4Floorplan`. -/
theorem n4_traj_mem_trapSet {lam : ℕ → ℝ} (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1)
    (t : ℕ → PairIdx n4Floorplan.numModules) {z : ℕ → CoordSpace n4Floorplan.totalDim}
    (hz0 : z 0 = n4LHS ∨ z 0 = n4RHS)
    (htraj : IsSequentialMapTraj
      (fun p : PairIdx n4Floorplan.numModules ↦ pairConstraintSet n4Floorplan p.1.1 p.1.2)
      lam t z)
    (n : ℕ) :
    z n ∈ n4TrapSet ∧ ∀ z_feas ∈ basicFeasibleSet n4Floorplan, 32 ≤ dist (z n) z_feas ^ 2 := by
  have htrap : z n ∈ n4TrapSet := by
    induction n with
    | zero =>
      rcases hz0 with h | h <;> rw [h]
      · exact n4TrapSet_initial_and_dist_sq.1
      · exact n4TrapSet_initial_and_dist_sq.2.1
    | succ k ih =>
      exact n4_relaxedProjSet_subset_trapSet (t k) (hlam k) ih
        ((isSequentialMapTraj_iff.mp htraj) k)
  exact ⟨htrap, n4TrapSet_initial_and_dist_sq.2.2 (z n) htrap⟩

/-! ### Over-relaxation escape counterexample (`λ = 8 / 5`, `tcad.tex:492-493`) -/

/-- Periodic lexicographic scanning schedule repeating `n4LexOrder` every `6` steps. -/
def n4LexSchedule (n : ℕ) : PairIdx n4Floorplan.numModules :=
  n4LexOrder[n % 6]'(by simp [n4LexOrder_def]; omega)

theorem n4LexSchedule_def (n : ℕ) :
    n4LexSchedule n = n4LexOrder[n % 6]'(by simp [n4LexOrder_def]; omega) := by rfl

private theorem n4LexOrder_length : n4LexOrder.length = 6 := by
  rw [n4LexOrder_def]; rfl

/-- `n4LexSchedule` visits every pair in cyclic blocks of length `6`. -/
theorem n4LexSchedule_cyclic (k : ℕ) (j : Fin n4LexOrder.length) :
    n4LexSchedule (k * n4LexOrder.length + j.1) = n4LexOrder[j.1] := by
  have hj : j.1 < 6 := n4LexOrder_length ▸ j.2
  have hmul : k * n4LexOrder.length = 6 * k := by rw [n4LexOrder_length, mul_comm]
  have hmod : (k * n4LexOrder.length + j.1) % 6 = j.1 := by rw [hmul]; omega
  rw [n4LexSchedule_def]
  exact congrArg (fun idx : Fin n4LexOrder.length ↦ n4LexOrder[idx.1])
    (Fin.ext (a := ⟨(k * n4LexOrder.length + j.1) % 6, by rw [hmod]; exact j.2⟩)
      (b := j) hmod)

/-- Every module pair appears infinitely often in `n4LexSchedule` (`IsSweepOrder`). -/
theorem n4LexSchedule_isSweepOrder :
    IsSweepOrder n4LexOrder.length (fun n ↦ ⟨n % 6, by simp [n4LexOrder_def]; omega⟩) := by
  rw [isSweepOrder_iff]; intro k; ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  refine ⟨i, Fin.ext ?_⟩
  have hi : i.1 < 6 := n4LexOrder_length ▸ i.2
  have hmul : k * n4LexOrder.length = 6 * k := by rw [n4LexOrder_length, mul_comm]
  dsimp only; rw [hmul]; omega

private noncomputable def n4YState (y₀ y₁ y₂ y₃ : ℝ) : CoordSpace n4Floorplan.totalDim :=
  mkCoord ![0, 0, 0, 4] ![y₀, y₁, y₂, y₃]

@[simp] private theorem xMod_n4YState (y₀ y₁ y₂ y₃ : ℝ) (i : Fin n4Floorplan.numModules) :
    xMod n4Floorplan (n4YState y₀ y₁ y₂ y₃) i = (![0, 0, 0, 4] : Fin 4 → ℝ) (toFin4 i) :=
  xMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![y₀, y₁, y₂, y₃] i

@[simp] private theorem yMod_n4YState (y₀ y₁ y₂ y₃ : ℝ) (i : Fin n4Floorplan.numModules) :
    yMod n4Floorplan (n4YState y₀ y₁ y₂ y₃) i = (![y₀, y₁, y₂, y₃] : Fin 4 → ℝ) (toFin4 i) :=
  yMod_mkCoord n4Floorplan ![0, 0, 0, 4] ![y₀, y₁, y₂, y₃] i

private theorem n4YState_combo (lam a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    n4YState a₀ a₁ a₂ a₃ + lam • (n4YState b₀ b₁ b₂ b₃ - n4YState a₀ a₁ a₂ a₃) =
      n4YState ((1 - lam) * a₀ + lam * b₀) ((1 - lam) * a₁ + lam * b₁)
        ((1 - lam) * a₂ + lam * b₂) ((1 - lam) * a₃ + lam * b₃) := by
  refine n4_coord_ext ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    xMod_affineCombo, yMod_affineCombo, xMod_n4YState, yMod_n4YState, toFin4_zero, toFin4_one,
    toFin4_two, toFin4_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, and_true]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem n4_unique_BA {i j : Fin n4Floorplan.numModules} (hij : i < j)
    (hp : (i, j) ≠ (0, 3)) {k₀ : RelPos} (hk₀ : k₀ = .B ∨ k₀ = .A)
    {y₀ y₁ y₂ y₃ c₀ c₁ c₂ c₃ : ℝ}
    (hc : projPairPiece n4Floorplan i j k₀ (n4YState y₀ y₁ y₂ y₃) = n4YState c₀ c₁ c₂ c₃)
    (herr : pairPieceErrSq n4Floorplan i j k₀ (n4YState y₀ y₁ y₂ y₃) <
      pairPieceErrSq n4Floorplan i j (if k₀ = .B then .A else .B) (n4YState y₀ y₁ y₂ y₃)) :
    metricProjSet (pairConstraintSet n4Floorplan i j) (n4YState y₀ y₁ y₂ y₃) =
      {n4YState c₀ c₁ c₂ c₃} := by
  classical
  have hfeas₀ : pieceFeasible n4Floorplan i j k₀ := by
    rcases hk₀ with rfl | rfl <;> simp <;> norm_num
  have hemp := n4_pairConstraintPiece_horizontal_empty ⟨(i, j), hij⟩
    (fun h ↦ hp (by simpa using congrArg Subtype.val h))
  refine unique_metricProjSet_pairConstraintSet isWellPosed_n4Floorplan (ne_of_lt hij)
    hfeas₀ hc fun k' hk' hfeas' ↦ ?_
  cases k'
  · have hm := projPairPiece_mem_pairConstraintPiece isWellPosed_n4Floorplan (ne_of_lt hij) hfeas'
      (n4YState y₀ y₁ y₂ y₃)
    rw [hemp.1] at hm; exact hm.elim
  · have hm := projPairPiece_mem_pairConstraintPiece isWellPosed_n4Floorplan (ne_of_lt hij) hfeas'
      (n4YState y₀ y₁ y₂ y₃)
    rw [hemp.2] at hm; exact hm.elim
  · rcases hk₀ with rfl | rfl
    · exact absurd rfl hk'
    · exact herr
  · rcases hk₀ with rfl | rfl
    · exact herr
    · exact absurd rfl hk'

private theorem n4_relaxed_step_BA {i j : Fin n4Floorplan.numModules} (hij : i < j)
    (hp : (i, j) ≠ (0, 3)) {k₀ : RelPos} (hk₀ : k₀ = .B ∨ k₀ = .A)
    {y₀ y₁ y₂ y₃ c₀ c₁ c₂ c₃ : ℝ}
    (hc : projPairPiece n4Floorplan i j k₀ (n4YState y₀ y₁ y₂ y₃) = n4YState c₀ c₁ c₂ c₃)
    (herr : pairPieceErrSq n4Floorplan i j k₀ (n4YState y₀ y₁ y₂ y₃) <
      pairPieceErrSq n4Floorplan i j (if k₀ = .B then .A else .B) (n4YState y₀ y₁ y₂ y₃)) :
    relaxedProjSet (pairConstraintSet n4Floorplan i j) (8 / 5) (n4YState y₀ y₁ y₂ y₃) =
      {n4YState ((1 - 8 / 5) * y₀ + 8 / 5 * c₀) ((1 - 8 / 5) * y₁ + 8 / 5 * c₁)
        ((1 - 8 / 5) * y₂ + 8 / 5 * c₂) ((1 - 8 / 5) * y₃ + 8 / 5 * c₃)} := by
  rw [relaxedProjSet_of_singleton (n4_unique_BA hij hp hk₀ hc herr), n4YState_combo]

private theorem n4_relaxed_fixed {i j : Fin n4Floorplan.numModules} {lam : ℝ}
    {y₀ y₁ y₂ y₃ : ℝ} (hz : n4YState y₀ y₁ y₂ y₃ ∈ pairConstraintSet n4Floorplan i j) :
    relaxedProjSet (pairConstraintSet n4Floorplan i j) lam (n4YState y₀ y₁ y₂ y₃) =
      {n4YState y₀ y₁ y₂ y₃} := by
  rw [relaxedProjSet_of_singleton (metricProjSet_eq_singleton_self_of_mem hz),
    sub_self, smul_zero, add_zero]

private noncomputable def n4EscA0 : ℝ := 447206 / 390625
private noncomputable def n4EscB0 : ℝ := 38772 / 390625
private noncomputable def n4EscC0 : ℝ := 258528 / 1953125

private noncomputable def n4EscapePrefix : List (CoordSpace n4Floorplan.totalDim) :=
  [ n4LHS
  , n4YState 0 (26 / 5) 4 8
  , n4YState 0 (26 / 5) 4 8
  , n4YState 0 (26 / 5) 4 8
  , n4YState 0 (186 / 25) (44 / 25) 8
  , n4YState 0 (242 / 125) (44 / 25) 8
  , n4YState 0 (242 / 125) (44 / 25) 8
  , n4YState 0 (3274 / 625) (44 / 25) 8
  , n4YState 0 (3274 / 625) (668 / 125) 8
  , n4YState 0 (3274 / 625) (668 / 125) 8
  , n4YState 0 (6634 / 3125) (26436 / 3125) 8
  , n4YState 0 (6634 / 3125) (26436 / 3125) 8
  , n4YState 0 (6634 / 3125) (120692 / 15625) (8 / 5)
  , n4YState 0 (80098 / 15625) (120692 / 15625) (8 / 5)
  , n4YState 0 (80098 / 15625) (120692 / 15625) (8 / 5)
  , n4YState 0 (80098 / 15625) (120692 / 15625) (8 / 5)
  , n4YState 0 (259706 / 78125) (637924 / 78125) (8 / 5)
  , n4YState 0 (2009706 / 390625) (637924 / 78125) (-86176 / 390625) ]

private theorem n4EscapePrefix_length : n4EscapePrefix.length = 18 := rfl

private noncomputable def n4EscapeTraj (n : ℕ) : CoordSpace n4Floorplan.totalDim :=
  if h : n < 18 then
    n4EscapePrefix[n]'(by rw [n4EscapePrefix_length]; exact h)
  else
    let m := (n - 18) / 6
    let a := (9 / 25 : ℝ) ^ m * n4EscA0
    let b := (9 / 25 : ℝ) ^ m * n4EscB0
    let c := (9 / 25 : ℝ) ^ m * n4EscC0
    match (n - 18) % 6 with
    | 4 => n4YState 0 (4 - 3 / 5 * a) (8 + 3 / 5 * b) c
    | 5 => n4YState 0 (4 + 9 / 25 * a) (8 + 3 / 5 * b) (-(3 / 5) * c)
    | _ => n4YState 0 (4 + a) (8 - b) c

private theorem n4_concrete_proj_B {i j : Fin n4Floorplan.numModules} (hij : i < j)
    (hp : (i, j) ≠ (0, 3)) {y₀ y₁ y₂ y₃ c₀ c₁ c₂ c₃ w₀ w₁ w₂ w₃ : ℝ}
    (hc : projPairPiece n4Floorplan i j .B (n4YState y₀ y₁ y₂ y₃) = n4YState c₀ c₁ c₂ c₃)
    (herr : pairPieceErrSq n4Floorplan i j .B (n4YState y₀ y₁ y₂ y₃) <
      pairPieceErrSq n4Floorplan i j .A (n4YState y₀ y₁ y₂ y₃))
    (h0 : (1 - 8 / 5) * y₀ + 8 / 5 * c₀ = w₀) (h1 : (1 - 8 / 5) * y₁ + 8 / 5 * c₁ = w₁)
    (h2 : (1 - 8 / 5) * y₂ + 8 / 5 * c₂ = w₂) (h3 : (1 - 8 / 5) * y₃ + 8 / 5 * c₃ = w₃) :
    relaxedProjSet (pairConstraintSet n4Floorplan i j) (8 / 5) (n4YState y₀ y₁ y₂ y₃) =
      {n4YState w₀ w₁ w₂ w₃} := by
  rw [n4_relaxed_step_BA hij hp (Or.inl rfl) hc herr, h0, h1, h2, h3]

private theorem n4_concrete_proj_A {i j : Fin n4Floorplan.numModules} (hij : i < j)
    (hp : (i, j) ≠ (0, 3)) {y₀ y₁ y₂ y₃ c₀ c₁ c₂ c₃ w₀ w₁ w₂ w₃ : ℝ}
    (hc : projPairPiece n4Floorplan i j .A (n4YState y₀ y₁ y₂ y₃) = n4YState c₀ c₁ c₂ c₃)
    (herr : pairPieceErrSq n4Floorplan i j .A (n4YState y₀ y₁ y₂ y₃) <
      pairPieceErrSq n4Floorplan i j .B (n4YState y₀ y₁ y₂ y₃))
    (h0 : (1 - 8 / 5) * y₀ + 8 / 5 * c₀ = w₀) (h1 : (1 - 8 / 5) * y₁ + 8 / 5 * c₁ = w₁)
    (h2 : (1 - 8 / 5) * y₂ + 8 / 5 * c₂ = w₂) (h3 : (1 - 8 / 5) * y₃ + 8 / 5 * c₃ = w₃) :
    relaxedProjSet (pairConstraintSet n4Floorplan i j) (8 / 5) (n4YState y₀ y₁ y₂ y₃) =
      {n4YState w₀ w₁ w₂ w₃} := by
  rw [n4_relaxed_step_BA hij hp (Or.inr rfl) hc herr, h0, h1, h2, h3]

private theorem n4_yState_ext {y₀ y₁ y₂ y₃ c₀ c₁ c₂ c₃ : ℝ}
    (h0 : y₀ = c₀) (h1 : y₁ = c₁) (h2 : y₂ = c₂) (h3 : y₃ = c₃) :
    n4YState y₀ y₁ y₂ y₃ = n4YState c₀ c₁ c₂ c₃ := by
  subst h0 h1 h2 h3; rfl

private theorem n4_sweep_prefix_steps (n : ℕ) (hn : n < 18) :
    relaxedProjSet
        (pairConstraintSet n4Floorplan (n4LexSchedule n).1.1 (n4LexSchedule n).1.2)
        (8 / 5) (n4EscapeTraj n) =
      {n4EscapeTraj (n + 1)} := by
  have h18 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases h18 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [n4EscapeTraj, n4LexSchedule_def, n4LexOrder_def];
      dsimp only [n4EscapePrefix, n4EscA0, n4EscB0, n4EscC0])
  · change relaxedProjSet (pairConstraintSet n4Floorplan 0 1) (8 / 5) (n4YState 0 2 4 8) =
      {n4YState 0 (26 / 5) 4 8}
    refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 4) (c₂ := 4) (c₃ := 8)
      ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.B, by simp; norm_num⟩)
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩)
  · refine n4_concrete_proj_A (by decide) (by decide) (c₀ := 0) (c₁ := 33 / 5) (c₂ := 13 / 5)
      (c₃ := 8) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 4) (c₂ := 44 / 25)
      (c₃ := 8) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.B, by simp; norm_num⟩)
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 4) (c₂ := 44 / 25)
      (c₃ := 8) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 3274 / 625) (c₂ := 4)
      (c₃ := 8) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩)
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 2057 / 625)
      (c₂ := 4557 / 625) (c₃ := 8) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.B, by simp; norm_num⟩)
  · refine n4_concrete_proj_A (by decide) (by decide) (c₀ := 0) (c₁ := 6634 / 3125) (c₂ := 8)
      (c₃ := 4) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 4)
      (c₂ := 120692 / 15625) (c₃ := 8 / 5) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.B, by simp; norm_num⟩)
  · exact n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.L, by simp; norm_num⟩)
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 4) (c₂ := 8)
      (c₃ := 8 / 5) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · refine n4_concrete_proj_A (by decide) (by decide) (c₀ := 0) (c₁ := 348603 / 78125)
      (c₂ := 637924 / 78125) (c₃ := 36103 / 78125) ?_ ?_ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
    · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
      norm_num
  · rw [dite_eq_left (by decide), dite_eq_right (by decide)]
    have hstep : relaxedProjSet (pairConstraintSet n4Floorplan 2 3) (8 / 5)
        (n4YState 0 (2009706 / 390625) (637924 / 78125) (-86176 / 390625)) =
        {n4YState 0 (2009706 / 390625) (3086228 / 390625) (258528 / 1953125)} := by
      refine n4_concrete_proj_A (by decide) (by decide) (c₀ := 0) (c₁ := 2009706 / 390625)
        (c₂ := 8) (c₃ := 0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · refine n4_coord_ext ?_; simp [projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
        norm_num
      · simp [pairPieceErrSq_def, projPairX_def, projPairY_def, projGapPair_def, clampBox_def]
        norm_num
    change relaxedProjSet (pairConstraintSet n4Floorplan 2 3) (8 / 5)
        (n4YState 0 (2009706 / 390625) (637924 / 78125) (-86176 / 390625)) =
      {n4YState 0 (4 + (9 / 25 : ℝ) ^ ((17 + 1 - 18) / 6) * (447206 / 390625))
        (8 - (9 / 25 : ℝ) ^ ((17 + 1 - 18) / 6) * (38772 / 390625))
        ((9 / 25 : ℝ) ^ ((17 + 1 - 18) / 6) * (258528 / 1953125))}
    rw [hstep]; congr 1; exact n4_yState_ext rfl (by norm_num) (by norm_num) (by norm_num)

private theorem n4_sweep_contract_steps {a b c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 3 / 2) (hb0 : 0 ≤ b)
    (hb : b ≤ a) (hc0 : 0 ≤ c) (hc : c ≤ 3 / 5 * a) :
    relaxedProjSet (pairConstraintSet n4Floorplan 0 1) (8 / 5) (n4YState 0 (4 + a) (8 - b) c) =
      {n4YState 0 (4 + a) (8 - b) c} ∧
    relaxedProjSet (pairConstraintSet n4Floorplan 0 2) (8 / 5) (n4YState 0 (4 + a) (8 - b) c) =
      {n4YState 0 (4 + a) (8 - b) c} ∧
    relaxedProjSet (pairConstraintSet n4Floorplan 0 3) (8 / 5) (n4YState 0 (4 + a) (8 - b) c) =
      {n4YState 0 (4 + a) (8 - b) c} ∧
    relaxedProjSet (pairConstraintSet n4Floorplan 1 2) (8 / 5) (n4YState 0 (4 + a) (8 - b) c) =
      {n4YState 0 (4 - 3 / 5 * a) (8 + 3 / 5 * b) c} ∧
    relaxedProjSet (pairConstraintSet n4Floorplan 1 3) (8 / 5)
        (n4YState 0 (4 - 3 / 5 * a) (8 + 3 / 5 * b) c) =
      {n4YState 0 (4 + 9 / 25 * a) (8 + 3 / 5 * b) (-(3 / 5) * c)} ∧
    relaxedProjSet (pairConstraintSet n4Floorplan 2 3) (8 / 5)
        (n4YState 0 (4 + 9 / 25 * a) (8 + 3 / 5 * b) (-(3 / 5) * c)) =
      {n4YState 0 (4 + 9 / 25 * a) (8 - 9 / 25 * b) (9 / 25 * c)} := by
  have hg12B : projGapPair 8 8 4 (4 + a) (8 - b) = (4, 8) := by
    rcases le_or_gt (clampBox 8 (4 + a) + 4) (clampBox 8 (8 - b)) with hle | hgt
    · rw [clampBox_eq_self (by linarith) (by linarith),
        clampBox_eq_self (by linarith) (by linarith)] at hle
      rw [projGapPair_eq_of_le (by
          rw [clampBox_eq_self (by linarith) (by linarith),
            clampBox_eq_self (by linarith) (by linarith)]; exact hle),
        clampBox_eq_self (by linarith) (by linarith),
        clampBox_eq_self (by linarith) (by linarith)]
      ext <;> dsimp only <;> linarith
    · rw [projGapPair_eq_of_gt hgt, show min (8 : ℝ) (8 - 4) = 4 by norm_num,
        clampBox_eq_top (by norm_num) (by linarith)]
      norm_num
  have hg12A : projGapPair 8 8 4 (8 - b) (4 + a) = (4, 8) := by
    have hgt : clampBox 8 (4 + a) < clampBox 8 (8 - b) + 4 := by
      rw [clampBox_eq_self (by linarith) (by linarith),
        clampBox_eq_self (by linarith) (by linarith)]
      linarith
    rw [projGapPair_eq_of_gt hgt, show min (8 : ℝ) (8 - 4) = 4 by norm_num,
      clampBox_eq_top (by norm_num) (by linarith)]
    norm_num
  have hg13A : projGapPair 8 8 4 c (4 - 3 / 5 * a) = (0, 4) := by
    rcases le_or_gt (clampBox 8 c + 4) (clampBox 8 (4 - 3 / 5 * a)) with hle | hgt
    · rw [clampBox_eq_self hc0 (by linarith),
        clampBox_eq_self (by linarith) (by linarith)] at hle
      rw [projGapPair_eq_of_le (by
          rw [clampBox_eq_self hc0 (by linarith),
            clampBox_eq_self (by linarith) (by linarith)]; exact hle),
        clampBox_eq_self hc0 (by linarith), clampBox_eq_self (by linarith) (by linarith)]
      ext <;> dsimp only <;> linarith
    · rw [projGapPair_eq_of_gt hgt, show min (8 : ℝ) (8 - 4) = 4 by norm_num,
        clampBox_eq_zero (by norm_num) (by linarith)]
      norm_num
  have hg13B : projGapPair 8 8 4 (4 - 3 / 5 * a) c = (0, 4) := by
    have hgt : clampBox 8 c < clampBox 8 (4 - 3 / 5 * a) + 4 := by
      rw [clampBox_eq_self (z := 4 - 3 / 5 * a) (by linarith) (by linarith),
        clampBox_eq_self (z := c) hc0 (by linarith)]
      linarith
    rw [projGapPair_eq_of_gt hgt, show min (8 : ℝ) (8 - 4) = 4 by norm_num,
      clampBox_eq_zero (by norm_num) (by linarith)]
    norm_num
  have hg23A : projGapPair 8 8 4 (-(3 / 5) * c) (8 + 3 / 5 * b) = (0, 8) := by
    have hle : clampBox 8 (-(3 / 5) * c) + 4 ≤ clampBox 8 (8 + 3 / 5 * b) := by
      rw [clampBox_eq_zero (by norm_num) (by linarith),
        clampBox_eq_top (by norm_num) (by linarith)]
      norm_num
    rw [projGapPair_eq_of_le hle, clampBox_eq_zero (by norm_num) (by linarith),
      clampBox_eq_top (by norm_num) (by linarith)]
  have hg23B : projGapPair 8 8 4 (8 + 3 / 5 * b) (-(3 / 5) * c) =
      (2 + 3 / 10 * (b - c), 6 + 3 / 10 * (b - c)) := by
    have hgt : clampBox 8 (-(3 / 5) * c) < clampBox 8 (8 + 3 / 5 * b) + 4 := by
      rw [clampBox_eq_top (z := 8 + 3 / 5 * b) (by norm_num) (by linarith),
        clampBox_eq_zero (z := -(3 / 5) * c) (by norm_num) (by linarith)]
      norm_num
    rw [projGapPair_eq_of_gt hgt, show min (8 : ℝ) (8 - 4) = 4 by norm_num,
      clampBox_eq_self (by linarith) (by linarith)]
    ext <;> dsimp only <;> ring
  have h12_4 : (12 : ℝ) - 4 = 8 := by norm_num
  have h8_8 : (8 : ℝ) - 8 = 0 := by norm_num
  have h8_6 : (8 : ℝ) - 6 = 2 := by norm_num
  have h8_4 : (8 : ℝ) - 4 = 4 := by norm_num
  refine ⟨n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.B, by
        simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
          mem_boundaryXSet_iff, mem_boundaryYSet_iff, n4Floorplan_dieWidth, n4Floorplan_dieHeight,
          n4Floorplan_width, n4Floorplan_height, xMod_n4YState, yMod_n4YState, toFin4_zero,
          toFin4_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        repeat' apply And.intro
        all_goals linarith⟩),
    n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.B, by
        simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
          mem_boundaryXSet_iff, mem_boundaryYSet_iff, n4Floorplan_dieWidth, n4Floorplan_dieHeight,
          n4Floorplan_width, n4Floorplan_height, xMod_n4YState, yMod_n4YState, toFin4_zero,
          toFin4_two, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        repeat' apply And.intro
        all_goals linarith⟩),
    n4_relaxed_fixed (mem_pairConstraintSet_iff.mpr ⟨.L, by
        simp only [mem_pairConstraintPiece_iff, mem_nonOverlapRelSet_iff, mem_pairBoundarySet_iff,
          mem_boundaryXSet_iff, mem_boundaryYSet_iff, n4Floorplan_dieWidth, n4Floorplan_dieHeight,
          n4Floorplan_width, n4Floorplan_height, xMod_n4YState, yMod_n4YState, toFin4_zero,
          toFin4_three, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons]
        repeat' apply And.intro
        all_goals linarith⟩),
    ?_, ?_, ?_⟩
  · refine n4_concrete_proj_B (by decide) (by decide) (c₀ := 0) (c₁ := 4) (c₂ := 8) (c₃ := c)
      ?_ ?_ (by ring) (by ring) (by ring) (by ring)
    · refine n4_coord_ext ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        xMod_projPairPiece, yMod_projPairPiece, projPairX_def, projPairY_def,
        n4Floorplan_dieWidth, n4Floorplan_dieHeight, n4Floorplan_width, n4Floorplan_height,
        xMod_n4YState, yMod_n4YState, toFin4_zero, toFin4_one, toFin4_two, toFin4_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, h12_4, h8_8, h8_6, hg12B]
      simp only [clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 0),
        clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp only [pairPieceErrSq_def, projPairX_def, projPairY_def, n4Floorplan_dieWidth,
        n4Floorplan_dieHeight, n4Floorplan_width, n4Floorplan_height, xMod_n4YState, yMod_n4YState,
        toFin4_one, toFin4_two, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons, Prod.fst_swap, Prod.snd_swap, h12_4, h8_8, h8_6,
        clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 0),
        clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2), hg12B, hg12A]
      nlinarith
  · refine n4_concrete_proj_A (by decide) (by decide) (c₀ := 0) (c₁ := 4)
      (c₂ := 8 + 3 / 5 * b) (c₃ := 0) ?_ ?_ (by ring) (by ring) (by ring) (by ring)
    · refine n4_coord_ext ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        xMod_projPairPiece, yMod_projPairPiece, projPairX_def, projPairY_def,
        n4Floorplan_dieWidth, n4Floorplan_dieHeight, n4Floorplan_width, n4Floorplan_height,
        xMod_n4YState, yMod_n4YState, toFin4_zero, toFin4_one, toFin4_two, toFin4_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Prod.fst_swap, Prod.snd_swap, h12_4, h8_8, h8_4,
        hg13A]
      simp only [clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 0),
        clampBox_eq_top (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 4)]
      norm_num
    · simp only [pairPieceErrSq_def, projPairX_def, projPairY_def, n4Floorplan_dieWidth,
        n4Floorplan_dieHeight, n4Floorplan_width, n4Floorplan_height, xMod_n4YState, yMod_n4YState,
        toFin4_one, toFin4_three, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons, Prod.fst_swap, Prod.snd_swap, h12_4, h8_8, h8_4,
        clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 0),
        clampBox_eq_top (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 4), hg13A, hg13B]
      nlinarith
  · refine n4_concrete_proj_A (by decide) (by decide) (c₀ := 0) (c₁ := 4 + 9 / 25 * a)
      (c₂ := 8) (c₃ := 0) ?_ ?_ (by ring) (by ring) (by ring) (by ring)
    · refine n4_coord_ext ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        xMod_projPairPiece, yMod_projPairPiece, projPairX_def, projPairY_def,
        n4Floorplan_dieWidth, n4Floorplan_dieHeight, n4Floorplan_width, n4Floorplan_height,
        xMod_n4YState, yMod_n4YState, toFin4_zero, toFin4_one, toFin4_two, toFin4_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Prod.fst_swap, Prod.snd_swap, h12_4, h8_6, h8_4,
        hg23A]
      simp only [clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2),
        clampBox_eq_top (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 4)]
      norm_num
    · simp only [pairPieceErrSq_def, projPairX_def, projPairY_def, n4Floorplan_dieWidth,
        n4Floorplan_dieHeight, n4Floorplan_width, n4Floorplan_height, xMod_n4YState, yMod_n4YState,
        toFin4_two, toFin4_three, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, Prod.fst_swap, Prod.snd_swap, h12_4, h8_6, h8_4,
        clampBox_eq_self (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2),
        clampBox_eq_top (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 4), hg23A, hg23B]
      nlinarith

private theorem n4_lex85_step_eq_singleton (n : ℕ) :
    relaxedProjSet
        (pairConstraintSet n4Floorplan (n4LexSchedule n).1.1 (n4LexSchedule n).1.2)
        (8 / 5) (n4EscapeTraj n) =
      {n4EscapeTraj (n + 1)} := by
  rcases lt_or_ge n 18 with hn | hn
  · exact n4_sweep_prefix_steps n hn
  · set m := (n - 18) / 6
    set r := (n - 18) % 6
    have hm_pow_nn : 0 ≤ (9 / 25 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have hm_pow_le : (9 / 25 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set a := (9 / 25 : ℝ) ^ m * n4EscA0
    set b := (9 / 25 : ℝ) ^ m * n4EscB0
    set c := (9 / 25 : ℝ) ^ m * n4EscC0
    have ha0 : 0 ≤ a := mul_nonneg hm_pow_nn (by norm_num [n4EscA0])
    have ha : a ≤ 3 / 2 := by
      have : n4EscA0 ≤ 3 / 2 := by norm_num [n4EscA0]
      nlinarith
    have hb0 : 0 ≤ b := mul_nonneg hm_pow_nn (by norm_num [n4EscB0])
    have hb : b ≤ a := by
      have : n4EscB0 ≤ n4EscA0 := by norm_num [n4EscA0, n4EscB0]
      exact mul_le_mul_of_nonneg_left this hm_pow_nn
    have hc0 : 0 ≤ c := mul_nonneg hm_pow_nn (by norm_num [n4EscC0])
    have hc : c ≤ 3 / 5 * a := by
      have : n4EscC0 ≤ 3 / 5 * n4EscA0 := by norm_num [n4EscA0, n4EscC0]
      have hmul := mul_le_mul_of_nonneg_left this hm_pow_nn
      linarith
    obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := n4_sweep_contract_steps ha0 ha hb0 hb hc0 hc
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    have hnot : ¬(n < 18) := by omega
    have hnot1 : ¬(n + 1 < 18) := by omega
    have hm0 : (n - 18) / 6 = m := rfl
    simp only [n4LexSchedule_def, n4LexOrder_def]
    rw [n4EscapeTraj, n4EscapeTraj, dite_eq_right hnot, dite_eq_right hnot1]
    rcases hr6 with h | h | h | h | h | h
    · have hdiv : n % 6 = 0 := by omega
      have hr0 : (n - 18) % 6 = 0 := h
      have hm1 : (n + 1 - 18) / 6 = m := by omega
      have hr1 : (n + 1 - 18) % 6 = 1 := by omega
      simp only [hdiv, List.getElem_cons_zero, hr0, hr1, hm0, hm1]
      simpa only [a, b, c] using hs0
    · have hdiv : n % 6 = 1 := by omega
      have hr0 : (n - 18) % 6 = 1 := h
      have hm1 : (n + 1 - 18) / 6 = m := by omega
      have hr1 : (n + 1 - 18) % 6 = 2 := by omega
      simp only [hdiv, List.getElem_cons_succ, List.getElem_cons_zero, hr0, hr1, hm0, hm1]
      simpa only [a, b, c] using hs1
    · have hdiv : n % 6 = 2 := by omega
      have hr0 : (n - 18) % 6 = 2 := h
      have hm1 : (n + 1 - 18) / 6 = m := by omega
      have hr1 : (n + 1 - 18) % 6 = 3 := by omega
      simp only [hdiv, List.getElem_cons_succ, List.getElem_cons_zero, hr0, hr1, hm0, hm1]
      simpa only [a, b, c] using hs2
    · have hdiv : n % 6 = 3 := by omega
      have hr0 : (n - 18) % 6 = 3 := h
      have hm1 : (n + 1 - 18) / 6 = m := by omega
      have hr1 : (n + 1 - 18) % 6 = 4 := by omega
      simp only [hdiv, List.getElem_cons_succ, List.getElem_cons_zero, hr0, hr1, hm0, hm1]
      simpa only [a, b, c] using hs3
    · have hdiv : n % 6 = 4 := by omega
      have hr0 : (n - 18) % 6 = 4 := h
      have hm1 : (n + 1 - 18) / 6 = m := by omega
      have hr1 : (n + 1 - 18) % 6 = 5 := by omega
      simp only [hdiv, List.getElem_cons_succ, List.getElem_cons_zero, hr0, hr1, hm0, hm1]
      simpa only [a, b, c] using hs4
    · have hdiv : n % 6 = 5 := by omega
      have hr0 : (n - 18) % 6 = 5 := h
      have hm1 : (n + 1 - 18) / 6 = m + 1 := by omega
      have hr1 : (n + 1 - 18) % 6 = 0 := by omega
      simp only [hdiv, List.getElem_cons_succ, List.getElem_cons_zero, hr0, hr1, hm0, hm1]
      rw [hs5]; congr 1
      refine n4_yState_ext rfl ?_ ?_ ?_ <;> (simp only [a, b, c, pow_succ']; ring)

private theorem n4EscapeTraj_tendsto : Tendsto n4EscapeTraj atTop (𝓝 n4Feasible) := by
  have hpow : Tendsto (fun m : ℕ ↦ (9 / 25 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hpow (ε / 4) (by linarith)
  refine ⟨18 + 6 * M, fun n hn ↦ ?_⟩
  have hnot : ¬(n < 18) := by omega
  set m := (n - 18) / 6
  have hm0 : (n - 18) / 6 = m := rfl
  have hm_ge : M ≤ m := by omega
  have hm_norm : (9 / 25 : ℝ) ^ m < ε / 4 := by
    have h1 := hM m hm_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) m)] at h1
  have hdist_le : dist (n4EscapeTraj n) n4Feasible ≤ 3 * (9 / 25 : ℝ) ^ m := by
    have hnn : 0 ≤ (9 / 25 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have hsq : dist (n4EscapeTraj n) n4Feasible ^ 2 ≤ (3 * (9 / 25 : ℝ) ^ m) ^ 2 := by
      rw [dist_sq_eq_sum]
      have hio : ∀ g : Fin n4Floorplan.numIO → ℝ, (∑ p, g p) = 0 :=
        fun _ ↦ Finset.sum_eq_zero fun p _ ↦ Fin.elim0 p
      have hs4 : ∀ f : Fin n4Floorplan.numModules → ℝ,
          (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := fun f ↦ Fin.sum_univ_four f
      rw [hio, hio, hs4, hs4]
      change _ ≤ _
      have hr_cases : (n - 18) % 6 = 0 ∨ (n - 18) % 6 = 1 ∨ (n - 18) % 6 = 2 ∨
          (n - 18) % 6 = 3 ∨ (n - 18) % 6 = 4 ∨ (n - 18) % 6 = 5 := by omega
      have hrA0 : 0 ≤ (9 / 25 : ℝ) ^ m * n4EscA0 := mul_nonneg hnn (by norm_num [n4EscA0])
      have hrA : (9 / 25 : ℝ) ^ m * n4EscA0 ≤ 6 / 5 * (9 / 25 : ℝ) ^ m := by
        have : n4EscA0 ≤ 6 / 5 := by norm_num [n4EscA0]
        nlinarith
      have hrB0 : 0 ≤ (9 / 25 : ℝ) ^ m * n4EscB0 := mul_nonneg hnn (by norm_num [n4EscB0])
      have hrB : (9 / 25 : ℝ) ^ m * n4EscB0 ≤ 1 / 5 * (9 / 25 : ℝ) ^ m := by
        have : n4EscB0 ≤ 1 / 5 := by norm_num [n4EscB0]
        nlinarith
      have hrC0 : 0 ≤ (9 / 25 : ℝ) ^ m * n4EscC0 := mul_nonneg hnn (by norm_num [n4EscC0])
      have hrC : (9 / 25 : ℝ) ^ m * n4EscC0 ≤ 1 / 5 * (9 / 25 : ℝ) ^ m := by
        have : n4EscC0 ≤ 1 / 5 := by norm_num [n4EscC0]
        nlinarith
      rcases hr_cases with h | h | h | h | h | h <;>
        (simp only [n4EscapeTraj, dite_eq_right hnot, h, hm0];
          rw [show n4Feasible = n4YState 0 4 8 0 by rw [n4Feasible_def]; rfl];
          simp only [xMod_n4YState, yMod_n4YState, toFin4_zero, toFin4_one, toFin4_two,
            toFin4_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
          nlinarith [sq_nonneg ((9 / 25 : ℝ) ^ m)])
    nlinarith [dist_nonneg (x := n4EscapeTraj n) (y := n4Feasible)]
  linarith

/-- Disproof of the unrestricted arbitrary-`λ` claim in `tcad.tex:492-493`:
for the standing parameter `λ = 8 / 5 ∈ (0, 2)` and lexicographic scanning schedule
`n4LexSchedule` starting from `n4LHS`, a trajectory `z` exists, is uniquely determined, exits
`n4TrapSet` after sweep 0 (`z 6`), reverses the vertical ordering of module `3` below `1` and `2`
at sweep 1 (`z 12`, breaking the claimed invariance of `1-2-4` and `1-3-4`), and converges to
`n4Feasible ∈ basicFeasibleSet n4Floorplan`. -/
theorem n4_overrelax_lex_escapes_and_converges :
    (8 / 5 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧
      (∃ z : ℕ → CoordSpace n4Floorplan.totalDim, z 0 = n4LHS ∧
        IsSequentialMapTraj
          (fun p : PairIdx n4Floorplan.numModules ↦ pairConstraintSet n4Floorplan p.1.1 p.1.2)
          (fun _ ↦ 8 / 5) n4LexSchedule z) ∧
      ∀ {z : ℕ → CoordSpace n4Floorplan.totalDim}, z 0 = n4LHS →
        IsSequentialMapTraj
          (fun p : PairIdx n4Floorplan.numModules ↦ pairConstraintSet n4Floorplan p.1.1 p.1.2)
          (fun _ ↦ 8 / 5) n4LexSchedule z →
          z 6 = mkCoord ![0, 0, 0, 4] ![0, 242 / 125, 44 / 25, 8] ∧
          z 6 ∉ n4TrapSet ∧
          z 12 = mkCoord ![0, 0, 0, 4] ![0, 6634 / 3125, 120692 / 15625, 8 / 5] ∧
          yMod n4Floorplan (z 12) 3 < yMod n4Floorplan (z 12) 1 ∧
          yMod n4Floorplan (z 12) 3 < yMod n4Floorplan (z 12) 2 ∧
          Tendsto z atTop (𝓝 n4Feasible) ∧
          n4Feasible ∈ basicFeasibleSet n4Floorplan := by
  refine ⟨by norm_num, ⟨n4EscapeTraj, rfl, ?_⟩, fun {z} hz0 htraj ↦ ?_⟩
  · rw [isSequentialMapTraj_iff]
    intro n; rw [n4_lex85_step_eq_singleton n, mem_singleton_iff]
  · have huniq : ∀ n, z n = n4EscapeTraj n := by
      intro n; induction n with
      | zero => exact hz0
      | succ k ih =>
        have hk := (isSequentialMapTraj_iff.mp htraj) k
        rw [ih, n4_lex85_step_eq_singleton k, mem_singleton_iff] at hk
        exact hk
    have hz6' : z 6 = n4YState 0 (242 / 125) (44 / 25) 8 := by rw [huniq 6]; rfl
    have hz12' : z 12 = n4YState 0 (6634 / 3125) (120692 / 15625) (8 / 5) := by
      rw [huniq 12]; rfl
    refine ⟨hz6', ?_, hz12', ?_, ?_, ?_, n4Feasible_mem_basicFeasibleSet⟩
    · intro hmem; rw [hz6', mem_n4TrapSet_iff] at hmem
      have hsum := hmem.2.2.2.2.2.2.2.1; simp at hsum; norm_num at hsum
    · rw [hz12']; simp; norm_num
    · rw [hz12']; simp; norm_num
    · exact n4EscapeTraj_tendsto.congr (fun n ↦ (huniq n).symm)

end
end Papers.arxiv_2406_03165
