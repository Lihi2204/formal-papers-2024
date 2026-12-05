module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.MazeGeom
public import Papers.arxiv_2412_14441.MazeMeshOps
public import Papers.arxiv_2412_14441.MazeMeshPhase1
public import Papers.arxiv_2412_14441.MazeMeshPhase2
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2412_14441.GeneralMatMul
import Papers.arxiv_2412_14441.GraphsAndPaths
import Papers.arxiv_2412_14441.MazeRefinement
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Dimensional Maze Shortest-Path Marking on a 3-D Mesh (Theorem 5)

This module assembles the bottom-up portal-distance solver (`mazePhase1`) and the top-down binary
midpoint-halving path marker (`mazePhase2`) to establish **Theorem 5 (`thm:3dmaze`)** of Stout
(arXiv:2412.14441):

- For any `4 ≤ c ≤ 9 / 2`, a solvable `n × n × n` 3-D maze embedded in a 3-D mesh of volume
  `Θ(n^c)` has a globally shortest path from `start` to `finish` marked in `Θ(n^(6 - c) log n)`
  steps (`theorem_5_3d_maze`).
- In particular, at `c = 9 / 2`, a shortest path is marked in `Θ(n^(3 / 2) log n)` steps on a
  3-D mesh of volume `Θ(n^(9 / 2))` (`theorem_5_3d_maze_nine_halves`).

## Main definitions

* `initRootActive`: 1-step root activation of `(startPortal q, finishPortal q)` between Phase 1 and
  Phase 2.
* `mazeSolveDyadic`: complete 3-D mesh program for a `2^q × 2^q × 2^q` maze.
* `mazeSide`, `mazeInputPos`, `mazeSolveForN`: padded 3-D mesh side length, injective voxel
  placement, and complete 3-D mesh solver for arbitrary `n × n × n` mazes.

## Main results

* `run_mazeSolveForN`: exact shortest-path marking (`Maze3D.MarksShortestPath`) for every solvable
  `n × n × n` 3-D maze (`n ≥ 1`).
* `mazeSide_vol_isTheta`: mesh volume `(mazeSide c n)^3 = Θ(n^c)` for `4 ≤ c ≤ 9 / 2`.
* `steps_mazeSolveForN_isTheta`: step complexity `(mazeSolveForN c n).steps = Θ(n^(6 - c) log n)`
  for `4 ≤ c ≤ 9 / 2`.
* `theorem_5_3d_maze`: Theorem 5 (`thm:3dmaze`) for general `4 ≤ c ≤ 9 / 2`.
* `theorem_5_3d_maze_nine_halves`: Theorem 5 specialization at `c = 9 / 2`.
-/

namespace Papers.arxiv_2412_14441

public section

/-! ### Complete 3-D Mesh Maze Solver -/

/-- Single local step between Phase 1 and Phase 2 initializing `portalActivePair` at the root
portal interface so that solely `(startPortal q, finishPortal q)` is active. -/
noncomputable def initRootActive (c : ℝ) (q : ℕ) : Mesh3D (mazeBoxSide c q) MazeState :=
  Mesh3D.localStep fun p st =>
    match portalLookup c q p with
    | some (p₁, p₂) =>
      { st with portalActivePair := decide (p₁ = startPortal q ∧ p₂ = finishPortal q) }
    | none => st

/-- Complete 3-D mesh program solving a `2^q × 2^q × 2^q` maze: Phase 1 (bottom-up all-pairs
portal distances) → root `(start, finish)` activation → Phase 2 (top-down midpoint-halving
shortest-path marking). -/
noncomputable def mazeSolveDyadic (c : ℝ) (q : ℕ) : Mesh3D (mazeBoxSide c q) MazeState :=
  ((mazePhase1 c q).seq (initRootActive c q)).seq (mazePhase2 c q)

/-- Side length of the 3-D mesh hosting the Theorem 5 solver for an `n × n × n` maze with
volume exponent `c` (`4 ≤ c ≤ 9 / 2`). -/
@[expose] noncomputable def mazeSide (c : ℝ) (n : ℕ) : ℕ :=
  mazeBoxSide c (mazeExp n)

/-- Injective embedding of every voxel of an `n × n × n` maze into the Theorem 5 3-D mesh. -/
@[expose] noncomputable def mazeInputPos (c : ℝ) (n : ℕ) (v : Coord3D n) :
    Coord3D (mazeSide c n) :=
  mazeVoxelPos c (mazeExp n) (padCoord v)

/-- Complete 3-D mesh program solving an arbitrary `n × n × n` maze by dyadic padding to
`2 ^ ⌈log₂ n⌉`. -/
noncomputable def mazeSolveForN (c : ℝ) (n : ℕ) : Mesh3D (mazeSide c n) MazeState :=
  mazeSolveDyadic c (mazeExp n)

/-- Injectivity of the voxel placement `mazeInputPos c n`. -/
theorem mazeInputPos_injective (c : ℝ) (n : ℕ) : Function.Injective (mazeInputPos c n) :=
  fun _ _ h => padCoord_injective n (mazeVoxelPos_injective c (mazeExp n) h)

/-- Exact step count of `mazeSolveDyadic c q`. -/
theorem steps_mazeSolveDyadic (c : ℝ) (q : ℕ) :
    (mazeSolveDyadic c q).steps = (mazePhase1 c q).steps + 1 + (mazePhase2 c q).steps := by
  dsimp only [mazeSolveDyadic, initRootActive]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep]

/-! ### Exact Shortest-Path Correctness -/

/-- Exactness of `mazeSolveDyadic c q` on any solvable dyadic `2^q × 2^q × 2^q` maze. -/
theorem run_mazeSolveDyadic {q : ℕ} (c : ℝ) (M : Maze3D (2 ^ q)) (hsolv : M.Solvable)
    (cfg : Coord3D (mazeBoxSide c q) → MazeState)
    (hinit : InitLeafCfg c M q 0 0 0 ⟨by simp, by simp, by simp⟩ cfg) :
    M.MarksShortestPath
      (fun v => ((mazeSolveDyadic c q).run cfg (mazeVoxelPos c q v)).marked) := by
  have hfit : 0 + 2 ^ q ≤ 2 ^ q ∧ 0 + 2 ^ q ≤ 2 ^ q ∧ 0 + 2 ^ q ≤ 2 ^ q := by simp
  dsimp only [mazeSolveDyadic]
  simp only [Mesh3D.run_seq]
  set c1 := (mazePhase1 c q).run cfg
  have hc1 : Phase1Post c M q 0 0 0 hfit c1 := run_mazePhase1 c M q 0 0 0 hfit cfg hinit
  set c2 := (initRootActive c q).run c1
  have hc2_P1 : Phase1Post c M q 0 0 0 hfit c2 := by
    refine phase1Post_congr (fun p => ?_) hc1
    dsimp only [c2, initRootActive]
    rw [Mesh3D.run_localStep]
    dsimp only
    cases portalLookup c q p <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hc2_A : ∀ p₁ p₂ : Portal q,
      (c2 (portalPos c q (p₁, p₂))).portalActivePair = rootActive q p₁ p₂ := fun p₁ p₂ => by
    dsimp only [c2, initRootActive]
    rw [rootActive_apply]
    rw [Mesh3D.run_localStep]
    dsimp only
    rw [portalLookup_portalPos]
  have hmark_eq : (fun v : Coord3D (2 ^ q) =>
      ((mazePhase2 c q).run c2 (mazeVoxelPos c q v)).marked) =
      topDownMark M q 0 0 0 hfit (rootActive q) := by
    funext v
    have hp2 := run_mazePhase2 c M q 0 0 0 hfit (rootActive q) c2 hc2_P1 hc2_A v
    have hv_eq : ((⟨0 + v.1.val, by omega⟩, ⟨0 + v.2.1.val, by omega⟩,
        ⟨0 + v.2.2.val, by omega⟩) : Coord3D (2 ^ q)) = v :=
      Prod.ext (Fin.ext (Nat.zero_add _))
        (Prod.ext (Fin.ext (Nat.zero_add _)) (Fin.ext (Nat.zero_add _)))
    simpa only [hv_eq] using hp2
  rw [hmark_eq]
  exact topDownMark_marksShortestPath M hsolv

/-- Exact shortest-path marking of `mazeSolveForN c n` for every solvable `n × n × n` maze:
starting from any configuration carrying `M`'s `(isWhite, isStart, isFinish)` flags at
`mazeInputPos c n v` and `(false, false, false)` at padded voxels outside `[0, n)^3`, running
`mazeSolveForN c n` marks the exact vertex set of a globally shortest path from `M.start` to
`M.finish`. -/
theorem run_mazeSolveForN (c : ℝ) {n : ℕ} (M : Maze3D n) (hsolv : M.Solvable)
    (cfg : Coord3D (mazeSide c n) → MazeState)
    (hIn : ∀ v : Coord3D n,
      (cfg (mazeInputPos c n v)).isWhite = M.isWhite v ∧
      (cfg (mazeInputPos c n v)).isStart = decide (v = M.start) ∧
      (cfg (mazeInputPos c n v)).isFinish = decide (v = M.finish))
    (hPad : ∀ w : Coord3D (mazePadSide n),
      ¬ (w.1.val < n ∧ w.2.1.val < n ∧ w.2.2.val < n) →
      (cfg (mazeVoxelPos c (mazeExp n) w)).isWhite = false ∧
      (cfg (mazeVoxelPos c (mazeExp n) w)).isStart = false ∧
      (cfg (mazeVoxelPos c (mazeExp n) w)).isFinish = false) :
    M.MarksShortestPath
      (fun v => ((mazeSolveForN c n).run cfg (mazeInputPos c n v)).marked) := by
  have hinit : InitLeafCfg c (padMaze M) (mazeExp n) 0 0 0 ⟨by simp, by simp, by simp⟩ cfg := by
    intro w
    have hw_eq : ((⟨0 + w.1.val, by simpa only [Nat.zero_add] using w.1.isLt⟩,
        ⟨0 + w.2.1.val, by simpa only [Nat.zero_add] using w.2.1.isLt⟩,
        ⟨0 + w.2.2.val, by simpa only [Nat.zero_add] using w.2.2.isLt⟩) :
          Coord3D (mazePadSide n)) = w :=
      Prod.ext (Fin.ext (Nat.zero_add _))
        (Prod.ext (Fin.ext (Nat.zero_add _)) (Fin.ext (Nat.zero_add _)))
    dsimp only
    rw [hw_eq]
    by_cases hlt : w.1.val < n ∧ w.2.1.val < n ∧ w.2.2.val < n
    · rcases hlt with ⟨h1, h2, h3⟩
      let v : Coord3D n := (⟨w.1.val, h1⟩, ⟨w.2.1.val, h2⟩, ⟨w.2.2.val, h3⟩)
      have hpad_v : padCoord v = w := rfl
      have hI := hIn v
      dsimp only [mazeInputPos] at hI
      rw [hpad_v] at hI
      have hstart_iff : w = (padMaze M).start ↔ v = M.start := by
        rw [← hpad_v]
        exact ⟨fun h => padCoord_injective n h, fun h => congrArg padCoord h⟩
      have hfin_iff : w = (padMaze M).finish ↔ v = M.finish := by
        rw [← hpad_v]
        exact ⟨fun h => padCoord_injective n h, fun h => congrArg padCoord h⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [padMaze_isWhite]
        simp only [h1, h2, h3, dite_true]
        exact hI.1
      · rw [hI.2.1, decide_eq_decide]
        exact hstart_iff.symm
      · rw [hI.2.2, decide_eq_decide]
        exact hfin_iff.symm
    · have hP := hPad w hlt
      have hnw : (padMaze M).isWhite w = false := by
        rw [padMaze_isWhite]
        split_ifs with h1 h2 h3
        · exact absurd ⟨h1, h2, h3⟩ hlt
        · rfl
        · rfl
        · rfl
      have hns : w ≠ (padMaze M).start := by
        intro h
        exact hlt (by rw [h]; exact ⟨M.start.1.isLt, M.start.2.1.isLt, M.start.2.2.isLt⟩)
      have hnf : w ≠ (padMaze M).finish := by
        intro h
        exact hlt (by rw [h]; exact ⟨M.finish.1.isLt, M.finish.2.1.isLt, M.finish.2.2.isLt⟩)
      exact ⟨hP.1.trans hnw.symm, hP.2.1.trans (decide_eq_false hns).symm,
        hP.2.2.trans (decide_eq_false hnf).symm⟩
  have hdyad := run_mazeSolveDyadic c (padMaze M) (solvable_padMaze hsolv) cfg hinit
  exact marksShortestPath_of_padMaze hdyad

/-! ### Volume and Step-Complexity Asymptotics (`4 ≤ c ≤ 9 / 2`) -/

private theorem unionCount_bounds_nat (r : ℕ) :
    4 ^ r ≤ unionCount r ∧ unionCount r ≤ 64 * 4 ^ r ∧ 2 ≤ unionCount r := by
  have h4pos : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by decide)
  rw [unionCount_eq]
  omega

private theorem two_rpow_four_thirds_ge : (5 / 2 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) := by
  have hpow : ((5 / 2 : ℝ) ^ 3) ≤ ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow

private theorem two_rpow_three_halves_ge : (5 / 2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hpow : ((5 / 2 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hpow

private theorem wsSide_bounds {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) (r : ℕ) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ r) ^ (c / 3) ≤ (algASide (c / 2) (unionCount r) : ℝ) ∧
      (algASide (c / 2) (unionCount r) : ℝ) ≤ 576 * ((2 : ℝ) ^ r) ^ (c / 3) := by
  have huc := unionCount_bounds_nat r
  have hvol := algASide_vol_bounds (by linarith : (2 : ℝ) ≤ c / 2)
    (by linarith : c / 2 ≤ 9 / 4) (by omega : 1 ≤ unionCount r)
  have h4eq : ((4 : ℝ) ^ r) ^ (c / 2) = ((2 : ℝ) ^ r) ^ c := by
    have h42 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ (2 : ℕ) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h42, ← Real.rpow_natCast ((2 : ℝ) ^ r), ← Real.rpow_mul (by positivity)]
    congr 1; norm_num; ring
  have hcube : (((2 : ℝ) ^ r) ^ (c / 3)) ^ 3 = ((2 : ℝ) ^ r) ^ c := by
    rw [← Real.rpow_natCast (((2 : ℝ) ^ r) ^ (c / 3)), ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  constructor
  · have hlo3 : ((1 / 2 : ℝ) * ((2 : ℝ) ^ r) ^ (c / 3)) ^ 3 ≤
        (algASide (c / 2) (unionCount r) : ℝ) ^ 3 := by
      have h4le : ((4 : ℝ) ^ r) ≤ (unionCount r : ℝ) := by exact_mod_cast huc.1
      have hrp : ((4 : ℝ) ^ r) ^ (c / 2) ≤ (unionCount r : ℝ) ^ (c / 2) :=
        Real.rpow_le_rpow (by positivity) h4le (by linarith)
      calc ((1 / 2 : ℝ) * ((2 : ℝ) ^ r) ^ (c / 3)) ^ 3
          = (1 / 8 : ℝ) * ((2 : ℝ) ^ r) ^ c := by rw [mul_pow, hcube]; ring
        _ = (1 / 8 : ℝ) * ((4 : ℝ) ^ r) ^ (c / 2) := by rw [h4eq]
        _ ≤ (1 / 8 : ℝ) * (unionCount r : ℝ) ^ (c / 2) := by linarith
        _ ≤ (algASide (c / 2) (unionCount r) : ℝ) ^ 3 := hvol.1
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.cast_nonneg _) hlo3
  · have hhi3 : (algASide (c / 2) (unionCount r) : ℝ) ^ 3 ≤
        (576 * ((2 : ℝ) ^ r) ^ (c / 3)) ^ 3 := by
      have hle64 : (unionCount r : ℝ) ≤ 64 * (4 : ℝ) ^ r := by exact_mod_cast huc.2.1
      have h64rp : (64 : ℝ) ^ (c / 2) ≤ (64 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h64_3 : (64 : ℝ) ^ (3 : ℝ) = 64 ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hrp : (unionCount r : ℝ) ^ (c / 2) ≤ (64 : ℝ) ^ 3 * ((2 : ℝ) ^ r) ^ c := by
        calc (unionCount r : ℝ) ^ (c / 2)
            ≤ (64 * (4 : ℝ) ^ r) ^ (c / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hle64 (by linarith)
          _ = (64 : ℝ) ^ (c / 2) * ((4 : ℝ) ^ r) ^ (c / 2) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (64 : ℝ) ^ (c / 2) * ((2 : ℝ) ^ r) ^ c := by rw [h4eq]
          _ ≤ (64 : ℝ) ^ 3 * ((2 : ℝ) ^ r) ^ c := by
              have : (64 : ℝ) ^ (c / 2) ≤ (64 : ℝ) ^ 3 := by rw [← h64_3]; exact h64rp
              exact mul_le_mul_of_nonneg_right this (by positivity)
      calc (algASide (c / 2) (unionCount r) : ℝ) ^ 3
          ≤ 729 * (unionCount r : ℝ) ^ (c / 2) := hvol.2
        _ ≤ 729 * ((64 : ℝ) ^ 3 * ((2 : ℝ) ^ r) ^ c) := by linarith
        _ = (576 * ((2 : ℝ) ^ r) ^ (c / 3)) ^ 3 := by rw [mul_pow, hcube]; ring
    exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hhi3

/-- Explicit side-length bounds `(1 / 8) * (2^q)^(c/3) ≤ mazeBoxSide c q ≤ 3000 * (2^q)^(c/3)`
for `4 ≤ c ≤ 9 / 2`. -/
theorem mazeBoxSide_bounds {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) (q : ℕ) :
    (1 / 8 : ℝ) * ((2 : ℝ) ^ q) ^ (c / 3) ≤ (mazeBoxSide c q : ℝ) ∧
      (mazeBoxSide c q : ℝ) ≤ 3000 * ((2 : ℝ) ^ q) ^ (c / 3) := by
  have h2ge : (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (c / 3) :=
    le_trans two_rpow_four_thirds_ge
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h2le : (2 : ℝ) ^ (c / 3) ≤ 4 := by
    calc (2 : ℝ) ^ (c / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hhi : ∀ r : ℕ, (mazeBoxSide c r : ℝ) ≤ 3000 * ((2 : ℝ) ^ r) ^ (c / 3) := by
    intro r
    induction r with
    | zero =>
      simp only [mazeBoxSide_zero, pow_zero, Real.one_rpow, mul_one]
      norm_num
    | succ r ih =>
      have hrec : (mazeBoxSide c (r + 1) : ℝ) =
          2 * (mazeBoxSide c r : ℝ) + (algASide (c / 2) (unionCount r) : ℝ) := by
        dsimp only [mazeBoxSide]; push_cast; ring
      have hws := (wsSide_bounds hc4 hc92 r).2
      have hstep : ((2 : ℝ) ^ (r + 1)) ^ (c / 3) = (2 : ℝ) ^ (c / 3) * ((2 : ℝ) ^ r) ^ (c / 3) := by
        rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      rw [hrec, hstep]
      have hscale : (6576 : ℝ) * ((2 : ℝ) ^ r) ^ (c / 3) ≤
          3000 * ((2 : ℝ) ^ (c / 3) * ((2 : ℝ) ^ r) ^ (c / 3)) := by
        have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ r) ^ (c / 3) := by positivity
        nlinarith
      linarith
  refine ⟨?_, hhi q⟩
  cases q with
  | zero =>
    simp only [mazeBoxSide_zero, pow_zero, Real.one_rpow, mul_one]
    norm_num
  | succ r =>
    have hrec : (algASide (c / 2) (unionCount r) : ℝ) ≤ (mazeBoxSide c (r + 1) : ℝ) := by
      dsimp only [mazeBoxSide]; push_cast; linarith
    have hws := (wsSide_bounds hc4 hc92 r).1
    have hstep : ((2 : ℝ) ^ (r + 1)) ^ (c / 3) = (2 : ℝ) ^ (c / 3) * ((2 : ℝ) ^ r) ^ (c / 3) := by
      rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
    rw [hstep]
    have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ r) ^ (c / 3) := by positivity
    nlinarith

/-- Explicit volume bounds `(1 / 512) * n^c ≤ (mazeSide c n)^3 ≤ (3000^3 * 32) * n^c` for
`4 ≤ c ≤ 9 / 2` and `1 ≤ n`. -/
theorem mazeSide_vol_bounds {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 512 : ℝ) * (n : ℝ) ^ c ≤ ((mazeSide c n : ℝ) ^ 3) ∧
      ((mazeSide c n : ℝ) ^ 3) ≤ (3000 ^ 3 * 32 : ℝ) * (n : ℝ) ^ c := by
  have hq := mazeBoxSide_bounds hc4 hc92 (mazeExp n)
  have hcube : (((2 : ℝ) ^ mazeExp n) ^ (c / 3)) ^ 3 = ((2 : ℝ) ^ mazeExp n) ^ c := by
    rw [← Real.rpow_natCast (((2 : ℝ) ^ mazeExp n) ^ (c / 3)), ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hloN : (n : ℝ) ≤ (2 : ℝ) ^ mazeExp n := by exact_mod_cast le_mazePadSide n
  have hhiN : (2 : ℝ) ^ mazeExp n ≤ 2 * (n : ℝ) := by exact_mod_cast mazePadSide_le_two_mul hn
  have h2c : (2 : ℝ) ^ c ≤ 32 := by
    calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 32 := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  constructor
  · calc (1 / 512 : ℝ) * (n : ℝ) ^ c
        ≤ (1 / 512 : ℝ) * ((2 : ℝ) ^ mazeExp n) ^ c :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hloN (by linarith))
            (by norm_num)
      _ = ((1 / 8 : ℝ) * ((2 : ℝ) ^ mazeExp n) ^ (c / 3)) ^ 3 := by rw [mul_pow, hcube]; ring
      _ ≤ (mazeSide c n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hq.1 3
  · calc (mazeSide c n : ℝ) ^ 3
        ≤ (3000 * ((2 : ℝ) ^ mazeExp n) ^ (c / 3)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hq.2 3
      _ = 3000 ^ 3 * ((2 : ℝ) ^ mazeExp n) ^ c := by rw [mul_pow, hcube]
      _ ≤ 3000 ^ 3 * (2 * (n : ℝ)) ^ c :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhiN (by linarith))
            (by positivity)
      _ = 3000 ^ 3 * ((2 : ℝ) ^ c * (n : ℝ) ^ c) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      _ ≤ (3000 ^ 3 * 32 : ℝ) * (n : ℝ) ^ c := by
          have hpos : (0 : ℝ) ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
          nlinarith

/-- Mesh volume asymptotics: `(mazeSide c n)^3 = Θ(n^c)` for `4 ≤ c ≤ 9 / 2`. -/
theorem mazeSide_vol_isTheta {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) :
    (fun n : ℕ => ((mazeSide c n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ c) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨3000 ^ 3 * 32, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos]
    exact (mazeSide_vol_bounds hc4 hc92 hn).2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨512, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)]
    linarith [(mazeSide_vol_bounds hc4 hc92 hn).1]

private theorem steps_mazeSolveDyadic_upper {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) (q : ℕ) :
    ((mazeSolveDyadic c q).steps : ℝ) ≤
      200000000 * ((2 : ℝ) ^ q) ^ (6 - c) * ((q : ℝ) + 1) := by
  have h2ge : (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (6 - c) :=
    le_trans two_rpow_three_halves_ge
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction q with
  | zero =>
    rw [steps_mazeSolveDyadic, steps_mazePhase1_zero, steps_mazePhase2_zero]
    simp only [pow_zero, Real.one_rpow, Nat.cast_zero, zero_add, mul_one]
    norm_num
  | succ r ih =>
    have hrec_nat : (mazeSolveDyadic c (r + 1)).steps =
        (mazeSolveDyadic c r).steps +
        144 * (14 * mazeBoxSide c (r + 1) + 2) +
        (3 * algASquareRounds (unionCount r) + 4) *
          (algAMatMulForN (c / 2) (unionCount r)).steps +
        (algARepeatSquare (c / 2) (unionCount r)).steps +
        7 * algASquareRounds (unionCount r) + 13 := by
      rw [steps_mazeSolveDyadic c (r + 1), steps_mazeSolveDyadic c r,
        steps_mazePhase1_succ c r, steps_mazePhase2_succ c r]
      ring
    have hrec : ((mazeSolveDyadic c (r + 1)).steps : ℝ) =
        ((mazeSolveDyadic c r).steps : ℝ) +
        144 * (14 * (mazeBoxSide c (r + 1) : ℝ) + 2) +
        (3 * (algASquareRounds (unionCount r) : ℝ) + 4) *
          ((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) +
        ((algARepeatSquare (c / 2) (unionCount r)).steps : ℝ) +
        7 * (algASquareRounds (unionCount r) : ℝ) + 13 := by
      exact_mod_cast hrec_nat
    set B : ℝ := ((2 : ℝ) ^ r) ^ (6 - c)
    set R : ℝ := (r : ℝ) + 1
    have hB1 : 1 ≤ B := Real.one_le_rpow (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hP1 : 1 ≤ B * R := by nlinarith
    -- 1. Bound `mazeBoxSide c (r + 1) ≤ 12000 * B`.
    have hH : (mazeBoxSide c (r + 1) : ℝ) ≤ 12000 * B := by
      have h1 := (mazeBoxSide_bounds hc4 hc92 (r + 1)).2
      have h2le : (2 : ℝ) ^ (c / 3) ≤ 4 := by
        calc (2 : ℝ) ^ (c / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hstep : ((2 : ℝ) ^ (r + 1)) ^ (c / 3) =
          (2 : ℝ) ^ (c / 3) * ((2 : ℝ) ^ r) ^ (c / 3) := by
        rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      have hexp : ((2 : ℝ) ^ r) ^ (c / 3) ≤ B :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by linarith)
      rw [hstep] at h1
      have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ r) ^ (c / 3) := by positivity
      nlinarith
    -- 2. Bound `M_r ≤ 979200 * B`.
    have huc := unionCount_bounds_nat r
    have hM : ((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) ≤ 979200 * B := by
      have hMb := (steps_algAMatMulForN_bounds (by linarith : (2 : ℝ) ≤ c / 2)
        (by linarith : c / 2 ≤ 9 / 4) (by omega : 1 ≤ unionCount r)).2
      have hle64 : (unionCount r : ℝ) ≤ 64 * (4 : ℝ) ^ r := by exact_mod_cast huc.2.1
      have h4eq : ((4 : ℝ) ^ r) ^ (3 - c / 2) = B := by
        have h42 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ (2 : ℕ) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h42, ← Real.rpow_natCast ((2 : ℝ) ^ r), ← Real.rpow_mul (by positivity)]
        dsimp only [B]; congr 1; norm_num; ring
      have h64le : (64 : ℝ) ^ (3 - c / 2) ≤ 64 := by
        calc (64 : ℝ) ^ (3 - c / 2) ≤ (64 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 64 := Real.rpow_one 64
      have hrp : (unionCount r : ℝ) ^ (3 - c / 2) ≤ 64 * B := by
        calc (unionCount r : ℝ) ^ (3 - c / 2)
            ≤ (64 * (4 : ℝ) ^ r) ^ (3 - c / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hle64 (by linarith)
          _ = (64 : ℝ) ^ (3 - c / 2) * ((4 : ℝ) ^ r) ^ (3 - c / 2) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (64 : ℝ) ^ (3 - c / 2) * B := by rw [h4eq]
          _ ≤ 64 * B := mul_le_mul_of_nonneg_right h64le (by positivity)
      linarith
    -- 3. Bound `L_r ≤ 12 * R`.
    have hL : (algASquareRounds (unionCount r) : ℝ) ≤ 12 * R := by
      have hLb := (algASquareRounds_bounds huc.2.2).2
      have hpow_le : unionCount r ≤ 2 ^ (2 * r + 6) := by
        have h1 : 64 * 4 ^ r = 2 ^ (2 * r + 6) := by
          have : 4 ^ r = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
          rw [this, pow_add]; norm_num; ring
        omega
      have hlog_le : Real.log (unionCount r : ℝ) ≤ 6 * R * Real.log 2 := by
        have h1 : Real.log (unionCount r : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * r + 6)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < unionCount r))
            (by exact_mod_cast hpow_le)
        rw [Real.log_pow] at h1
        have h2 : ((2 * r + 6 : ℕ) : ℝ) ≤ 6 * R := by dsimp only [R]; push_cast; linarith
        nlinarith
      have hmul : (2 / Real.log 2) * Real.log (unionCount r : ℝ) ≤
          (2 / Real.log 2) * (6 * R * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hcancel : (2 / Real.log 2) * (6 * R * Real.log 2) = 12 * R := by field_simp; ring
      linarith
    -- 4. Bound `Sq_r = 1 + L_r * (M_r + 1) ≤ 12000000 * B * R`.
    have hSq : ((algARepeatSquare (c / 2) (unionCount r)).steps : ℝ) ≤ 12000000 * (B * R) := by
      have hsq_eq : ((algARepeatSquare (c / 2) (unionCount r)).steps : ℝ) =
          1 + (algASquareRounds (unionCount r) : ℝ) *
            (((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) + 1) := by
        rw [steps_algARepeatSquare]; push_cast; ring
      rw [hsq_eq]
      have hM1 : ((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) + 1 ≤ 979201 * B := by linarith
      have hprod : (algASquareRounds (unionCount r) : ℝ) *
          (((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) + 1) ≤
          (12 * R) * (979201 * B) :=
        mul_le_mul hL hM1 (by positivity) (by positivity)
      nlinarith
    -- 5. Combine all per-level bounds and conclude the geometric induction step.
    have hLM : (3 * (algASquareRounds (unionCount r) : ℝ) + 4) *
        ((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) ≤ 40000000 * (B * R) := by
      have h1 : 3 * (algASquareRounds (unionCount r) : ℝ) + 4 ≤ 40 * R := by linarith
      have hprod : (3 * (algASquareRounds (unionCount r) : ℝ) + 4) *
          ((algAMatMulForN (c / 2) (unionCount r)).steps : ℝ) ≤ (40 * R) * (979200 * B) :=
        mul_le_mul h1 hM (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have htot : ((mazeSolveDyadic c (r + 1)).steps : ℝ) ≤ 280000000 * (B * R) := by
      have hB_le : B ≤ B * R := by nlinarith
      have hR_le : R ≤ B * R := by nlinarith
      rw [hrec]
      linarith
    have hstepB : ((2 : ℝ) ^ (r + 1)) ^ (6 - c) = (2 : ℝ) ^ (6 - c) * B := by
      dsimp only [B]; rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
    have hstepR : ((r + 1 : ℕ) : ℝ) + 1 = R + 1 := by dsimp only [R]; push_cast; ring
    rw [hstepB, hstepR]
    have hBR_le : B * R ≤ B * (R + 1) := by nlinarith
    have hscale : 280000000 * (B * R) ≤ 200000000 * ((2 : ℝ) ^ (6 - c) * B) * (R + 1) := by
      have h1 : 280000000 * (B * R) ≤ 500000000 * (B * (R + 1)) := by nlinarith
      have h2 : 500000000 * (B * (R + 1)) = 200000000 * ((5 / 2 : ℝ) * B) * (R + 1) := by ring
      have h3 : 200000000 * ((5 / 2 : ℝ) * B) * (R + 1) ≤
          200000000 * ((2 : ℝ) ^ (6 - c) * B) * (R + 1) := by
        have hpos : (0 : ℝ) ≤ B * (R + 1) := by positivity
        nlinarith
      linarith
    linarith

/-- Explicit step-count bounds
`(1 / (6561 * log 2)) * n^(6-c) log n ≤ (mazeSolveForN c n).steps ≤
 (2400000000 / log 2) * n^(6-c) log n` for `4 ≤ c ≤ 9 / 2` and `2 ≤ n`. -/
theorem steps_mazeSolveForN_bounds {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 / (6561 * Real.log 2)) * ((n : ℝ) ^ (6 - c) * Real.log (n : ℝ)) ≤
        ((mazeSolveForN c n).steps : ℝ) ∧
      ((mazeSolveForN c n).steps : ℝ) ≤
        (2400000000 / Real.log 2) * ((n : ℝ) ^ (6 - c) * Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hq1 : 1 ≤ mazeExp n := by
    by_contra h0
    have hz : mazeExp n = 0 := by omega
    have hle : n ≤ 2 ^ mazeExp n := le_mazePadSide n
    rw [hz, pow_zero] at hle
    omega
  constructor
  · -- Lower bound: level `r = mazeExp n - 1` runs `algARepeatSquare (c / 2) (unionCount r)`.
    set r := mazeExp n - 1
    have hq_eq : mazeExp n = r + 1 := by omega
    have huc := unionCount_bounds_nat r
    have hstep_gen : ∀ q, 1 ≤ q →
        (algARepeatSquare (c / 2) (unionCount (q - 1))).steps ≤ (mazeSolveDyadic c q).steps := by
      rintro (_ | k) hq
      · omega
      · rw [Nat.add_sub_cancel, steps_mazeSolveDyadic, steps_mazePhase1_succ]
        omega
    have hstep_ge : (algARepeatSquare (c / 2) (unionCount r)).steps ≤
        (mazeSolveForN c n).steps := hstep_gen (mazeExp n) hq1
    have hsq_lo := (steps_algARepeatSquare_bounds (by linarith : (2 : ℝ) ≤ c / 2)
      (by linarith : c / 2 ≤ 9 / 4) huc.2.2).1
    have hn2_le_uc : n ^ 2 ≤ unionCount r := by
      have h1 : n ≤ 2 ^ (r + 1) := by rw [← hq_eq]; exact le_mazePadSide n
      have h2 : n ^ 2 ≤ (2 ^ (r + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : (2 ^ (r + 1)) ^ 2 = 4 * 4 ^ r := by
        rw [← pow_mul, show (r + 1) * 2 = 2 * (r + 1) by ring, pow_mul,
          show (2 : ℕ) ^ 2 = 4 by decide, pow_succ']
      rw [unionCount_eq]
      omega
    have hn2R : ((n : ℝ) ^ 2) ≤ (unionCount r : ℝ) := by exact_mod_cast hn2_le_uc
    have hrpow_ge : (n : ℝ) ^ (6 - c) ≤ (unionCount r : ℝ) ^ (3 - c / 2) := by
      have h1 : ((n : ℝ) ^ (2 : ℕ)) ^ (3 - c / 2) = (n : ℝ) ^ (6 - c) := by
        rw [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; norm_num; ring
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hn2R (by linarith)
    have hlog_uc_ge : Real.log (n : ℝ) ≤ Real.log (unionCount r : ℝ) := by
      have h1 : Real.log ((n : ℝ) ^ 2) ≤ Real.log (unionCount r : ℝ) :=
        Real.log_le_log (by positivity) hn2R
      rw [Real.log_pow] at h1
      have h2 : (2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (unionCount r : ℝ) := by simpa using h1
      linarith
    have hprod_ge : (n : ℝ) ^ (6 - c) * Real.log (n : ℝ) ≤
        (unionCount r : ℝ) ^ (3 - c / 2) * Real.log (unionCount r : ℝ) :=
      mul_le_mul hrpow_ge hlog_uc_ge (by linarith) (by positivity)
    have hstepR : ((algARepeatSquare (c / 2) (unionCount r)).steps : ℝ) ≤
        ((mazeSolveForN c n).steps : ℝ) := by exact_mod_cast hstep_ge
    have hcoeff : (0 : ℝ) ≤ 1 / (6561 * Real.log 2) := by positivity
    calc (1 / (6561 * Real.log 2)) * ((n : ℝ) ^ (6 - c) * Real.log (n : ℝ))
        ≤ (1 / (6561 * Real.log 2)) *
            ((unionCount r : ℝ) ^ (3 - c / 2) * Real.log (unionCount r : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge hcoeff
      _ ≤ ((algARepeatSquare (c / 2) (unionCount r)).steps : ℝ) := hsq_lo
      _ ≤ ((mazeSolveForN c n).steps : ℝ) := hstepR
  · -- Upper bound from `steps_mazeSolveDyadic_upper`.
    have hup := steps_mazeSolveDyadic_upper hc4 hc92 (mazeExp n)
    have hhiN : (2 : ℝ) ^ mazeExp n ≤ 2 * (n : ℝ) := by
      exact_mod_cast mazePadSide_le_two_mul (by omega : 1 ≤ n)
    have h2exp : (2 : ℝ) ^ (6 - c) ≤ 4 := by
      calc (2 : ℝ) ^ (6 - c) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hrpow_hi : ((2 : ℝ) ^ mazeExp n) ^ (6 - c) ≤ 4 * (n : ℝ) ^ (6 - c) := by
      calc ((2 : ℝ) ^ mazeExp n) ^ (6 - c)
          ≤ (2 * (n : ℝ)) ^ (6 - c) := Real.rpow_le_rpow (by positivity) hhiN (by linarith)
        _ = (2 : ℝ) ^ (6 - c) * (n : ℝ) ^ (6 - c) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
        _ ≤ 4 * (n : ℝ) ^ (6 - c) := mul_le_mul_of_nonneg_right h2exp (by positivity)
    have hq_le : (mazeExp n : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log (n : ℝ) := by
      have hlt : 2 ^ (mazeExp n - 1) < n := by
        by_contra hge
        have hle : mazeExp n ≤ mazeExp n - 1 :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_not_lt hge)
        omega
      have hltR : (2 : ℝ) ^ (mazeExp n - 1) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hlt
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (mazeExp n - 1)) hltR
      rw [Real.log_pow, Nat.cast_sub hq1, Nat.cast_one] at hlog
      have hmul : ((mazeExp n : ℝ) + 1) * Real.log 2 ≤ 3 * Real.log (n : ℝ) := by linarith
      have hdiv : (mazeExp n : ℝ) + 1 ≤ (3 * Real.log (n : ℝ)) / Real.log 2 :=
        (le_div_iff₀ hlog2).mpr hmul
      linarith [show (3 * Real.log (n : ℝ)) / Real.log 2 =
        (3 / Real.log 2) * Real.log (n : ℝ) by ring]
    have hprod : ((2 : ℝ) ^ mazeExp n) ^ (6 - c) * ((mazeExp n : ℝ) + 1) ≤
        (4 * (n : ℝ) ^ (6 - c)) * ((3 / Real.log 2) * Real.log (n : ℝ)) :=
      mul_le_mul hrpow_hi hq_le (by positivity) (by positivity)
    have hfin : 200000000 * ((4 * (n : ℝ) ^ (6 - c)) * ((3 / Real.log 2) * Real.log (n : ℝ))) =
        (2400000000 / Real.log 2) * ((n : ℝ) ^ (6 - c) * Real.log (n : ℝ)) := by ring
    dsimp only [mazeSolveForN]
    linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 200000000)]

/-- Asymptotic step complexity `(mazeSolveForN c n).steps = Θ(n^(6 - c) log n)` for
`4 ≤ c ≤ 9 / 2`. -/
theorem steps_mazeSolveForN_isTheta {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) :
    (fun n : ℕ => ((mazeSolveForN c n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (6 - c) * Real.log (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2400000000 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (6 - c) * Real.log (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_nn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
    exact (steps_mazeSolveForN_bounds hc4 hc92 hn).2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6561 * Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (6 - c) * Real.log (n : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_nn
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlo := (steps_mazeSolveForN_bounds hc4 hc92 hn).1
    have hcancel : (6561 * Real.log 2) * (1 / (6561 * Real.log 2)) = 1 := by field_simp
    calc (n : ℝ) ^ (6 - c) * Real.log (n : ℝ)
        = (6561 * Real.log 2) *
            ((1 / (6561 * Real.log 2)) * ((n : ℝ) ^ (6 - c) * Real.log (n : ℝ))) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (6561 * Real.log 2) * ((mazeSolveForN c n).steps : ℝ) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)

/-! ### Headline Theorem 5 (`thm:3dmaze`) -/

/-- **Theorem 5 (`thm:3dmaze`)**: Given a solvable `n × n × n` 3-D maze embedded in a 3-D mesh of
volume `Θ(n^c)` with `4 ≤ c ≤ 9 / 2`, the 3-D mesh program `mazeSolveForN c n` marks the exact
vertex set of a globally shortest path from `start` to `finish` in `Θ(n^(6 - c) log n)` steps. -/
theorem theorem_5_3d_maze {c : ℝ} (hc4 : 4 ≤ c) (hc92 : c ≤ 9 / 2) :
    (∀ n, Function.Injective (mazeInputPos c n)) ∧
    (∀ (n : ℕ) (M : Maze3D n), M.Solvable →
      ∀ (cfg : Coord3D (mazeSide c n) → MazeState),
        (∀ v : Coord3D n,
          (cfg (mazeInputPos c n v)).isWhite = M.isWhite v ∧
          (cfg (mazeInputPos c n v)).isStart = decide (v = M.start) ∧
          (cfg (mazeInputPos c n v)).isFinish = decide (v = M.finish)) →
        (∀ w : Coord3D (mazePadSide n),
          ¬ (w.1.val < n ∧ w.2.1.val < n ∧ w.2.2.val < n) →
          (cfg (mazeVoxelPos c (mazeExp n) w)).isWhite = false ∧
          (cfg (mazeVoxelPos c (mazeExp n) w)).isStart = false ∧
          (cfg (mazeVoxelPos c (mazeExp n) w)).isFinish = false) →
        M.MarksShortestPath
          (fun v => ((mazeSolveForN c n).run cfg (mazeInputPos c n v)).marked)) ∧
    (fun n : ℕ => ((mazeSide c n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ c) ∧
    (fun n : ℕ => ((mazeSolveForN c n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (6 - c) * Real.log (n : ℝ)) :=
  ⟨fun n => mazeInputPos_injective c n,
   fun _ M hsolv cfg hIn hPad => run_mazeSolveForN c M hsolv cfg hIn hPad,
   mazeSide_vol_isTheta hc4 hc92,
   steps_mazeSolveForN_isTheta hc4 hc92⟩

/-- **Theorem 5 (`thm:3dmaze`, `c = 9 / 2`)**: On a 3-D mesh of volume `Θ(n^(9 / 2))`, a shortest
path in a solvable `n × n × n` 3-D maze is marked in `Θ(n^(3 / 2) log n)` steps. -/
theorem theorem_5_3d_maze_nine_halves :
    (∀ n, Function.Injective (mazeInputPos (9 / 2) n)) ∧
    (∀ (n : ℕ) (M : Maze3D n), M.Solvable →
      ∀ (cfg : Coord3D (mazeSide (9 / 2) n) → MazeState),
        (∀ v : Coord3D n,
          (cfg (mazeInputPos (9 / 2) n v)).isWhite = M.isWhite v ∧
          (cfg (mazeInputPos (9 / 2) n v)).isStart = decide (v = M.start) ∧
          (cfg (mazeInputPos (9 / 2) n v)).isFinish = decide (v = M.finish)) →
        (∀ w : Coord3D (mazePadSide n),
          ¬ (w.1.val < n ∧ w.2.1.val < n ∧ w.2.2.val < n) →
          (cfg (mazeVoxelPos (9 / 2) (mazeExp n) w)).isWhite = false ∧
          (cfg (mazeVoxelPos (9 / 2) (mazeExp n) w)).isStart = false ∧
          (cfg (mazeVoxelPos (9 / 2) (mazeExp n) w)).isFinish = false) →
        M.MarksShortestPath
          (fun v => ((mazeSolveForN (9 / 2) n).run cfg (mazeInputPos (9 / 2) n v)).marked)) ∧
    (fun n : ℕ => ((mazeSide (9 / 2) n : ℝ) ^ 3)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (9 / 2 : ℝ)) ∧
    (fun n : ℕ => ((mazeSolveForN (9 / 2) n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ)) := by
  have h := theorem_5_3d_maze (c := (9 / 2 : ℝ)) (by norm_num) (le_refl _)
  simpa only [show (6 : ℝ) - 9 / 2 = 3 / 2 by norm_num] using h

end

end Papers.arxiv_2412_14441
