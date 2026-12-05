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

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Nat.Log
public import CslibFrontier.Algorithms.ShortestPaths.Power
public import Papers.arxiv_2412_14441.MeshModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Support: 3-D Voxel Mazes, Dyadic Portal Graphs, and Midpoint Refinement

This module provides the genuine 3-D voxel maze definitions and dyadic subcube graph theory
supporting Theorem 5 (`thm:3dmaze`) in `Mazes3D.lean`:

* `Maze3D n`: an `n × n × n` grid of white/black voxels (`Coord3D n → Bool`) with designated
  white `start` and `finish` voxels and face-adjacency (`dist3D u v = 1`).
* `Maze3D.IsValidWalk`, `Maze3D.Solvable`, `Maze3D.IsShortestPath`, `Maze3D.MarksShortestPath`:
  exact path and shortest-path marking semantics.
* Dyadic subcube portal indexing `Portal r := Fin (6 * 4 ^ r + 2)`, union portal graph
  `UnionPortal r := Coord3D 2 × Portal r`, bottom-up tropical shortest-distance induction over
  `MinTropical (WithTop (ℕ ×ₗ ℕ))`, and top-down binary midpoint refinement preserving global
  shortest paths.

## Main definitions

* `Papers.arxiv_2412_14441.Maze3D`, `Maze3D.IsValidWalk`, `Maze3D.Solvable`,
  `Maze3D.IsShortestPath`, `Maze3D.MarksShortestPath`.
* `Papers.arxiv_2412_14441.padMaze`: power-of-two padding of an `n × n × n` maze.
* `Papers.arxiv_2412_14441.Portal`, `Papers.arxiv_2412_14441.UnionPortal`,
  `Papers.arxiv_2412_14441.MazeWeight`: dyadic portal indexing and lexicographic
  `(voxelDist, portalHops)` tropical weights.

## Main results

* `Papers.arxiv_2412_14441.marksShortestPath_of_padMaze`: shortest-path markings on the padded
  power-of-two maze restrict exactly to shortest-path markings on the original `n × n × n` maze.
* `Papers.arxiv_2412_14441.isExactSubcubeDist_base`: base-level (`r = 0`) single-voxel portal
  distance exactness.
* `Papers.arxiv_2412_14441.unionStepMatrix_sound`: soundness of the inductive 1-hop union portal
  graph `unionStepMatrix` over `MinTropical (WithTop (ℕ ×ₗ ℕ))`.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Genuine 3-D Voxel Maze Carrier and Shortest-Path Specification -/

/-- An `n × n × n` 3-D voxel maze (`arXiv:2412.14441`, Section 5): each voxel in `Coord3D n` is
white (`true`) or black (`false`), with designated white `start` and `finish` voxels. Two white
voxels are adjacent iff they share a face (`dist3D u v = 1`). -/
@[ext] structure Maze3D (n : ℕ) where
  /-- Whether each voxel is white (`true`) or black (`false`). -/
  isWhite : Coord3D n → Bool
  /-- Designated starting white voxel. -/
  start : Coord3D n
  /-- Designated finishing white voxel. -/
  finish : Coord3D n
  /-- The starting voxel is white. -/
  start_white : isWhite start = true
  /-- The finishing voxel is white. -/
  finish_white : isWhite finish = true

/-- `M.IsValidWalk u l` holds iff `u :: l` is a sequence of face-adjacent white voxels in `M`. -/
@[expose] def Maze3D.IsValidWalk {n : ℕ} (M : Maze3D n) : Coord3D n → List (Coord3D n) → Prop
  | u, [] => M.isWhite u = true
  | u, v :: l => M.isWhite u = true ∧ dist3D u v = 1 ∧ M.IsValidWalk v l

/-- Every voxel in `u :: l` of a valid walk is white. -/
theorem Maze3D.isWhite_of_mem_validWalk {n : ℕ} {M : Maze3D n} {u : Coord3D n}
    {l : List (Coord3D n)} (h : M.IsValidWalk u l) {x : Coord3D n} (hx : x ∈ u :: l) :
    M.isWhite x = true := by
  induction l generalizing u with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst hx
    exact h
  | cons v tl ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2.2 hmem

/-- Appending two valid walks yields a valid walk. -/
theorem Maze3D.IsValidWalk.append {n : ℕ} {M : Maze3D n} {u : Coord3D n}
    {l₁ l₂ : List (Coord3D n)} (h₁ : M.IsValidWalk u l₁)
    (h₂ : M.IsValidWalk (l₁.getLastD u) l₂) :
    M.IsValidWalk u (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil => simpa using h₂
  | cons v tl ih =>
    rw [List.getLastD_cons] at h₂
    exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

/-- Splitting an appended valid walk yields valid prefix and suffix walks. -/
theorem Maze3D.IsValidWalk.split {n : ℕ} {M : Maze3D n} {u : Coord3D n}
    {l₁ l₂ : List (Coord3D n)} (h : M.IsValidWalk u (l₁ ++ l₂)) :
    M.IsValidWalk u l₁ ∧ M.IsValidWalk (l₁.getLastD u) l₂ := by
  induction l₁ generalizing u with
  | nil =>
    refine ⟨?_, h⟩
    exact M.isWhite_of_mem_validWalk h (List.mem_cons_self ..)
  | cons v tl ih =>
    obtain ⟨h1, h2⟩ := ih h.2.2
    rw [List.getLastD_cons]
    exact ⟨⟨h.1, h.2.1, h1⟩, h2⟩

/-- A 3-D maze `M` is solvable iff there exists a valid walk from `M.start` to `M.finish`. -/
@[expose] def Maze3D.Solvable {n : ℕ} (M : Maze3D n) : Prop :=
  ∃ l : List (Coord3D n), M.IsValidWalk M.start l ∧ l.getLastD M.start = M.finish

/-- `l` is a shortest valid walk from `M.start` to `M.finish`. -/
@[expose] def Maze3D.IsShortestPath {n : ℕ} (M : Maze3D n) (l : List (Coord3D n)) : Prop :=
  M.IsValidWalk M.start l ∧ l.getLastD M.start = M.finish ∧
  ∀ l' : List (Coord3D n), M.IsValidWalk M.start l' → l'.getLastD M.start = M.finish →
    l.length ≤ l'.length

/-- A boolean marking `marked : Coord3D n → Bool` marks a shortest path of `M` iff there exists
an actual shortest valid walk `l` from `M.start` to `M.finish` whose vertex set equals
`{v | marked v = true}`. -/
@[expose] def Maze3D.MarksShortestPath {n : ℕ} (M : Maze3D n) (marked : Coord3D n → Bool) : Prop :=
  ∃ l : List (Coord3D n), M.IsShortestPath l ∧
    ∀ v : Coord3D n, marked v = true ↔ v ∈ M.start :: l

/-! ### Power-of-Two Padding of an `n × n × n` Maze -/

/-- Dyadic exponent `q = ⌈log₂ n⌉` for an `n × n × n` maze. -/
abbrev mazeExp (n : ℕ) : ℕ := Nat.clog 2 n

/-- Power-of-two padded side length `2 ^ ⌈log₂ n⌉`. -/
abbrev mazePadSide (n : ℕ) : ℕ := 2 ^ mazeExp n

/-- `n ≤ mazePadSide n` for every `n`. -/
theorem le_mazePadSide (n : ℕ) : n ≤ mazePadSide n :=
  Nat.le_pow_clog (by decide) n

/-- `mazePadSide n ≤ 2 * n` for every `n ≥ 1`. -/
theorem mazePadSide_le_two_mul {n : ℕ} (hn : 1 ≤ n) : mazePadSide n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; simp [mazePadSide, mazeExp]
  · have hclog1 : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hz : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [hz, pow_zero] at hle
      omega
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hge
      have hle : Nat.clog 2 n ≤ Nat.clog 2 n - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_not_lt hge)
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    dsimp only [mazePadSide, mazeExp]
    omega

/-- Lift a coordinate in `Coord3D n` to `Coord3D (mazePadSide n)`. -/
@[expose] def padCoord {n : ℕ} (v : Coord3D n) : Coord3D (mazePadSide n) :=
  (⟨v.1.val, lt_of_lt_of_le v.1.isLt (le_mazePadSide n)⟩,
   ⟨v.2.1.val, lt_of_lt_of_le v.2.1.isLt (le_mazePadSide n)⟩,
   ⟨v.2.2.val, lt_of_lt_of_le v.2.2.isLt (le_mazePadSide n)⟩)

/-- `padCoord` is injective. -/
theorem padCoord_injective (n : ℕ) : Function.Injective (@padCoord n) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h))
    (Prod.ext (Fin.ext (congrArg (fun p => p.2.1.val) h))
      (Fin.ext (congrArg (fun p => p.2.2.val) h)))

/-- `padCoord` preserves 3-D Manhattan distance. -/
theorem dist3D_padCoord {n : ℕ} (u v : Coord3D n) :
    dist3D (padCoord u) (padCoord v) = dist3D u v := rfl

/-- Pad `M : Maze3D n` to `Maze3D (mazePadSide n)` by filling all extra voxels with black. -/
@[expose] def padMaze {n : ℕ} (M : Maze3D n) : Maze3D (mazePadSide n) where
  isWhite p :=
    if h1 : p.1.val < n then
      if h2 : p.2.1.val < n then
        if h3 : p.2.2.val < n then M.isWhite (⟨p.1.val, h1⟩, ⟨p.2.1.val, h2⟩, ⟨p.2.2.val, h3⟩)
        else false
      else false
    else false
  start := padCoord M.start
  finish := padCoord M.finish
  start_white := by
    have h1 : (padCoord M.start).1.val < n := M.start.1.isLt
    have h2 : (padCoord M.start).2.1.val < n := M.start.2.1.isLt
    have h3 : (padCoord M.start).2.2.val < n := M.start.2.2.isLt
    simp only [h1, h2, h3, dite_true]
    exact M.start_white
  finish_white := by
    have h1 : (padCoord M.finish).1.val < n := M.finish.1.isLt
    have h2 : (padCoord M.finish).2.1.val < n := M.finish.2.1.isLt
    have h3 : (padCoord M.finish).2.2.val < n := M.finish.2.2.isLt
    simp only [h1, h2, h3, dite_true]
    exact M.finish_white

@[simp] theorem padMaze_start {n : ℕ} (M : Maze3D n) : (padMaze M).start = padCoord M.start := rfl

@[simp] theorem padMaze_finish {n : ℕ} (M : Maze3D n) :
    (padMaze M).finish = padCoord M.finish := rfl

theorem padMaze_isWhite {n : ℕ} (M : Maze3D n) (p : Coord3D (mazePadSide n)) :
    (padMaze M).isWhite p =
      if h1 : p.1.val < n then
        if h2 : p.2.1.val < n then
          if h3 : p.2.2.val < n then
            M.isWhite (⟨p.1.val, h1⟩, ⟨p.2.1.val, h2⟩, ⟨p.2.2.val, h3⟩)
          else false
        else false
      else false := rfl

/-- Every white voxel of `padMaze M` lies inside `[0, n)^3`. -/
theorem inBounds_of_padMaze_white {n : ℕ} {M : Maze3D n} {p : Coord3D (mazePadSide n)}
    (hw : (padMaze M).isWhite p = true) :
    p.1.val < n ∧ p.2.1.val < n ∧ p.2.2.val < n := by
  dsimp only [padMaze] at hw
  split_ifs at hw with h1 h2 h3
  · exact ⟨h1, h2, h3⟩

/-- Valid walks in `M` lift to valid walks in `padMaze M`. -/
theorem isValidWalk_padMaze_map {n : ℕ} {M : Maze3D n} {u : Coord3D n} {l : List (Coord3D n)}
    (h : M.IsValidWalk u l) : (padMaze M).IsValidWalk (padCoord u) (l.map padCoord) := by
  induction l generalizing u with
  | nil =>
    simp only [List.map_nil, Maze3D.IsValidWalk, padMaze, padCoord, u.1.isLt, u.2.1.isLt,
      u.2.2.isLt, dite_true]
    exact h
  | cons v tl ih =>
    refine ⟨?_, ?_, ih h.2.2⟩
    · simp only [padMaze, padCoord, u.1.isLt, u.2.1.isLt, u.2.2.isLt, dite_true]
      exact h.1
    · exact h.2.1

/-- Valid walks in `padMaze M` project back to valid walks of the same length in `M`. -/
theorem exists_unpad_validWalk {n : ℕ} {M : Maze3D n} {u : Coord3D n}
    {l : List (Coord3D (mazePadSide n))} (h : (padMaze M).IsValidWalk (padCoord u) l) :
    ∃ l₀ : List (Coord3D n), l = l₀.map padCoord ∧ M.IsValidWalk u l₀ := by
  induction l generalizing u with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    simp only [Maze3D.IsValidWalk, padMaze, padCoord, u.1.isLt, u.2.1.isLt, u.2.2.isLt,
      dite_true] at h
    exact h
  | cons v tl ih =>
    have hv_white : (padMaze M).isWhite v = true :=
      (padMaze M).isWhite_of_mem_validWalk h.2.2 (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := inBounds_of_padMaze_white hv_white
    let v₀ : Coord3D n := (⟨v.1.val, h1⟩, ⟨v.2.1.val, h2⟩, ⟨v.2.2.val, h3⟩)
    have hvEq : padCoord v₀ = v := rfl
    rw [← hvEq] at h
    obtain ⟨tl₀, htl_eq, htl_valid⟩ := ih h.2.2
    refine ⟨v₀ :: tl₀, by simp [hvEq, htl_eq], ?_, h.2.1, htl_valid⟩
    have hu_white : (padMaze M).isWhite (padCoord u) = true := h.1
    simp only [padMaze, padCoord, u.1.isLt, u.2.1.isLt, u.2.2.isLt, dite_true] at hu_white
    exact hu_white

theorem getLastD_eq_getLast {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLastD d = l.getLast h := by
  induction l generalizing d with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [List.getLastD_cons, ih (by simp) a]
      symm
      exact List.getLast_cons (by simp)

theorem getLastD_append_cons {α : Type*} (l₁ l₂ : List α) (a b : α) :
    (l₁ ++ b :: l₂).getLastD a = l₂.getLastD b := by
  induction l₁ generalizing a with
  | nil => exact List.getLastD_cons
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

/-- Solvability of `M` implies solvability of `padMaze M`. -/
theorem solvable_padMaze {n : ℕ} {M : Maze3D n} (h : M.Solvable) : (padMaze M).Solvable := by
  obtain ⟨l, hv, hlast⟩ := h
  refine ⟨l.map padCoord, isValidWalk_padMaze_map hv, ?_⟩
  cases l with
  | nil => simpa [padMaze] using congrArg padCoord hlast
  | cons v tl =>
    rw [getLastD_eq_getLast (by simp), List.getLast_map,
      ← getLastD_eq_getLast (by simp)]
    exact congrArg padCoord hlast

/-- A shortest-path marking of `padMaze M` restricts via `padCoord` to a shortest-path marking
of `M`. -/
theorem marksShortestPath_of_padMaze {n : ℕ} {M : Maze3D n}
    {marked : Coord3D (mazePadSide n) → Bool}
    (h : (padMaze M).MarksShortestPath marked) :
    M.MarksShortestPath (fun v => marked (padCoord v)) := by
  obtain ⟨l, ⟨hval, hlast, hmin⟩, hmark⟩ := h
  obtain ⟨l₀, rfl, hval₀⟩ := exists_unpad_validWalk hval
  have hlast₀ : l₀.getLastD M.start = M.finish := by
    apply padCoord_injective n
    cases l₀ with
    | nil => simpa [padMaze] using hlast
    | cons v tl =>
      have hne : List.map padCoord (v :: tl) ≠ [] := by simp
      rw [getLastD_eq_getLast (by simp), ← List.getLast_map (f := padCoord) (h := hne),
        ← getLastD_eq_getLast hne]
      exact hlast
  refine ⟨l₀, ⟨hval₀, hlast₀, fun l' hl' hlast' => ?_⟩, fun v => ?_⟩
  · have hlast_map : (l'.map padCoord).getLastD (padMaze M).start = (padMaze M).finish := by
      cases l' with
      | nil => simpa [padMaze] using congrArg padCoord hlast'
      | cons v tl =>
        rw [getLastD_eq_getLast (by simp), List.getLast_map,
          ← getLastD_eq_getLast (by simp)]
        exact congrArg padCoord hlast'
    have hle := hmin (l'.map padCoord) (isValidWalk_padMaze_map hl') hlast_map
    simpa using hle
  · rw [hmark (padCoord v)]
    change padCoord v ∈ (M.start :: l₀).map padCoord ↔ v ∈ M.start :: l₀
    exact List.mem_map_of_injective (padCoord_injective n)

/-! ### Dyadic Subcubes, Portal Indexing, and Lexicographic Tropical Weights -/

/-- Lexicographic tropical weight carrier `MinTropical (WithTop (ℕ ×ₗ ℕ))` tracking
`(voxelDist, portalHops)`. Using `MinTropical` lets Phase 1 reuse `CslibFrontier` shortest-path
matrix power theory directly. -/
abbrev MazeWeight : Type := MinTropical (WithTop (ℕ ×ₗ ℕ))

/-- Construct a finite `MazeWeight` from `(voxelDist, portalHops)`. -/
@[expose] def mkMazeWeight (d p : ℕ) : MazeWeight :=
  MinTropical.trop (WithTop.some (toLex (d, p)))

/-- Extract `Option (ℕ × ℕ)` `(voxelDist, portalHops)` from a `MazeWeight`. -/
@[expose] def readMazeWeight (w : MazeWeight) : Option (ℕ × ℕ) :=
  match w.untrop with
  | ⊤ => none
  | WithTop.some x => some (ofLex x)

/-- Reading a finite `mkMazeWeight d p` returns `some (d, p)`. -/
@[simp] theorem readMazeWeight_mk (d p : ℕ) : readMazeWeight (mkMazeWeight d p) = some (d, p) := rfl

/-- Reading tropical zero (`∞`) returns `none`. -/
@[simp] theorem readMazeWeight_zero : readMazeWeight (0 : MazeWeight) = none := rfl

/-- `readMazeWeight w = some (d, hp)` iff `w = mkMazeWeight d hp`. -/
theorem readMazeWeight_eq_some_iff (w : MazeWeight) (d hp : ℕ) :
    readMazeWeight w = some (d, hp) ↔ w = mkMazeWeight d hp := by
  constructor
  · intro h
    dsimp only [readMazeWeight] at h
    cases ht : w.untrop with
    | top => simp [ht] at h
    | coe val =>
      rw [ht] at h
      injection h with hpair
      apply MinTropical.untrop_injective
      rw [ht]; change WithTop.some val = WithTop.some (toLex (d, hp)); rw [← hpair]; rfl
  · intro h; subst h; rfl

/-- `readMazeWeight w = none` iff `w = 0` (tropical `∞`). -/
theorem readMazeWeight_eq_none_iff (w : MazeWeight) : readMazeWeight w = none ↔ w = 0 := by
  constructor
  · intro h
    dsimp only [readMazeWeight] at h
    cases ht : w.untrop with
    | top => exact MinTropical.untrop_injective ht
    | coe val => simp [ht] at h
  · intro h; subst h; rfl

/-- Tropical `1` equals `mkMazeWeight 0 0`. -/
@[simp] theorem one_eq_mkMazeWeight : (1 : MazeWeight) = mkMazeWeight 0 0 := rfl

/-- Tropical multiplication adds `(voxelDist, portalHops)` componentwise. -/
theorem mkMazeWeight_mul (d₁ p₁ d₂ p₂ : ℕ) :
    mkMazeWeight d₁ p₁ * mkMazeWeight d₂ p₂ = mkMazeWeight (d₁ + d₂) (p₁ + p₂) := rfl

/-- Every `MazeWeight` matrix automatically has no negative cycles (`ℕ ×ₗ ℕ` is non-negative). -/
theorem noNegCycle_mazeWeight {V : Type*} (W : Matrix V V MazeWeight) :
    Cslib.Algorithms.ShortestPaths.NoNegCycle W := by
  intro i l _
  set x := Cslib.Algorithms.ShortestPaths.walkWeight W i l
  rw [← MinTropical.untrop_le_iff]
  cases hx : x.untrop with
  | top => exact le_top
  | coe y =>
    change (WithTop.some (toLex (0, 0)) : WithTop (ℕ ×ₗ ℕ)) ≤ WithTop.some y
    rw [WithTop.coe_le_coe, Prod.Lex.le_iff]
    change 0 < (ofLex y).1 ∨ 0 = (ofLex y).1 ∧ 0 ≤ (ofLex y).2
    by_cases ha : 0 < (ofLex y).1
    · exact Or.inl ha
    · exact Or.inr ⟨by omega, Nat.zero_le _⟩

/-- Number of portals of a level-`r` dyadic subcube (`6` faces of `2^r × 2^r` plus `start` and
`finish` slots). -/
abbrev portalCount (r : ℕ) : ℕ := 6 * 4 ^ r + 2

theorem portalCount_eq (r : ℕ) : portalCount r = 6 * 4 ^ r + 2 := rfl

theorem portalCount_pos (r : ℕ) : 0 < portalCount r := by dsimp only [portalCount]; omega

/-- Portal index set of a level-`r` dyadic subcube. -/
abbrev Portal (r : ℕ) : Type := Fin (portalCount r)

/-- Number of portals in the union of the `8` child octants of a level-`(r + 1)` subcube. -/
abbrev unionCount (r : ℕ) : ℕ := 8 * portalCount r

theorem unionCount_eq (r : ℕ) : unionCount r = 8 * (6 * 4 ^ r + 2) := rfl

theorem unionCount_pos (r : ℕ) : 0 < unionCount r := by dsimp only [unionCount, portalCount]; omega

/-- Union portal index set of the `8` child octants of a level-`(r + 1)` subcube. -/
abbrev UnionPortal (r : ℕ) : Type := Fin (unionCount r)

/-- Index of the `start` portal slot in `Portal r`. -/
@[expose] def startPortal (r : ℕ) : Portal r := ⟨6 * 4 ^ r, by dsimp only [portalCount]; omega⟩

@[simp] theorem startPortal_val (r : ℕ) : (startPortal r).val = 6 * 4 ^ r := rfl

/-- Index of the `finish` portal slot in `Portal r`. -/
@[expose] def finishPortal (r : ℕ) : Portal r := ⟨6 * 4 ^ r + 1, by dsimp only [portalCount]; omega⟩

@[simp] theorem finishPortal_val (r : ℕ) : (finishPortal r).val = 6 * 4 ^ r + 1 := rfl

/-- Index of face `f : Fin 6`, local 2-D coordinates `(u, v) : Fin (2^r) × Fin (2^r)` in
`Portal r`. -/
@[expose] def facePortal (r : ℕ) (f : Fin 6) (u v : Fin (2 ^ r)) : Portal r :=
  ⟨f.val * 4 ^ r + (u.val * 2 ^ r + v.val), by
    have h4 : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
    have huv : u.val * 2 ^ r + v.val < 4 ^ r := by
      calc u.val * 2 ^ r + v.val < u.val * 2 ^ r + 2 ^ r := by omega
        _ = (u.val + 1) * 2 ^ r := by ring
        _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ u.isLt
        _ = 4 ^ r := h4
    calc f.val * 4 ^ r + (u.val * 2 ^ r + v.val)
        < f.val * 4 ^ r + 4 ^ r := by omega
      _ = (f.val + 1) * 4 ^ r := by ring
      _ ≤ 6 * 4 ^ r := Nat.mul_le_mul_right _ f.isLt
      _ < 6 * 4 ^ r + 2 := by omega⟩

@[simp] theorem facePortal_val (r : ℕ) (f : Fin 6) (u v : Fin (2 ^ r)) :
    (facePortal r f u v).val = f.val * 4 ^ r + (u.val * 2 ^ r + v.val) := rfl

/-- Every `facePortal` index is strictly less than `6 * 4 ^ r`. -/
theorem facePortal_lt (r : ℕ) (f : Fin 6) (u v : Fin (2 ^ r)) :
    (facePortal r f u v).val < 6 * 4 ^ r := by
  have h4 : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
  have huv : u.val * 2 ^ r + v.val < 4 ^ r := by
    calc u.val * 2 ^ r + v.val < u.val * 2 ^ r + 2 ^ r := by omega
      _ = (u.val + 1) * 2 ^ r := by ring
      _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ u.isLt
      _ = 4 ^ r := h4
  dsimp only [facePortal]
  calc f.val * 4 ^ r + (u.val * 2 ^ r + v.val)
      < f.val * 4 ^ r + 4 ^ r := by omega
    _ = (f.val + 1) * 4 ^ r := by ring
    _ ≤ 6 * 4 ^ r := Nat.mul_le_mul_right _ f.isLt

/-- Flatten an octant coordinate `oct : Coord3D 2` to `Fin 8`. -/
@[expose] def flatOct (oct : Coord3D 2) : Fin 8 :=
  ⟨oct.1.val * 4 + oct.2.1.val * 2 + oct.2.2.val, by omega⟩

/-- Unflatten `Fin 8` back to `Coord3D 2`. -/
@[expose] def unflatOct (idx : Fin 8) : Coord3D 2 :=
  (⟨idx.val / 4, by omega⟩, ⟨(idx.val / 2) % 2, by omega⟩, ⟨idx.val % 2, by omega⟩)

/-- `flatOct` and `unflatOct` are inverses. -/
theorem unflatOct_flatOct (oct : Coord3D 2) : unflatOct (flatOct oct) = oct := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    (dsimp only [unflatOct, flatOct]; omega)

/-- `flatOct (unflatOct idx) = idx`. -/
theorem flatOct_unflatOct (idx : Fin 8) : flatOct (unflatOct idx) = idx :=
  Fin.ext (by dsimp only [unflatOct, flatOct]; omega)

/-- Combine child octant `oct : Coord3D 2` and child portal `p : Portal r` into `UnionPortal r`. -/
@[expose] def mkUnionPortal (r : ℕ) (oct : Coord3D 2) (p : Portal r) : UnionPortal r :=
  ⟨(flatOct oct).val * portalCount r + p.val, by
    calc (flatOct oct).val * portalCount r + p.val
        < (flatOct oct).val * portalCount r + portalCount r := by omega
      _ = ((flatOct oct).val + 1) * portalCount r := by ring
      _ ≤ 8 * portalCount r := Nat.mul_le_mul_right _ (flatOct oct).isLt⟩

/-- Extract child octant from `u : UnionPortal r`. -/
@[expose] def unionOct {r : ℕ} (u : UnionPortal r) : Coord3D 2 :=
  unflatOct ⟨u.val / portalCount r, Nat.div_lt_of_lt_mul (by
    have h := u.isLt; dsimp only [unionCount] at h; linarith)⟩

/-- Extract child portal from `u : UnionPortal r`. -/
@[expose] def unionChild {r : ℕ} (u : UnionPortal r) : Portal r :=
  ⟨u.val % portalCount r, Nat.mod_lt _ (by dsimp only [portalCount]; omega)⟩

/-- `unionOct (mkUnionPortal r oct p) = oct`. -/
@[simp] theorem unionOct_mkUnionPortal (r : ℕ) (oct : Coord3D 2) (p : Portal r) :
    unionOct (mkUnionPortal r oct p) = oct := by
  have hpc : 0 < portalCount r := by dsimp only [portalCount]; omega
  have hd : ((flatOct oct).val * portalCount r + p.val) / portalCount r = (flatOct oct).val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpc, Nat.div_eq_of_lt p.isLt, zero_add]
  dsimp only [unionOct, mkUnionPortal]
  have hfin : (⟨((flatOct oct).val * portalCount r + p.val) / portalCount r,
      Nat.div_lt_of_lt_mul (by
        have h := (mkUnionPortal r oct p).isLt
        dsimp only [unionCount, mkUnionPortal] at h
        linarith)⟩ : Fin 8) = flatOct oct := Fin.ext hd
  rw [hfin, unflatOct_flatOct]

/-- `unionChild (mkUnionPortal r oct p) = p`. -/
@[simp] theorem unionChild_mkUnionPortal (r : ℕ) (oct : Coord3D 2) (p : Portal r) :
    unionChild (mkUnionPortal r oct p) = p := by
  refine Fin.ext ?_
  dsimp only [unionChild, mkUnionPortal]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]

/-- `mkUnionPortal r (unionOct u) (unionChild u) = u`. -/
@[simp] theorem mkUnionPortal_eta {r : ℕ} (u : UnionPortal r) :
    mkUnionPortal r (unionOct u) (unionChild u) = u := by
  refine Fin.ext ?_
  dsimp only [mkUnionPortal, unionOct, unionChild]
  rw [flatOct_unflatOct]
  change (u.val / portalCount r) * portalCount r + u.val % portalCount r = u.val
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Dyadic subcube predicate: voxel `v : Coord3D (2 ^ q)` lies in the level-`r` subcube at origin
`(ox, oy, oz)`. -/
@[expose] def inSubcube {q : ℕ} (r ox oy oz : ℕ) (v : Coord3D (2 ^ q)) : Prop :=
  ox ≤ v.1.val ∧ v.1.val < ox + 2 ^ r ∧
  oy ≤ v.2.1.val ∧ v.2.1.val < oy + 2 ^ r ∧
  oz ≤ v.2.2.val ∧ v.2.2.val < oz + 2 ^ r

theorem inSubcube_iff {q : ℕ} (r ox oy oz : ℕ) (v : Coord3D (2 ^ q)) :
    inSubcube r ox oy oz v ↔
      ox ≤ v.1.val ∧ v.1.val < ox + 2 ^ r ∧
      oy ≤ v.2.1.val ∧ v.2.1.val < oy + 2 ^ r ∧
      oz ≤ v.2.2.val ∧ v.2.2.val < oz + 2 ^ r := Iff.rfl

/-- Decidability of `inSubcube`. -/
instance instDecidableInSubcube {q : ℕ} (r ox oy oz : ℕ) (v : Coord3D (2 ^ q)) :
    Decidable (inSubcube r ox oy oz v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Local 3-D coordinate inside a level-`r` subcube of a face slot `(f, u, v)`. -/
@[expose] def faceLocalCoord (r : ℕ) (f : Fin 6) (u v : Fin (2 ^ r)) : Coord3D (2 ^ r) :=
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hmax : 2 ^ r - 1 < 2 ^ r := by omega
  match f with
  | ⟨0, _⟩ => (⟨0, hpos⟩, u, v)
  | ⟨1, _⟩ => (⟨2 ^ r - 1, hmax⟩, u, v)
  | ⟨2, _⟩ => (u, ⟨0, hpos⟩, v)
  | ⟨3, _⟩ => (u, ⟨2 ^ r - 1, hmax⟩, v)
  | ⟨4, _⟩ => (u, v, ⟨0, hpos⟩)
  | ⟨5, _⟩ => (u, v, ⟨2 ^ r - 1, hmax⟩)

theorem faceLocalCoord_zero (f : Fin 6) (u v : Fin (2 ^ 0)) :
    faceLocalCoord 0 f u v = (0, 0, 0) := by
  fin_cases f <;> exact Prod.ext (Fin.ext (by dsimp only [faceLocalCoord]; omega))
    (Prod.ext (Fin.ext (by dsimp only [faceLocalCoord]; omega))
      (Fin.ext (by dsimp only [faceLocalCoord]; omega)))

/-- Underlying voxel in `Coord3D (2 ^ q)` of a portal `p : Portal r` of subcube `(r, ox, oy, oz)`
in maze `M`, returning `none` if the portal is inactive (black voxel or `start`/`finish` outside
the subcube). -/
@[expose] def portalVoxel {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
    (p : Portal r) : Option (Coord3D (2 ^ q)) :=
  if hp : p.val < 6 * 4 ^ r then
    have h4pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
    have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    let f : Fin 6 := ⟨p.val / 4 ^ r, Nat.div_lt_of_lt_mul (by linarith)⟩
    let rem := p.val % 4 ^ r
    have hrem : rem < 2 ^ r * 2 ^ r := by
      have : 4 ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
      rw [← this]; exact Nat.mod_lt _ h4pos
    let u : Fin (2 ^ r) := ⟨rem / 2 ^ r, Nat.div_lt_of_lt_mul hrem⟩
    let v : Fin (2 ^ r) := ⟨rem % 2 ^ r, Nat.mod_lt _ h2pos⟩
    let loc := faceLocalCoord r f u v
    let c : Coord3D (2 ^ q) :=
      (⟨ox + loc.1.val, by have := loc.1.isLt; omega⟩,
       ⟨oy + loc.2.1.val, by have := loc.2.1.isLt; omega⟩,
       ⟨oz + loc.2.2.val, by have := loc.2.2.isLt; omega⟩)
    if M.isWhite c then some c else none
  else if p.val = 6 * 4 ^ r then
    if inSubcube r ox oy oz M.start then some M.start else none
  else
    if inSubcube r ox oy oz M.finish then some M.finish else none

theorem portalVoxel_start {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q) :
    portalVoxel M r ox oy oz hfit (startPortal r) =
      if inSubcube r ox oy oz M.start then some M.start else none := by
  simp [portalVoxel, startPortal]

theorem portalVoxel_finish {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q) :
    portalVoxel M r ox oy oz hfit (finishPortal r) =
      if inSubcube r ox oy oz M.finish then some M.finish else none := by
  simp [portalVoxel, finishPortal]

theorem portalVoxel_zero_isSome {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q) (p : Portal 0) :
    let v : Coord3D (2 ^ q) := (⟨ox, by omega⟩, ⟨oy, by omega⟩, ⟨oz, by omega⟩)
    (portalVoxel M 0 ox oy oz hfit p).isSome =
      if p.val < 6 then M.isWhite v
      else if p.val = 6 then decide (v = M.start)
      else decide (v = M.finish) := by
  intro v
  have hv_in : ∀ x : Coord3D (2 ^ q), inSubcube 0 ox oy oz x ↔ v = x := fun x => by
    dsimp only [inSubcube, v]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6'⟩
      exact Prod.ext (Fin.ext (by dsimp only; omega))
        (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
    · intro h; rw [← h]
      exact ⟨le_rfl, by dsimp only; omega, le_rfl, by dsimp only; omega,
        le_rfl, by dsimp only; omega⟩
  dsimp only [portalVoxel]
  by_cases hlt : p.val < 6
  · have hlt' : p.val < 6 * 4 ^ 0 := by omega
    simp only [hlt, ite_true, hlt', dite_true]
    have hcoord : (⟨ox + (faceLocalCoord 0
        ⟨p.val / 4 ^ 0, Nat.div_lt_of_lt_mul (by linarith)⟩
        ⟨p.val % 4 ^ 0 / 2 ^ 0, Nat.div_lt_of_lt_mul (by simp [Nat.mod_one])⟩
        ⟨p.val % 4 ^ 0 % 2 ^ 0, Nat.mod_lt _ (by decide)⟩).1.val, by omega⟩,
      ⟨oy + (faceLocalCoord 0
        ⟨p.val / 4 ^ 0, Nat.div_lt_of_lt_mul (by linarith)⟩
        ⟨p.val % 4 ^ 0 / 2 ^ 0, Nat.div_lt_of_lt_mul (by simp [Nat.mod_one])⟩
        ⟨p.val % 4 ^ 0 % 2 ^ 0, Nat.mod_lt _ (by decide)⟩).2.1.val, by omega⟩,
      ⟨oz + (faceLocalCoord 0
        ⟨p.val / 4 ^ 0, Nat.div_lt_of_lt_mul (by linarith)⟩
        ⟨p.val % 4 ^ 0 / 2 ^ 0, Nat.div_lt_of_lt_mul (by simp [Nat.mod_one])⟩
        ⟨p.val % 4 ^ 0 % 2 ^ 0, Nat.mod_lt _ (by decide)⟩).2.2.val, by omega⟩) = v := by
      exact Prod.ext (Fin.ext (by simp [v]))
        (Prod.ext (Fin.ext (by simp [v])) (Fin.ext (by simp [v])))
    rw [hcoord]; cases M.isWhite v <;> rfl
  · have hlt' : ¬ p.val < 6 * 4 ^ 0 := by omega
    simp only [hlt, ite_false, hlt', dite_false]
    by_cases h6 : p.val = 6
    · simp only [h6, ite_true, hv_in]; by_cases hs : v = M.start <;> simp [hs]
    · have h6' : p.val ≠ 6 * 4 ^ 0 := by omega
      simp only [h6, ite_false, h6', hv_in]; by_cases hf : v = M.finish <;> simp [hf]

/-- Every active portal voxel lies inside the subcube and is white. -/
theorem portalVoxel_spec {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
    (p : Portal r) {v : Coord3D (2 ^ q)}
    (hv : portalVoxel M r ox oy oz hfit p = some v) :
    inSubcube r ox oy oz v ∧ M.isWhite v = true := by
  dsimp only [portalVoxel] at hv
  by_cases h1 : p.val < 6 * 4 ^ r
  · simp only [h1, dite_true] at hv
    set loc := faceLocalCoord r
      ⟨p.val / 4 ^ r, Nat.div_lt_of_lt_mul (by linarith)⟩
      ⟨p.val % 4 ^ r / 2 ^ r, Nat.div_lt_of_lt_mul (by
        have h4 : 4 ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
        rw [← h4]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))⟩
      ⟨p.val % 4 ^ r % 2 ^ r, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    set c : Coord3D (2 ^ q) :=
      (⟨ox + loc.1.val, by have := loc.1.isLt; omega⟩,
       ⟨oy + loc.2.1.val, by have := loc.2.1.isLt; omega⟩,
       ⟨oz + loc.2.2.val, by have := loc.2.2.isLt; omega⟩)
    by_cases h2 : M.isWhite c = true
    · simp only [h2, ite_true] at hv
      injection hv with hEq; subst hEq
      have h1lt := loc.1.isLt
      have h2lt := loc.2.1.isLt
      have h3lt := loc.2.2.isLt
      dsimp only [inSubcube, c]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, h2⟩
    · simp [h2] at hv
  · simp only [h1, dite_false] at hv
    by_cases h3 : p.val = 6 * 4 ^ r
    · simp only [h3, ite_true] at hv
      by_cases h4 : inSubcube r ox oy oz M.start
      · simp only [h4, ite_true] at hv
        injection hv with hEq; subst hEq
        exact ⟨h4, M.start_white⟩
      · simp [h4] at hv
    · simp only [h3, ite_false] at hv
      by_cases h5 : inSubcube r ox oy oz M.finish
      · simp only [h5, ite_true] at hv
        injection hv with hEq; subst hEq
        exact ⟨h5, M.finish_white⟩
      · simp [h5] at hv

/-- Evaluation of `portalVoxel` on `facePortal r f u v`. -/
theorem portalVoxel_facePortal {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
    (f : Fin 6) (u v : Fin (2 ^ r)) :
    let loc := faceLocalCoord r f u v
    let c : Coord3D (2 ^ q) :=
      (⟨ox + loc.1.val, by have := loc.1.isLt; omega⟩,
       ⟨oy + loc.2.1.val, by have := loc.2.1.isLt; omega⟩,
       ⟨oz + loc.2.2.val, by have := loc.2.2.isLt; omega⟩)
    portalVoxel M r ox oy oz hfit (facePortal r f u v) = if M.isWhite c then some c else none := by
  have h4pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have h4 : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
  have huv : u.val * 2 ^ r + v.val < 4 ^ r := by
    calc u.val * 2 ^ r + v.val < u.val * 2 ^ r + 2 ^ r := by omega
      _ = (u.val + 1) * 2 ^ r := by ring
      _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right _ u.isLt
      _ = 4 ^ r := h4
  have hlt : (facePortal r f u v).val < 6 * 4 ^ r := facePortal_lt r f u v
  have hf : (facePortal r f u v).val / 4 ^ r = f.val := by
    dsimp only [facePortal]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h4pos, Nat.div_eq_of_lt huv, zero_add]
  have hrem : (facePortal r f u v).val % 4 ^ r = u.val * 2 ^ r + v.val := by
    dsimp only [facePortal]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt huv]
  have hu : (u.val * 2 ^ r + v.val) / 2 ^ r = u.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2pos, Nat.div_eq_of_lt v.isLt, zero_add]
  have hv : (u.val * 2 ^ r + v.val) % 2 ^ r = v.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  dsimp only [portalVoxel]
  simp only [hlt, dite_true]
  have hrem_lt : (facePortal r f u v).val % 4 ^ r < 2 ^ r * 2 ^ r := by
    rw [h4]; exact Nat.mod_lt _ h4pos
  have hf' : (⟨(facePortal r f u v).val / 4 ^ r,
      Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 6) = f := Fin.ext hf
  have hu' : (⟨(facePortal r f u v).val % 4 ^ r / 2 ^ r,
      Nat.div_lt_of_lt_mul hrem_lt⟩ : Fin (2 ^ r)) = u := Fin.ext (by dsimp only; rw [hrem, hu])
  have hv' : (⟨(facePortal r f u v).val % 4 ^ r % 2 ^ r,
      Nat.mod_lt _ h2pos⟩ : Fin (2 ^ r)) = v := Fin.ext (by dsimp only; rw [hrem, hv])
  have hloc : faceLocalCoord r
      ⟨(facePortal r f u v).val / 4 ^ r, Nat.div_lt_of_lt_mul (by linarith)⟩
      ⟨(facePortal r f u v).val % 4 ^ r / 2 ^ r, Nat.div_lt_of_lt_mul hrem_lt⟩
      ⟨(facePortal r f u v).val % 4 ^ r % 2 ^ r, Nat.mod_lt _ h2pos⟩ = faceLocalCoord r f u v := by
    rw [hf', hu', hv']
  have h1 : ∀ (a b : Coord3D (2 ^ r)), a = b →
      (let ca : Coord3D (2 ^ q) :=
        (⟨ox + a.1.val, by have := a.1.isLt; omega⟩,
         ⟨oy + a.2.1.val, by have := a.2.1.isLt; omega⟩,
         ⟨oz + a.2.2.val, by have := a.2.2.isLt; omega⟩)
       if M.isWhite ca then some ca else none) =
      (let cb : Coord3D (2 ^ q) :=
        (⟨ox + b.1.val, by have := b.1.isLt; omega⟩,
         ⟨oy + b.2.1.val, by have := b.2.1.isLt; omega⟩,
         ⟨oz + b.2.2.val, by have := b.2.2.isLt; omega⟩)
       if M.isWhite cb then some cb else none) := fun a b hab => by subst hab; rfl
  exact h1 _ _ hloc

/-- Every white voxel on the boundary of subcube `(r, ox, oy, oz)` is hit by some `facePortal`
with index `< 6 * 4 ^ r`. -/
theorem exists_facePortal_of_boundary {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
    {v : Coord3D (2 ^ q)} (hin : inSubcube r ox oy oz v) (hw : M.isWhite v = true)
    (hbdr : v.1.val = ox ∨ v.1.val = ox + 2 ^ r - 1 ∨
            v.2.1.val = oy ∨ v.2.1.val = oy + 2 ^ r - 1 ∨
            v.2.2.val = oz ∨ v.2.2.val = oz + 2 ^ r - 1) :
    ∃ p : Portal r, p.val < 6 * 4 ^ r ∧ portalVoxel M r ox oy oz hfit p = some v := by
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  dsimp only [inSubcube] at hin
  have hclose : ∀ (f : Fin 6) (u w : Fin (2 ^ r)),
      ox + (faceLocalCoord r f u w).1.val = v.1.val →
      oy + (faceLocalCoord r f u w).2.1.val = v.2.1.val →
      oz + (faceLocalCoord r f u w).2.2.val = v.2.2.val →
      ∃ p : Portal r, p.val < 6 * 4 ^ r ∧ portalVoxel M r ox oy oz hfit p = some v := by
    intro f u w hx hy hz
    refine ⟨facePortal r f u w, facePortal_lt r f u w, ?_⟩
    rw [portalVoxel_facePortal]
    have hEq : ((⟨ox + (faceLocalCoord r f u w).1.val,
          by have := (faceLocalCoord r f u w).1.isLt; omega⟩,
        ⟨oy + (faceLocalCoord r f u w).2.1.val,
          by have := (faceLocalCoord r f u w).2.1.isLt; omega⟩,
        ⟨oz + (faceLocalCoord r f u w).2.2.val,
          by have := (faceLocalCoord r f u w).2.2.isLt; omega⟩) : Coord3D (2 ^ q)) = v :=
      Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hz))
    rw [hEq, hw]
    rfl
  rcases hbdr with hx0 | hx1 | hy0 | hy1 | hz0 | hz1
  · exact hclose 0 ⟨v.2.1.val - oy, by omega⟩ ⟨v.2.2.val - oz, by omega⟩
      (by dsimp only [faceLocalCoord]; omega) (by dsimp only [faceLocalCoord]; omega)
      (by dsimp only [faceLocalCoord]; omega)
  · exact hclose 1 ⟨v.2.1.val - oy, by omega⟩ ⟨v.2.2.val - oz, by omega⟩
      (by dsimp only [faceLocalCoord]; omega) (by dsimp only [faceLocalCoord]; omega)
      (by dsimp only [faceLocalCoord]; omega)
  · exact hclose 2 ⟨v.1.val - ox, by omega⟩ ⟨v.2.2.val - oz, by omega⟩
      (by dsimp only [faceLocalCoord]; omega) (by dsimp only [faceLocalCoord]; omega)
      (by dsimp only [faceLocalCoord]; omega)
  · exact hclose 3 ⟨v.1.val - ox, by omega⟩ ⟨v.2.2.val - oz, by omega⟩
      (by dsimp only [faceLocalCoord]; omega) (by dsimp only [faceLocalCoord]; omega)
      (by dsimp only [faceLocalCoord]; omega)
  · exact hclose 4 ⟨v.1.val - ox, by omega⟩ ⟨v.2.1.val - oy, by omega⟩
      (by dsimp only [faceLocalCoord]; omega) (by dsimp only [faceLocalCoord]; omega)
      (by dsimp only [faceLocalCoord]; omega)
  · exact hclose 5 ⟨v.1.val - ox, by omega⟩ ⟨v.2.1.val - oy, by omega⟩
      (by dsimp only [faceLocalCoord]; omega) (by dsimp only [faceLocalCoord]; omega)
      (by dsimp only [faceLocalCoord]; omega)

/-- If `v ∈ Q` and `w ∉ Q` are face-adjacent (`dist3D v w = 1`), then `v` lies on the boundary of
subcube `Q`. -/
theorem boundary_of_step_out {q : ℕ} {r ox oy oz : ℕ} {v w : Coord3D (2 ^ q)}
    (hv : inSubcube r ox oy oz v) (hw : ¬ inSubcube r ox oy oz w) (hd : dist3D v w = 1) :
    v.1.val = ox ∨ v.1.val = ox + 2 ^ r - 1 ∨
    v.2.1.val = oy ∨ v.2.1.val = oy + 2 ^ r - 1 ∨
    v.2.2.val = oz ∨ v.2.2.val = oz + 2 ^ r - 1 := by
  dsimp only [inSubcube] at hv hw
  rw [dist3D_eq] at hd
  dsimp only [Nat.dist] at hd
  omega

/-! ### Static Parent-to-Child Portal Mapping and Inter-Child Adjacency -/

/-- For a parent face portal `p : Portal (r + 1)` with `p.val < 6 * 4 ^ (r + 1)`, its unique
corresponding child portal in `UnionPortal r`. (For `start`/`finish`, this returns a default slot;
use `parentCandPortals` for all cases.) -/
@[expose] def parentFaceToUnion (r : ℕ) (p : Portal (r + 1)) : UnionPortal r :=
  if hp : p.val < 6 * 4 ^ (r + 1) then
    have h4pos : 0 < 4 ^ (r + 1) := Nat.pow_pos (by decide)
    have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    let f : Fin 6 := ⟨p.val / 4 ^ (r + 1), Nat.div_lt_of_lt_mul (by linarith)⟩
    let rem := p.val % 4 ^ (r + 1)
    have hrem : rem < 2 ^ (r + 1) * 2 ^ (r + 1) := by
      have : 4 ^ (r + 1) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← mul_pow]; norm_num
      rw [← this]; exact Nat.mod_lt _ h4pos
    let u : Fin (2 ^ (r + 1)) := ⟨rem / 2 ^ (r + 1), Nat.div_lt_of_lt_mul hrem⟩
    let v : Fin (2 ^ (r + 1)) := ⟨rem % 2 ^ (r + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have h2s : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
    let bu : Fin 2 := ⟨u.val / 2 ^ r, Nat.div_lt_of_lt_mul (by rw [← h2s]; exact u.isLt)⟩
    let bv : Fin 2 := ⟨v.val / 2 ^ r, Nat.div_lt_of_lt_mul (by rw [← h2s]; exact v.isLt)⟩
    let lu : Fin (2 ^ r) := ⟨u.val % 2 ^ r, Nat.mod_lt _ h2pos⟩
    let lv : Fin (2 ^ r) := ⟨v.val % 2 ^ r, Nat.mod_lt _ h2pos⟩
    let oct : Coord3D 2 := match f with
      | ⟨0, _⟩ => (0, bu, bv)
      | ⟨1, _⟩ => (1, bu, bv)
      | ⟨2, _⟩ => (bu, 0, bv)
      | ⟨3, _⟩ => (bu, 1, bv)
      | ⟨4, _⟩ => (bu, bv, 0)
      | ⟨5, _⟩ => (bu, bv, 1)
    mkUnionPortal r oct (facePortal r f lu lv)
  else
    mkUnionPortal r (0, 0, 0) (startPortal r)

theorem parentFaceToUnion_child_lt (r : ℕ) {p : Portal (r + 1)} (hp : p.val < 6 * 4 ^ (r + 1)) :
    (unionChild (parentFaceToUnion r p)).val < 6 * 4 ^ r := by
  dsimp only [parentFaceToUnion]
  rw [dite_eq_left_of_eq_true (eq_true hp), unionChild_mkUnionPortal]
  exact facePortal_lt r _ _ _

theorem parentFaceToUnion_inj (r : ℕ) {p₁ p₂ : Portal (r + 1)}
    (hlt₁ : p₁.val < 6 * 4 ^ (r + 1)) (hlt₂ : p₂.val < 6 * 4 ^ (r + 1))
    (hpf : parentFaceToUnion r p₁ = parentFaceToUnion r p₂) : p₁ = p₂ := by
  dsimp only [parentFaceToUnion] at hpf
  rw [dite_eq_left_of_eq_true (eq_true hlt₁), dite_eq_left_of_eq_true (eq_true hlt₂)] at hpf
  have hchild := congrArg unionChild hpf
  have hoct := congrArg unionOct hpf
  simp only [unionChild_mkUnionPortal, unionOct_mkUnionPortal] at hchild hoct
  have h4pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have h4eq : 4 ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  have h4s : 4 ^ (r + 1) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← mul_pow]; norm_num
  set f₁ : Fin 6 := ⟨p₁.val / 4 ^ (r + 1), Nat.div_lt_of_lt_mul (by linarith)⟩
  set f₂ : Fin 6 := ⟨p₂.val / 4 ^ (r + 1), Nat.div_lt_of_lt_mul (by linarith)⟩
  set rem₁ := p₁.val % 4 ^ (r + 1); set rem₂ := p₂.val % 4 ^ (r + 1)
  set u₁ := rem₁ / 2 ^ (r + 1); set v₁ := rem₁ % 2 ^ (r + 1)
  set u₂ := rem₂ / 2 ^ (r + 1); set v₂ := rem₂ % 2 ^ (r + 1)
  have hface_val : f₁.val * 4 ^ r + (u₁ % 2 ^ r * 2 ^ r + v₁ % 2 ^ r) =
      f₂.val * 4 ^ r + (u₂ % 2 ^ r * 2 ^ r + v₂ % 2 ^ r) := by
    simpa only [facePortal_val] using congrArg Fin.val hchild
  have hrem_lt : ∀ a b : ℕ, a % 2 ^ r * 2 ^ r + b % 2 ^ r < 4 ^ r := fun a b => by
    have ha := Nat.mod_lt a h2pos; have hb := Nat.mod_lt b h2pos
    have : a % 2 ^ r * 2 ^ r + 2 ^ r ≤ 2 ^ r * 2 ^ r := by
      calc a % 2 ^ r * 2 ^ r + 2 ^ r = (a % 2 ^ r + 1) * 2 ^ r := by ring
        _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) ha
    omega
  have hrem1_lt := hrem_lt u₁ v₁; have hrem2_lt := hrem_lt u₂ v₂
  have hf_eq : f₁.val = f₂.val := by
    have hdiv := congrArg (· / 4 ^ r) hface_val
    rw [Nat.add_comm _ (u₁ % 2 ^ r * 2 ^ r + v₁ % 2 ^ r), Nat.add_mul_div_right _ _ h4pos,
      Nat.div_eq_of_lt hrem1_lt, zero_add, Nat.add_comm _ (u₂ % 2 ^ r * 2 ^ r + v₂ % 2 ^ r),
      Nat.add_mul_div_right _ _ h4pos, Nat.div_eq_of_lt hrem2_lt, zero_add] at hdiv
    exact hdiv
  have hmod_uv : u₁ % 2 ^ r * 2 ^ r + v₁ % 2 ^ r = u₂ % 2 ^ r * 2 ^ r + v₂ % 2 ^ r := by
    rw [hf_eq] at hface_val; omega
  have hu_mod : u₁ % 2 ^ r = u₂ % 2 ^ r := by
    have hdiv := congrArg (· / 2 ^ r) hmod_uv
    rw [Nat.add_comm _ (v₁ % 2 ^ r), Nat.add_mul_div_right _ _ h2pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ h2pos), zero_add, Nat.add_comm _ (v₂ % 2 ^ r),
      Nat.add_mul_div_right _ _ h2pos, Nat.div_eq_of_lt (Nat.mod_lt _ h2pos), zero_add] at hdiv
    exact hdiv
  have hv_mod : v₁ % 2 ^ r = v₂ % 2 ^ r := by rw [hu_mod] at hmod_uv; omega
  have hf_fin : f₁ = f₂ := Fin.ext hf_eq
  rw [hf_fin] at hoct
  have hbu_bv : u₁ / 2 ^ r = u₂ / 2 ^ r ∧ v₁ / 2 ^ r = v₂ / 2 ^ r := by
    rcases f₂ with ⟨fv, hfv⟩
    match fv, hfv with
    | 0, _ | 1, _ =>
      exact ⟨congrArg (fun t => t.2.1.val) hoct, congrArg (fun t => t.2.2.val) hoct⟩
    | 2, _ | 3, _ =>
      exact ⟨congrArg (fun t => t.1.val) hoct, congrArg (fun t => t.2.2.val) hoct⟩
    | 4, _ | 5, _ =>
      exact ⟨congrArg (fun t => t.1.val) hoct, congrArg (fun t => t.2.1.val) hoct⟩
  have hu_eq : u₁ = u₂ := by
    rw [← Nat.div_add_mod u₁ (2 ^ r), ← Nat.div_add_mod u₂ (2 ^ r), hbu_bv.1, hu_mod]
  have hv_eq : v₁ = v₂ := by
    rw [← Nat.div_add_mod v₁ (2 ^ r), ← Nat.div_add_mod v₂ (2 ^ r), hbu_bv.2, hv_mod]
  have hrem_eq : rem₁ = rem₂ := by
    rw [← Nat.div_add_mod rem₁ (2 ^ (r + 1)), ← Nat.div_add_mod rem₂ (2 ^ (r + 1))]
    exact congrArg₂ (· + ·) (congrArg (2 ^ (r + 1) * ·) hu_eq) hv_eq
  exact Fin.ext (by
    rw [← Nat.div_add_mod p₁.val (4 ^ (r + 1)), ← Nat.div_add_mod p₂.val (4 ^ (r + 1))]
    exact congrArg₂ (· + ·) (congrArg (4 ^ (r + 1) * ·) hf_eq) hrem_eq)

/-- Static candidate list (length 1 for faces, length 8 for `start`/`finish`) of `UnionPortal r`
entries corresponding to a parent portal `p : Portal (r + 1)`. For any maze `M`, at most one
candidate in `parentCandPortals r p` is active, and its voxel equals `portalVoxel M (r+1) ... p`. -/
@[expose] def parentCandPortals (r : ℕ) (p : Portal (r + 1)) : List (UnionPortal r) :=
  if p.val < 6 * 4 ^ (r + 1) then
    [parentFaceToUnion r p]
  else if p.val = 6 * 4 ^ (r + 1) then
    (List.finRange 8).map fun idx => mkUnionPortal r (unflatOct idx) (startPortal r)
  else
    (List.finRange 8).map fun idx => mkUnionPortal r (unflatOct idx) (finishPortal r)

theorem parentCandPortals_eq (r : ℕ) (p : Portal (r + 1)) :
    parentCandPortals r p =
      if p.val < 6 * 4 ^ (r + 1) then [parentFaceToUnion r p]
      else if p.val = 6 * 4 ^ (r + 1) then
        (List.finRange 8).map fun idx => mkUnionPortal r (unflatOct idx) (startPortal r)
      else (List.finRange 8).map fun idx => mkUnionPortal r (unflatOct idx) (finishPortal r) := rfl

/-- Child subcube origin inside a level-`(r + 1)` subcube at `(ox, oy, oz)`. -/
@[expose] def childOrigin (r ox oy oz : ℕ) (oct : Coord3D 2) : ℕ × ℕ × ℕ :=
  (ox + oct.1.val * 2 ^ r, oy + oct.2.1.val * 2 ^ r, oz + oct.2.2.val * 2 ^ r)

@[simp] theorem childOrigin_fst (r ox oy oz : ℕ) (oct : Coord3D 2) :
    (childOrigin r ox oy oz oct).1 = ox + oct.1.val * 2 ^ r := rfl

@[simp] theorem childOrigin_snd_fst (r ox oy oz : ℕ) (oct : Coord3D 2) :
    (childOrigin r ox oy oz oct).2.1 = oy + oct.2.1.val * 2 ^ r := rfl

@[simp] theorem childOrigin_snd_snd (r ox oy oz : ℕ) (oct : Coord3D 2) :
    (childOrigin r ox oy oz oct).2.2 = oz + oct.2.2.val * 2 ^ r := rfl

/-- Fit proof for child octant `oct` inside a fitting level-`(r + 1)` subcube. -/
theorem childFit {q r ox oy oz : ℕ}
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (oct : Coord3D 2) :
    (childOrigin r ox oy oz oct).1 + 2 ^ r ≤ 2 ^ q ∧
    (childOrigin r ox oy oz oct).2.1 + 2 ^ r ≤ 2 ^ q ∧
    (childOrigin r ox oy oz oct).2.2 + 2 ^ r ≤ 2 ^ q := by
  dsimp only [childOrigin]
  rcases hfit with ⟨hx, hy, hz⟩
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  rcases oct with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-- Underlying voxel in `Coord3D (2 ^ q)` of a union portal `u : UnionPortal r`. -/
@[expose] def unionVoxel {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (u : UnionPortal r) : Option (Coord3D (2 ^ q)) :=
  let oct := unionOct u
  let o := childOrigin r ox oy oz oct
  portalVoxel M r o.1 o.2.1 o.2.2 (childFit hfit oct) (unionChild u)

theorem unionVoxel_eq {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (u : UnionPortal r) :
    unionVoxel M r ox oy oz hfit u =
      portalVoxel M r (childOrigin r ox oy oz (unionOct u)).1
        (childOrigin r ox oy oz (unionOct u)).2.1
        (childOrigin r ox oy oz (unionOct u)).2.2
        (childFit hfit (unionOct u)) (unionChild u) := rfl

/-- Static inter-octant adjacency predicate on `UnionPortal r` (maze-independent!): `true` iff
`u₁` and `u₂` lie in distinct child octants and their geometric face coordinates are face-adjacent
across an internal dividing plane of the `(r + 1)`-cube. -/
@[expose] def staticUnionAdj (r : ℕ) (u₁ u₂ : UnionPortal r) : Bool :=
  let o₁ := unionOct u₁
  let o₂ := unionOct u₂
  let p₁ := unionChild u₁
  let p₂ := unionChild u₂
  if hc : o₁ ≠ o₂ ∧ p₁.val < 6 * 4 ^ r ∧ p₂.val < 6 * 4 ^ r then
    have h4pos : 0 < 4 ^ r := Nat.pow_pos (by decide)
    have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    let f₁ : Fin 6 := ⟨p₁.val / 4 ^ r, Nat.div_lt_of_lt_mul (by linarith [hc.2.1])⟩
    let f₂ : Fin 6 := ⟨p₂.val / 4 ^ r, Nat.div_lt_of_lt_mul (by linarith [hc.2.2])⟩
    let rem₁ := p₁.val % 4 ^ r
    let rem₂ := p₂.val % 4 ^ r
    have h4 : 4 ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
    let loc₁ := faceLocalCoord r f₁
      ⟨rem₁ / 2 ^ r, Nat.div_lt_of_lt_mul (by rw [← h4]; exact Nat.mod_lt _ h4pos)⟩
      ⟨rem₁ % 2 ^ r, Nat.mod_lt _ h2pos⟩
    let loc₂ := faceLocalCoord r f₂
      ⟨rem₂ / 2 ^ r, Nat.div_lt_of_lt_mul (by rw [← h4]; exact Nat.mod_lt _ h4pos)⟩
      ⟨rem₂ % 2 ^ r, Nat.mod_lt _ h2pos⟩
    let x₁ := o₁.1.val * 2 ^ r + loc₁.1.val
    let y₁ := o₁.2.1.val * 2 ^ r + loc₁.2.1.val
    let z₁ := o₁.2.2.val * 2 ^ r + loc₁.2.2.val
    let x₂ := o₂.1.val * 2 ^ r + loc₂.1.val
    let y₂ := o₂.2.1.val * 2 ^ r + loc₂.2.1.val
    let z₂ := o₂.2.2.val * 2 ^ r + loc₂.2.2.val
    decide (Nat.dist x₁ x₂ + Nat.dist y₁ y₂ + Nat.dist z₁ z₂ = 1)
  else false

theorem staticUnionAdj_child_lt {r : ℕ} {u₁ u₂ : UnionPortal r}
    (h : staticUnionAdj r u₁ u₂ = true) :
    (unionChild u₁).val < 6 * 4 ^ r ∧ (unionChild u₂).val < 6 * 4 ^ r := by
  dsimp only [staticUnionAdj] at h
  split_ifs at h with hc
  exact ⟨hc.2.1, hc.2.2⟩

/-- `staticUnionAdj r u₁ u₂ = true` iff `u₁, u₂` are face portals in distinct octants whose voxels
(when active) are face-adjacent (`dist3D = 1`). -/
theorem staticUnionAdj_spec {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    {u₁ u₂ : UnionPortal r} {v₁ v₂ : Coord3D (2 ^ q)}
    (hv₁ : unionVoxel M r ox oy oz hfit u₁ = some v₁)
    (hv₂ : unionVoxel M r ox oy oz hfit u₂ = some v₂)
    (hp₁ : (unionChild u₁).val < 6 * 4 ^ r) (hp₂ : (unionChild u₂).val < 6 * 4 ^ r)
    (hne : unionOct u₁ ≠ unionOct u₂) :
    staticUnionAdj r u₁ u₂ = true ↔ dist3D v₁ v₂ = 1 := by
  dsimp only [unionVoxel, portalVoxel, childOrigin] at hv₁ hv₂
  simp only [hp₁, hp₂, dite_true] at hv₁ hv₂
  split_ifs at hv₁ with hw₁
  · split_ifs at hv₂ with hw₂
    · injection hv₁ with heq₁; injection hv₂ with heq₂
      subst heq₁; subst heq₂
      dsimp only [staticUnionAdj]
      have hc : unionOct u₁ ≠ unionOct u₂ ∧ (unionChild u₁).val < 6 * 4 ^ r ∧
          (unionChild u₂).val < 6 * 4 ^ r := ⟨hne, hp₁, hp₂⟩
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      simp only [decide_eq_true_eq, dist3D_eq]
      have hd : ∀ a b c : ℕ, Nat.dist (a + b) (a + c) = Nat.dist b c := fun a b c => by
        unfold Nat.dist; omega
      simp only [Nat.add_assoc, hd]

/-- `parentCandPortals` exactness: for every parent portal `p : Portal (r + 1)`, the active
voxels among `parentCandPortals r p` consist of `portalVoxel M (r + 1) ox oy oz hfit p` (at most
one active candidate). -/
theorem parentCandPortals_spec {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (p : Portal (r + 1)) :
    (∀ u ∈ parentCandPortals r p, ∀ v,
      unionVoxel M r ox oy oz hfit u = some v →
      portalVoxel M (r + 1) ox oy oz hfit p = some v) ∧
    (∀ v, portalVoxel M (r + 1) ox oy oz hfit p = some v →
      ∃! u, u ∈ parentCandPortals r p ∧ unionVoxel M r ox oy oz hfit u = some v) := by
  have h2pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have h4pos : 0 < 4 ^ (r + 1) := Nat.pow_pos (by decide)
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  by_cases hp : p.val < 6 * 4 ^ (r + 1)
  · have hEq : unionVoxel M r ox oy oz hfit (parentFaceToUnion r p) =
        portalVoxel M (r + 1) ox oy oz hfit p := by
      dsimp only [parentFaceToUnion, unionVoxel]
      simp only [hp, dite_true, unionOct_mkUnionPortal, unionChild_mkUnionPortal]
      rw [portalVoxel_facePortal]
      dsimp only [portalVoxel]
      simp only [hp, dite_true]
      -- Show the two `Coord3D (2 ^ q)` points are equal via `fin_cases` on `f : Fin 6`.
      have hface_split : ∀ (f : Fin 6) (u v : Fin (2 ^ (r + 1))),
          let bu : Fin 2 := ⟨u.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := u.isLt; omega)⟩
          let bv : Fin 2 := ⟨v.val / 2 ^ r, Nat.div_lt_of_lt_mul (by have := v.isLt; omega)⟩
          let lu : Fin (2 ^ r) := ⟨u.val % 2 ^ r, Nat.mod_lt _ h2pos⟩
          let lv : Fin (2 ^ r) := ⟨v.val % 2 ^ r, Nat.mod_lt _ h2pos⟩
          let oct : Coord3D 2 := match f with
            | ⟨0, _⟩ => (0, bu, bv) | ⟨1, _⟩ => (1, bu, bv) | ⟨2, _⟩ => (bu, 0, bv)
            | ⟨3, _⟩ => (bu, 1, bv) | ⟨4, _⟩ => (bu, bv, 0) | ⟨5, _⟩ => (bu, bv, 1)
          let o := childOrigin r ox oy oz oct
          let loc := faceLocalCoord r f lu lv
          let ploc := faceLocalCoord (r + 1) f u v
          o.1 + loc.1.val = ox + ploc.1.val ∧
          o.2.1 + loc.2.1.val = oy + ploc.2.1.val ∧
          o.2.2 + loc.2.2.val = oz + ploc.2.2.val := by
        intro f u v
        have hdmU : u.val / 2 ^ r * 2 ^ r + u.val % 2 ^ r = u.val := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        have hdmV : v.val / 2 ^ r * 2 ^ r + v.val % 2 ^ r = v.val := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        fin_cases f <;> dsimp only [childOrigin, faceLocalCoord] <;>
          exact ⟨by omega, by omega, by omega⟩
      have hrem : p.val % 4 ^ (r + 1) < 2 ^ (r + 1) * 2 ^ (r + 1) := by
        have : 4 ^ (r + 1) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← mul_pow]; norm_num
        rw [← this]; exact Nat.mod_lt _ h4pos
      have ⟨h1, h2, h3⟩ := hface_split
        ⟨p.val / 4 ^ (r + 1), Nat.div_lt_of_lt_mul (by linarith)⟩
        ⟨p.val % 4 ^ (r + 1) / 2 ^ (r + 1), Nat.div_lt_of_lt_mul hrem⟩
        ⟨p.val % 4 ^ (r + 1) % 2 ^ (r + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      have hpt : ∀ (loc1 loc2 : Coord3D (2 ^ q)),
          loc1.1.val = loc2.1.val → loc1.2.1.val = loc2.2.1.val → loc1.2.2.val = loc2.2.2.val →
          (if M.isWhite loc1 then some loc1 else none) =
            (if M.isWhite loc2 then some loc2 else none) := by
        intro loc1 loc2 hx hy hz
        have : loc1 = loc2 := Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hz))
        rw [this]
      exact hpt _ _ h1 h2 h3
    constructor
    · intro u hu v hv
      simp only [parentCandPortals, hp, ite_true, List.mem_singleton] at hu
      subst hu
      exact hEq.symm.trans hv
    · intro v hv
      refine ⟨parentFaceToUnion r p, ⟨by simp [parentCandPortals, hp], hEq.trans hv⟩, ?_⟩
      rintro u ⟨hu, _⟩
      simp only [parentCandPortals, hp, ite_true, List.mem_singleton] at hu
      exact hu
  · have hpart : ∀ (w : Coord3D (2 ^ q)),
        inSubcube (r + 1) ox oy oz w ↔
          ∃ oct : Coord3D 2,
            inSubcube r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
              (childOrigin r ox oy oz oct).2.2 w := by
      intro w
      constructor
      · intro hw
        dsimp only [inSubcube] at hw
        refine ⟨(⟨(w.1.val - ox) / 2 ^ r, Nat.div_lt_of_lt_mul (by omega)⟩,
                 ⟨(w.2.1.val - oy) / 2 ^ r, Nat.div_lt_of_lt_mul (by omega)⟩,
                 ⟨(w.2.2.val - oz) / 2 ^ r, Nat.div_lt_of_lt_mul (by omega)⟩), ?_⟩
        dsimp only [inSubcube, childOrigin]
        have hdm1 : (w.1.val - ox) / 2 ^ r * 2 ^ r + (w.1.val - ox) % 2 ^ r = w.1.val - ox := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        have hdm2 : (w.2.1.val - oy) / 2 ^ r * 2 ^ r + (w.2.1.val - oy) % 2 ^ r = w.2.1.val - oy :=
          by rw [Nat.mul_comm, Nat.div_add_mod]
        have hdm3 : (w.2.2.val - oz) / 2 ^ r * 2 ^ r + (w.2.2.val - oz) % 2 ^ r = w.2.2.val - oz :=
          by rw [Nat.mul_comm, Nat.div_add_mod]
        have hm1 : (w.1.val - ox) % 2 ^ r < 2 ^ r := Nat.mod_lt _ h2pos
        have hm2 : (w.2.1.val - oy) % 2 ^ r < 2 ^ r := Nat.mod_lt _ h2pos
        have hm3 : (w.2.2.val - oz) % 2 ^ r < 2 ^ r := Nat.mod_lt _ h2pos
        omega
      · rintro ⟨oct, hoct⟩
        dsimp only [inSubcube, childOrigin] at hoct ⊢
        rcases hoct with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
        have h1 : oct.1.val ≤ 1 := by omega
        have h2 : oct.2.1.val ≤ 1 := by omega
        have h3 : oct.2.2.val ≤ 1 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    have huniq_oct : ∀ (w : Coord3D (2 ^ q)) (oct₁ oct₂ : Coord3D 2),
        inSubcube r (childOrigin r ox oy oz oct₁).1 (childOrigin r ox oy oz oct₁).2.1
          (childOrigin r ox oy oz oct₁).2.2 w →
        inSubcube r (childOrigin r ox oy oz oct₂).1 (childOrigin r ox oy oz oct₂).2.1
          (childOrigin r ox oy oz oct₂).2.2 w → oct₁ = oct₂ := by
      intro w oct₁ oct₂ h₁ h₂
      dsimp only [inSubcube, childOrigin] at h₁ h₂
      have heq : ∀ (a b : Fin 2) (c x : ℕ), c + a.val * 2 ^ r ≤ x → x < c + a.val * 2 ^ r + 2 ^ r →
          c + b.val * 2 ^ r ≤ x → x < c + b.val * 2 ^ r + 2 ^ r → a = b := by
        intro a b c x ha1 ha2 hb1 hb2
        fin_cases a <;> fin_cases b <;> dsimp only at ha1 ha2 hb1 hb2 <;> first | rfl | omega
      exact Prod.ext (heq oct₁.1 oct₂.1 ox w.1.val h₁.1 h₁.2.1 h₂.1 h₂.2.1)
        (Prod.ext (heq oct₁.2.1 oct₂.2.1 oy w.2.1.val h₁.2.2.1 h₁.2.2.2.1 h₂.2.2.1 h₂.2.2.2.1)
          (heq oct₁.2.2 oct₂.2.2 oz w.2.2.val h₁.2.2.2.2.1 h₁.2.2.2.2.2 h₂.2.2.2.2.1 h₂.2.2.2.2.2))
    by_cases hpS : p.val = 6 * 4 ^ (r + 1)
    · have hu_start : ∀ idx : Fin 8,
          unionVoxel M r ox oy oz hfit (mkUnionPortal r (unflatOct idx) (startPortal r)) =
            if inSubcube r (childOrigin r ox oy oz (unflatOct idx)).1
                (childOrigin r ox oy oz (unflatOct idx)).2.1
                (childOrigin r ox oy oz (unflatOct idx)).2.2 M.start
            then some M.start else none := by
        intro idx
        dsimp only [unionVoxel, portalVoxel]
        simp only [unionOct_mkUnionPortal, unionChild_mkUnionPortal, startPortal, lt_self_iff_false,
          dite_false, ite_true]
      constructor
      · intro u hu v hv
        rw [parentCandPortals] at hu
        simp only [hp, ite_false] at hu
        simp only [hpS, ite_true, List.mem_map, List.mem_finRange, true_and] at hu
        obtain ⟨idx, rfl⟩ := hu
        rw [hu_start] at hv
        split_ifs at hv with hin
        · injection hv with hEq; subst hEq
          have hinP : inSubcube (r + 1) ox oy oz M.start := (hpart M.start).mpr ⟨unflatOct idx, hin⟩
          dsimp only [portalVoxel]
          simp only [hp, dite_false]
          simp only [hpS, ite_true, hinP]
      · intro v hv
        dsimp only [portalVoxel] at hv
        simp only [hp, dite_false] at hv
        simp only [hpS, ite_true] at hv
        split_ifs at hv with hinP
        · injection hv with hEq; subst hEq
          obtain ⟨oct, hoct⟩ := (hpart M.start).mp hinP
          refine ⟨mkUnionPortal r oct (startPortal r), ⟨?_, ?_⟩, ?_⟩
          · rw [parentCandPortals]; simp only [hp, ite_false]
            simp only [hpS, ite_true, List.mem_map, List.mem_finRange, true_and]
            exact ⟨flatOct oct, by rw [unflatOct_flatOct]⟩
          · rw [show mkUnionPortal r oct (startPortal r) =
              mkUnionPortal r (unflatOct (flatOct oct)) (startPortal r) by rw [unflatOct_flatOct],
              hu_start, unflatOct_flatOct]
            simp only [hoct, ite_true]
          · rintro u ⟨hu, hv'⟩
            rw [parentCandPortals] at hu; simp only [hp, ite_false] at hu
            simp only [hpS, ite_true, List.mem_map, List.mem_finRange, true_and] at hu
            obtain ⟨idx, rfl⟩ := hu
            rw [hu_start] at hv'
            split_ifs at hv' with hidx
            · rw [huniq_oct M.start (unflatOct idx) oct hidx hoct]
    · have hu_fin : ∀ idx : Fin 8,
          unionVoxel M r ox oy oz hfit (mkUnionPortal r (unflatOct idx) (finishPortal r)) =
            if inSubcube r (childOrigin r ox oy oz (unflatOct idx)).1
                (childOrigin r ox oy oz (unflatOct idx)).2.1
                (childOrigin r ox oy oz (unflatOct idx)).2.2 M.finish
            then some M.finish else none := by
        intro idx
        dsimp only [unionVoxel, portalVoxel]
        simp only [unionOct_mkUnionPortal, unionChild_mkUnionPortal, finishPortal]
        have h1 : ¬ 6 * 4 ^ r + 1 < 6 * 4 ^ r := by omega
        have h2 : ¬ 6 * 4 ^ r + 1 = 6 * 4 ^ r := by omega
        simp only [h1, h2, dite_false, ite_false]
      constructor
      · intro u hu v hv
        rw [parentCandPortals] at hu; simp only [hp, ite_false] at hu
        simp only [hpS, ite_false, List.mem_map, List.mem_finRange, true_and] at hu
        obtain ⟨idx, rfl⟩ := hu
        rw [hu_fin] at hv
        split_ifs at hv with hin
        · injection hv with hEq; subst hEq
          have hinP : inSubcube (r + 1) ox oy oz M.finish :=
            (hpart M.finish).mpr ⟨unflatOct idx, hin⟩
          dsimp only [portalVoxel]
          simp only [hp, dite_false]; simp only [hpS, ite_false, hinP, ite_true]
      · intro v hv
        dsimp only [portalVoxel] at hv
        simp only [hp, dite_false] at hv; simp only [hpS, ite_false] at hv
        split_ifs at hv with hinP
        · injection hv with hEq; subst hEq
          obtain ⟨oct, hoct⟩ := (hpart M.finish).mp hinP
          refine ⟨mkUnionPortal r oct (finishPortal r), ⟨?_, ?_⟩, ?_⟩
          · rw [parentCandPortals]; simp only [hp, ite_false]
            simp only [hpS, ite_false, List.mem_map, List.mem_finRange, true_and]
            exact ⟨flatOct oct, by rw [unflatOct_flatOct]⟩
          · rw [show mkUnionPortal r oct (finishPortal r) =
              mkUnionPortal r (unflatOct (flatOct oct)) (finishPortal r) by rw [unflatOct_flatOct],
              hu_fin, unflatOct_flatOct]
            simp only [hoct, ite_true]
          · rintro u ⟨hu, hv'⟩
            rw [parentCandPortals] at hu; simp only [hp, ite_false] at hu
            simp only [hpS, ite_false, List.mem_map, List.mem_finRange, true_and] at hu
            obtain ⟨idx, rfl⟩ := hu
            rw [hu_fin] at hv'
            split_ifs at hv' with hidx
            · rw [huniq_oct M.finish (unflatOct idx) oct hidx hoct]

/-! ### Subcube Shortest Distances, Bottom-Up Exactness, and Top-Down Path Refinement -/

/-- `SubcubeWalk M r ox oy oz u l` holds iff `u :: l` is a valid white-voxel walk staying entirely
within the level-`r` dyadic subcube `(r, ox, oy, oz)`. -/
@[expose] def SubcubeWalk {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (u : Coord3D (2 ^ q)) (l : List (Coord3D (2 ^ q))) : Prop :=
  M.IsValidWalk u l ∧ ∀ x ∈ u :: l, inSubcube r ox oy oz x

/-- Base-level (`r = 0`) portal distance matrix on a single voxel `(ox, oy, oz)`: two active
portals of the same single white voxel have distance `0` (and `0` portal hops), else `∞`. -/
@[expose] def basePortalDist {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q) :
    Matrix (Portal 0) (Portal 0) MazeWeight :=
  fun p₁ p₂ =>
    if (portalVoxel M 0 ox oy oz hfit p₁).isSome ∧ (portalVoxel M 0 ox oy oz hfit p₂).isSome then
      mkMazeWeight 0 0
    else 0

theorem basePortalDist_apply {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q) (p₁ p₂ : Portal 0) :
    basePortalDist M ox oy oz hfit p₁ p₂ =
      if (portalVoxel M 0 ox oy oz hfit p₁).isSome ∧ (portalVoxel M 0 ox oy oz hfit p₂).isSome then
        mkMazeWeight 0 0
      else 0 := rfl

/-- 1-hop union-graph weight matrix on `UnionPortal r` built from the 8 children's portal distance
matrices `D_child` and static inter-octant face adjacency. -/
@[expose] def unionStepMatrix {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight) :
    Matrix (UnionPortal r) (UnionPortal r) MazeWeight :=
  fun u₁ u₂ =>
    if u₁ = u₂ then 1
    else if unionOct u₁ = unionOct u₂ then
      match readMazeWeight (Dchild (unionOct u₁) (unionChild u₁) (unionChild u₂)) with
      | some (d, _) => mkMazeWeight d 1
      | none => 0
    else if staticUnionAdj r u₁ u₂ &&
        (unionVoxel M r ox oy oz hfit u₁).isSome &&
        (unionVoxel M r ox oy oz hfit u₂).isSome then
      mkMazeWeight 1 1
    else 0

theorem unionStepMatrix_apply {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight) (u₁ u₂ : UnionPortal r) :
    unionStepMatrix M r ox oy oz hfit Dchild u₁ u₂ =
      if u₁ = u₂ then 1
      else if unionOct u₁ = unionOct u₂ then
        match readMazeWeight (Dchild (unionOct u₁) (unionChild u₁) (unionChild u₂)) with
        | some (d, _) => mkMazeWeight d 1
        | none => 0
      else if staticUnionAdj r u₁ u₂ &&
          (unionVoxel M r ox oy oz hfit u₁).isSome &&
          (unionVoxel M r ox oy oz hfit u₂).isSome then
        mkMazeWeight 1 1
      else 0 := rfl

/-- Inductive specification of the exact dyadic portal distance matrix `dyadicDist M r ox oy oz`:
its finite entries match exact shortest `SubcubeWalk` lengths (and have `0` portal hops). -/
@[expose] def IsExactSubcubeDist {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ r ≤ 2 ^ q ∧ oy + 2 ^ r ≤ 2 ^ q ∧ oz + 2 ^ r ≤ 2 ^ q)
    (D : Matrix (Portal r) (Portal r) MazeWeight) : Prop :=
  ∀ p₁ p₂ : Portal r,
    (∀ d hp, readMazeWeight (D p₁ p₂) = some (d, hp) →
      ∃ v₁ v₂ l, portalVoxel M r ox oy oz hfit p₁ = some v₁ ∧
        portalVoxel M r ox oy oz hfit p₂ = some v₂ ∧
        SubcubeWalk M r ox oy oz v₁ l ∧ l.getLastD v₁ = v₂ ∧ l.length = d) ∧
    (∀ v₁ v₂ l, portalVoxel M r ox oy oz hfit p₁ = some v₁ →
      portalVoxel M r ox oy oz hfit p₂ = some v₂ →
      SubcubeWalk M r ox oy oz v₁ l → l.getLastD v₁ = v₂ →
      ∃ d hp, readMazeWeight (D p₁ p₂) = some (d, hp) ∧ d ≤ l.length)

/-- Base case (`r = 0`): `basePortalDist` satisfies `IsExactSubcubeDist`. -/
theorem isExactSubcubeDist_base {q : ℕ} (M : Maze3D (2 ^ q)) (ox oy oz : ℕ)
    (hfit : ox + 2 ^ 0 ≤ 2 ^ q ∧ oy + 2 ^ 0 ≤ 2 ^ q ∧ oz + 2 ^ 0 ≤ 2 ^ q) :
    IsExactSubcubeDist M 0 ox oy oz hfit (basePortalDist M ox oy oz hfit) := by
  intro p₁ p₂
  have hsing : ∀ v₁ v₂ : Coord3D (2 ^ q),
      inSubcube 0 ox oy oz v₁ → inSubcube 0 ox oy oz v₂ → v₁ = v₂ := by
    intro v₁ v₂ h₁ h₂
    dsimp only [inSubcube] at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  constructor
  · intro d hp hread
    dsimp only [basePortalDist] at hread
    split_ifs at hread with hboth
    · rw [readMazeWeight_mk] at hread
      injection hread with hpair
      have hd0 : d = 0 := congrArg Prod.fst hpair |>.symm
      subst hd0
      obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hboth.1
      obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp hboth.2
      obtain ⟨hin₁, hw₁⟩ := portalVoxel_spec M 0 ox oy oz hfit p₁ hv₁
      obtain ⟨hin₂, _⟩ := portalVoxel_spec M 0 ox oy oz hfit p₂ hv₂
      have heq : v₁ = v₂ := hsing v₁ v₂ hin₁ hin₂
      subst heq
      exact ⟨v₁, v₁, [], hv₁, hv₂,
        ⟨hw₁, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hin₁⟩, rfl, rfl⟩
    · simp at hread
  · intro v₁ v₂ l hv₁ hv₂ _ _
    dsimp only [basePortalDist]
    simp only [hv₁, hv₂, Option.isSome_some, and_self, ite_true, readMazeWeight_mk]
    exact ⟨0, 0, rfl, Nat.zero_le _⟩

/-- Every finite entry of `walkWeight (unionStepMatrix ...)` realizes a `SubcubeWalk` in the
parent `(r + 1)`-cube of length equal to `voxelDist`. -/
theorem unionStepMatrix_sound {q : ℕ} (M : Maze3D (2 ^ q)) (r ox oy oz : ℕ)
    (hfit : ox + 2 ^ (r + 1) ≤ 2 ^ q ∧ oy + 2 ^ (r + 1) ≤ 2 ^ q ∧ oz + 2 ^ (r + 1) ≤ 2 ^ q)
    (Dchild : Coord3D 2 → Matrix (Portal r) (Portal r) MazeWeight)
    (hchild : ∀ oct, IsExactSubcubeDist M r (childOrigin r ox oy oz oct).1
      (childOrigin r ox oy oz oct).2.1 (childOrigin r ox oy oz oct).2.2
      (childFit hfit oct) (Dchild oct)) :
    ∀ (u₁ u₂ : UnionPortal r) (d hp : ℕ),
      readMazeWeight (unionStepMatrix M r ox oy oz hfit Dchild u₁ u₂) = some (d, hp) →
      (u₁ = u₂ ∧ d = 0 ∧ hp = 0) ∨
      (∃ v₁ v₂ l, unionVoxel M r ox oy oz hfit u₁ = some v₁ ∧
        unionVoxel M r ox oy oz hfit u₂ = some v₂ ∧
        SubcubeWalk M (r + 1) ox oy oz v₁ l ∧ l.getLastD v₁ = v₂ ∧ l.length = d ∧ hp = 1) := by
  have hsub_lift : ∀ (oct : Coord3D 2) (x : Coord3D (2 ^ q)),
      inSubcube r (childOrigin r ox oy oz oct).1 (childOrigin r ox oy oz oct).2.1
        (childOrigin r ox oy oz oct).2.2 x → inSubcube (r + 1) ox oy oz x := by
    intro oct x hx
    dsimp only [inSubcube, childOrigin] at hx ⊢
    rcases hx with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
    have h1 : oct.1.val ≤ 1 := by omega
    have h2 : oct.2.1.val ≤ 1 := by omega
    have h3 : oct.2.2.val ≤ 1 := by omega
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  intro u₁ u₂ d hp hread
  dsimp only [unionStepMatrix] at hread
  split_ifs at hread with heq hsame hadj
  · left
    rw [one_eq_mkMazeWeight, readMazeWeight_mk] at hread
    injection hread with hpair
    exact ⟨heq, (congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
  · right
    cases hr : readMazeWeight (Dchild (unionOct u₁) (unionChild u₁) (unionChild u₂)) with
    | none => simp [hr] at hread
    | some dp =>
      rw [hr, readMazeWeight_mk] at hread
      injection hread with hpair
      have hd : dp.1 = d := congrArg Prod.fst hpair
      have hhp : 1 = hp := congrArg Prod.snd hpair
      obtain ⟨v₁, v₂, l, hv₁, hv₂, hwalk, hlast, hlen⟩ :=
        (hchild (unionOct u₁) (unionChild u₁) (unionChild u₂)).1 dp.1 dp.2 hr
      refine ⟨v₁, v₂, l, hv₁, ?_, ⟨hwalk.1, fun x hx => hsub_lift (unionOct u₁) x (hwalk.2 x hx)⟩,
        hlast, hlen.trans hd, hhp.symm⟩
      dsimp only [unionVoxel]
      rw [← hsame]
      exact hv₂
  · right
    rw [readMazeWeight_mk] at hread
    injection hread with hpair
    have hd : 1 = d := congrArg Prod.fst hpair
    have hhp : 1 = hp := congrArg Prod.snd hpair
    simp only [Bool.and_eq_true] at hadj
    obtain ⟨⟨hstat, hact₁⟩, hact₂⟩ := hadj
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hact₁
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp hact₂
    obtain ⟨hin₁, hw₁⟩ :=
      portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u₁)) (unionChild u₁) hv₁
    obtain ⟨hin₂, hw₂⟩ :=
      portalVoxel_spec M r _ _ _ (childFit hfit (unionOct u₂)) (unionChild u₂) hv₂
    have hlt₁ : (unionChild u₁).val < 6 * 4 ^ r := by
      dsimp only [staticUnionAdj] at hstat
      split_ifs at hstat with hc
      · exact hc.2.1
    have hlt₂ : (unionChild u₂).val < 6 * 4 ^ r := by
      dsimp only [staticUnionAdj] at hstat
      split_ifs at hstat with hc
      · exact hc.2.2
    have hdist : dist3D v₁ v₂ = 1 :=
      (staticUnionAdj_spec M r ox oy oz hfit hv₁ hv₂ hlt₁ hlt₂ hsame).mp hstat
    refine ⟨v₁, v₂, [v₂], hv₁, hv₂, ⟨⟨hw₁, hdist, hw₂⟩, fun x hx => ?_⟩, rfl, by simp [hd],
      hhp.symm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hsub_lift (unionOct u₁) x hin₁
    · exact hsub_lift (unionOct u₂) x hin₂
  · simp at hread

/-- Multiplicativity of `Cslib.Algorithms.ShortestPaths.walkWeight` over walk concatenation. -/
theorem walkWeight_append {V R : Type*} [Semiring R] (W : Matrix V V R) (u : V)
    (l₁ l₂ : List V) :
    Cslib.Algorithms.ShortestPaths.walkWeight W u (l₁ ++ l₂) =
      Cslib.Algorithms.ShortestPaths.walkWeight W u l₁ *
        Cslib.Algorithms.ShortestPaths.walkWeight W (l₁.getLastD u) l₂ := by
  induction l₁ generalizing u with
  | nil => simp [Cslib.Algorithms.ShortestPaths.walkWeight_nil]
  | cons v tl ih =>
    simp only [List.cons_append, Cslib.Algorithms.ShortestPaths.walkWeight_cons,
      List.getLastD_cons, mul_assoc]
    rw [ih v]

end Papers.arxiv_2412_14441
