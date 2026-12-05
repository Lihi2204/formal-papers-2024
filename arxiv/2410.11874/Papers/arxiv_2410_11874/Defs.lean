module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Analysis.SpecialFunctions.PrincipalLambertW
public import PaperLib.Combinatorics.Enumerative.GouldSequence
public import PaperLib.Combinatorics.Enumerative.BoundedKingPaths
public import PaperLib.Probability.Combinatorics.UniformDistinctOccupancy

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Carriers and Definitions for Percolation Threshold Time-Complexity Analysis

This module establishes the shared mathematical and algorithmic carriers for Daniel García Solla,
*"On the time complexity analysis of numerical percolation threshold estimation"*
(`arXiv:2410.11874`), across 1-, 2-, and 3-dimensional site-percolation grids:

* Moore (8-neighbor) and von Neumann (4-neighbor) simple graphs on `Fin n × Fin m`, the
  1-dimensional path graph on `Fin n` (with graph isomorphism to `mooreGridGraph n 1`), and the
  3-dimensional Moore graph on `Fin n × Fin n × Fin n`.
* Exact connected-component cluster counts `clusterCount`, total cluster sizes `totalClusterSize`
  (`s(n, k)`), aggregate cluster counts `totalClusterCount` (`N(n, k)`), average cluster sizes
  `avgClusterSize` (`c(n, k)`), top-to-bottom site percolation `percolates`, left-to-right
  von Neumann blocking `vonNeumannBlocksLR`, and terminal-state enumerators `terminalStateCount`
  (`p_{n,m}(n, k)`).
* Executable specification of Algorithm 1 (`PercolationState`, `initState`, `dfsHelper`,
  `insertStep`) and its memory footprint `algSpaceUnits n = 3 * n ^ 2 - 2 * n`.
* Hyperbolic cluster-size models, plane-curve curvature, 2D and 3D traversal-reach probability
  scalar fields, continuous and discrete estimators (`ĉ_0`, `ĉ_1`) with image-range normalization,
  recalls of canonical `PaperLib` coupon-collector, Gould, Motzkin, and principal Lambert `W_0`
  declarations, and the best-, worst-, and average-case runtime functionals across dimensions 1–3.
-/

public section

namespace Papers.arxiv_2410_11874

open Finset PaperLib

/-! ### Grid graphs and neighborhoods (`main.tex:95–173`, `1865`, `2869`, `3650`) -/

/-- The eight Moore-neighborhood coordinate displacements from Algorithm 1 (`main.tex:102, 172`). -/
@[expose]
def mooreOffsets : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]

/-- The Moore-neighborhood (8-neighbor / king-move) simple graph on an `n × m` matrix of cells
`Fin n × Fin m` (`main.tex:102, 172`). -/
@[expose]
def mooreGridGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) where
  Adj u v := u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1, by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidability of adjacency in `mooreGridGraph n m`. -/
instance instDecidableRelMooreGridGraph (n m : ℕ) : DecidableRel (mooreGridGraph n m).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1))

/-- The von Neumann (4-neighbor / orthogonal) simple graph on `Fin n × Fin m` (`main.tex:2869`). -/
@[expose]
def vonNeumannGridGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) where
  Adj u v := |(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1
  symm := ⟨fun u v h ↦ by rwa [abs_sub_comm (v.1 : ℤ), abs_sub_comm (v.2 : ℤ)]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Computable decidability of adjacency in `vonNeumannGridGraph n m`. -/
instance instDecidableRelVonNeumannGridGraph (n m : ℕ) :
    DecidableRel (vonNeumannGridGraph n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (|(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1))

/-- The 1-dimensional site-percolation path graph on `Fin n` (`main.tex:1865`). -/
@[expose]
def grid1DGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := |(u : ℤ) - (v : ℤ)| = 1
  symm := ⟨fun u v h ↦ by rwa [abs_sub_comm (v : ℤ)]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Computable decidability of adjacency in `grid1DGraph n`. -/
instance instDecidableRelGrid1DGraph (n : ℕ) : DecidableRel (grid1DGraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (|(u : ℤ) - (v : ℤ)| = 1))

/-- The 3-dimensional Moore-neighborhood (26-neighbor) simple graph on `Fin n × Fin n × Fin n`
(`main.tex:3649`). -/
@[expose]
def mooreGrid3DGraph (n : ℕ) : SimpleGraph (Fin n × Fin n × Fin n) where
  Adj u v := u ≠ v ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧
    |(u.2.1 : ℤ) - (v.2.1 : ℤ)| ≤ 1 ∧ |(u.2.2 : ℤ) - (v.2.2 : ℤ)| ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1,
    by rw [abs_sub_comm]; exact h.2.2.1, by rw [abs_sub_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Canonical graph isomorphism identifying the 1-dimensional graph `grid1DGraph n` with the
`(n, 1)` matrix Moore graph `mooreGridGraph n 1` (`main.tex:1865`). -/
@[expose]
def grid1DGraphIsoMoore (n : ℕ) : grid1DGraph n ≃g mooreGridGraph n 1 where
  toFun i := (i, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  map_rel_iff' {i j} := by
    simp only [Equiv.coe_fn_mk, mooreGridGraph, grid1DGraph, sub_self, zero_le_one,
      and_true, ne_eq, Prod.mk.injEq, Fin.ext_iff, abs_le]
    constructor
    · rintro ⟨hne, h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    · intro h
      by_cases hle : (i : ℤ) ≤ (j : ℤ)
      · rw [abs_of_nonpos (by omega)] at h; omega
      · rw [abs_of_pos (by omega)] at h; omega

/-- The Moore-neighborhood offset list contains all `8` king directions. -/
theorem mooreOffsets_length : mooreOffsets.length = 8 := by decide

/-- Two cells are adjacent in `mooreGridGraph n m` iff their coordinate displacement lies in
`mooreOffsets`. -/
theorem mooreGridGraph_adj_iff_mem_offsets {n m : ℕ} (u v : Fin n × Fin m) :
    (mooreGridGraph n m).Adj u v ↔
      ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ)) ∈ mooreOffsets := by
  simp only [mooreGridGraph, mooreOffsets, List.mem_cons, List.not_mem_nil, or_false,
    ne_eq, Prod.ext_iff, Fin.ext_iff, abs_le]
  omega

theorem vonNeumannGridGraph_adj_iff {n m : ℕ} (u v : Fin n × Fin m) :
    (vonNeumannGridGraph n m).Adj u v ↔
      |(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1 := Iff.rfl

theorem grid1DGraph_adj_iff {n : ℕ} (u v : Fin n) :
    (grid1DGraph n).Adj u v ↔ |(u : ℤ) - (v : ℤ)| = 1 := Iff.rfl

/-! ### State space, sequence space, clusters, and percolation (`main.tex:184–268`, `1914`,
  `2842`) -/

/-- Full state space `S_{n, m}` of all occupancy configurations on an `n × m` grid
(`main.tex:251–255`). -/
@[expose]
def stateSpace (n m : ℕ) : Finset (Finset (Fin n × Fin m)) := univ

/-- Restricted state space `S_{n, m, k}` of configurations with exactly `k` occupied cells. -/
@[expose]
def statesOfCard (n m k : ℕ) : Finset (Finset (Fin n × Fin m)) :=
  univ.filter fun S ↦ S.card = k

/-- Restricted 1D state space of subsets of `Fin n` with exactly `k` occupied cells. -/
@[expose]
def states1DOfCard (n k : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S ↦ S.card = k

/-- Length-bounded insertion sequence space `S'_n(L)` of sequences indexing `0, 1, ..., L` cell
insertions in an `n × n` matrix (`main.tex:263`). -/
@[expose]
def boundedSeqSpace (n L : ℕ) : Finset (Fin (L + 1) → Fin n × Fin n) := univ

/-- Occupancy ratio `p = |S| / n^2` of a state `S` on an `n × n` matrix (`main.tex:184`). -/
@[expose]
noncomputable def occupancyRatio (n : ℕ) (S : Finset (Fin n × Fin n)) : ℝ :=
  (S.card : ℝ) / ((n : ℝ) ^ 2)

/-- Occupancy ratio `p_{k, M} = k / M` for `k` elements in a system of `M` total cells
(`main.tex:1278`). -/
@[expose]
noncomputable def cellOccupancy (M : ℕ) (k : ℝ) : ℝ :=
  k / (M : ℝ)

/-- Number of Moore-connected clusters (connected components of the induced subgraph) in an
occupancy state `S ⊆ Fin n × Fin m` (`main.tex:1265, 1914, 2687`). -/
@[expose]
noncomputable def clusterCount (n m : ℕ) (S : Finset (Fin n × Fin m)) : ℕ := by
  classical
  exact Fintype.card ((mooreGridGraph n m).induce (S : Set (Fin n × Fin m))).ConnectedComponent

/-- Number of connected clusters in a 1D occupancy state `S ⊆ Fin n` (`main.tex:1914`). -/
@[expose]
noncomputable def clusterCount1D (n : ℕ) (S : Finset (Fin n)) : ℕ := by
  classical
  exact Fintype.card ((grid1DGraph n).induce (S : Set (Fin n))).ConnectedComponent

/-- Sum `s(n, k)` of all cluster sizes across all `k`-element states of an `n × m` system
(`main.tex:1914, 2687`). -/
@[expose]
def totalClusterSize (n m k : ℕ) : ℕ :=
  ∑ S ∈ statesOfCard n m k, S.card

/-- Total count `N(n, k)` of clusters across all `k`-element states of an `n × m` system
(`main.tex:1914, 2687, 2712`). -/
@[expose]
noncomputable def totalClusterCount (n m k : ℕ) : ℕ :=
  ∑ S ∈ statesOfCard n m k, clusterCount n m S

/-- Exact average cluster size `c(n, k) = s(n, k) / N(n, k)` on an `n × m` system
(`main.tex:1914, 2687, 3337`). -/
@[expose]
noncomputable def avgClusterSize (n m k : ℕ) : ℝ :=
  (totalClusterSize n m k : ℝ) / (totalClusterCount n m k : ℝ)

/-- Sum `s(n, k)` of all cluster sizes across all `k`-element states of a 1D system of size `n`
(`main.tex:1918`). -/
@[expose]
def totalClusterSize1D (n k : ℕ) : ℕ :=
  ∑ S ∈ states1DOfCard n k, S.card

/-- Total number `N(n, k)` of clusters across all `k`-element states of a 1D system of size `n`
(`main.tex:1914, 2728`). -/
@[expose]
noncomputable def totalClusterCount1D (n k : ℕ) : ℕ :=
  ∑ S ∈ states1DOfCard n k, clusterCount1D n S

/-- Exact average cluster size `c(n, k) = s(n, k) / N(n, k)` in a 1D system of size `n`
(`main.tex:1914, 1943`). -/
@[expose]
noncomputable def avgClusterSize1D (n k : ℕ) : ℝ :=
  (totalClusterSize1D n k : ℝ) / (totalClusterCount1D n k : ℝ)

/-- Reachability from an occupied cell `u ∈ S` to row `targetRow` inside the induced Moore subgraph
of `S` (`main.tex:126–142`). -/
@[expose]
def reachesRow (n m : ℕ) (S : Finset (Fin n × Fin m))
    (u : {x : Fin n × Fin m // x ∈ S}) (targetRow : ℕ) : Prop :=
  ∃ v : {x : Fin n × Fin m // x ∈ S},
    (v.1.1 : ℕ) = targetRow ∧
      ((mooreGridGraph n m).induce (S : Set (Fin n × Fin m))).Reachable u v

/-- A state `S ⊆ Fin n × Fin m` is terminal (percolates) if it contains an occupied Moore-path
connecting the top row (`i = 0`) to the bottom row (`i = n - 1`) (`main.tex:172, 184, 2851`). -/
@[expose]
def percolates (n m : ℕ) (S : Finset (Fin n × Fin m)) : Prop :=
  ∃ u v : {x : Fin n × Fin m // x ∈ S},
    (u.1.1 : ℕ) = 0 ∧ (v.1.1 : ℕ) = n - 1 ∧
      ((mooreGridGraph n m).induce (S : Set (Fin n × Fin m))).Reachable u v

/-- Complementary left-to-right blocking condition: a set of empty cells `E ⊆ Fin n × Fin m`
contains a von Neumann (4-neighbor) path connecting the left column (`j = 0`) to the right column
(`j = m - 1`) (`main.tex:2869`). -/
@[expose]
def vonNeumannBlocksLR (n m : ℕ) (E : Finset (Fin n × Fin m)) : Prop :=
  ∃ u v : {x : Fin n × Fin m // x ∈ E},
    (u.1.2 : ℕ) = 0 ∧ (v.1.2 : ℕ) = m - 1 ∧
      ((vonNeumannGridGraph n m).induce (E : Set (Fin n × Fin m))).Reachable u v

/-- A 1D state `S ⊆ Fin n` percolates if it contains an occupied path connecting `0` to `n - 1`
(`main.tex:1873, 1960`). -/
@[expose]
def percolates1D (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ u v : {x : Fin n // x ∈ S},
    (u.1 : ℕ) = 0 ∧ (v.1 : ℕ) = n - 1 ∧
      ((grid1DGraph n).induce (S : Set (Fin n))).Reachable u v

/-- Terminal-state indicator `i(S) ∈ {0, 1}` (`main.tex:322–324`). -/
@[expose]
noncomputable def terminalIndicator (n m : ℕ) (S : Finset (Fin n × Fin m)) : ℝ := by
  classical
  exact if percolates n m S then 1 else 0

/-- Exact count `p_{n, m}(n, k)` of percolating `k`-element states in an `n × m` matrix
(`main.tex:1739, 2851, 3026, 3108, 3122`). -/
@[expose]
noncomputable def terminalStateCount (n m k : ℕ) : ℕ := by
  classical
  exact ((statesOfCard n m k).filter (percolates n m)).card

/-- Exact count `p(n, k)` of percolating `k`-element states in a square `n × n` matrix
(`main.tex:2854–2872`). -/
noncomputable abbrev terminalStates2D (n k : ℕ) : ℕ :=
  terminalStateCount n n k

/-- Exact count `p_{1D}(n, k)` of percolating `k`-element states in a 1D system of length `n`
(`main.tex:1958–1960`). -/
@[expose]
noncomputable def terminalStates1D (n k : ℕ) : ℕ := by
  classical
  exact ((states1DOfCard n k).filter (percolates1D n)).card

theorem card_statesOfCard (n m k : ℕ) :
    (statesOfCard n m k).card = (n * m).choose k := by
  simp [statesOfCard]

theorem card_states1DOfCard (n k : ℕ) :
    (states1DOfCard n k).card = n.choose k := by
  simp [states1DOfCard]

theorem totalClusterSize_eq (n m k : ℕ) :
    totalClusterSize n m k = k * (n * m).choose k := by
  rw [totalClusterSize]
  calc ∑ S ∈ statesOfCard n m k, S.card
      = ∑ _S ∈ statesOfCard n m k, k :=
        sum_congr rfl fun S hS ↦ (mem_filter.mp hS).2
    _ = (statesOfCard n m k).card * k := by simp
    _ = k * (n * m).choose k := by rw [card_statesOfCard, mul_comm]

theorem totalClusterSize1D_eq (n k : ℕ) :
    totalClusterSize1D n k = k * n.choose k := by
  rw [totalClusterSize1D]
  calc ∑ S ∈ states1DOfCard n k, S.card
      = ∑ _S ∈ states1DOfCard n k, k :=
        sum_congr rfl fun S hS ↦ (mem_filter.mp hS).2
    _ = (states1DOfCard n k).card * k := by simp
    _ = k * n.choose k := by rw [card_states1DOfCard, mul_comm]

/-! ### Executable Algorithm 1 (`PercolationSystem2D`, `main.tex:95–148, 218`) -/

/-- State of `PercolationSystem2D` (Algorithm 1, `main.tex:99–109`): the set of occupied cells and
the boolean percolation flag. -/
@[ext]
structure PercolationState (n : ℕ) where
  /-- Currently occupied cells `grid[i][j] = True`. -/
  occupied : Finset (Fin n × Fin n)
  /-- Cached flag indicating whether the system has percolated. -/
  percolate : Bool
  deriving DecidableEq

/-- `Initialize(n)` (Algorithm 1, `main.tex:105–109`): empty grid with `percolate = false`. -/
@[expose]
def initState (n : ℕ) : PercolationState n :=
  { occupied := ∅, percolate := false }

/-- Valid in-bounds Moore neighbor corresponding to offset `d = (di, dj)` from `cur`, if it lies in
`0 ≤ newI < n`, `0 ≤ newJ < n` (`main.tex:133–135`). -/
@[expose]
def stepMooreCell (n : ℕ) (cur : Fin n × Fin n) (d : ℤ × ℤ) : Option (Fin n × Fin n) :=
  let newI : ℤ := d.1 + (cur.1 : ℤ)
  let newJ : ℤ := d.2 + (cur.2 : ℤ)
  if h : 0 ≤ newI ∧ newI < (n : ℤ) ∧ 0 ≤ newJ ∧ newJ < (n : ℤ) then
    some (⟨newI.toNat, by omega⟩, ⟨newJ.toNat, by omega⟩)
  else
    none

/-- Recursive depth-first traversal `helper(i, j, up)` (Algorithm 1, `main.tex:126–142`), threaded
with the mutable `visited` matrix register and bounded by recursion fuel `fuel`. -/
@[expose]
def dfsHelper (n : ℕ) (grid : Finset (Fin n × Fin n)) (up : ℕ) :
    ℕ → Fin n × Fin n → Finset (Fin n × Fin n) → Bool × Finset (Fin n × Fin n)
  | 0, cur, visited => (decide ((cur.1 : ℕ) = up), visited)
  | fuel + 1, cur, visited =>
    if (cur.1 : ℕ) = up then
      (true, visited)
    else
      let visited' := insert cur visited
      mooreOffsets.foldl
        (fun acc d ↦
          if acc.1 then acc
          else
            match stepMooreCell n cur d with
            | none => acc
            | some nxt =>
              if nxt ∈ grid ∧ nxt ∉ acc.2 then
                dfsHelper n grid up fuel nxt acc.2
              else
                acc)
        (false, visited')

/-- `Insert(i, j)` (Algorithm 1, `main.tex:112–124`): if `cell` is unoccupied, mark it occupied,
clear `visited`, run `helper(i, j, 0)`, clear `visited` again, and combine with
`helper(i, j, n - 1)`. -/
@[expose]
def insertStep (n : ℕ) (st : PercolationState n) (cell : Fin n × Fin n) : PercolationState n :=
  if cell ∈ st.occupied then
    st
  else
    let grid' := insert cell st.occupied
    let reachTop := (dfsHelper n grid' 0 (n * n) cell ∅).1
    let reachBot := (dfsHelper n grid' (n - 1) (n * n) cell ∅).1
    { occupied := grid', percolate := reachTop && reachBot }

/-- Maximum elementary memory units `3 * n^2 - 2 * n` consumed by grid (`n^2`), visited register
(`n^2`), and worst-case non-terminal DFS call stack (`n^2 - 2 * n`) (`main.tex:218`). -/
@[expose]
def algSpaceUnits (n : ℕ) : ℕ :=
  3 * n ^ 2 - 2 * n

/-! ### Canonical `PaperLib` recalls (`main.tex:1634, 1688, 1996, 2001, 2860, 3040–3052, 3546`) -/

/-- Probability `H_M(i, k)` that `i` independent uniform insertion attempts into an `M`-cell system
occupy exactly `k` distinct cells (`main.tex:1688, 1958, 2842, 3024`). -/
public noncomputable abbrev distinctOccupancyProb : ℕ → ℕ → ℕ → ℝ :=
  PaperLib.UniformOccupancy.uniformDistinctProb

/-- Expected number of occupied cells `E_M(t) = M * (1 - (1 - 1 / M) ^ t)` at iteration `t` in an
`M`-cell system (`main.tex:1634, 2019, 3761`). -/
public noncomputable abbrev expectedElements : ℕ → ℝ → ℝ :=
  PaperLib.UniformOccupancy.expectedDistinctCount

/-- Expected iterations `I(M, k) = M * (H_M - H_{M - k})` to insert `k` distinct elements in an
`M`-cell system (`main.tex:2001, 2898`). -/
public noncomputable abbrev partialExpectedIters : ℕ → ℕ → ℝ :=
  PaperLib.UniformOccupancy.partialCouponCollectorTime

/-- Expected iterations `I(M, M) = M * H_M` to fill all `M` cells of an `M`-cell system
(`main.tex:1996, 2884`). -/
public noncomputable abbrev fullExpectedIters : ℕ → ℝ :=
  PaperLib.UniformOccupancy.couponCollectorTime

/-- Gould's sequence `G(k) = ∑_{i=0}^k (binom(k, i) mod 2) = 2^k / gcd(2^k, k!)` (OEIS A001316,
`main.tex:3040`). -/
public abbrev gouldSeq : ℕ → ℕ :=
  PaperLib.Nat.gould

/-- Odd factorial denominator `μ(k) = k! / gcd(2^k, k!)` (OEIS A049606, `main.tex:3045`). -/
public abbrev gouldDenom : ℕ → ℕ :=
  PaperLib.Nat.oddFactorialDenom

/-- Signed Stirling number of the first kind (OEIS A008275, `main.tex:3049–3053`). -/
public abbrev stirlingFirstSigned : ℕ → ℕ → ℤ :=
  PaperLib.Nat.signedStirlingFirst

/-- Motzkin number `M_k` (OEIS A001006, `main.tex:2860`). -/
public abbrev motzkinNum : ℕ → ℕ :=
  PaperLib.BoundedKingPath.motzkin

/-- Principal real branch `W_0` of the Lambert `W` function (`main.tex:3546–3581`). -/
public noncomputable abbrev principalLambertW : ℝ → ℝ :=
  PaperLib.Real.lambertW0

/-! ### Hyperbolic cluster models, curvature, and scalar-field estimators (`main.tex:747–1558`) -/

/-- Shifted reciprocal prototype `c_0(k) = 1 / (b - k)` (`main.tex:753`). -/
@[expose]
noncomputable def shiftedReciprocal (b k : ℝ) : ℝ :=
  1 / (b - k)

/-- Two-parameter hyperbolic cluster-size ansatz `c_1(k; a, b) = a / (a - k + b)`
(`main.tex:747, 762`). -/
@[expose]
noncomputable def hyperbolicCluster (a b k : ℝ) : ℝ :=
  a / (a - k + b)

/-- Signed plane curvature `κ_f(k) = f''(k) / (1 + (f'(k))^2)^(3/2)` of a graph `y = f(k)`
(`main.tex:751`). -/
@[expose]
noncomputable def graphCurvature (f : ℝ → ℝ) (k : ℝ) : ℝ :=
  deriv (deriv f) k / (1 + deriv f k ^ 2) ^ ((3 : ℝ) / 2)

/-- Closed-form curvature `2 a / ((a - k + b)^3 * (1 + a^2 / (a - k + b)^4)^(3/2))` of
`hyperbolicCluster a b` (`main.tex:769, 781, 953`). -/
@[expose]
noncomputable def hyperbolicCurvature (a b k : ℝ) : ℝ :=
  2 * a / ((a - k + b) ^ 3 * (1 + a ^ 2 / (a - k + b) ^ 4) ^ ((3 : ℝ) / 2))

/-- Boundary-fitted hyperbolic cluster-size function `M / (M - k + 1)` for a system of `M` cells,
exact in 1D (`M = n`) and serving as the constraint-derived model in 2D (`M = n^2`) and 3D
(`M = n^3`) (`main.tex:1015, 1943, 2687, 3853`). -/
@[expose]
noncomputable def modelCluster (M : ℕ) (k : ℝ) : ℝ :=
  (M : ℝ) / ((M : ℝ) - k + 1)

/-- Curvature-parameterized interpolation family
`c(n, k, ξ) = ((k - 1) / (n^2 - 1))^ξ * (n^2 - 1) + 1` between `k` (`ξ = 1`) and `1` (`ξ → ∞`)
(`main.tex:1057`). -/
@[expose]
noncomputable def powerClusterFamily (n : ℕ) (k ξ : ℝ) : ℝ :=
  ((k - 1) / ((n : ℝ) ^ 2 - 1)) ^ ξ * ((n : ℝ) ^ 2 - 1) + 1

/-- 2D BFS traversal probability scalar field `f_BFS(x, y, p) = p^(|x| + |y|)`
(`main.tex:1361`). -/
@[expose]
noncomputable def bfsScalarField2D (p x y : ℝ) : ℝ :=
  p ^ (|x| + |y|)

/-- 2D Moore-neighborhood DFS traversal probability scalar field
`f(x, y, p) = p^(|x| + |y| + |x + y| + |x - y|)` (`main.tex:1372`). -/
@[expose]
noncomputable def dfsScalarField2D (p x y : ℝ) : ℝ :=
  p ^ (|x| + |y| + |x + y| + |x - y|)

/-- 3D traversal probability scalar field
`f(x, y, z, p) = p^(|x| + |y| + |z| + |x - y| + |x + y|)` (`main.tex:3653`). -/
@[expose]
noncomputable def dfsScalarField3D (p x y z : ℝ) : ℝ :=
  p ^ (|x| + |y| + |z| + |x - y| + |x + y|)

/-- Image-range normalization `M * (x / (x + M))` mapping `[0, ∞)` into `[0, M)` with limit `M` as
`x → ∞` (`main.tex:1551, 1893, 3684`). -/
@[expose]
noncomputable def rangeNormalize (M x : ℝ) : ℝ :=
  M * (x / (x + M))

/-- Unnormalized 2D continuous average-cluster-size estimator `2 / (3 * ln^2 p)`
(`main.tex:1457`). -/
@[expose]
noncomputable def c0Raw2D (p : ℝ) : ℝ :=
  2 / (3 * Real.log p ^ 2)

/-- Range-normalized 2D continuous average-cluster-size estimator
`ĉ_0(n, p) = 2 n^2 / (3 n^2 ln^2 p + 2)` (`main.tex:1551`). -/
@[expose]
noncomputable def c0Hat2D (n : ℕ) (p : ℝ) : ℝ :=
  2 * (n : ℝ) ^ 2 / (3 * (n : ℝ) ^ 2 * Real.log p ^ 2 + 2)

/-- Unnormalized 2D discrete average-cluster-size estimator (`main.tex:1518`). -/
@[expose]
noncomputable def c1Raw2D (p : ℝ) : ℝ :=
  (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
    ((p - 1) ^ 2 * (p ^ 2 + 1) * (p ^ 2 + p + 1))

/-- Range-normalized 2D discrete average-cluster-size estimator (`main.tex:1557`). -/
@[expose]
noncomputable def c1Hat2D (n : ℕ) (p : ℝ) : ℝ :=
  let num := p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1
  let den := (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p - 1) ^ 2
  (n : ℝ) ^ 2 * num / ((n : ℝ) ^ 2 * den + num)

/-- Unnormalized 1D continuous average-cluster-size estimator `-2 / (3 * ln p)`
(`main.tex:1889`). -/
@[expose]
noncomputable def c0Raw1D (p : ℝ) : ℝ :=
  -2 / (3 * Real.log p)

/-- Range-normalized 1D continuous average-cluster-size estimator `2 n / (2 - 3 n ln p)`
(`main.tex:1893`). -/
@[expose]
noncomputable def c0Hat1D (n : ℕ) (p : ℝ) : ℝ :=
  2 * (n : ℝ) / (2 - 3 * (n : ℝ) * Real.log p)

/-- Unnormalized 1D discrete average-cluster-size estimator `(1 + p^3) / (1 - p^3)`
(`main.tex:1901`). -/
@[expose]
noncomputable def c1Raw1D (p : ℝ) : ℝ :=
  (1 + p ^ 3) / (1 - p ^ 3)

/-- Range-normalized 1D discrete average-cluster-size estimator
`n (p^3 + 1) / (-n p^3 + n + p^3 + 1)` (`main.tex:1906`). -/
@[expose]
noncomputable def c1Hat1D (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * (p ^ 3 + 1) / (-(n : ℝ) * p ^ 3 + (n : ℝ) + p ^ 3 + 1)

/-- Unnormalized 3D continuous average-cluster-size estimator `-4 / (3 * ln^3 p)`
(`main.tex:3679`). -/
@[expose]
noncomputable def c0Raw3D (p : ℝ) : ℝ :=
  -4 / (3 * Real.log p ^ 3)

/-- Range-normalized 3D continuous average-cluster-size estimator `4 n^3 / (4 - 3 n^3 ln^3 p)`
(`main.tex:3684`). -/
@[expose]
noncomputable def c0Hat3D (n : ℕ) (p : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 3 / (4 - 3 * (n : ℝ) ^ 3 * Real.log p ^ 3)

/-- Exact closed form of the unnormalized 3D discrete scalar-field sum
`∑_{x, y, z ∈ ℤ} p^(|x| + |y| + |z| + |x - y| + |x + y|) = c1Raw2D p * (1 + p) / (1 - p)`
(`main.tex:3688`; see `README.md` `## Formalization Notes`). -/
@[expose]
noncomputable def c1Raw3DExact (p : ℝ) : ℝ :=
  (1 + p) * (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
    ((1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1))

/-- Range-normalized form of the exact 3D discrete scalar-field estimator. -/
@[expose]
noncomputable def c1Hat3DExact (n : ℕ) (p : ℝ) : ℝ :=
  let num := (1 + p) * (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1)
  let den := (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1)
  (n : ℝ) ^ 3 * num / ((n : ℝ) ^ 3 * den + num)

/-- Unnormalized 3D rational estimator corresponding to the 7-region decomposition at
`main.tex:3693–3696`. -/
@[expose]
noncomputable def c1Raw3DPaper (p : ℝ) : ℝ :=
  -(p ^ 11 - p ^ 10 + p ^ 9 + 12 * p ^ 8 + 7 * p ^ 7 + 7 * p ^ 4 + 4 * p ^ 3 + p ^ 2 - p + 1) /
    ((p - 1) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1))

/-- Range-normalized 3D rational estimator (`main.tex:3700–3703`). -/
@[expose]
noncomputable def c1Hat3DPaper (n : ℕ) (p : ℝ) : ℝ :=
  let num :=
    p ^ 11 - p ^ 10 + p ^ 9 + 12 * p ^ 8 + 7 * p ^ 7 + 7 * p ^ 4 + 4 * p ^ 3 + p ^ 2 - p + 1
  let den := (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)
  (n : ℝ) ^ 3 * num / ((n : ℝ) ^ 3 * den + num)

/-! ### Stopping-time CDF and best/worst/average runtime functionals (`main.tex:1749–4004`) -/

/-- Exact cumulative distribution function `Pr[I_{n, m} ≤ i]` of the percolation stopping time
under uniform random cell insertions into an `n × m` system (`main.tex:1749, 2842, 3024`). -/
@[expose]
noncomputable def terminationCDF (n m i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 1),
    ((terminalStateCount n m j : ℝ) / ((n * m).choose j : ℝ)) *
      distinctOccupancyProb (n * m) i j

/-- Best-case segment iteration count `g(x) = n / 2^x` (`main.tex:1779`). -/
@[expose]
noncomputable def bestCaseSegCount (n : ℝ) (x : ℕ) : ℝ :=
  n / (2 : ℝ) ^ x

/-- Best-case segment traversal size sequence `q(x)` defined recursively by `q(2) = 2` and
`q(x) = 2 * (q(x - 1) + 1)` for `x > 2` (OEIS A095121, `main.tex:1784`). -/
@[expose]
def bestCaseSegCluster : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | x + 3 => 2 * (bestCaseSegCluster (x + 2) + 1)

/-- Best-case total runtime sum `T_best(n, λ) = n / 2 + ∑_{x=2}^λ q(x) * g(x)`
(`main.tex:1809`). -/
@[expose]
noncomputable def bestCaseTimeSum (n : ℝ) (lam : ℕ) : ℝ :=
  n / 2 + ∑ x ∈ Icc 2 lam, (bestCaseSegCluster x : ℝ) * bestCaseSegCount n x

/-- Best-case runtime evaluated at `λ = log_2 n`: `n * (log_2 n + 2^(1 - log_2 n) - 3 / 2)`
(`main.tex:1836`). -/
@[expose]
noncomputable def bestCaseTimeAsymp (n : ℝ) : ℝ :=
  n * (Real.logb 2 n + (2 : ℝ) ^ (1 - Real.logb 2 n) - 3 / 2)

/-- Worst-case per-iteration workload `(1 - E_M(t) / M) * E_M(t)` in an `M`-cell system
(`main.tex:2015, 3136, 3757`). -/
@[expose]
noncomputable def worstCaseIterCost (M : ℕ) (t : ℝ) : ℝ :=
  (1 - expectedElements M t / (M : ℝ)) * expectedElements M t

/-- Closed-form continuous worst-case complexity `-M * ((1 - 1 / M)^I - 1)^2 / (2 * ln(1 - 1 / M))`
for an `M`-cell system run for `I` iterations (`main.tex:2042, 3154, 3777`). -/
@[expose]
noncomputable def worstCaseClosedInt (M : ℕ) (I : ℝ) : ℝ :=
  -(M : ℝ) * ((1 - 1 / (M : ℝ)) ^ I - 1) ^ 2 / (2 * Real.log (1 - 1 / (M : ℝ)))

/-- Discrete worst-case complexity `∑_{i=0}^L (1 - E_M(i) / M) * E_M(i)`
(`main.tex:2075, 3189, 3802`). -/
@[expose]
noncomputable def worstCaseDiscSum (M L : ℕ) : ℝ :=
  ∑ i ∈ range (L + 1), worstCaseIterCost M (i : ℝ)

/-- Closed-form expression for the discrete worst-case complexity evaluated at a real upper bound
`I` (`main.tex:2078, 3191, 3804`). -/
@[expose]
noncomputable def worstCaseClosedDisc (M : ℕ) (I : ℝ) : ℝ :=
  (M : ℝ) * ((M : ℝ) - 1) * ((1 - 1 / (M : ℝ)) ^ I - 1) *
    (((M : ℝ) - 1) * (1 - 1 / (M : ℝ)) ^ I - (M : ℝ)) / (2 * (M : ℝ) - 1)

/-- Average-case per-iteration workload `(1 - E_M(t) / M) * (M / (M - E_M(t) + 1))` using the
hyperbolic cluster model (exact in 1D) (`main.tex:2136, 3253, 3853`). -/
@[expose]
noncomputable def avgCaseIterCost (M : ℕ) (t : ℝ) : ℝ :=
  (1 - expectedElements M t / (M : ℝ)) * modelCluster M (expectedElements M t)

/-- Closed-form continuous average-case complexity
`(ln(M * (1 - 1 / M)^I + 1) - ln(M + 1)) / ln(1 - 1 / M)` (`main.tex:2154, 3869`). -/
@[expose]
noncomputable def avgCaseClosedInt (M : ℕ) (I : ℝ) : ℝ :=
  (Real.log ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ I + 1) - Real.log ((M : ℝ) + 1)) /
    Real.log (1 - 1 / (M : ℝ))

/-- Discrete average-case complexity `∑_{i=0}^L (1 - E_M(i) / M) * (M / (M - E_M(i) + 1))`
(`main.tex:2136, 3253, 3853`). -/
@[expose]
noncomputable def avgCaseDiscSum (M L : ℕ) : ℝ :=
  ∑ i ∈ range (L + 1), avgCaseIterCost M (i : ℝ)

/-- Exact probabilistic per-iteration workload `T_iter(n, i)` in 1D (`main.tex:2251`). -/
@[expose]
noncomputable def probIterCost1D (n i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 1),
    (1 - (j : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (j : ℝ) + 1)) *
      distinctOccupancyProb n i j

/-- Exact probabilistic average-case runtime sum `∑_{i=0}^L T_iter(n, i)` in 1D
(`main.tex:2246`). -/
@[expose]
noncomputable def probAvgDiscSum1D (n L : ℕ) : ℝ :=
  ∑ i ∈ range (L + 1), probIterCost1D n i

/-- Per-iteration 1D workload using the continuous estimator `ĉ_0` (continuously extended by `0` at
`t = 0`, `main.tex:2313, 2318`). -/
@[expose]
noncomputable def c0IterCost1D (n : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then 0
  else (1 - expectedElements n t / (n : ℝ)) * c0Hat1D n (expectedElements n t / (n : ℝ))

/-- Per-iteration 1D workload using the discrete estimator `ĉ_1` (`main.tex:2438, 2442`). -/
@[expose]
noncomputable def c1IterCost1D (n : ℕ) (t : ℝ) : ℝ :=
  (1 - expectedElements n t / (n : ℝ)) * c1Hat1D n (expectedElements n t / (n : ℝ))

/-! ### Complementary blocking-state space & semantic characterization API -/

/-- Complementary `d`-element left-to-right von Neumann blocking configurations in `Fin n × Fin m`
(`main.tex:2869, 3108, 3122`). -/
@[expose]
noncomputable def blockingStates (n m d : ℕ) : Finset (Finset (Fin n × Fin m)) := by
  classical
  exact (statesOfCard n m d).filter (vonNeumannBlocksLR n m)

@[simp]
theorem mem_blockingStates {n m d : ℕ} {E : Finset (Fin n × Fin m)} :
    E ∈ blockingStates n m d ↔ E ∈ statesOfCard n m d ∧ vonNeumannBlocksLR n m E := by
  classical
  simp [blockingStates]

@[simp]
theorem grid1DGraphIsoMoore_apply (n : ℕ) (i : Fin n) :
    grid1DGraphIsoMoore n i = (i, 0) := rfl

@[simp]
theorem grid1DGraphIsoMoore_symm_apply (n : ℕ) (p : Fin n × Fin 1) :
    (grid1DGraphIsoMoore n).symm p = p.1 := rfl

theorem stateSpace_eq_univ (n m : ℕ) : stateSpace n m = univ := rfl

theorem statesOfCard_eq_filter (n m k : ℕ) :
    statesOfCard n m k = univ.filter fun S ↦ S.card = k := rfl

@[simp]
theorem mem_statesOfCard {n m k : ℕ} {S : Finset (Fin n × Fin m)} :
    S ∈ statesOfCard n m k ↔ S.card = k := by
  simp [statesOfCard]

theorem states1DOfCard_eq_filter (n k : ℕ) :
    states1DOfCard n k = univ.filter fun S ↦ S.card = k := rfl

@[simp]
theorem mem_states1DOfCard {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ states1DOfCard n k ↔ S.card = k := by
  simp [states1DOfCard]

theorem boundedSeqSpace_eq_univ (n L : ℕ) : boundedSeqSpace n L = univ := rfl

theorem occupancyRatio_eq_div (n : ℕ) (S : Finset (Fin n × Fin n)) :
    occupancyRatio n S = (S.card : ℝ) / ((n : ℝ) ^ 2) := rfl

theorem clusterCount_eq_card (n m : ℕ) (S : Finset (Fin n × Fin m)) :
    clusterCount n m S = by
      classical
      exact Fintype.card
        ((mooreGridGraph n m).induce (S : Set (Fin n × Fin m))).ConnectedComponent := rfl

theorem clusterCount1D_eq_card (n : ℕ) (S : Finset (Fin n)) :
    clusterCount1D n S = by
      classical
      exact Fintype.card ((grid1DGraph n).induce (S : Set (Fin n))).ConnectedComponent := rfl

theorem totalClusterSize_eq_sum (n m k : ℕ) :
    totalClusterSize n m k = ∑ S ∈ statesOfCard n m k, S.card := rfl

theorem totalClusterCount_eq_sum (n m k : ℕ) :
    totalClusterCount n m k = ∑ S ∈ statesOfCard n m k, clusterCount n m S := rfl

theorem avgClusterSize_eq_div (n m k : ℕ) :
    avgClusterSize n m k = (totalClusterSize n m k : ℝ) / (totalClusterCount n m k : ℝ) := rfl

theorem totalClusterCount1D_eq_sum (n k : ℕ) :
    totalClusterCount1D n k = ∑ S ∈ states1DOfCard n k, clusterCount1D n S := rfl

theorem avgClusterSize1D_eq_div (n k : ℕ) :
    avgClusterSize1D n k = (totalClusterSize1D n k : ℝ) / (totalClusterCount1D n k : ℝ) := rfl

theorem terminalStateCount_eq_card (n m k : ℕ) :
    terminalStateCount n m k = by
      classical
      exact ((statesOfCard n m k).filter (percolates n m)).card := rfl

theorem terminalStates2D_eq_count (n k : ℕ) :
    terminalStates2D n k = terminalStateCount n n k := rfl

theorem terminalStates1D_eq_card (n k : ℕ) :
    terminalStates1D n k = by
      classical
      exact ((states1DOfCard n k).filter (percolates1D n)).card := rfl

theorem stepMooreCell_eq_some_iff {n : ℕ} (cur nxt : Fin n × Fin n) (d : ℤ × ℤ) :
    stepMooreCell n cur d = some nxt ↔
      d = ((nxt.1 : ℤ) - (cur.1 : ℤ), (nxt.2 : ℤ) - (cur.2 : ℤ)) := by
  simp only [stepMooreCell]
  split_ifs with h
  · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; omega⟩
    have := Int.toNat_of_nonneg h.1; have := Int.toNat_of_nonneg h.2.2.1; omega
  · simp only [false_iff]; rintro ⟨rfl, rfl⟩; apply h
    have := nxt.1.2; have := nxt.2.2; omega

theorem dfsHelper_succ (n : ℕ) (grid : Finset (Fin n × Fin n)) (up fuel : ℕ)
    (cur : Fin n × Fin n) (visited : Finset (Fin n × Fin n)) :
    dfsHelper n grid up (fuel + 1) cur visited =
      if (cur.1 : ℕ) = up then (true, visited)
      else
        mooreOffsets.foldl
          (fun acc d ↦
            if acc.1 then acc
            else
              match stepMooreCell n cur d with
              | none => acc
              | some nxt =>
                if nxt ∈ grid ∧ nxt ∉ acc.2 then dfsHelper n grid up fuel nxt acc.2 else acc)
          (false, insert cur visited) := rfl

theorem insertStep_eq_ite (n : ℕ) (st : PercolationState n) (cell : Fin n × Fin n) :
    insertStep n st cell =
      if cell ∈ st.occupied then st
      else
        let grid' := insert cell st.occupied
        { occupied := grid',
          percolate := (dfsHelper n grid' 0 (n * n) cell ∅).1 &&
            (dfsHelper n grid' (n - 1) (n * n) cell ∅).1 } := rfl

theorem algSpaceUnits_eq_sub (n : ℕ) : algSpaceUnits n = 3 * n ^ 2 - 2 * n := rfl

theorem distinctOccupancyProb_eq_uniform (M i k : ℕ) :
    distinctOccupancyProb M i k = PaperLib.UniformOccupancy.uniformDistinctProb M i k := rfl

theorem expectedElements_eq_expectedDistinct (M : ℕ) (t : ℝ) :
    expectedElements M t = PaperLib.UniformOccupancy.expectedDistinctCount M t := rfl

theorem partialExpectedIters_eq_partial (M k : ℕ) :
    partialExpectedIters M k = PaperLib.UniformOccupancy.partialCouponCollectorTime M k := rfl

theorem fullExpectedIters_eq_coupon (M : ℕ) :
    fullExpectedIters M = PaperLib.UniformOccupancy.couponCollectorTime M := rfl

theorem gouldSeq_eq_gould (k : ℕ) : gouldSeq k = PaperLib.Nat.gould k := rfl

theorem gouldDenom_eq_oddFactorialDenom (k : ℕ) :
    gouldDenom k = PaperLib.Nat.oddFactorialDenom k := rfl

theorem stirlingFirstSigned_eq_signed (n k : ℕ) :
    stirlingFirstSigned n k = PaperLib.Nat.signedStirlingFirst n k := rfl

theorem motzkinNum_eq_motzkin (k : ℕ) : motzkinNum k = PaperLib.BoundedKingPath.motzkin k := rfl

theorem principalLambertW_eq_lambertW0 (x : ℝ) :
    principalLambertW x = PaperLib.Real.lambertW0 x := rfl

theorem shiftedReciprocal_eq_div (b k : ℝ) : shiftedReciprocal b k = 1 / (b - k) := rfl

theorem hyperbolicCluster_eq_div (a b k : ℝ) :
    hyperbolicCluster a b k = a / (a - k + b) := rfl

theorem graphCurvature_eq_div (f : ℝ → ℝ) (k : ℝ) :
    graphCurvature f k = deriv (deriv f) k / (1 + deriv f k ^ 2) ^ ((3 : ℝ) / 2) := rfl

theorem hyperbolicCurvature_eq_div (a b k : ℝ) :
    hyperbolicCurvature a b k =
      2 * a / ((a - k + b) ^ 3 * (1 + a ^ 2 / (a - k + b) ^ 4) ^ ((3 : ℝ) / 2)) := rfl

theorem modelCluster_eq_div (M : ℕ) (k : ℝ) :
    modelCluster M k = (M : ℝ) / ((M : ℝ) - k + 1) := rfl

theorem powerClusterFamily_eq_add (n : ℕ) (k ξ : ℝ) :
    powerClusterFamily n k ξ =
      ((k - 1) / ((n : ℝ) ^ 2 - 1)) ^ ξ * ((n : ℝ) ^ 2 - 1) + 1 := rfl

theorem dfsScalarField2D_eq_rpow (p x y : ℝ) :
    dfsScalarField2D p x y = p ^ (|x| + |y| + |x + y| + |x - y|) := rfl

theorem dfsScalarField3D_eq_rpow (p x y z : ℝ) :
    dfsScalarField3D p x y z = p ^ (|x| + |y| + |z| + |x - y| + |x + y|) := rfl

theorem rangeNormalize_eq_mul_div (M x : ℝ) :
    rangeNormalize M x = M * (x / (x + M)) := rfl

theorem c0Raw2D_eq_div (p : ℝ) : c0Raw2D p = 2 / (3 * Real.log p ^ 2) := rfl

theorem c0Hat2D_eq_div (n : ℕ) (p : ℝ) :
    c0Hat2D n p = 2 * (n : ℝ) ^ 2 / (3 * (n : ℝ) ^ 2 * Real.log p ^ 2 + 2) := rfl

theorem c1Raw2D_eq_div (p : ℝ) :
    c1Raw2D p = (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
      ((p - 1) ^ 2 * (p ^ 2 + 1) * (p ^ 2 + p + 1)) := rfl

theorem c1Hat2D_eq_div (n : ℕ) (p : ℝ) :
    c1Hat2D n p =
      let num := p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1
      let den := (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p - 1) ^ 2
      (n : ℝ) ^ 2 * num / ((n : ℝ) ^ 2 * den + num) := rfl

theorem c0Raw1D_eq_div (p : ℝ) : c0Raw1D p = -2 / (3 * Real.log p) := rfl

theorem c0Hat1D_eq_div (n : ℕ) (p : ℝ) :
    c0Hat1D n p = 2 * (n : ℝ) / (2 - 3 * (n : ℝ) * Real.log p) := rfl

theorem c1Raw1D_eq_div (p : ℝ) : c1Raw1D p = (1 + p ^ 3) / (1 - p ^ 3) := rfl

theorem c1Hat1D_eq_div (n : ℕ) (p : ℝ) :
    c1Hat1D n p = (n : ℝ) * (p ^ 3 + 1) / (-(n : ℝ) * p ^ 3 + (n : ℝ) + p ^ 3 + 1) := rfl

theorem c0Raw3D_eq_div (p : ℝ) : c0Raw3D p = -4 / (3 * Real.log p ^ 3) := rfl

theorem c0Hat3D_eq_div (n : ℕ) (p : ℝ) :
    c0Hat3D n p = 4 * (n : ℝ) ^ 3 / (4 - 3 * (n : ℝ) ^ 3 * Real.log p ^ 3) := rfl

theorem c1Raw3DExact_eq_div (p : ℝ) :
    c1Raw3DExact p = (1 + p) * (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) /
      ((1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1)) := rfl

theorem c1Hat3DExact_eq_div (n : ℕ) (p : ℝ) :
    c1Hat3DExact n p =
      let num := (1 + p) * (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1)
      let den := (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1)
      (n : ℝ) ^ 3 * num / ((n : ℝ) ^ 3 * den + num) := rfl

theorem c1Raw3DPaper_eq_div (p : ℝ) :
    c1Raw3DPaper p =
      -(p ^ 11 - p ^ 10 + p ^ 9 + 12 * p ^ 8 + 7 * p ^ 7 + 7 * p ^ 4 + 4 * p ^ 3 + p ^ 2 - p + 1) /
        ((p - 1) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) := rfl

theorem c1Hat3DPaper_eq_div (n : ℕ) (p : ℝ) :
    c1Hat3DPaper n p =
      let num :=
        p ^ 11 - p ^ 10 + p ^ 9 + 12 * p ^ 8 + 7 * p ^ 7 + 7 * p ^ 4 + 4 * p ^ 3 + p ^ 2 - p + 1
      let den := (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)
      (n : ℝ) ^ 3 * num / ((n : ℝ) ^ 3 * den + num) := rfl

theorem terminationCDF_eq_sum (n m i : ℕ) :
    terminationCDF n m i =
      ∑ j ∈ range (i + 1),
        ((terminalStateCount n m j : ℝ) / ((n * m).choose j : ℝ)) *
          distinctOccupancyProb (n * m) i j := rfl

theorem bestCaseSegCount_eq_div (n : ℝ) (x : ℕ) :
    bestCaseSegCount n x = n / (2 : ℝ) ^ x := rfl

theorem bestCaseTimeSum_eq_add (n : ℝ) (lam : ℕ) :
    bestCaseTimeSum n lam =
      n / 2 + ∑ x ∈ Icc 2 lam, (bestCaseSegCluster x : ℝ) * bestCaseSegCount n x := rfl

theorem bestCaseTimeAsymp_eq_mul (n : ℝ) :
    bestCaseTimeAsymp n = n * (Real.logb 2 n + (2 : ℝ) ^ (1 - Real.logb 2 n) - 3 / 2) := rfl

theorem worstCaseIterCost_eq_mul (M : ℕ) (t : ℝ) :
    worstCaseIterCost M t = (1 - expectedElements M t / (M : ℝ)) * expectedElements M t := rfl

theorem worstCaseClosedInt_eq_div (M : ℕ) (I : ℝ) :
    worstCaseClosedInt M I =
      -(M : ℝ) * ((1 - 1 / (M : ℝ)) ^ I - 1) ^ 2 / (2 * Real.log (1 - 1 / (M : ℝ))) := rfl

theorem worstCaseDiscSum_eq_sum (M L : ℕ) :
    worstCaseDiscSum M L = ∑ i ∈ range (L + 1), worstCaseIterCost M (i : ℝ) := rfl

theorem worstCaseClosedDisc_eq_div (M : ℕ) (I : ℝ) :
    worstCaseClosedDisc M I =
      (M : ℝ) * ((M : ℝ) - 1) * ((1 - 1 / (M : ℝ)) ^ I - 1) *
        (((M : ℝ) - 1) * (1 - 1 / (M : ℝ)) ^ I - (M : ℝ)) / (2 * (M : ℝ) - 1) := rfl

theorem avgCaseIterCost_eq_mul (M : ℕ) (t : ℝ) :
    avgCaseIterCost M t =
      (1 - expectedElements M t / (M : ℝ)) * modelCluster M (expectedElements M t) := rfl

theorem avgCaseClosedInt_eq_div (M : ℕ) (I : ℝ) :
    avgCaseClosedInt M I =
      (Real.log ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ I + 1) - Real.log ((M : ℝ) + 1)) /
        Real.log (1 - 1 / (M : ℝ)) := rfl

theorem avgCaseDiscSum_eq_sum (M L : ℕ) :
    avgCaseDiscSum M L = ∑ i ∈ range (L + 1), avgCaseIterCost M (i : ℝ) := rfl

theorem probIterCost1D_eq_sum (n i : ℕ) :
    probIterCost1D n i =
      ∑ j ∈ range (i + 1),
        (1 - (j : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (j : ℝ) + 1)) *
          distinctOccupancyProb n i j := rfl

theorem probAvgDiscSum1D_eq_sum (n L : ℕ) :
    probAvgDiscSum1D n L = ∑ i ∈ range (L + 1), probIterCost1D n i := rfl

theorem c0IterCost1D_eq_ite (n : ℕ) (t : ℝ) :
    c0IterCost1D n t =
      if t = 0 then 0
      else (1 - expectedElements n t / (n : ℝ)) * c0Hat1D n (expectedElements n t / (n : ℝ)) := rfl

theorem c1IterCost1D_eq_mul (n : ℕ) (t : ℝ) :
    c1IterCost1D n t =
      (1 - expectedElements n t / (n : ℝ)) * c1Hat1D n (expectedElements n t / (n : ℝ)) := rfl

end Papers.arxiv_2410_11874
