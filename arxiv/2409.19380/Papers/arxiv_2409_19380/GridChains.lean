module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2409_19380.Discretization

/-!
# Piecewise-Linear Grid Chains and Trapezoidal Segment Energies

Grid vertices, valid dynamic-programming subsets `R`, strictly monotone piecewise-linear chains in
`Γ(R)`, homeomorphism realization on `[0, 1]`, trapezoidal segment energy `fullSegmentEnergy`,
`R`-adjusted segment energy `adjSegmentEnergy`, and path energies under standard Lean axioms.

## Main declarations

* `gridOrigin`, `gridTerminal`, `gridPlanarPt`, `IsEndpointGridSet`, `IsValidGridSet`,
  `fullInteriorGridSet`, `isValidGridSet_fullInteriorGridSet`, `diag_mem_fullInteriorGridSet`
* `GridChain`, `GridChain.ofSubset`, `GridChain.swap`, `diagonalGridChain`,
  `nonempty_gridChain_of_isEndpointGridSet`, `nonempty_gridChain_of_isValidGridSet`
* `gridSegSlope`, `gridSegSlope_pos`, `gridLinearSeg`, `gridLinearSeg_eq_barycentric`,
  `GridChain.eval`, `GridChain.continuous_eval`, `GridChain.strictMono_eval`,
  `GridChain.toHomeomorph`
* `segNodeMismatch`, `fullSegmentEnergy`, `activeFirstCoords`, `consecutivePairs`,
  `adjSegmentEnergy`, `adjSegmentEnergy_eq_fullSegmentEnergy`, `fullPathEnergy`, `adjPathEnergy`,
  `adjPathEnergy_eq_fullPathEnergy`, `adjPathEnergy_fullInterior_eq_fullPathEnergy`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 2, lines 257–301: `N × M` grid vertices `(t_i, z_j)`, piecewise-linear positive-slope
    homeomorphisms `Γ` on `[0, 1]`, trapezoidal segment energy Equation (3), and total path
    energy `E_0(γ)`.
  - Section 2, lines 328–388: valid grid subsets `R` containing corners `(1, 1)` and `(N, M)`,
    restricted chain space `Γ(R)`, active first-coordinate index set `M`, and `R`-adjusted segment
    and path energies.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2409_19380

/-! ### 1. Grid Vertices, Valid Subsets, Piecewise-Linear Chains, and Homeomorphisms -/

/-- Bottom-left corner `(0, 0)` of the `N × M` grid for `2 ≤ N` and `2 ≤ M`. -/
@[expose] def gridOrigin {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) : Fin N × Fin M :=
  (⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Definitional unfolding of `gridOrigin`. -/
theorem gridOrigin_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    gridOrigin hN hM = (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl

/-- Top-right corner `(N - 1, M - 1)` of the `N × M` grid for `2 ≤ N` and `2 ≤ M`. -/
@[expose] def gridTerminal {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) : Fin N × Fin M :=
  (⟨N - 1, by omega⟩, ⟨M - 1, by omega⟩)

/-- Definitional unfolding of `gridTerminal`. -/
theorem gridTerminal_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    gridTerminal hN hM = (⟨N - 1, by omega⟩, ⟨M - 1, by omega⟩) := rfl

/-- The bottom-left and top-right grid corners are distinct whenever `2 ≤ N` and `2 ≤ M`. -/
theorem gridOrigin_ne_gridTerminal {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    gridOrigin hN hM ≠ gridTerminal hN hM := by
  intro h
  have h1 : (0 : ℕ) = N - 1 := congrArg (fun p : Fin N × Fin M ↦ p.1.1) h
  omega

/-- Planar coordinates `(t_i, z_j) ∈ [0, 1] × [0, 1]` of a grid vertex `p = (i, j)`. -/
@[expose] def gridPlanarPt {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (p : Fin N × Fin M) : ℝ × ℝ :=
  (P₁.pts p.1, P₂.pts p.2)

/-- Definitional unfolding of `gridPlanarPt`. -/
theorem gridPlanarPt_def {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (p : Fin N × Fin M) :
    gridPlanarPt P₁ P₂ p = (P₁.pts p.1, P₂.pts p.2) := rfl

/-- Every planar grid point lies in the unit square `[0, 1] × [0, 1]`. -/
theorem gridPlanarPt_mem_Icc {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (p : Fin N × Fin M) :
    gridPlanarPt P₁ P₂ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨P₁.pts_mem_Icc p.1, P₂.pts_mem_Icc p.2⟩

/-- Planar coordinates of `gridOrigin` are `(0, 0)`. -/
@[simp, grind =]
theorem gridPlanarPt_origin {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M) :
    gridPlanarPt P₁ P₂ (gridOrigin P₁.hN P₂.hN) = (0, 0) :=
  Prod.ext P₁.pts_zero P₂.pts_zero

/-- Planar coordinates of `gridTerminal` are `(1, 1)`. -/
@[simp, grind =]
theorem gridPlanarPt_terminal {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M) :
    gridPlanarPt P₁ P₂ (gridTerminal P₁.hN P₂.hN) = (1, 1) :=
  Prod.ext P₁.pts_last P₂.pts_last

/-- Grid vertex subset containing both corners `(0, 0)` and `(N - 1, M - 1)`. -/
@[expose] def IsEndpointGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) : Prop :=
  gridOrigin hN hM ∈ R ∧ gridTerminal hN hM ∈ R

/-- Definitional unfolding of `IsEndpointGridSet`. -/
theorem isEndpointGridSet_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) :
    IsEndpointGridSet hN hM R ↔ gridOrigin hN hM ∈ R ∧ gridTerminal hN hM ∈ R := Iff.rfl

/-- The full `N × M` grid `Finset.univ` contains both corners. -/
theorem isEndpointGridSet_univ {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    IsEndpointGridSet hN hM Finset.univ :=
  ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- Valid dynamic-programming vertex subset `R`: contains the corners `(0, 0)` and
`(N - 1, M - 1)`, and every other vertex in `R` is a strict interior grid point. -/
@[expose] def IsValidGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) : Prop :=
  (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ R ∧
    (⟨N - 1, by omega⟩, ⟨M - 1, by omega⟩) ∈ R ∧
    ∀ p ∈ R,
      p = (⟨0, by omega⟩, ⟨0, by omega⟩) ∨
      p = (⟨N - 1, by omega⟩, ⟨M - 1, by omega⟩) ∨
      (0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1)

/-- Definitional unfolding of `IsValidGridSet`. -/
theorem isValidGridSet_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) :
    IsValidGridSet hN hM R ↔
      gridOrigin hN hM ∈ R ∧
      gridTerminal hN hM ∈ R ∧
      ∀ p ∈ R,
        p = gridOrigin hN hM ∨
        p = gridTerminal hN hM ∨
        (0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1) := Iff.rfl

/-- Every valid grid set contains both endpoints `(0, 0)` and `(N - 1, M - 1)`. -/
theorem IsValidGridSet.isEndpointGridSet {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (hR : IsValidGridSet hN hM R) :
    IsEndpointGridSet hN hM R :=
  ⟨hR.1, hR.2.1⟩

/-- Every non-origin vertex in a valid grid set has strictly positive grid coordinates. -/
theorem IsValidGridSet.pos_of_ne_origin {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (hR : IsValidGridSet hN hM R)
    {p : Fin N × Fin M} (hp : p ∈ R) (hne : p ≠ gridOrigin hN hM) :
    0 < p.1.1 ∧ 0 < p.2.1 := by
  rcases hR.2.2 p hp with rfl | rfl | ⟨h1, _, h2, _⟩
  · exact absurd rfl hne
  · exact ⟨by dsimp [gridTerminal]; omega, by dsimp [gridTerminal]; omega⟩
  · exact ⟨h1, h2⟩

/-- Maximal valid grid vertex set consisting of `(0, 0)`, `(N - 1, M - 1)`, and all strict
interior grid points `(i, j)` with `0 < i < N - 1` and `0 < j < M - 1`. -/
@[expose] def fullInteriorGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    Finset (Fin N × Fin M) :=
  insert (gridOrigin hN hM)
    (insert (gridTerminal hN hM)
      (Finset.univ.filter fun p : Fin N × Fin M ↦
        0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1))

/-- Definitional unfolding of `fullInteriorGridSet`. -/
theorem fullInteriorGridSet_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    fullInteriorGridSet hN hM =
      insert (gridOrigin hN hM)
        (insert (gridTerminal hN hM)
          (Finset.univ.filter fun p : Fin N × Fin M ↦
            0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1)) := rfl

/-- Membership characterization for `fullInteriorGridSet`. -/
@[simp, grind =]
theorem mem_fullInteriorGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (p : Fin N × Fin M) :
    p ∈ fullInteriorGridSet hN hM ↔
      p = gridOrigin hN hM ∨
      p = gridTerminal hN hM ∨
      (0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1) := by
  simp [fullInteriorGridSet]

/-- `fullInteriorGridSet` satisfies `IsValidGridSet`. -/
theorem isValidGridSet_fullInteriorGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    IsValidGridSet hN hM (fullInteriorGridSet hN hM) :=
  ⟨by simp [gridOrigin], by simp [gridTerminal],
    fun p hp ↦ (mem_fullInteriorGridSet hN hM p).mp hp⟩

/-- Every valid grid set is a subset of `fullInteriorGridSet`. -/
theorem IsValidGridSet.subset_fullInteriorGridSet {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (hR : IsValidGridSet hN hM R) :
    R ⊆ fullInteriorGridSet hN hM :=
  fun p hp ↦ (mem_fullInteriorGridSet hN hM p).mpr (hR.2.2 p hp)

/-- On a square `N × N` grid, every diagonal vertex `(m, m)` belongs to `fullInteriorGridSet`. -/
theorem diag_mem_fullInteriorGridSet {N : ℕ} (hN : 2 ≤ N) (m : Fin N) :
    (m, m) ∈ fullInteriorGridSet hN hN := by
  rw [mem_fullInteriorGridSet]
  by_cases hm0 : m.1 = 0
  · left; ext <;> exact hm0
  · by_cases hmN : m.1 = N - 1
    · right; left; ext <;> exact hmN
    · right; right
      have hlt : m.1 < N - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt m.2) hmN
      exact ⟨Nat.pos_of_ne_zero hm0, hlt, Nat.pos_of_ne_zero hm0, hlt⟩

/-- When `3 ≤ M`, every first coordinate `m : Fin N` occurs in `fullInteriorGridSet hN hM`. -/
theorem firstCoords_fullInteriorGridSet_of_three_le {N M : ℕ} (hN : 2 ≤ N) {hM : 2 ≤ M}
    (hM3 : 3 ≤ M) (m : Fin N) :
    ∃ n : Fin M, (m, n) ∈ fullInteriorGridSet hN hM := by
  by_cases hm0 : m.1 = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [mem_fullInteriorGridSet]; left; ext <;> simp [gridOrigin, hm0]
  · by_cases hmN : m.1 = N - 1
    · refine ⟨⟨M - 1, by omega⟩, ?_⟩
      rw [mem_fullInteriorGridSet]; right; left; ext <;> simp [gridTerminal, hmN]
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [mem_fullInteriorGridSet]; right; right
      have hlt : m.1 < N - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt m.2) hmN
      exact ⟨Nat.pos_of_ne_zero hm0, hlt, by dsimp; omega, by dsimp; omega⟩

/-- Monotone grid chain from `(0, 0)` to `(N - 1, M - 1)` with vertices in `R` and strictly
increasing coordinates along each linear segment, representing an element of `Γ(R)`. -/
structure GridChain {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Finset (Fin N × Fin M)) where
  /-- Number of interior vertices (`numInterior + 1` segments, `numInterior + 2` vertices). -/
  numInterior : ℕ
  /-- Ordered vertices of the chain from `(0, 0)` to `(N - 1, M - 1)`. -/
  verts : Fin (numInterior + 2) → Fin N × Fin M
  /-- Initial vertex is `(0, 0)`. -/
  verts_zero : verts 0 = gridOrigin hN hM
  /-- Terminal vertex is `(N - 1, M - 1)`. -/
  verts_last : verts (Fin.last (numInterior + 1)) = gridTerminal hN hM
  /-- Every chain vertex belongs to `R`. -/
  verts_mem : ∀ s, verts s ∈ R
  /-- Both grid coordinates increase strictly across each consecutive segment. -/
  step_lt : ∀ s : Fin (numInterior + 1),
    (verts s.castSucc).1 < (verts s.succ).1 ∧ (verts s.castSucc).2 < (verts s.succ).2

/-- First grid coordinates along a `GridChain` are strictly increasing. -/
theorem GridChain.strictMono_fst {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (c : GridChain hN hM R) :
    StrictMono (fun s ↦ (c.verts s).1) :=
  Fin.strictMono_iff_lt_succ.mpr fun s ↦ (c.step_lt s).1

/-- Second grid coordinates along a `GridChain` are strictly increasing. -/
theorem GridChain.strictMono_snd {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (c : GridChain hN hM R) :
    StrictMono (fun s ↦ (c.verts s).2) :=
  Fin.strictMono_iff_lt_succ.mpr fun s ↦ (c.step_lt s).2

/-- Number of vertices `c.numInterior + 2` in a `GridChain` is at most `N`. -/
theorem GridChain.numInterior_add_two_le_left {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (c : GridChain hN hM R) :
    c.numInterior + 2 ≤ N := by
  simpa using Fintype.card_le_of_injective (fun s ↦ (c.verts s).1) c.strictMono_fst.injective

/-- Number of vertices `c.numInterior + 2` in a `GridChain` is at most `M`. -/
theorem GridChain.numInterior_add_two_le_right {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (c : GridChain hN hM R) :
    c.numInterior + 2 ≤ M := by
  simpa using Fintype.card_le_of_injective (fun s ↦ (c.verts s).2) c.strictMono_snd.injective

/-- Inclusion of vertex subsets induces an inclusion of `GridChain` spaces. -/
@[expose] def GridChain.ofSubset {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R₁ R₂ : Finset (Fin N × Fin M)} (hsub : R₁ ⊆ R₂) (c : GridChain hN hM R₁) :
    GridChain hN hM R₂ where
  numInterior := c.numInterior
  verts := c.verts
  verts_zero := c.verts_zero
  verts_last := c.verts_last
  verts_mem s := hsub (c.verts_mem s)
  step_lt := c.step_lt

/-- Every vertex of any `GridChain` (even over `Finset.univ`) automatically belongs to
`fullInteriorGridSet`, since intermediate vertices have strictly monotone coordinates. -/
theorem GridChain.verts_mem_fullInteriorGridSet {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (c : GridChain hN hM R) (s : Fin (c.numInterior + 2)) :
    c.verts s ∈ fullInteriorGridSet hN hM := by
  rw [mem_fullInteriorGridSet]
  by_cases hs0 : s = 0
  · left; rw [hs0, c.verts_zero]
  · by_cases hsL : s = Fin.last (c.numInterior + 1)
    · right; left; rw [hsL, c.verts_last]
    · right; right
      have h0s : (0 : Fin (c.numInterior + 2)) < s := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs0)
      have hsLast : s < Fin.last (c.numInterior + 1) := lt_of_le_of_ne (Fin.le_last s) hsL
      have h1a := c.strictMono_fst h0s
      have h1b := c.strictMono_fst hsLast
      have h2a := c.strictMono_snd h0s
      have h2b := c.strictMono_snd hsLast
      dsimp only at h1a h1b h2a h2b
      rw [c.verts_zero] at h1a h2a
      rw [c.verts_last] at h1b h2b
      exact ⟨h1a, h1b, h2a, h2b⟩

/-- Coordinate-swapped grid chain on the `M × N` grid with `R.image Prod.swap`. -/
@[expose] def GridChain.swap {N M : ℕ} {hN : 2 ≤ N} {hM : 2 ≤ M}
    {R : Finset (Fin N × Fin M)} (c : GridChain hN hM R) :
    GridChain hM hN (R.image Prod.swap) where
  numInterior := c.numInterior
  verts s := (c.verts s).swap
  verts_zero := by simp [c.verts_zero, gridOrigin]
  verts_last := by simp [c.verts_last, gridTerminal]
  verts_mem s := Finset.mem_image.mpr ⟨c.verts s, c.verts_mem s, rfl⟩
  step_lt s := ⟨(c.step_lt s).2, (c.step_lt s).1⟩

/-- Canonical two-vertex diagonal chain joining `(0, 0)` directly to `(N - 1, M - 1)`. -/
@[expose] def diagonalGridChain {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {R : Finset (Fin N × Fin M)} (hR : IsEndpointGridSet hN hM R) :
    GridChain hN hM R where
  numInterior := 0
  verts := ![gridOrigin hN hM, gridTerminal hN hM]
  verts_zero := rfl
  verts_last := rfl
  verts_mem s := by fin_cases s; exacts [hR.1, hR.2]
  step_lt s := by
    fin_cases s
    exact ⟨Fin.lt_def.mpr (by dsimp [gridOrigin, gridTerminal]; omega),
      Fin.lt_def.mpr (by dsimp [gridOrigin, gridTerminal]; omega)⟩

/-- Definitional unfolding of `diagonalGridChain`. -/
theorem diagonalGridChain_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {R : Finset (Fin N × Fin M)} (hR : IsEndpointGridSet hN hM R) :
    (diagonalGridChain hN hM hR).numInterior = 0 ∧
      (diagonalGridChain hN hM hR).verts = ![gridOrigin hN hM, gridTerminal hN hM] :=
  ⟨rfl, rfl⟩

/-- `GridChain hN hM R` is nonempty whenever `R` contains both corners. -/
theorem nonempty_gridChain_of_isEndpointGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {R : Finset (Fin N × Fin M)} (hR : IsEndpointGridSet hN hM R) :
    Nonempty (GridChain hN hM R) :=
  ⟨diagonalGridChain hN hM hR⟩

/-- `GridChain hN hM R` is nonempty for every valid grid vertex set `R`. -/
theorem nonempty_gridChain_of_isValidGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {R : Finset (Fin N × Fin M)} (hR : IsValidGridSet hN hM R) :
    Nonempty (GridChain hN hM R) :=
  ⟨diagonalGridChain hN hM hR.isEndpointGridSet⟩

/-- Slope `(z_{q.2} - z_{p.2}) / (t_{q.1} - t_{p.1})` of the planar segment joining `p` to `q`. -/
@[expose] noncomputable def gridSegSlope {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (p q : Fin N × Fin M) : ℝ :=
  (P₂.pts q.2 - P₂.pts p.2) / (P₁.pts q.1 - P₁.pts p.1)

/-- Definitional unfolding of `gridSegSlope`. -/
theorem gridSegSlope_def {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (p q : Fin N × Fin M) :
    gridSegSlope P₁ P₂ p q = (P₂.pts q.2 - P₂.pts p.2) / (P₁.pts q.1 - P₁.pts p.1) := rfl

/-- Strict positivity of `gridSegSlope P₁ P₂ p q` whenever `p.1 < q.1` and `p.2 < q.2`. -/
theorem gridSegSlope_pos {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {p q : Fin N × Fin M} (h1 : p.1 < q.1) (h2 : p.2 < q.2) :
    0 < gridSegSlope P₁ P₂ p q :=
  div_pos (sub_pos.mpr (P₂.strictMono h2)) (sub_pos.mpr (P₁.strictMono h1))

/-- Any diagonal step `(k, k) → (i, i)` (`k < i`) on identical partitions has unit slope `1`. -/
@[simp, grind =]
theorem gridSegSlope_diag {N : ℕ} (P : UnitPartition N) {k i : Fin N} (hki : k < i) :
    gridSegSlope P P (k, k) (i, i) = 1 :=
  div_self (sub_pos.mpr (P.strictMono hki)).ne'

/-- Affine function `t ↦ z_{p.2} + L (t - t_{p.1})` whose graph joins `(t_{p.1}, z_{p.2})` to
`(t_{q.1}, z_{q.2})`. -/
@[expose] noncomputable def gridLinearSeg {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (p q : Fin N × Fin M) (t : ℝ) : ℝ :=
  P₂.pts p.2 + gridSegSlope P₁ P₂ p q * (t - P₁.pts p.1)

/-- Definitional unfolding of `gridLinearSeg`. -/
theorem gridLinearSeg_def {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (p q : Fin N × Fin M) (t : ℝ) :
    gridLinearSeg P₁ P₂ p q t = P₂.pts p.2 + gridSegSlope P₁ P₂ p q * (t - P₁.pts p.1) := rfl

/-- Left-endpoint interpolation `gridLinearSeg P₁ P₂ p q (P₁.pts p.1) = P₂.pts p.2`. -/
@[simp, grind =]
theorem gridLinearSeg_left {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (p q : Fin N × Fin M) :
    gridLinearSeg P₁ P₂ p q (P₁.pts p.1) = P₂.pts p.2 := by
  simp [gridLinearSeg]

/-- Right-endpoint interpolation `gridLinearSeg P₁ P₂ p q (P₁.pts q.1) = P₂.pts q.2` when
`p.1 < q.1`. -/
theorem gridLinearSeg_right {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {p q : Fin N × Fin M} (h1 : p.1 < q.1) :
    gridLinearSeg P₁ P₂ p q (P₁.pts q.1) = P₂.pts q.2 := by
  have hne : P₁.pts q.1 - P₁.pts p.1 ≠ 0 := (sub_pos.mpr (P₁.strictMono h1)).ne'
  rw [gridLinearSeg_def, gridSegSlope_def, div_mul_cancel₀ _ hne, add_sub_cancel]

/-- Equivalence of `gridLinearSeg` with the two-point barycentric interpolation formula used in
Procedure `opt-diffeom`. -/
theorem gridLinearSeg_eq_barycentric {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {p q : Fin N × Fin M} (h1 : p.1 < q.1) (t : ℝ) :
    gridLinearSeg P₁ P₂ p q t =
      ((P₁.pts q.1 - t) / (P₁.pts q.1 - P₁.pts p.1)) * P₂.pts p.2 +
        ((t - P₁.pts p.1) / (P₁.pts q.1 - P₁.pts p.1)) * P₂.pts q.2 := by
  have hne : P₁.pts q.1 - P₁.pts p.1 ≠ 0 := (sub_pos.mpr (P₁.strictMono h1)).ne'
  rw [gridLinearSeg_def, gridSegSlope_def]
  field_simp [hne]
  ring

/-- Strict monotonicity of `gridLinearSeg P₁ P₂ p q` when `p.1 < q.1` and `p.2 < q.2`. -/
theorem gridLinearSeg_strictMono {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {p q : Fin N × Fin M} (h1 : p.1 < q.1) (h2 : p.2 < q.2) :
    StrictMono (gridLinearSeg P₁ P₂ p q) := fun _ _ hab ↦ by
  dsimp [gridLinearSeg]
  linarith [mul_lt_mul_of_pos_left hab (gridSegSlope_pos P₁ P₂ h1 h2)]

/-- Any diagonal step `(k, k) → (i, i)` (`k < i`) on identical partitions induces the identity
function `t ↦ t`. -/
@[simp, grind =]
theorem gridLinearSeg_diag {N : ℕ} (P : UnitPartition N) {k i : Fin N} (hki : k < i) (t : ℝ) :
    gridLinearSeg P P (k, k) (i, i) t = t := by
  rw [gridLinearSeg_def, gridSegSlope_diag P hki, one_mul, add_sub_cancel]

private noncomputable def piecewiseLinearKnots :
    {K : ℕ} → (Fin (K + 2) → ℝ) → (Fin (K + 2) → ℝ) → ℝ → ℝ
  | 0, X, Y, t =>
      Y 0 + ((Y 1 - Y 0) / (X 1 - X 0)) * (t - X 0)
  | _ + 1, X, Y, t =>
      if t ≤ X 1 then
        Y 0 + ((Y 1 - Y 0) / (X 1 - X 0)) * (t - X 0)
      else
        piecewiseLinearKnots (fun s ↦ X s.succ) (fun s ↦ Y s.succ) t

private lemma piecewiseLinearKnots_zero_knot {K : ℕ} {X Y : Fin (K + 2) → ℝ}
    (hX : StrictMono X) :
    piecewiseLinearKnots X Y (X 0) = Y 0 := by
  cases K with
  | zero => simp [piecewiseLinearKnots]
  | succ K' =>
    have hle : X 0 ≤ X 1 := (hX (Fin.lt_def.mpr (by simp))).le
    simp [piecewiseLinearKnots, hle]

private lemma piecewiseLinearKnots_knot :
    ∀ {K : ℕ} {X Y : Fin (K + 2) → ℝ}, StrictMono X →
      ∀ s : Fin (K + 2), piecewiseLinearKnots X Y (X s) = Y s
  | 0, X, Y, hX, s => by
    fin_cases s
    · simp [piecewiseLinearKnots]
    · have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
      dsimp [piecewiseLinearKnots]
      rw [div_mul_cancel₀ _ hne, add_sub_cancel]
  | K' + 1, X, Y, hX, s => by
    refine Fin.cases ?_ (fun s' ↦ ?_) s
    · exact piecewiseLinearKnots_zero_knot hX
    · by_cases hs'0 : s' = 0
      · subst hs'0
        have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
        have hsucc : Fin.succ (0 : Fin (K' + 2)) = 1 := rfl
        rw [hsucc]
        dsimp [piecewiseLinearKnots]
        rw [ite_eq_left le_rfl, div_mul_cancel₀ _ hne, add_sub_cancel]
      · have hgt : X 1 < X s'.succ :=
          hX (Fin.lt_def.mpr (by
            have : 0 < s'.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs'0)
            change 1 < s'.1 + 1; omega))
        dsimp [piecewiseLinearKnots]
        rw [ite_eq_right (not_le.mpr hgt)]
        exact piecewiseLinearKnots_knot (fun _ _ hab ↦ hX (Fin.succ_lt_succ_iff.mpr hab)) s'

private lemma piecewiseLinearKnots_panel :
    ∀ {K : ℕ} {X Y : Fin (K + 2) → ℝ}, StrictMono X →
      ∀ (s : Fin (K + 1)) {t : ℝ}, t ∈ Icc (X s.castSucc) (X s.succ) →
        piecewiseLinearKnots X Y t =
          Y s.castSucc + ((Y s.succ - Y s.castSucc) / (X s.succ - X s.castSucc)) *
            (t - X s.castSucc)
  | 0, X, Y, _, s, t, _ => by
    fin_cases s
    rfl
  | K' + 1, X, Y, hX, s, t, ht => by
    revert ht
    refine Fin.cases ?_ (fun s' ↦ ?_) s
    · intro ht
      have hsucc : Fin.succ (0 : Fin (K' + 2)) = 1 := rfl
      have hle : t ≤ X 1 := hsucc ▸ ht.2
      dsimp [piecewiseLinearKnots]
      rw [ite_eq_left hle]
    · intro ht
      have hX1_le : X 1 ≤ X s'.succ.castSucc :=
        hX.monotone (Fin.le_def.mpr (by change 1 ≤ s'.1 + 1; omega))
      by_cases htle : t ≤ X 1
      · have ht_eq : t = X 1 := le_antisymm htle (hX1_le.trans ht.1)
        have hs'0 : s' = 0 := by
          by_contra hne
          have hpos : 0 < s'.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
          have hlt : X 1 < X s'.succ.castSucc :=
            hX (Fin.lt_def.mpr (by change 1 < s'.1 + 1; omega))
          linarith [ht.1]
        subst hs'0
        rw [ht_eq]
        have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
        dsimp [piecewiseLinearKnots]
        rw [ite_eq_left le_rfl, div_mul_cancel₀ _ hne, add_sub_cancel]
        ring
      · dsimp [piecewiseLinearKnots]
        rw [ite_eq_right htle]
        exact piecewiseLinearKnots_panel (fun _ _ hab ↦ hX (Fin.succ_lt_succ_iff.mpr hab)) s' ht

private lemma continuous_piecewiseLinearKnots :
    ∀ {K : ℕ} {X Y : Fin (K + 2) → ℝ}, StrictMono X →
      Continuous (piecewiseLinearKnots X Y)
  | 0, X, Y, _ => by
    change Continuous fun t ↦ Y 0 + ((Y 1 - Y 0) / (X 1 - X 0)) * (t - X 0)
    fun_prop
  | K' + 1, X, Y, hX => by
    change Continuous fun t ↦
      if t ≤ X 1 then Y 0 + ((Y 1 - Y 0) / (X 1 - X 0)) * (t - X 0)
      else piecewiseLinearKnots (fun s ↦ X s.succ) (fun s ↦ Y s.succ) t
    refine continuous_if_le continuous_id continuous_const
      (by fun_prop : Continuous fun t ↦ Y 0 + ((Y 1 - Y 0) / (X 1 - X 0)) * (t - X 0)).continuousOn
      (continuous_piecewiseLinearKnots
        (fun _ _ hab ↦ hX (Fin.succ_lt_succ_iff.mpr hab))).continuousOn ?_
    intro t ht
    rw [ht]
    have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
    rw [div_mul_cancel₀ _ hne, add_sub_cancel]
    exact (piecewiseLinearKnots_zero_knot (Y := fun s ↦ Y s.succ)
      (fun _ _ hab ↦ hX (Fin.succ_lt_succ_iff.mpr hab))).symm

private lemma strictMono_piecewiseLinearKnots :
    ∀ {K : ℕ} {X Y : Fin (K + 2) → ℝ}, StrictMono X → StrictMono Y →
      StrictMono (piecewiseLinearKnots X Y)
  | 0, X, Y, hX, hY => fun a b hab ↦ by
    have hsl : 0 < (Y 1 - Y 0) / (X 1 - X 0) :=
      div_pos (sub_pos.mpr (hY (Fin.lt_def.mpr (by simp))))
        (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp))))
    dsimp [piecewiseLinearKnots]
    linarith [mul_lt_mul_of_pos_left hab hsl]
  | K' + 1, X, Y, hX, hY => fun a b hab ↦ by
    have hsl : 0 < (Y 1 - Y 0) / (X 1 - X 0) :=
      div_pos (sub_pos.mpr (hY (Fin.lt_def.mpr (by simp))))
        (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp))))
    have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
    have ih := strictMono_piecewiseLinearKnots
      (X := fun s : Fin (K' + 2) ↦ X s.succ) (Y := fun s : Fin (K' + 2) ↦ Y s.succ)
      (fun _ _ h ↦ hX (Fin.succ_lt_succ_iff.mpr h))
      (fun _ _ h ↦ hY (Fin.succ_lt_succ_iff.mpr h))
    have hknot : piecewiseLinearKnots (fun s : Fin (K' + 2) ↦ X s.succ)
        (fun s : Fin (K' + 2) ↦ Y s.succ) (X 1) = Y 1 :=
      piecewiseLinearKnots_zero_knot (fun _ _ h ↦ hX (Fin.succ_lt_succ_iff.mpr h))
    dsimp [piecewiseLinearKnots]
    by_cases hb : b ≤ X 1
    · rw [ite_eq_left (hab.le.trans hb), ite_eq_left hb]
      linarith [mul_lt_mul_of_pos_left hab hsl]
    · rw [ite_eq_right hb]
      by_cases ha : a ≤ X 1
      · rw [ite_eq_left ha]
        have h1 : Y 0 + ((Y 1 - Y 0) / (X 1 - X 0)) * (a - X 0) ≤ Y 1 := by
          have hmul : ((Y 1 - Y 0) / (X 1 - X 0)) * (a - X 0) ≤
              ((Y 1 - Y 0) / (X 1 - X 0)) * (X 1 - X 0) :=
            mul_le_mul_of_nonneg_left (by linarith) hsl.le
          rw [div_mul_cancel₀ _ hne] at hmul
          linarith
        exact h1.trans_lt (hknot ▸ ih (not_le.mp hb))
      · rw [ite_eq_right ha]
        exact ih hab

private lemma piecewiseLinearKnots_inv :
    ∀ {K : ℕ} {X Y : Fin (K + 2) → ℝ}, StrictMono X → StrictMono Y →
      ∀ t : ℝ, piecewiseLinearKnots Y X (piecewiseLinearKnots X Y t) = t
  | 0, X, Y, hX, hY, t => by
    have hneX : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
    have hneY : Y 1 - Y 0 ≠ 0 := (sub_pos.mpr (hY (Fin.lt_def.mpr (by simp)))).ne'
    dsimp [piecewiseLinearKnots]
    field_simp [hneX, hneY]
    ring
  | K' + 1, X, Y, hX, hY, t => by
    have hsm := strictMono_piecewiseLinearKnots hX hY
    have h1 : piecewiseLinearKnots X Y (X 1) = Y 1 := piecewiseLinearKnots_knot hX 1
    have hiff : piecewiseLinearKnots X Y t ≤ Y 1 ↔ t ≤ X 1 := h1 ▸ hsm.le_iff_le
    by_cases ht : t ≤ X 1
    · have hyt : piecewiseLinearKnots X Y t ≤ Y 1 := hiff.mpr ht
      have hneX : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
      have hneY : Y 1 - Y 0 ≠ 0 := (sub_pos.mpr (hY (Fin.lt_def.mpr (by simp)))).ne'
      conv_lhs => rw [piecewiseLinearKnots, ite_eq_left hyt]
      dsimp [piecewiseLinearKnots]
      rw [ite_eq_left ht]
      field_simp [hneX, hneY]
      ring
    · have hyt : ¬ piecewiseLinearKnots X Y t ≤ Y 1 := mt hiff.mp ht
      conv_lhs => rw [piecewiseLinearKnots, ite_eq_right hyt]
      dsimp [piecewiseLinearKnots]
      rw [ite_eq_right ht]
      exact piecewiseLinearKnots_inv
        (fun _ _ h ↦ hX (Fin.succ_lt_succ_iff.mpr h))
        (fun _ _ h ↦ hY (Fin.succ_lt_succ_iff.mpr h)) t

/-- Piecewise-linear evaluation `γ : ℝ → ℝ` induced by `c : GridChain` on partitions `P₁` and `P₂`,
agreeing with `gridLinearSeg` on every component `[t_{p.1}, t_{q.1}]`. -/
noncomputable def GridChain.eval {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (t : ℝ) : ℝ :=
  piecewiseLinearKnots (fun s ↦ P₁.pts (c.verts s).1) (fun s ↦ P₂.pts (c.verts s).2) t

/-- Knot interpolation `c.eval P₁ P₂ (P₁.pts (c.verts s).1) = P₂.pts (c.verts s).2`. -/
@[simp, grind =]
theorem GridChain.eval_knot {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (s : Fin (c.numInterior + 2)) :
    c.eval P₁ P₂ (P₁.pts (c.verts s).1) = P₂.pts (c.verts s).2 :=
  piecewiseLinearKnots_knot (P₁.strictMono.comp c.strictMono_fst) s

/-- Agreement of `GridChain.eval` with `gridLinearSeg` on every component interval. -/
theorem GridChain.eval_eq_gridLinearSeg {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (s : Fin (c.numInterior + 1))
    {t : ℝ} (ht : t ∈ Icc (P₁.pts (c.verts s.castSucc).1) (P₁.pts (c.verts s.succ).1)) :
    c.eval P₁ P₂ t = gridLinearSeg P₁ P₂ (c.verts s.castSucc) (c.verts s.succ) t :=
  piecewiseLinearKnots_panel (P₁.strictMono.comp c.strictMono_fst) s ht

/-- Boundary value `c.eval P₁ P₂ 0 = 0`. -/
@[simp, grind =]
theorem GridChain.eval_zero {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    c.eval P₁ P₂ 0 = 0 := by
  have hk := c.eval_knot P₁ P₂ 0
  rw [c.verts_zero, gridOrigin_def, P₁.pts_zero, P₂.pts_zero] at hk
  exact hk

/-- Boundary value `c.eval P₁ P₂ 1 = 1`. -/
@[simp, grind =]
theorem GridChain.eval_one {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    c.eval P₁ P₂ 1 = 1 := by
  have hk := c.eval_knot P₁ P₂ (Fin.last (c.numInterior + 1))
  rw [c.verts_last, gridTerminal_def, P₁.pts_last, P₂.pts_last] at hk
  exact hk

/-- Global continuity of `c.eval P₁ P₂ : ℝ → ℝ`. -/
theorem GridChain.continuous_eval {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    Continuous (c.eval P₁ P₂) :=
  continuous_piecewiseLinearKnots (P₁.strictMono.comp c.strictMono_fst)

/-- Global strict monotonicity of `c.eval P₁ P₂ : ℝ → ℝ`. -/
theorem GridChain.strictMono_eval {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    StrictMono (c.eval P₁ P₂) :=
  strictMono_piecewiseLinearKnots (P₁.strictMono.comp c.strictMono_fst)
    (P₂.strictMono.comp c.strictMono_snd)

/-- Strict monotonicity of `c.eval P₁ P₂` on `[0, 1]`. -/
theorem GridChain.strictMonoOn_eval {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    StrictMonoOn (c.eval P₁ P₂) (Icc 0 1) :=
  (c.strictMono_eval P₁ P₂).strictMonoOn _

/-- `c.eval P₁ P₂` maps `[0, 1]` into `[0, 1]`. -/
theorem GridChain.eval_mem_Icc {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    c.eval P₁ P₂ t ∈ Icc 0 1 :=
  ⟨c.eval_zero P₁ P₂ ▸ (c.strictMono_eval P₁ P₂).monotone ht.1,
    c.eval_one P₁ P₂ ▸ (c.strictMono_eval P₁ P₂).monotone ht.2⟩

/-- Exact two-sided inverse `c.swap.eval P₂ P₁ (c.eval P₁ P₂ t) = t` for every `t : ℝ`. -/
@[simp, grind =]
theorem GridChain.eval_swap_eval {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (t : ℝ) :
    c.swap.eval P₂ P₁ (c.eval P₁ P₂ t) = t :=
  piecewiseLinearKnots_inv (P₁.strictMono.comp c.strictMono_fst)
    (P₂.strictMono.comp c.strictMono_snd) t

/-- Exact right-inverse `c.eval P₁ P₂ (c.swap.eval P₂ P₁ y) = y` for every `y : ℝ`. -/
@[simp, grind =]
theorem GridChain.eval_eval_swap {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (y : ℝ) :
    c.eval P₁ P₂ (c.swap.eval P₂ P₁ y) = y :=
  piecewiseLinearKnots_inv (P₂.strictMono.comp c.strictMono_snd)
    (P₁.strictMono.comp c.strictMono_fst) y

/-- Any `GridChain` on identical partitions `P` whose vertices all lie on the grid diagonal
`(m, m)` evaluates to the identity `t ↦ t` on all of `ℝ`. -/
theorem GridChain.eval_eq_id_of_diag {N : ℕ} (P : UnitPartition N)
    {R : Finset (Fin N × Fin N)} (c : GridChain P.hN P.hN R)
    (hdiag : ∀ s, (c.verts s).1 = (c.verts s).2) (t : ℝ) :
    c.eval P P t = t := by
  have hXY : (fun s ↦ P.pts (c.verts s).2) = (fun s ↦ P.pts (c.verts s).1) :=
    funext fun s ↦ congrArg P.pts (hdiag s).symm
  have hid : ∀ {K : ℕ} {X : Fin (K + 2) → ℝ}, StrictMono X →
      ∀ x, piecewiseLinearKnots X X x = x := by
    intro K
    induction K with
    | zero =>
      intro X hX x
      have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
      dsimp [piecewiseLinearKnots]
      rw [div_self hne, one_mul, add_sub_cancel]
    | succ K' ih =>
      intro X hX x
      have hne : X 1 - X 0 ≠ 0 := (sub_pos.mpr (hX (Fin.lt_def.mpr (by simp)))).ne'
      dsimp [piecewiseLinearKnots]
      split_ifs
      · rw [div_self hne, one_mul, add_sub_cancel]
      · exact ih (fun _ _ h ↦ hX (Fin.succ_lt_succ_iff.mpr h)) x
  dsimp [GridChain.eval]
  rw [hXY]
  exact hid (P.strictMono.comp c.strictMono_fst) t

/-- Genuine topological homeomorphism `Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1` induced by a piecewise-linear
grid chain `c : GridChain P₁.hN P₂.hN R`. -/
noncomputable def GridChain.toHomeomorph {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨c.eval P₁ P₂ x.1, c.eval_mem_Icc P₁ P₂ x.2⟩
  invFun y := ⟨c.swap.eval P₂ P₁ y.1, c.swap.eval_mem_Icc P₂ P₁ y.2⟩
  left_inv x := Subtype.ext (c.eval_swap_eval P₁ P₂ x.1)
  right_inv y := Subtype.ext (c.eval_eval_swap P₁ P₂ y.1)
  continuous_toFun := ((c.continuous_eval P₁ P₂).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((c.swap.continuous_eval P₂ P₁).comp continuous_subtype_val).subtype_mk _

/-- Underlying value of `GridChain.toHomeomorph` agrees with `GridChain.eval`. -/
@[simp, grind =]
theorem GridChain.toHomeomorph_apply_coe {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (x : Icc (0 : ℝ) 1) :
    ((c.toHomeomorph P₁ P₂ x : Icc (0 : ℝ) 1) : ℝ) = c.eval P₁ P₂ x.1 := by rfl

/-- Underlying value of `(GridChain.toHomeomorph).symm` agrees with `c.swap.eval P₂ P₁`. -/
@[simp, grind =]
theorem GridChain.toHomeomorph_symm_apply_coe {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (y : Icc (0 : ℝ) 1) :
    (((c.toHomeomorph P₁ P₂).symm y : Icc (0 : ℝ) 1) : ℝ) = c.swap.eval P₂ P₁ y.1 := by rfl

/-! ### 2. Trapezoidal Segment Energy, `R`-Adjusted Energy, and Path Energy -/

/-- Squared Euclidean SRVF mismatch `F_m = ‖q₁(t_m) - √L • q₂Interp(α(t_m))‖^2` at node `m` along
the linear segment joining grid vertices `p` and `q`. -/
@[expose] noncomputable def segNodeMismatch {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) (m : Fin N) : ℝ :=
  ‖q₁ m - Real.sqrt (gridSegSlope P₁ P₂ p q) •
      q₂Interp (gridLinearSeg P₁ P₂ p q (P₁.pts m))‖ ^ 2

/-- Definitional unfolding of `segNodeMismatch`. -/
theorem segNodeMismatch_def {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) (m : Fin N) :
    segNodeMismatch P₁ P₂ q₁ q₂Interp p q m =
      ‖q₁ m - Real.sqrt (gridSegSlope P₁ P₂ p q) •
          q₂Interp (gridLinearSeg P₁ P₂ p q (P₁.pts m))‖ ^ 2 := rfl

/-- Nonnegativity of `segNodeMismatch`. -/
theorem segNodeMismatch_nonneg {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) (m : Fin N) :
    0 ≤ segNodeMismatch P₁ P₂ q₁ q₂Interp p q m :=
  sq_nonneg _

/-- Zero nodal mismatch along any diagonal segment `(k, k) → (i, i)` (`k < i`) when `P₁ = P₂ = P`
and `q₁ m = q₂Interp (P.pts m)`. -/
theorem segNodeMismatch_diag_self {d N : ℕ} (P : UnitPartition N)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    {k i m : Fin N} (hki : k < i) (hself : q₁ m = q₂Interp (P.pts m)) :
    segNodeMismatch P P q₁ q₂Interp (k, k) (i, i) m = 0 := by
  rw [segNodeMismatch_def, gridSegSlope_diag P hki, gridLinearSeg_diag P hki, Real.sqrt_one,
    one_smul, hself, sub_self, norm_zero, sq, mul_zero]

/-- Full trapezoidal segment energy
`(1 / 2) * ∑_{m = p.1}^{q.1 - 1} (t_{m+1} - t_m) (F_{m+1} + F_m)` over all partition panels
between `p.1` and `q.1`. -/
@[expose] noncomputable def fullSegmentEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ p.1.1 ≤ m.1 ∧ m.1 < q.1.1),
      (P₁.pts ⟨m.1 + 1, by have := P₁.hN; omega⟩ - P₁.pts ⟨m.1, by have := P₁.hN; omega⟩) *
        (segNodeMismatch P₁ P₂ q₁ q₂Interp p q ⟨m.1 + 1, by have := P₁.hN; omega⟩ +
          segNodeMismatch P₁ P₂ q₁ q₂Interp p q ⟨m.1, by have := P₁.hN; omega⟩)

/-- Definitional unfolding of `fullSegmentEnergy`. -/
theorem fullSegmentEnergy_def {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) :
    fullSegmentEnergy P₁ P₂ q₁ q₂Interp p q =
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ p.1.1 ≤ m.1 ∧ m.1 < q.1.1),
          (P₁.pts ⟨m.1 + 1, by have := P₁.hN; omega⟩ - P₁.pts ⟨m.1, by have := P₁.hN; omega⟩) *
            (segNodeMismatch P₁ P₂ q₁ q₂Interp p q ⟨m.1 + 1, by have := P₁.hN; omega⟩ +
              segNodeMismatch P₁ P₂ q₁ q₂Interp p q ⟨m.1, by have := P₁.hN; omega⟩) := rfl

/-- Nonnegativity of `fullSegmentEnergy`. -/
theorem fullSegmentEnergy_nonneg {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) :
    0 ≤ fullSegmentEnergy P₁ P₂ q₁ q₂Interp p q := by
  rw [fullSegmentEnergy_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ ?_)
  · exact (P₁.stepSize_pos m).le
  · exact add_nonneg (segNodeMismatch_nonneg _ _ _ _ _ _ _) (segNodeMismatch_nonneg _ _ _ _ _ _ _)

/-- `R`-adjusted active first-coordinate index set `{m : Fin N | k ≤ m ≤ i ∧ ∃ n, (m, n) ∈ R}`. -/
@[expose] def activeFirstCoords {N M : ℕ} (R : Finset (Fin N × Fin M))
    (k i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun m : Fin N ↦ k ≤ m ∧ m ≤ i ∧ ∃ n : Fin M, (m, n) ∈ R

/-- Definitional unfolding of `activeFirstCoords`. -/
theorem activeFirstCoords_def {N M : ℕ} (R : Finset (Fin N × Fin M)) (k i : Fin N) :
    activeFirstCoords R k i =
      Finset.univ.filter fun m : Fin N ↦ k ≤ m ∧ m ≤ i ∧ ∃ n : Fin M, (m, n) ∈ R := rfl

/-- Membership characterization for `activeFirstCoords`. -/
@[simp, grind =]
theorem mem_activeFirstCoords {N M : ℕ} (R : Finset (Fin N × Fin M)) (k i m : Fin N) :
    m ∈ activeFirstCoords R k i ↔ k ≤ m ∧ m ≤ i ∧ ∃ n : Fin M, (m, n) ∈ R := by
  simp [activeFirstCoords]

/-- Adjacent strictly increasing pairs `(m₁, m₂)` in a finite linearly ordered set `S` with no
intermediate element of `S` strictly between `m₁` and `m₂`. -/
@[expose] def consecutivePairs {α : Type*} [LinearOrder α] (S : Finset α) : Finset (α × α) :=
  (S ×ˢ S).filter fun uv ↦ uv.1 < uv.2 ∧ ∀ w ∈ S, ¬ (uv.1 < w ∧ w < uv.2)

/-- Definitional unfolding of `consecutivePairs`. -/
theorem consecutivePairs_def {α : Type*} [LinearOrder α] (S : Finset α) :
    consecutivePairs S =
      (S ×ˢ S).filter fun uv ↦ uv.1 < uv.2 ∧ ∀ w ∈ S, ¬ (uv.1 < w ∧ w < uv.2) := rfl

/-- Membership characterization for `consecutivePairs`. -/
@[simp, grind =]
theorem mem_consecutivePairs {α : Type*} [LinearOrder α] (S : Finset α) (uv : α × α) :
    uv ∈ consecutivePairs S ↔
      uv.1 ∈ S ∧ uv.2 ∈ S ∧ uv.1 < uv.2 ∧ ∀ w ∈ S, ¬ (uv.1 < w ∧ w < uv.2) := by
  simp [consecutivePairs, and_assoc]

/-- `R`-adjusted trapezoidal segment energy summing `(1 / 2) (t_{m₂} - t_{m₁}) (F_{m₂} + F_{m₁})`
over consecutive pairs `(m₁, m₂)` in `activeFirstCoords R p.1 q.1`. -/
@[expose] noncomputable def adjSegmentEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M))
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ uv ∈ consecutivePairs (activeFirstCoords R p.1 q.1),
      (P₁.pts uv.2 - P₁.pts uv.1) *
        (segNodeMismatch P₁ P₂ q₁ q₂Interp p q uv.2 +
          segNodeMismatch P₁ P₂ q₁ q₂Interp p q uv.1)

/-- Definitional unfolding of `adjSegmentEnergy`. -/
theorem adjSegmentEnergy_def {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M))
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) :
    adjSegmentEnergy P₁ P₂ R q₁ q₂Interp p q =
      (1 / 2 : ℝ) *
        ∑ uv ∈ consecutivePairs (activeFirstCoords R p.1 q.1),
          (P₁.pts uv.2 - P₁.pts uv.1) *
            (segNodeMismatch P₁ P₂ q₁ q₂Interp p q uv.2 +
              segNodeMismatch P₁ P₂ q₁ q₂Interp p q uv.1) := rfl

/-- Nonnegativity of `adjSegmentEnergy`. -/
theorem adjSegmentEnergy_nonneg {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (R : Finset (Fin N × Fin M))
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) :
    0 ≤ adjSegmentEnergy P₁ P₂ R q₁ q₂Interp p q := by
  rw [adjSegmentEnergy_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun uv huv ↦ mul_nonneg ?_ ?_)
  · exact (sub_pos.mpr (P₁.strictMono (mem_consecutivePairs _ _ |>.mp huv).2.2.1)).le
  · exact add_nonneg (segNodeMismatch_nonneg _ _ _ _ _ _ _) (segNodeMismatch_nonneg _ _ _ _ _ _ _)

/-- Zero `R`-adjusted segment energy along any diagonal step `(k, k) → (i, i)` (`k < i`) when
`P₁ = P₂ = P` and `∀ l, q₁ l = q₂Interp (P.pts l)`. -/
theorem adjSegmentEnergy_diag_self {d N : ℕ} (P : UnitPartition N)
    (R : Finset (Fin N × Fin N))
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    {k i : Fin N} (hki : k < i) (hself : ∀ l, q₁ l = q₂Interp (P.pts l)) :
    adjSegmentEnergy P P R q₁ q₂Interp (k, k) (i, i) = 0 := by
  rw [adjSegmentEnergy_def]
  suffices h0 : ∑ uv ∈ consecutivePairs (activeFirstCoords R k i),
      (P.pts uv.2 - P.pts uv.1) *
        (segNodeMismatch P P q₁ q₂Interp (k, k) (i, i) uv.2 +
          segNodeMismatch P P q₁ q₂Interp (k, k) (i, i) uv.1) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun uv _ ↦ ?_
  rw [segNodeMismatch_diag_self P hki (hself uv.2), segNodeMismatch_diag_self P hki (hself uv.1)]
  ring

/-- When every first coordinate `m` with `p.1 ≤ m ≤ q.1` occurs in `R`, `adjSegmentEnergy` agrees
exactly with `fullSegmentEnergy`. -/
theorem adjSegmentEnergy_eq_fullSegmentEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (R : Finset (Fin N × Fin M))
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M)
    (hcov : ∀ m : Fin N, p.1 ≤ m → m ≤ q.1 → ∃ n : Fin M, (m, n) ∈ R) :
    adjSegmentEnergy P₁ P₂ R q₁ q₂Interp p q = fullSegmentEnergy P₁ P₂ q₁ q₂Interp p q := by
  have hN := P₁.hN
  rw [adjSegmentEnergy_def, fullSegmentEnergy_def]
  congr 1
  symm
  refine Finset.sum_bij (fun (m : Fin (N - 1)) _ ↦
    (⟨m.1, by omega⟩, ⟨m.1 + 1, by omega⟩)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rw [mem_consecutivePairs, mem_activeFirstCoords, mem_activeFirstCoords]
    have hm1 : p.1 ≤ ⟨m.1, by omega⟩ := Fin.le_def.mpr hm.1
    have hm2 : (⟨m.1, by omega⟩ : Fin N) ≤ q.1 := Fin.le_def.mpr hm.2.le
    have hm3 : p.1 ≤ ⟨m.1 + 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have hm4 : (⟨m.1 + 1, by omega⟩ : Fin N) ≤ q.1 := Fin.le_def.mpr hm.2
    refine ⟨⟨hm1, hm2, hcov _ hm1 hm2⟩, ⟨hm3, hm4, hcov _ hm3 hm4⟩,
      Fin.lt_def.mpr (by simp), fun w _ ⟨hw1, hw2⟩ ↦ ?_⟩
    change m.1 < w.1 at hw1
    change w.1 < m.1 + 1 at hw2
    omega
  · intro m₁ _ m₂ _ heq
    have hval : m₁.1 = m₂.1 := congrArg (fun uv : Fin N × Fin N ↦ uv.1.1) heq
    exact Fin.ext hval
  · intro uv huv
    rw [mem_consecutivePairs, mem_activeFirstCoords, mem_activeFirstCoords] at huv
    rcases huv with ⟨⟨hu1, _, _⟩, ⟨_, hv2, _⟩, huv_lt, hgap⟩
    have huv_succ : uv.2.1 = uv.1.1 + 1 := by
      by_contra hne
      have hlt_mid : uv.1.1 + 1 < uv.2.1 := by change uv.1.1 < uv.2.1 at huv_lt; omega
      let w : Fin N := ⟨uv.1.1 + 1, by have := uv.2.2; omega⟩
      have hw_mem : w ∈ activeFirstCoords R p.1 q.1 := by
        rw [mem_activeFirstCoords]
        have hpw : p.1 ≤ w := Fin.le_def.mpr (by change p.1.1 ≤ uv.1.1 at hu1; dsimp [w]; omega)
        have hwq : w ≤ q.1 := Fin.le_def.mpr (by change uv.2.1 ≤ q.1.1 at hv2; dsimp [w]; omega)
        exact ⟨hpw, hwq, hcov w hpw hwq⟩
      exact hgap w hw_mem ⟨Fin.lt_def.mpr (by simp [w]), Fin.lt_def.mpr hlt_mid⟩
    refine ⟨⟨uv.1.1, by have := uv.2.2; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu1, by change uv.2.1 ≤ q.1.1 at hv2; omega⟩
    · exact Prod.ext rfl (Fin.ext huv_succ.symm)
  · intros; rfl

/-- On `R = Finset.univ`, `adjSegmentEnergy` agrees identically with `fullSegmentEnergy`. -/
@[simp, grind =]
theorem adjSegmentEnergy_univ_eq_fullSegmentEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin M) :
    adjSegmentEnergy P₁ P₂ Finset.univ q₁ q₂Interp p q = fullSegmentEnergy P₁ P₂ q₁ q₂Interp p q :=
  adjSegmentEnergy_eq_fullSegmentEnergy P₁ P₂ Finset.univ q₁ q₂Interp p q
    fun _ _ _ ↦ ⟨⟨0, by have := P₂.hN; omega⟩, Finset.mem_univ _⟩

/-- Unadjusted total path energy `E_0(γ)` summing `fullSegmentEnergy` across all linear segments
of `c : GridChain P₁.hN P₂.hN R`. -/
@[expose] noncomputable def fullPathEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) : ℝ :=
  ∑ s : Fin (c.numInterior + 1),
    fullSegmentEnergy P₁ P₂ q₁ q₂Interp (c.verts s.castSucc) (c.verts s.succ)

/-- Definitional unfolding of `fullPathEnergy`. -/
theorem fullPathEnergy_def {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) :
    fullPathEnergy P₁ P₂ q₁ q₂Interp c =
      ∑ s : Fin (c.numInterior + 1),
        fullSegmentEnergy P₁ P₂ q₁ q₂Interp (c.verts s.castSucc) (c.verts s.succ) := rfl

/-- Nonnegativity of `fullPathEnergy`. -/
theorem fullPathEnergy_nonneg {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) :
    0 ≤ fullPathEnergy P₁ P₂ q₁ q₂Interp c := by
  rw [fullPathEnergy_def P₁ P₂ q₁ q₂Interp c]
  exact Finset.sum_nonneg fun _ _ ↦ fullSegmentEnergy_nonneg _ _ _ _ _ _

/-- `R`-adjusted total path energy `E_0(γ)` summing `adjSegmentEnergy` across all linear segments
of `c : GridChain P₁.hN P₂.hN R`. -/
@[expose] noncomputable def adjPathEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) : ℝ :=
  ∑ s : Fin (c.numInterior + 1),
    adjSegmentEnergy P₁ P₂ R q₁ q₂Interp (c.verts s.castSucc) (c.verts s.succ)

/-- Definitional unfolding of `adjPathEnergy`. -/
theorem adjPathEnergy_def {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp c =
      ∑ s : Fin (c.numInterior + 1),
        adjSegmentEnergy P₁ P₂ R q₁ q₂Interp (c.verts s.castSucc) (c.verts s.succ) := rfl

/-- Nonnegativity of `adjPathEnergy`. -/
theorem adjPathEnergy_nonneg {d N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) :
    0 ≤ adjPathEnergy P₁ P₂ q₁ q₂Interp c := by
  rw [adjPathEnergy_def P₁ P₂ q₁ q₂Interp c]
  exact Finset.sum_nonneg fun _ _ ↦ adjSegmentEnergy_nonneg _ _ _ _ _ _ _

/-- Whenever every first coordinate `m : Fin N` occurs in `R`, `adjPathEnergy` coincides with
`fullPathEnergy` on every `c : GridChain P₁.hN P₂.hN R`. -/
theorem adjPathEnergy_eq_fullPathEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) {R : Finset (Fin N × Fin M)}
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN R) (hcov : ∀ m : Fin N, ∃ n : Fin M, (m, n) ∈ R) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp c = fullPathEnergy P₁ P₂ q₁ q₂Interp c :=
  Finset.sum_congr rfl fun s _ ↦
    adjSegmentEnergy_eq_fullSegmentEnergy P₁ P₂ R q₁ q₂Interp
      (c.verts s.castSucc) (c.verts s.succ) fun m _ _ ↦ hcov m

/-- On `R = Finset.univ`, `adjPathEnergy` coincides with `fullPathEnergy`. -/
@[simp, grind =]
theorem adjPathEnergy_univ_eq_fullPathEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN Finset.univ) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp c = fullPathEnergy P₁ P₂ q₁ q₂Interp c :=
  adjPathEnergy_eq_fullPathEnergy P₁ P₂ q₁ q₂Interp c
    fun _ ↦ ⟨⟨0, by have := P₂.hN; omega⟩, Finset.mem_univ _⟩

/-- On `fullInteriorGridSet` with `3 ≤ M`, `adjPathEnergy` coincides with `fullPathEnergy`. -/
theorem adjPathEnergy_fullInterior_eq_fullPathEnergy {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (hM3 : 3 ≤ M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (c : GridChain P₁.hN P₂.hN (fullInteriorGridSet P₁.hN P₂.hN)) :
    adjPathEnergy P₁ P₂ q₁ q₂Interp c = fullPathEnergy P₁ P₂ q₁ q₂Interp c :=
  adjPathEnergy_eq_fullPathEnergy P₁ P₂ q₁ q₂Interp c
    (firstCoords_fullInteriorGridSet_of_three_le P₁.hN hM3)

end Papers.arxiv_2409_19380
