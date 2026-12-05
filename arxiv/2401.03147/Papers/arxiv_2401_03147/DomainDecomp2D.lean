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

public import Papers.arxiv_2401_03147.CellBasis2D

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Domain Decomposition, Layer Topology, and Proposition 4.1

Formalizes the 2D Cartesian mesh, global midpoint boundary/interface formulation, tridiagonal
layer decompositions, BFS and concentric annular domain decompositions, and Proposition 4.1 from
Section 2.3 and Section 4.1 (`main.tex:520–537, 972–1255`) of
`arXiv:2401.03147v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03147.Mesh2D`, `BoundaryInflow2D`, `Mesh2D.IsGlobalSolution`,
  `Mesh2D.reconstructedField`, `Mesh2D.reconstructed_field_exact`, `Mesh2D.uniformSnOne`:
  2D Cartesian TFPM mesh carrier, boundary midpoint inflow data, global
  boundary/interface solution predicate, exact cellwise PDE satisfaction, and
  concrete four-direction (`N = 1`) $S_N$ mesh constructor.
- `Papers.arxiv_2401_03147.AdjCell2D`, `LayerDecomp2D`, `bfsLayerDecomp2D`,
  `bfsLayerDecomp2D_cellsInLayer_zero`, `bfsLayerDecomp2D_cellsInLayer_succ`, `figure3bDecomp`:
  cell-edge adjacency, tridiagonal layer decomposition carrier (`main.tex:980–983`), general
  Manhattan/BFS seed layer constructor (`main.tex:987–992`), and the concrete six-layer `6 × 6`
  decomposition of Figure 3(b).
- `Papers.arxiv_2401_03147.annularDecomp2D`, `annularDecomp2D_card_cellsInLayer`,
  `annularDecomp2D_lBeta`, `annularDecomp2D_lB_zero`, `annularDecomp2D_lB_of_pos`,
  `annularDecomp2D_lAPlus`, `annularDecomp2D_lD`: concentric `K`-layer annular decomposition on
  the `2K × 2K` grid (Figure 3(a)) and exact closed-form layer dimension counts.
- `Papers.arxiv_2401_03147.Side2D`, `cellNeighbor?`, `LayerDecomp2D.proposition_4_1_inter_eq`,
  `LayerDecomp2D.proposition_4_1_dof_nat`, `LayerDecomp2D.proposition_4_1_dof_real`:
  canonical cell-side classification and Proposition 4.1 (`\label{proposition1}`, equations
  `\eqref{l1}` and `\eqref{l2}`).

## Source correspondence

- Section 2.3: `Mesh2D`, `BoundaryInflow2D`,
  `Mesh2D.IsGlobalSolution`, `Mesh2D.reconstructed_field_exact`.
- Section 4.1 (`main.tex:976–1151`): `LayerDecomp2D`,
  `bfsLayerDecomp2D`, `figure3bDecomp`, `annularDecomp2D`, `annularDecomp2D_lBeta`,
  `annularDecomp2D_lB_zero`, `annularDecomp2D_lD`, `annularDecomp2D_lAPlus`.
- Section 4.1 Proposition 4.1:
  `LayerDecomp2D.proposition_4_1_inter_eq`, `LayerDecomp2D.proposition_4_1_dof_nat`,
  `LayerDecomp2D.proposition_4_1_dof_real`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open Finset

/-! ### 1. 2D Cartesian Mesh, Boundary Inflow, and Global Midpoint Formulation -/

/-- A 2D Cartesian TFPM mesh of `(nx + 1) × (ny + 1)` cells over a balanced `2 * q`-ordinate
quadrature rule `Q`, with strictly increasing grid coordinates `xNodes`, `yNodes` and a bundled
`CellBasis2D` on every cell `C_{i,j}`. -/
@[ext]
structure Mesh2D (q nx ny : ℕ) (Q : BalancedQuad2D q) where
  /-- Horizontal grid coordinates `x_0 < x_1 < ⋯ < x_{nx+1}`. -/
  xNodes : Fin (nx + 2) → ℝ
  /-- Strict monotonicity of horizontal grid coordinates. -/
  xNodes_strictMono : StrictMono xNodes
  /-- Vertical grid coordinates `y_0 < y_1 < ⋯ < y_{ny+1}`. -/
  yNodes : Fin (ny + 2) → ℝ
  /-- Strict monotonicity of vertical grid coordinates. -/
  yNodes_strictMono : StrictMono yNodes
  /-- Cell geometry and constant cross sections `C_{i,j}` on the `(nx + 1) × (ny + 1)` grid. -/
  cells : Fin (nx + 1) × Fin (ny + 1) → Cell2D
  /-- Left cell boundary matches `xNodes i.castSucc`. -/
  cells_xL : ∀ p, (cells p).xL = xNodes p.1.castSucc
  /-- Right cell boundary matches `xNodes i.succ`. -/
  cells_xR : ∀ p, (cells p).xR = xNodes p.1.succ
  /-- Bottom cell boundary matches `yNodes j.castSucc`. -/
  cells_yB : ∀ p, (cells p).yB = yNodes p.2.castSucc
  /-- Top cell boundary matches `yNodes j.succ`. -/
  cells_yT : ∀ p, (cells p).yT = yNodes p.2.succ
  /-- Local `2 * (2 * q)`-mode TFPM basis on each cell `p`. -/
  basis : ∀ p, CellBasis2D (2 * q) (cells p) Q.toQuad2D

/-- Exterior boundary inflow values `\eqref{bc2d}` sampled at boundary cell-edge midpoints:
`psiL` (`c_m > 0` at `x = x_0`), `psiR` (`c_m < 0` at `x = x_I`),
`psiB` (`s_m > 0` at `y = y_0`), and `psiT` (`s_m < 0` at `y = y_J`). -/
@[ext]
structure BoundaryInflow2D (q nx ny : ℕ) where
  /-- Left boundary inflow (`c_m > 0`) on `j : Fin (ny + 1)`. -/
  psiL : Fin (ny + 1) → Fin q → ℝ
  /-- Right boundary inflow (`c_m < 0`) on `j : Fin (ny + 1)`. -/
  psiR : Fin (ny + 1) → Fin q → ℝ
  /-- Bottom boundary inflow (`s_m > 0`) on `i : Fin (nx + 1)`. -/
  psiB : Fin (nx + 1) → Fin q → ℝ
  /-- Top boundary inflow (`s_m < 0`) on `i : Fin (nx + 1)`. -/
  psiT : Fin (nx + 1) → Fin q → ℝ

namespace Mesh2D

section Basic

variable {q nx ny : ℕ} {Q : BalancedQuad2D q} (G : Mesh2D q nx ny Q)

/-- Horizontal midpoint formula `(x_i + x_{i+1}) / 2` expressed via `G.xNodes`. -/
theorem cells_midX (p : Fin (nx + 1) × Fin (ny + 1)) :
    (G.cells p).midX = (G.xNodes p.1.castSucc + G.xNodes p.1.succ) / 2 := by
  rw [Cell2D.midX_def, G.cells_xL, G.cells_xR]

/-- Vertical midpoint formula `(y_j + y_{j+1}) / 2` expressed via `G.yNodes`. -/
theorem cells_midY (p : Fin (nx + 1) × Fin (ny + 1)) :
    (G.cells p).midY = (G.yNodes p.2.castSucc + G.yNodes p.2.succ) / 2 := by
  rw [Cell2D.midY_def, G.cells_yB, G.cells_yT]

/-- Cells in the same column share the same horizontal midpoint `midX`. -/
theorem midX_eq_of_fst_eq {p₁ p₂ : Fin (nx + 1) × Fin (ny + 1)} (h : p₁.1 = p₂.1) :
    (G.cells p₁).midX = (G.cells p₂).midX := by rw [G.cells_midX, G.cells_midX, h]

/-- Cells in the same row share the same vertical midpoint `midY`. -/
theorem midY_eq_of_snd_eq {p₁ p₂ : Fin (nx + 1) × Fin (ny + 1)} (h : p₁.2 = p₂.2) :
    (G.cells p₁).midY = (G.cells p₂).midY := by rw [G.cells_midY, G.cells_midY, h]

/-- Global 2D TFPM boundary and interface equations `\eqref{bc2d}` and `\eqref{ic2d}` for cell
coefficient vectors `α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ`. -/
def IsGlobalSolution (bdy : BoundaryInflow2D q nx ny)
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) : Prop :=
  (∀ j : Fin (ny + 1),
    posCMatrixAt Q (G.basis (0, j)) (G.xNodes 0) (G.cells (0, j)).midY *ᵥ α (0, j) =
      bdy.psiL j) ∧
  (∀ j : Fin (ny + 1),
    negCMatrixAt Q (G.basis (Fin.last nx, j)) (G.xNodes (Fin.last (nx + 1)))
      (G.cells (Fin.last nx, j)).midY *ᵥ α (Fin.last nx, j) = bdy.psiR j) ∧
  (∀ i : Fin (nx + 1),
    posSMatrixAt Q (G.basis (i, 0)) (G.cells (i, 0)).midX (G.yNodes 0) *ᵥ α (i, 0) =
      bdy.psiB i) ∧
  (∀ i : Fin (nx + 1),
    negSMatrixAt Q (G.basis (i, Fin.last ny)) (G.cells (i, Fin.last ny)).midX
      (G.yNodes (Fin.last (ny + 1))) *ᵥ α (i, Fin.last ny) = bdy.psiT i) ∧
  (∀ (i : Fin nx) (j : Fin (ny + 1)),
    (G.basis (i.castSucc, j)).matrixAt (G.xNodes i.castSucc.succ)
      (G.cells (i.castSucc, j)).midY *ᵥ α (i.castSucc, j) =
    (G.basis (i.succ, j)).matrixAt (G.xNodes i.succ.castSucc)
      (G.cells (i.succ, j)).midY *ᵥ α (i.succ, j)) ∧
  (∀ (i : Fin (nx + 1)) (j : Fin ny),
    (G.basis (i, j.castSucc)).matrixAt (G.cells (i, j.castSucc)).midX
      (G.yNodes j.castSucc.succ) *ᵥ α (i, j.castSucc) =
    (G.basis (i, j.succ)).matrixAt (G.cells (i, j.succ)).midX
      (G.yNodes j.succ.castSucc) *ᵥ α (i, j.succ))

/-- Reconstructed local angular flux field `ψ_{i,j}(x, y) = A_{i,j}(x, y) α_{i,j}` on cell `p`. -/
noncomputable def reconstructedField
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1)) (x y : ℝ) : Fin (2 * q) → ℝ :=
  (G.basis p).eval (α p) x y

/-- Any global TFPM coefficient vector `α` solving `G.IsGlobalSolution bdy α` reconstructs cellwise
fields solving `(G.cells p).SolvesPDE` on every cell while satisfying all exterior inflow
(`\eqref{bc2d}`) and interior midpoint continuity (`\eqref{ic2d}`) conditions. -/
theorem reconstructed_field_exact {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α) :
    (∀ p, (G.cells p).SolvesPDE Q.toQuad2D (G.reconstructedField α p)) ∧
    (∀ (j : Fin (ny + 1)) (r : Fin q),
      G.reconstructedField α (0, j) (G.xNodes 0) (G.cells (0, j)).midY (Q.posCIdx r) =
        bdy.psiL j r) ∧
    (∀ (j : Fin (ny + 1)) (r : Fin q),
      G.reconstructedField α (Fin.last nx, j) (G.xNodes (Fin.last (nx + 1)))
        (G.cells (Fin.last nx, j)).midY (Q.negCIdx r) = bdy.psiR j r) ∧
    (∀ (i : Fin (nx + 1)) (r : Fin q),
      G.reconstructedField α (i, 0) (G.cells (i, 0)).midX (G.yNodes 0) (Q.posSIdx r) =
        bdy.psiB i r) ∧
    (∀ (i : Fin (nx + 1)) (r : Fin q),
      G.reconstructedField α (i, Fin.last ny) (G.cells (i, Fin.last ny)).midX
        (G.yNodes (Fin.last (ny + 1))) (Q.negSIdx r) = bdy.psiT i r) ∧
    (∀ (i : Fin nx) (j : Fin (ny + 1)),
      G.reconstructedField α (i.castSucc, j) (G.xNodes i.castSucc.succ)
        (G.cells (i.castSucc, j)).midY =
      G.reconstructedField α (i.succ, j) (G.xNodes i.succ.castSucc)
        (G.cells (i.succ, j)).midY) ∧
    (∀ (i : Fin (nx + 1)) (j : Fin ny),
      G.reconstructedField α (i, j.castSucc) (G.cells (i, j.castSucc)).midX
        (G.yNodes j.castSucc.succ) =
      G.reconstructedField α (i, j.succ) (G.cells (i, j.succ)).midX
        (G.yNodes j.succ.castSucc)) := by
  rcases hsol with ⟨hL, hR, hB, hT, hV, hH⟩
  refine ⟨fun p ↦ (G.basis p).eval_solvesPDE (α p),
    fun j r ↦ by simpa [reconstructedField] using congrFun (hL j) r,
    fun j r ↦ by simpa [reconstructedField] using congrFun (hR j) r,
    fun i r ↦ by simpa [reconstructedField] using congrFun (hB i) r,
    fun i r ↦ by simpa [reconstructedField] using congrFun (hT i) r, hV, hH⟩

end Basic

/-- Concrete non-degenerate `Mesh2D` on `[0, nx + 1] × [0, ny + 1]` for the four-direction (`N = 1`)
balanced 2D $S_N$ quadrature rule `snBalanced2D` with arbitrary positive cell cross sections. -/
noncomputable def uniformSnOne (nx ny : ℕ)
    (sigmaT sigmaA eps : Fin (nx + 1) × Fin (ny + 1) → ℝ)
    (hT : ∀ p, 0 < sigmaT p) (hA : ∀ p, 0 ≤ sigmaA p) (heps : ∀ p, 0 < eps p) :
    Mesh2D (1 * (1 + 1)) nx ny (snBalanced2D (N := 1) le_rfl) where
  xNodes i := (i.val : ℝ)
  xNodes_strictMono _ _ hij := Nat.cast_lt.mpr hij
  yNodes j := (j.val : ℝ)
  yNodes_strictMono _ _ hij := Nat.cast_lt.mpr hij
  cells p :=
    { xL := (p.1.val : ℝ), xR := ((p.1.val + 1 : ℕ) : ℝ)
      yB := (p.2.val : ℝ), yT := ((p.2.val + 1 : ℕ) : ℝ)
      sigmaT := sigmaT p, sigmaA := sigmaA p, eps := eps p
      xL_lt_xR := by exact_mod_cast Nat.lt_succ_self p.1.val
      yB_lt_yT := by exact_mod_cast Nat.lt_succ_self p.2.val
      sigmaT_pos := hT p, sigmaA_nonneg := hA p, eps_pos := heps p }
  cells_xL _ := rfl
  cells_xR _ := rfl
  cells_yB _ := rfl
  cells_yT _ := rfl
  basis _ := snBalanced2D_one_cellBasis _

end Mesh2D

/-! ### 2. Cell-Edge Adjacency, Tridiagonal Layer Decompositions, BFS, and Annular Decomposition -/

/-- Two cells on the `(nx + 1) × (ny + 1)` grid share a common cell edge iff their Manhattan (`ℓ¹`)
index distance equals `1`. -/
def AdjCell2D {nx ny : ℕ} (p₁ p₂ : Fin (nx + 1) × Fin (ny + 1)) : Prop :=
  Int.natAbs ((p₁.1 : ℤ) - p₂.1) + Int.natAbs ((p₁.2 : ℤ) - p₂.2) = 1

/-- Decidability of `AdjCell2D`. -/
instance instDecidableRelAdjCell2D {nx ny : ℕ} : DecidableRel (@AdjCell2D nx ny) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = 1))

/-- Symmetry of cell-edge adjacency `AdjCell2D`. -/
theorem AdjCell2D.symm {nx ny : ℕ} {p₁ p₂ : Fin (nx + 1) × Fin (ny + 1)}
    (h : AdjCell2D p₁ p₂) : AdjCell2D p₂ p₁ := by
  unfold AdjCell2D at h ⊢
  rw [← Int.natAbs_neg ((p₂.1 : ℤ) - p₁.1), ← Int.natAbs_neg ((p₂.2 : ℤ) - p₁.2)]
  simpa [neg_sub] using h

/-- Edge-adjacent cells are distinct. -/
theorem AdjCell2D.ne {nx ny : ℕ} {p₁ p₂ : Fin (nx + 1) × Fin (ny + 1)}
    (h : AdjCell2D p₁ p₂) : p₁ ≠ p₂ := by rintro rfl; simp [AdjCell2D] at h

/-- A tridiagonal domain decomposition of the `(nx + 1) × (ny + 1)` grid into `L + 1` nonempty
pairwise-disjoint cell layers `Ω_0, …, Ω_L` (`Ω_1, …, Ω_S` in 1-indexed paper notation,
`main.tex:980–983`) such that edge-adjacent cells lie in the same or consecutive layers. -/
@[ext]
structure LayerDecomp2D (nx ny L : ℕ) where
  /-- Layer assignment `p ↦ s ∈ Fin (L + 1)` partitioning the grid into `L + 1` disjoint layers. -/
  layerOf : Fin (nx + 1) × Fin (ny + 1) → Fin (L + 1)
  /-- Surjectivity ensuring every layer `Ω_s` contains at least one cell. -/
  layer_surj : Function.Surjective layerOf
  /-- Property (2) (`main.tex:982`): edge-adjacent cells lie in identical or consecutive layers. -/
  adj_tridiag : ∀ p₁ p₂, AdjCell2D p₁ p₂ →
    (layerOf p₁).val ≤ (layerOf p₂).val + 1 ∧ (layerOf p₂).val ≤ (layerOf p₁).val + 1

namespace LayerDecomp2D

section Partition

variable {nx ny L : ℕ} (D : LayerDecomp2D nx ny L)

/-- Finset of cells belonging to layer `s : Fin (L + 1)`. -/
def cellsInLayer (s : Fin (L + 1)) : Finset (Fin (nx + 1) × Fin (ny + 1)) :=
  Finset.univ.filter fun p ↦ D.layerOf p = s

/-- Membership in `D.cellsInLayer s` holds iff `D.layerOf p = s`. -/
@[simp]
theorem mem_cellsInLayer {s : Fin (L + 1)} {p : Fin (nx + 1) × Fin (ny + 1)} :
    p ∈ D.cellsInLayer s ↔ D.layerOf p = s := by simp [cellsInLayer]

/-- Every layer `Ω_s` is nonempty. -/
theorem cellsInLayer_nonempty (s : Fin (L + 1)) : (D.cellsInLayer s).Nonempty := by
  obtain ⟨p, hp⟩ := D.layer_surj s; exact ⟨p, D.mem_cellsInLayer.mpr hp⟩

/-- Distinct layers `Ω_{s₁}` and `Ω_{s₂}` are disjoint (Property (1), `main.tex:981`). -/
theorem disjoint_cellsInLayer {s₁ s₂ : Fin (L + 1)} (hne : s₁ ≠ s₂) :
    Disjoint (D.cellsInLayer s₁) (D.cellsInLayer s₂) := by
  rw [Finset.disjoint_left]
  exact fun _ hp₁ hp₂ ↦ hne ((D.mem_cellsInLayer.mp hp₁).symm.trans (D.mem_cellsInLayer.mp hp₂))

/-- The disjoint union of all layers `Ω_0, …, Ω_L` covers `Ω` (Property (1), `main.tex:981`). -/
theorem biUnion_cellsInLayer : Finset.univ.biUnion D.cellsInLayer = Finset.univ := by
  ext p; simp [mem_cellsInLayer]

/-- Cumulative union `⋃_{s' ≤ s} Ω_{s'}` of the first `s + 1` layers. -/
def cumCells (s : Fin (L + 1)) : Finset (Fin (nx + 1) × Fin (ny + 1)) :=
  Finset.univ.filter fun p ↦ D.layerOf p ≤ s

/-- Membership in `D.cumCells s` holds iff `D.layerOf p ≤ s`. -/
@[simp]
theorem mem_cumCells {s : Fin (L + 1)} {p : Fin (nx + 1) × Fin (ny + 1)} :
    p ∈ D.cumCells s ↔ D.layerOf p ≤ s := by simp [cumCells]

/-- Expression of `D.cumCells s` as the union `⋃_{s' ≤ s} D.cellsInLayer s'`. -/
theorem cumCells_eq_biUnion (s : Fin (L + 1)) :
    D.cumCells s = (Finset.univ.filter (· ≤ s)).biUnion D.cellsInLayer := by
  ext p; simp [mem_cumCells, mem_cellsInLayer]

end Partition

end LayerDecomp2D

/-! #### 2.1 Manhattan / BFS Layer Constructor (`main.tex:987–992`) and Figure 3(b) -/

/-- Manhattan (`ℓ¹`) cell distance between two grid cells `p` and `r`. -/
def manhattanDist2D {nx ny : ℕ} (p r : Fin (nx + 1) × Fin (ny + 1)) : ℕ :=
  Int.natAbs ((p.1 : ℤ) - r.1) + Int.natAbs ((p.2 : ℤ) - r.2)

private lemma manhattanDist2D_self {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    manhattanDist2D p p = 0 := by simp [manhattanDist2D]

private lemma manhattanDist2D_eq_zero {nx ny : ℕ} {p r : Fin (nx + 1) × Fin (ny + 1)} :
    manhattanDist2D p r = 0 ↔ p = r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ manhattanDist2D_self p⟩
  unfold manhattanDist2D at h
  have hp1 : (p.1 : ℤ) = r.1 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
  have hp2 : (p.2 : ℤ) = r.2 := sub_eq_zero.mp (Int.natAbs_eq_zero.mp (by omega))
  ext <;> [exact Nat.cast_injective hp1; exact Nat.cast_injective hp2]

private lemma manhattanDist2D_triangle {nx ny : ℕ} (p q r : Fin (nx + 1) × Fin (ny + 1)) :
    manhattanDist2D p r ≤ manhattanDist2D p q + manhattanDist2D q r := by
  unfold manhattanDist2D
  have h1 := Int.natAbs_add_le ((p.1 : ℤ) - q.1) ((q.1 : ℤ) - r.1)
  have h2 := Int.natAbs_add_le ((p.2 : ℤ) - q.2) ((q.2 : ℤ) - r.2)
  rw [sub_add_sub_cancel] at h1 h2
  omega

/-- Minimum `ℓ¹` grid distance from cell `p` to a nonempty seed set `seed ⊆ Ω`. -/
def cellDist {nx ny : ℕ} (seed : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (hseed : seed.Nonempty) (p : Fin (nx + 1) × Fin (ny + 1)) : ℕ :=
  (seed.image (manhattanDist2D p)).min' (hseed.image _)

/-- Maximum layer index `S - 1` reached by BFS / `ℓ¹` distance from `seed` across the grid. -/
def maxLayer {nx ny : ℕ} (seed : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (hseed : seed.Nonempty) : ℕ :=
  (Finset.univ.image (cellDist seed hseed)).max' (Finset.univ_nonempty.image _)

/-- Every cell's distance to `seed` is bounded by `maxLayer seed hseed`. -/
theorem cellDist_le_maxLayer {nx ny : ℕ} (seed : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (hseed : seed.Nonempty) (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellDist seed hseed p ≤ maxLayer seed hseed :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))

/-- A cell has zero distance to `seed` iff it belongs to `seed`. -/
theorem cellDist_eq_zero_iff {nx ny : ℕ} {seed : Finset (Fin (nx + 1) × Fin (ny + 1))}
    (hseed : seed.Nonempty) {p : Fin (nx + 1) × Fin (ny + 1)} :
    cellDist seed hseed p = 0 ↔ p ∈ seed := by
  constructor
  · intro h0
    have hmem : 0 ∈ seed.image (manhattanDist2D p) := h0 ▸ Finset.min'_mem _ (hseed.image _)
    rcases Finset.mem_image.mp hmem with ⟨r, hr, hdist⟩
    rwa [manhattanDist2D_eq_zero.mp hdist]
  · intro hp
    have hle : cellDist seed hseed p ≤ manhattanDist2D p p :=
      Finset.min'_le (seed.image (manhattanDist2D p)) _ (Finset.mem_image_of_mem _ hp)
    rw [manhattanDist2D_self] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- Manhattan distance to `seed` changes by at most `1` across adjacent cells. -/
theorem cellDist_le_succ_of_adj {nx ny : ℕ} {seed : Finset (Fin (nx + 1) × Fin (ny + 1))}
    (hseed : seed.Nonempty) {p₁ p₂ : Fin (nx + 1) × Fin (ny + 1)} (hadj : AdjCell2D p₁ p₂) :
    cellDist seed hseed p₁ ≤ cellDist seed hseed p₂ + 1 := by
  have hmem : cellDist seed hseed p₂ ∈ seed.image (manhattanDist2D p₂) :=
    Finset.min'_mem (seed.image (manhattanDist2D p₂)) (hseed.image _)
  rcases Finset.mem_image.mp hmem with ⟨r, hr, hdr⟩
  have hle : cellDist seed hseed p₁ ≤ manhattanDist2D p₁ r :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
  have htri := manhattanDist2D_triangle p₁ p₂ r
  change manhattanDist2D p₁ p₂ = 1 at hadj
  omega

private lemma exists_adj_step_toward {nx ny : ℕ} {p r : Fin (nx + 1) × Fin (ny + 1)}
    (hpos : 0 < manhattanDist2D p r) :
    ∃ q : Fin (nx + 1) × Fin (ny + 1),
      AdjCell2D p q ∧ manhattanDist2D q r + 1 = manhattanDist2D p r := by
  unfold manhattanDist2D at hpos
  by_cases h1 : p.1.val < r.1.val
  · exact ⟨(⟨p.1.val + 1, by omega⟩, p.2),
      by unfold AdjCell2D; dsimp only; omega, by unfold manhattanDist2D; dsimp only; omega⟩
  · by_cases h2 : r.1.val < p.1.val
    · exact ⟨(⟨p.1.val - 1, by omega⟩, p.2),
        by unfold AdjCell2D; dsimp only; omega, by unfold manhattanDist2D; dsimp only; omega⟩
    · by_cases h3 : p.2.val < r.2.val
      · exact ⟨(p.1, ⟨p.2.val + 1, by omega⟩),
          by unfold AdjCell2D; dsimp only; omega, by unfold manhattanDist2D; dsimp only; omega⟩
      · exact ⟨(p.1, ⟨p.2.val - 1, by omega⟩),
          by unfold AdjCell2D; dsimp only; omega, by unfold manhattanDist2D; dsimp only; omega⟩

private lemma exists_cellDist_eq {nx ny : ℕ} (seed : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (hseed : seed.Nonempty) : ∀ k ≤ maxLayer seed hseed, ∃ p, cellDist seed hseed p = k := by
  have hmax_mem : maxLayer seed hseed ∈ Finset.univ.image (cellDist seed hseed) :=
    Finset.max'_mem _ (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmax_mem with ⟨pMax, _, hpMax⟩
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = maxLayer seed hseed - d := ⟨maxLayer seed hseed - k, by omega⟩
  clear hk
  induction d with
  | zero => exact ⟨pMax, by simpa using hpMax⟩
  | succ d ih =>
    rcases ih with ⟨p, hp⟩
    by_cases hzero : maxLayer seed hseed - d = 0
    · exact ⟨p, by omega⟩
    · have hmem : cellDist seed hseed p ∈ seed.image (manhattanDist2D p) :=
        Finset.min'_mem _ (hseed.image _)
      rcases Finset.mem_image.mp hmem with ⟨r, hr, hdr⟩
      obtain ⟨q, hadj, hstep⟩ := exists_adj_step_toward (p := p) (r := r) (by omega)
      have hq_le : cellDist seed hseed q ≤ manhattanDist2D q r :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem (manhattanDist2D q) hr)
      have hp_le := cellDist_le_succ_of_adj hseed hadj
      exact ⟨q, by omega⟩

/-- BFS / Manhattan-distance tridiagonal layer decomposition starting from an arbitrary nonempty
seed `Ω_1 = seed` (`main.tex:987–992`). -/
def bfsLayerDecomp2D (nx ny : ℕ) (seed : Finset (Fin (nx + 1) × Fin (ny + 1)))
    (hseed : seed.Nonempty) : LayerDecomp2D nx ny (maxLayer seed hseed) where
  layerOf p := ⟨cellDist seed hseed p, Nat.lt_succ_of_le (cellDist_le_maxLayer seed hseed p)⟩
  layer_surj s := by
    obtain ⟨p, hp⟩ := exists_cellDist_eq seed hseed s.val (Nat.le_of_lt_succ s.isLt)
    exact ⟨p, Fin.ext hp⟩
  adj_tridiag _ _ hadj :=
    ⟨cellDist_le_succ_of_adj hseed hadj, cellDist_le_succ_of_adj hseed hadj.symm⟩

/-- In `bfsLayerDecomp2D`, the initial layer `Ω_0` (`Ω_1` in 1-indexed paper notation) equals
`seed` (`main.tex:989`). -/
@[simp]
theorem bfsLayerDecomp2D_cellsInLayer_zero {nx ny : ℕ}
    (seed : Finset (Fin (nx + 1) × Fin (ny + 1))) (hseed : seed.Nonempty) :
    (bfsLayerDecomp2D nx ny seed hseed).cellsInLayer 0 = seed := by
  ext p; simp [LayerDecomp2D.mem_cellsInLayer, bfsLayerDecomp2D, Fin.ext_iff, cellDist_eq_zero_iff]

/-- Inductive BFS characterization (`main.tex:990`): for every `j : Fin (maxLayer seed hseed)`,
layer `j.succ` consists precisely of all cells outside `⋃_{s' ≤ j.castSucc} Ω_{s'}` that share a
cell edge with at least one cell in `⋃_{s' ≤ j.castSucc} Ω_{s'}`. -/
theorem bfsLayerDecomp2D_cellsInLayer_succ {nx ny : ℕ}
    (seed : Finset (Fin (nx + 1) × Fin (ny + 1))) (hseed : seed.Nonempty)
    (j : Fin (maxLayer seed hseed)) :
    let D := bfsLayerDecomp2D nx ny seed hseed
    D.cellsInLayer j.succ =
      Finset.univ.filter fun p ↦
        p ∉ D.cumCells j.castSucc ∧ ∃ q ∈ D.cumCells j.castSucc, AdjCell2D p q := by
  intro D; ext p
  simp only [LayerDecomp2D.mem_cellsInLayer, Finset.mem_filter, Finset.mem_univ, true_and,
    LayerDecomp2D.mem_cumCells, D, bfsLayerDecomp2D, Fin.ext_iff, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc, not_le]
  constructor
  · intro hp
    have hmem : cellDist seed hseed p ∈ seed.image (manhattanDist2D p) :=
      Finset.min'_mem _ (hseed.image _)
    rcases Finset.mem_image.mp hmem with ⟨r, hr, hdr⟩
    obtain ⟨q, hadj, hstep⟩ := exists_adj_step_toward (p := p) (r := r) (by omega)
    have hq_le : cellDist seed hseed q ≤ manhattanDist2D q r :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem (manhattanDist2D q) hr)
    exact ⟨by omega, q, by omega, hadj⟩
  · rintro ⟨hgt, q, hq, hadj⟩
    have hle := cellDist_le_succ_of_adj hseed hadj; omega

/-- Two-cell seed set `{(1, 1), (4, 4)}` on the `6 × 6` (`Fin 6 × Fin 6`) grid corresponding to
cells `(2, 2)` and `(5, 5)` in 1-indexed paper coordinates (`main.tex:999`, Figure 3(b)). -/
def figure3bSeeds : Finset (Fin 6 × Fin 6) :=
  {((1 : Fin 6), (1 : Fin 6)), ((4 : Fin 6), (4 : Fin 6))}

/-- Nonemptiness of `figure3bSeeds`. -/
theorem figure3bSeeds_nonempty : figure3bSeeds.Nonempty := ⟨(1, 1), by simp [figure3bSeeds]⟩

/-- The BFS decomposition from `figure3bSeeds` on the `6 × 6` grid reaches maximum layer `5`
(six layers `Ω_1, …, Ω_6`, Figure 3(b)). -/
theorem maxLayer_figure3bSeeds : maxLayer figure3bSeeds figure3bSeeds_nonempty = 5 := by decide

/-- Six-layer decomposition of the `6 × 6` grid generated from seeds `(1, 1)` and `(4, 4)`,
matching Figure 3(b) (`\label{mesh2}`, `main.tex:999, 1078–1133`). -/
def figure3bDecomp : LayerDecomp2D 5 5 5 :=
  maxLayer_figure3bSeeds ▸ bfsLayerDecomp2D 5 5 figure3bSeeds figure3bSeeds_nonempty

/-! #### 2.2 Concentric Annular Decomposition (`annularDecomp2D`, Figure 3(a)) -/

/-- Concentric ring index `min(min(i, 2K - 1 - i), min(j, 2K - 1 - j))` on the `2K × 2K` grid
`Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1)` (`0` on the outermost boundary ring `Ω_1`, `K - 1` on
the innermost `2 × 2` core `Ω_{I/2}`). -/
def ringIndex (K : ℕ) (hK : 1 ≤ K)
    (p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1)) : Fin (K - 1 + 1) :=
  ⟨min (min p.1.val (2 * K - 1 - p.1.val)) (min p.2.val (2 * K - 1 - p.2.val)), by omega⟩

/-- Value formula for `ringIndex`. -/
@[simp]
theorem ringIndex_val (K : ℕ) (hK : 1 ≤ K)
    (p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1)) :
    (ringIndex K hK p).val =
      min (min p.1.val (2 * K - 1 - p.1.val)) (min p.2.val (2 * K - 1 - p.2.val)) := rfl

/-- Concentric `K`-layer annular decomposition of the `2K × 2K` grid (`main.tex:994, 1136–1228`,
Figure 3(a) `\label{mesh1}`). -/
def annularDecomp2D {K : ℕ} (hK : 1 ≤ K) :
    LayerDecomp2D (2 * K - 1) (2 * K - 1) (K - 1) where
  layerOf := ringIndex K hK
  layer_surj s := ⟨(⟨s.val, by omega⟩, ⟨s.val, by omega⟩), Fin.ext (by simp; omega)⟩
  adj_tridiag _ _ hadj := by unfold AdjCell2D at hadj; simp only [ringIndex_val]; omega

private lemma filter_le_ringIndex_card {K : ℕ} (hK : 1 ≤ K) (k : ℕ) (hk : k ≤ K) :
    (Finset.univ.filter fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
      k ≤ (ringIndex K hK p).val).card = (2 * K - 2 * k) * (2 * K - 2 * k) := by
  let S1D := Finset.univ.filter fun i : Fin (2 * K - 1 + 1) ↦ k ≤ i.val ∧ k ≤ 2 * K - 1 - i.val
  have hprod : (Finset.univ.filter fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
      k ≤ (ringIndex K hK p).val) = S1D ×ˢ S1D := by
    ext ⟨i, j⟩; simp [S1D, le_min_iff, and_assoc]
  have h1D : S1D.card = 2 * K - 2 * k := by
    have hbij : S1D.card = (Finset.Ico k (2 * K - k)).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ by
          simp only [S1D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, by rw [Finset.mem_Ico] at hn; omega⟩,
          by rw [Finset.mem_Ico] at hn; simp [S1D]; omega, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  rw [hprod, Finset.card_product, h1D]

/-- Each annular layer `Ω_s` (`0 ≤ s < K`) contains `4 * (2 * K - 1 - 2 * s)` cells
(`4 * (I + 1 - 2 * s_paper)` for `I = 2 * K` and `s_paper = s + 1`, `main.tex:1137`). -/
theorem annularDecomp2D_card_cellsInLayer {K : ℕ} (hK : 1 ≤ K) (s : Fin (K - 1 + 1)) :
    ((annularDecomp2D hK).cellsInLayer s).card = 4 * (2 * K - 1 - 2 * s.val) := by
  let outer := Finset.univ.filter fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
    s.val ≤ (ringIndex K hK p).val
  let inner := Finset.univ.filter fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
    s.val + 1 ≤ (ringIndex K hK p).val
  have hsub : inner ⊆ outer := fun p hp ↦ by
    simp only [inner, outer, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
  have hsdiff : (annularDecomp2D hK).cellsInLayer s = outer \ inner := by
    ext p
    simp only [LayerDecomp2D.mem_cellsInLayer, annularDecomp2D, Fin.ext_iff, outer, inner,
      Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    filter_le_ringIndex_card hK s.val (by omega),
    filter_le_ringIndex_card hK (s.val + 1) (by omega)]
  obtain ⟨m, hm⟩ : ∃ m, K = s.val + 1 + m := ⟨K - (s.val + 1), by omega⟩
  have h1 : 2 * K - 2 * s.val = 2 * m + 2 := by omega
  have h2 : 2 * K - 2 * (s.val + 1) = 2 * m := by omega
  have h3 : 2 * K - 1 - 2 * s.val = 2 * m + 1 := by omega
  rw [h1, h2, h3]
  have hsq : (2 * m + 2) * (2 * m + 2) = 2 * m * (2 * m) + 4 * (2 * m + 1) := by ring
  omega

/-! ### 3. Cell Sides, Layer Edge Classification, and Proposition 4.1 -/

/-- The four sides of a 2D Cartesian cell `C_{i,j}`. -/
inductive Side2D | left | right | bottom | top
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the four sides of a 2D cell. -/
instance instFintypeSide2D : Fintype Side2D where
  elems := {.left, .right, .bottom, .top}
  complete sd := by cases sd <;> simp

/-- A 2D cell has four sides. -/
@[simp]
theorem card_side2D : Fintype.card Side2D = 4 := rfl

namespace Side2D

/-- Opposite cell side across a shared interior cell edge. -/
def opp : Side2D → Side2D
  | .left => .right | .right => .left | .bottom => .top | .top => .bottom

/-- Taking `opp` twice is the identity. -/
@[simp]
theorem opp_opp (sd : Side2D) : sd.opp.opp = sd := by cases sd <;> rfl

/-- Boolean indicator selecting `.right` and `.top` as canonical representatives of undirected
interior cell edges. -/
def isPosDir : Side2D → Bool
  | .right | .top => true | .left | .bottom => false

/-- Opposite sides flip `isPosDir`. -/
@[simp]
theorem isPosDir_opp (sd : Side2D) : sd.opp.isPosDir = !sd.isPosDir := by cases sd <;> rfl

end Side2D

/-- Neighboring cell across side `sd` of `p` (`none` iff `(p, sd)` lies on the exterior boundary
`∂Ω`). -/
def cellNeighbor? {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    Side2D → Option (Fin (nx + 1) × Fin (ny + 1))
  | .left => if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none
  | .right => if h : p.1.val < nx then some (⟨p.1.val + 1, by omega⟩, p.2) else none
  | .bottom => if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none
  | .top => if h : p.2.val < ny then some (p.1, ⟨p.2.val + 1, by omega⟩) else none

private lemma cellNeighbor?_opp_of_eq_some {nx ny : ℕ}
    {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D}
    (h : cellNeighbor? p sd = some p') : cellNeighbor? p' sd.opp = some p := by
  cases sd <;> simp only [cellNeighbor?, Side2D.opp] at h ⊢ <;>
    split_ifs at h with h1 <;> injection h with hp' <;> subst hp' <;> dsimp only <;>
    rw [dite_eq_left_of_eq_true (eq_true (by omega))] <;>
    congr 1 <;> ext <;> dsimp only <;> omega

/-- Symmetry of `cellNeighbor?` across opposite sides `sd` and `sd.opp`. -/
theorem cellNeighbor?_eq_some_iff_opp {nx ny : ℕ}
    {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D} :
    cellNeighbor? p sd = some p' ↔ cellNeighbor? p' sd.opp = some p :=
  ⟨cellNeighbor?_opp_of_eq_some, fun h ↦ by simpa using cellNeighbor?_opp_of_eq_some h⟩

/-- Any cell side with an interior neighbor `cellNeighbor? p sd = some p'` connects edge-adjacent
cells `AdjCell2D p p'`. -/
theorem adjCell2D_of_cellNeighbor? {nx ny : ℕ} {p p' : Fin (nx + 1) × Fin (ny + 1)}
    {sd : Side2D} (h : cellNeighbor? p sd = some p') : AdjCell2D p p' := by
  cases sd <;> simp only [cellNeighbor?] at h <;> split_ifs at h with h1 <;>
    injection h with hp' <;> subst hp' <;> unfold AdjCell2D <;> dsimp only <;> omega

private lemma card_eq_of_cellNeighbor_opp {nx ny : ℕ}
    {S T : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D)}
    (hfwd : ∀ e ∈ S, ∃ p', cellNeighbor? e.1 e.2 = some p' ∧ (p', e.2.opp) ∈ T)
    (hbwd : ∀ e' ∈ T, ∃ p, cellNeighbor? e'.1 e'.2 = some p ∧ (p, e'.2.opp) ∈ S) :
    S.card = T.card := by
  refine Finset.card_bij
    (fun e he ↦
      ((cellNeighbor? e.1 e.2).get (by rcases hfwd e he with ⟨p', hp', _⟩; simp [hp']), e.2.opp))
    (fun e he ↦ by rcases hfwd e he with ⟨p', hp', hT⟩; simpa [hp'] using hT)
    (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun e' he' ↦ ?_)
  · rcases Prod.mk.inj heq with ⟨hp_eq, hsd_eq⟩
    have hsd : e₁.2 = e₂.2 := by simpa using congrArg Side2D.opp hsd_eq
    rcases hfwd e₁ he₁ with ⟨p₁', hp₁', _⟩; rcases hfwd e₂ he₂ with ⟨p₂', hp₂', _⟩
    have hp12' : p₁' = p₂' := by simpa [hp₁', hp₂'] using hp_eq
    subst hp12'
    have hop1 := cellNeighbor?_eq_some_iff_opp.mp hp₁'
    rw [hsd] at hop1
    exact Prod.ext (Option.some.inj (hop1.symm.trans (cellNeighbor?_eq_some_iff_opp.mp hp₂'))) hsd
  · rcases hbwd e' he' with ⟨p, hp, hS⟩
    refine ⟨(p, e'.2.opp), hS, ?_⟩
    ext <;> simp [cellNeighbor?_eq_some_iff_opp.mp hp]

namespace LayerDecomp2D

section EdgesAndProposition41

variable {nx ny L : ℕ} (D : LayerDecomp2D nx ny L)

/-- All `4 * #(Ω_s)` cell-sides `(p, sd)` belonging to cells `p ∈ Ω_s`. -/
def sidesOfLayer (s : Fin (L + 1)) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  D.cellsInLayer s ×ˢ Finset.univ

/-- Cardinality `#(sidesOfLayer s) = #(cellsInLayer s) * 4`. -/
@[simp]
theorem card_sidesOfLayer (s : Fin (L + 1)) :
    (D.sidesOfLayer s).card = (D.cellsInLayer s).card * 4 := by simp [sidesOfLayer]

/-- Exterior boundary cell-sides `(p, sd)` in layer `s` (`cellNeighbor? p sd = none`). -/
def bdySides (s : Fin (L + 1)) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  (D.sidesOfLayer s).filter fun e ↦ cellNeighbor? e.1 e.2 = none

/-- Directed interior cell-sides `(p, sd)` in layer `s` whose neighbor also lies in layer `s`. -/
def intraSides (s : Fin (L + 1)) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  (D.sidesOfLayer s).filter fun e ↦ ∃ p', cellNeighbor? e.1 e.2 = some p' ∧ D.layerOf p' = s

/-- Undirected interior edges within layer `s`, canonically represented by `(p, sd) ∈ intraSides s`
with `sd ∈ {.right, .top}`. -/
def intraEdges (s : Fin (L + 1)) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  (D.intraSides s).filter fun e ↦ e.2.isPosDir = true

/-- Directed cell-sides `(p, sd)` in layer `s` facing the next layer `s + 1`. -/
def interPlusSides (s : Fin (L + 1)) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  (D.sidesOfLayer s).filter fun e ↦
    ∃ p', cellNeighbor? e.1 e.2 = some p' ∧ (D.layerOf p').val = s.val + 1

/-- Directed cell-sides `(p, sd)` in layer `s` facing the previous layer `s - 1`. -/
def interMinusSides (s : Fin (L + 1)) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  (D.sidesOfLayer s).filter fun e ↦
    ∃ p', cellNeighbor? e.1 e.2 = some p' ∧ (D.layerOf p').val + 1 = s.val

/-- Canonical inter-layer interface edges between `Ω_j` (`j.castSucc`) and `Ω_{j+1}` (`j.succ`),
indexed by cell-sides `(p, sd)` in `Ω_j` whose neighbor across `sd` lies in `Ω_{j+1}`. -/
def interEdges (j : Fin L) : Finset ((Fin (nx + 1) × Fin (ny + 1)) × Side2D) :=
  D.interPlusSides j.castSucc

/-- Every undirected intra-layer edge in `intraEdges s` accounts for exactly two directed cell-sides
`(p, sd)` and `(p', sd.opp)` in `intraSides s`. -/
theorem card_intraSides_eq_two_mul (s : Fin (L + 1)) :
    (D.intraSides s).card = 2 * (D.intraEdges s).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := D.intraSides s)
    (p := fun e ↦ e.2.isPosDir = true)
  suffices hbij : (D.intraEdges s).card =
      ((D.intraSides s).filter fun e ↦ ¬e.2.isPosDir = true).card by
    change (D.intraEdges s).card + _ = _ at hsplit; omega
  refine card_eq_of_cellNeighbor_opp (fun e he ↦ ?_) (fun e' he' ↦ ?_)
  · simp only [intraEdges, intraSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, mem_cellsInLayer] at he
    rcases he with ⟨⟨hes, p', hp', hp's⟩, hpos⟩
    refine ⟨p', hp', ?_⟩
    simp only [intraSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, mem_cellsInLayer, Side2D.isPosDir_opp, hpos]
    exact ⟨⟨hp's, e.1, cellNeighbor?_eq_some_iff_opp.mp hp', hes⟩, by simp⟩
  · simp only [intraSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, mem_cellsInLayer] at he'
    rcases he' with ⟨⟨he's, p, hp, hps⟩, hneg⟩
    refine ⟨p, hp, ?_⟩
    simp only [intraEdges, intraSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, mem_cellsInLayer, Side2D.isPosDir_opp]
    exact ⟨⟨hps, e'.1, cellNeighbor?_eq_some_iff_opp.mp hp, he's⟩,
      by cases h : e'.2.isPosDir <;> simp_all⟩

/-- Opposite-side bijection between `interEdges j` (sides in `Ω_j` facing `Ω_{j+1}`) and
`interMinusSides j.succ` (sides in `Ω_{j+1}` facing `Ω_j`). -/
theorem card_interMinusSides_succ (j : Fin L) :
    (D.interMinusSides j.succ).card = (D.interEdges j).card := by
  refine card_eq_of_cellNeighbor_opp (fun e' he' ↦ ?_) (fun e he ↦ ?_)
  · simp only [interMinusSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, mem_cellsInLayer] at he'
    rcases he' with ⟨he's, p, hp, hps⟩
    refine ⟨p, hp, ?_⟩
    simp only [interEdges, interPlusSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, mem_cellsInLayer]
    exact ⟨Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hps ⊢; omega),
      e'.1, cellNeighbor?_eq_some_iff_opp.mp hp, by simp [he's]⟩
  · simp only [interEdges, interPlusSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, mem_cellsInLayer] at he
    rcases he with ⟨hes, p', hp', hp's⟩
    refine ⟨p', hp', ?_⟩
    simp only [interMinusSides, sidesOfLayer, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true, mem_cellsInLayer]
    exact ⟨Fin.ext (by simpa using hp's), e.1, cellNeighbor?_eq_some_iff_opp.mp hp', by simp [hes]⟩

/-- Layer `0` has no previous-layer interface sides. -/
theorem interMinusSides_zero_eq_empty : D.interMinusSides 0 = ∅ := by ext e; simp [interMinusSides]

/-- The final layer `Fin.last L` has no next-layer interface sides. -/
theorem interPlusSides_last_eq_empty : D.interPlusSides (Fin.last L) = ∅ := by
  ext e
  simp only [interPlusSides, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
    not_exists, Fin.val_last]
  intro _ p' _ hval; have := (D.layerOf p').isLt; omega

/-- Exact four-way partition of `sidesOfLayer s` into exterior boundary sides, intra-layer sides,
previous-layer interface sides, and next-layer interface sides. -/
theorem card_sidesOfLayer_partition (s : Fin (L + 1)) :
    (D.cellsInLayer s).card * 4 =
      (D.bdySides s).card + 2 * (D.intraEdges s).card +
        (D.interMinusSides s).card + (D.interPlusSides s).card := by
  rw [← D.card_sidesOfLayer s, ← D.card_intraSides_eq_two_mul s]
  have hunion : D.sidesOfLayer s =
      (D.bdySides s ∪ D.intraSides s) ∪ (D.interMinusSides s ∪ D.interPlusSides s) := by
    ext e
    simp only [Finset.mem_union, bdySides, intraSides, interMinusSides, interPlusSides,
      Finset.mem_filter]
    refine ⟨fun he ↦ ?_,
      fun h ↦ by rcases h with ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h⟩
    cases hnb : cellNeighbor? e.1 e.2 with
    | none => exact Or.inl (Or.inl ⟨he, rfl⟩)
    | some p' =>
      have hes : D.layerOf e.1 = s := by simpa [sidesOfLayer, mem_cellsInLayer] using he
      have htri := D.adj_tridiag e.1 p' (adjCell2D_of_cellNeighbor? hnb); rw [hes] at htri
      by_cases h0 : (D.layerOf p').val = s.val
      · exact Or.inl (Or.inr ⟨he, p', rfl, Fin.ext h0⟩)
      · by_cases h1 : (D.layerOf p').val + 1 = s.val
        · exact Or.inr (Or.inl ⟨he, p', rfl, h1⟩)
        · exact Or.inr (Or.inr ⟨he, p', rfl, by omega⟩)
  have hdisj1 : Disjoint (D.bdySides s) (D.intraSides s) := by
    rw [Finset.disjoint_left]; rintro e hb hi
    simp only [bdySides, intraSides, Finset.mem_filter] at hb hi
    rcases hi.2 with ⟨_, hp', _⟩; rw [hb.2] at hp'; cases hp'
  have hdisj2 : Disjoint (D.interMinusSides s) (D.interPlusSides s) := by
    rw [Finset.disjoint_left]; rintro e hm hp
    simp only [interMinusSides, interPlusSides, Finset.mem_filter] at hm hp
    rcases hm.2 with ⟨_, hp₁, hv₁⟩; rcases hp.2 with ⟨_, hp₂, hv₂⟩
    rw [hp₁] at hp₂; injection hp₂ with h; subst h; omega
  have hdisj3 : Disjoint (D.bdySides s ∪ D.intraSides s)
      (D.interMinusSides s ∪ D.interPlusSides s) := by
    rw [Finset.disjoint_left]; rintro e h12 h34
    simp only [Finset.mem_union, bdySides, intraSides, interMinusSides, interPlusSides,
      Finset.mem_filter] at h12 h34
    rcases h12 with ⟨_, hn⟩ | ⟨_, _, hp₁, hv₁⟩ <;>
      rcases h34 with ⟨_, _, hp₂, hv₂⟩ | ⟨_, _, hp₂, hv₂⟩
    · rw [hn] at hp₂; cases hp₂
    · rw [hn] at hp₂; cases hp₂
    · rw [hp₁] at hp₂; injection hp₂ with h; subst h; rw [hv₁] at hv₂; omega
    · rw [hp₁] at hp₂; injection hp₂ with h; subst h; rw [hv₁] at hv₂; omega
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj1,
    Finset.card_union_of_disjoint hdisj2]
  omega

/-- Degree of freedom `l^{\beta}_s = #(Ω_s) * (2 * Mbar)` (`Mbar = 2 * q`) of layer `s`
(`main.tex:1251`). -/
def lBeta (q : ℕ) (s : Fin (L + 1)) : ℕ := (D.cellsInLayer s).card * (2 * (2 * q))

/-- Number of exterior inflow equations `l^B_s = #(bdySides s) * q` in layer `s`
(`main.tex:1251`). -/
def lB (q : ℕ) (s : Fin (L + 1)) : ℕ := (D.bdySides s).card * q

/-- Number of intra-layer interface equations `l^D_s = #(intraEdges s) * (2 * q)` in layer `s`
(`main.tex:1251`). -/
def lD (q : ℕ) (s : Fin (L + 1)) : ℕ := (D.intraEdges s).card * (2 * q)

/-- Full inter-layer interface row count `#(interEdges j) * (2 * q)` between `Ω_j` and `Ω_{j+1}`. -/
def lInter (q : ℕ) (j : Fin L) : ℕ := (D.interEdges j).card * (2 * q)

/-- Half-range directional interface row count `#(interEdges j) * q` between `Ω_j` and `Ω_{j+1}`. -/
def lHalfInter (q : ℕ) (j : Fin L) : ℕ := (D.interEdges j).card * q

/-- Row count `l^{A,+}_s` of `A_s^+` (`0` at `s = Fin.last L`, `main.tex:1251`). -/
def lAPlus (q : ℕ) (s : Fin (L + 1)) : ℕ := if h : s.val < L then D.lInter q ⟨s.val, h⟩ else 0

/-- Row count `l^{A,-}_s` of `A_s^-` (`0` at `s = 0`, `main.tex:1251`). -/
def lAMinus (q : ℕ) (s : Fin (L + 1)) : ℕ :=
  if h : 0 < s.val then D.lInter q ⟨s.val - 1, by omega⟩ else 0

/-- Boundary value `l^{A,-}_1 = 0` (`main.tex:1251`). -/
@[simp] theorem lAMinus_zero (q : ℕ) : D.lAMinus q 0 = 0 := by simp [lAMinus]

/-- Boundary value `l^{A,+}_S = 0` (`main.tex:1251`). -/
@[simp] theorem lAPlus_last (q : ℕ) : D.lAPlus q (Fin.last L) = 0 := by simp [lAPlus]

/-- Proposition 4.1, equation `\eqref{l1}` (`\label{proposition1}`, `main.tex:1252`):
`l^{A,+}_{s-1} = l^{A,-}_s` for all consecutive layers `j.castSucc` and `j.succ`. -/
theorem proposition_4_1_inter_eq (q : ℕ) (j : Fin L) :
    D.lAPlus q j.castSucc = D.lAMinus q j.succ := by
  simp only [lAPlus, lAMinus, Fin.val_castSucc, j.isLt, dite_true, Fin.val_succ,
    Nat.zero_lt_succ, Nat.add_sub_cancel]

/-- Express `lAPlus q s` via `#(interPlusSides s) * (2 * q)`. -/
theorem lAPlus_eq_card_interPlusSides (q : ℕ) (s : Fin (L + 1)) :
    D.lAPlus q s = (D.interPlusSides s).card * (2 * q) := by
  unfold lAPlus lInter interEdges; split_ifs with h
  · rw [show (⟨s.val, h⟩ : Fin L).castSucc = s from Fin.ext rfl]
  · rw [show s = Fin.last L from Fin.ext (by simp; omega), D.interPlusSides_last_eq_empty]; simp

/-- Express `lAMinus q s` via `#(interMinusSides s) * (2 * q)`. -/
theorem lAMinus_eq_card_interMinusSides (q : ℕ) (s : Fin (L + 1)) :
    D.lAMinus q s = (D.interMinusSides s).card * (2 * q) := by
  unfold lAMinus lInter; split_ifs with h
  · let j : Fin L := ⟨s.val - 1, by omega⟩
    have hcard : (D.interMinusSides s).card = (D.interEdges j).card := by
      rw [← show j.succ = s from Fin.ext (by simp [j]; omega), D.card_interMinusSides_succ j]
    exact congrArg (· * (2 * q)) hcard.symm
  · have hs0 : s = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hs0, D.interMinusSides_zero_eq_empty]; simp

/-- `lAPlus q s` is always even. -/
theorem even_lAPlus (q : ℕ) (s : Fin (L + 1)) : 2 ∣ D.lAPlus q s := by
  rw [D.lAPlus_eq_card_interPlusSides]; exact ⟨(D.interPlusSides s).card * q, by ring⟩

/-- `lAMinus q s` is always even. -/
theorem even_lAMinus (q : ℕ) (s : Fin (L + 1)) : 2 ∣ D.lAMinus q s := by
  rw [D.lAMinus_eq_card_interMinusSides]; exact ⟨(D.interMinusSides s).card * q, by ring⟩

/-- Half of `lAPlus q s` equals `#(interPlusSides s) * q`. -/
@[simp]
theorem lAPlus_div_two (q : ℕ) (s : Fin (L + 1)) :
    D.lAPlus q s / 2 = (D.interPlusSides s).card * q := by
  rw [D.lAPlus_eq_card_interPlusSides,
    show (D.interPlusSides s).card * (2 * q) = 2 * ((D.interPlusSides s).card * q) by ring,
    Nat.mul_div_right _ (by decide)]

/-- Half of `lAMinus q s` equals `#(interMinusSides s) * q`. -/
@[simp]
theorem lAMinus_div_two (q : ℕ) (s : Fin (L + 1)) :
    D.lAMinus q s / 2 = (D.interMinusSides s).card * q := by
  rw [D.lAMinus_eq_card_interMinusSides,
    show (D.interMinusSides s).card * (2 * q) = 2 * ((D.interMinusSides s).card * q) by ring,
    Nat.mul_div_right _ (by decide)]

/-- On `j.castSucc`, `lAPlus / 2` equals `lHalfInter q j`. -/
theorem lAPlus_castSucc_div_two (q : ℕ) (j : Fin L) :
    D.lAPlus q j.castSucc / 2 = D.lHalfInter q j := by rw [D.lAPlus_div_two]; rfl

/-- On `j.succ`, `lAMinus / 2` equals `lHalfInter q j`. -/
theorem lAMinus_succ_div_two (q : ℕ) (j : Fin L) :
    D.lAMinus q j.succ / 2 = D.lHalfInter q j := by
  rw [← D.proposition_4_1_inter_eq, D.lAPlus_castSucc_div_two]

/-- Proposition 4.1, equation `\eqref{l2}` in `ℕ` (`\label{proposition1}`, `main.tex:1253`):
`l^{\beta}_s = l^B_s + l^D_s + l^{A,-}_s / 2 + l^{A,+}_s / 2`. -/
theorem proposition_4_1_dof_nat (q : ℕ) (s : Fin (L + 1)) :
    D.lBeta q s = D.lB q s + D.lD q s + D.lAMinus q s / 2 + D.lAPlus q s / 2 := by
  rw [lBeta, lB, lD, D.lAMinus_div_two, D.lAPlus_div_two]
  have hpart := congrArg (· * q) (D.card_sidesOfLayer_partition s); linarith

/-- Proposition 4.1, equation `\eqref{l2}` over `ℝ` (`\label{proposition1}`, `main.tex:1253`):
`l^{\beta}_s = l^B_s + l^D_s + (1 / 2) * l^{A,-}_s + (1 / 2) * l^{A,+}_s`. -/
theorem proposition_4_1_dof_real (q : ℕ) (s : Fin (L + 1)) :
    (D.lBeta q s : ℝ) =
      D.lB q s + D.lD q s + (1 / 2 : ℝ) * D.lAMinus q s + (1 / 2 : ℝ) * D.lAPlus q s := by
  have hreal : (D.lBeta q s : ℝ) =
      (D.lB q s : ℝ) + D.lD q s + (D.lAMinus q s / 2 : ℕ) + (D.lAPlus q s / 2 : ℕ) := by
    exact_mod_cast D.proposition_4_1_dof_nat q s
  have hpR : (D.lAPlus q s : ℝ) = 2 * ((D.lAPlus q s / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (D.even_lAPlus q s)).symm
  have hmR : (D.lAMinus q s : ℝ) = 2 * ((D.lAMinus q s / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (D.even_lAMinus q s)).symm
  linarith

end EdgesAndProposition41

end LayerDecomp2D

/-! #### 3.1 Closed-Form Dimension Formulas for the Annular Decomposition (`main.tex:1137–1183`) -/

/-- In `annularDecomp2D`, only the outermost layer `Ω_0` (`Ω_1` in 1-indexed paper notation) has
edges on `∂Ω`; all interior layers `0 < s.val` have `bdySides s = ∅` (`main.tex:994`). -/
theorem annularDecomp2D_bdySides_of_pos {K : ℕ} (hK : 1 ≤ K) {s : Fin (K - 1 + 1)}
    (hs : 0 < s.val) : (annularDecomp2D hK).bdySides s = ∅ := by
  ext ⟨p, sd⟩
  simp only [LayerDecomp2D.bdySides, LayerDecomp2D.sidesOfLayer, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, and_true, LayerDecomp2D.mem_cellsInLayer, annularDecomp2D,
    Fin.ext_iff, ringIndex_val, Finset.notMem_empty, iff_false, not_and]
  intro _ hnone
  cases sd <;> simp only [cellNeighbor?, dite_eq_right_iff, reduceCtorEq, imp_false, not_lt]
    at hnone <;> omega

/-- In `annularDecomp2D`, `lB q s = 0` for all interior layers `0 < s.val`
(`main.tex:994, 1147`). -/
theorem annularDecomp2D_lB_of_pos {K : ℕ} (hK : 1 ≤ K) (q : ℕ) {s : Fin (K - 1 + 1)}
    (hs : 0 < s.val) : (annularDecomp2D hK).lB q s = 0 := by
  simp [LayerDecomp2D.lB, annularDecomp2D_bdySides_of_pos hK hs]

private lemma card_filter_prod_side2D {α : Type*} [Fintype α]
    (P : α × Side2D → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (α × Side2D)).filter P).card =
      ∑ sd : Side2D, ((Finset.univ : Finset α).filter fun a ↦ P (a, sd)).card := by
  classical
  have heq : (Finset.univ : Finset (α × Side2D)).filter P =
      (Finset.univ : Finset Side2D).biUnion
        (fun sd ↦ ((Finset.univ : Finset α).filter fun a ↦ P (a, sd)).image (·, sd)) := by
    ext ⟨a, sd⟩; simp
  rw [heq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun sd _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
  · intro sd₁ _ sd₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
    rintro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h2eq⟩
    exact hne (Prod.mk.inj h2eq).2.symm

private lemma card_slice_fst {N c a b : ℕ} (hc : c < N) (hb : b ≤ N) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter
      fun p ↦ p.1.val = c ∧ a ≤ p.2.val ∧ p.2.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun p _ ↦ p.2.val)
    (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simpa using hp.2)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h))
    (fun n hn ↦ by rw [Finset.mem_Ico] at hn; exact ⟨(⟨c, hc⟩, ⟨n, by omega⟩), by simp [hn], rfl⟩)

private lemma card_slice_snd {N c a b : ℕ} (hc : c < N) (hb : b ≤ N) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter
      fun p ↦ p.2.val = c ∧ a ≤ p.1.val ∧ p.1.val < b).card = b - a := by
  rw [← card_slice_fst hc hb]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)

/-- The outermost annular layer `Ω_0` has `4 * (2 * K)` exterior boundary cell-sides. -/
theorem annularDecomp2D_card_bdySides_zero {K : ℕ} (hK : 1 ≤ K) :
    ((annularDecomp2D hK).bdySides 0).card = 4 * (2 * K) := by
  have heq : (annularDecomp2D hK).bdySides 0 =
      (Finset.univ : Finset ((Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1)) × Side2D)).filter
        fun e ↦ cellNeighbor? e.1 e.2 = none := by
    ext ⟨p, sd⟩
    simp only [LayerDecomp2D.bdySides, LayerDecomp2D.sidesOfLayer, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, true_and, LayerDecomp2D.mem_cellsInLayer,
      annularDecomp2D, Fin.ext_iff, ringIndex_val, Fin.val_zero]
    refine ⟨And.right, fun hnone ↦ ⟨?_, hnone⟩⟩
    cases sd <;> simp only [cellNeighbor?, dite_eq_right_iff, reduceCtorEq, imp_false, not_lt]
      at hnone <;> omega
  rw [heq, card_filter_prod_side2D]
  have hside : ∀ sd : Side2D,
      ((Finset.univ : Finset (Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1))).filter
        fun p ↦ cellNeighbor? p sd = none).card = 2 * K := by
    intro sd; cases sd
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          cellNeighbor? p .left = none) = Finset.univ.filter (fun p ↦ p.1.val = 0 ∧ 0 ≤ p.2.val ∧
          p.2.val < 2 * K - 1 + 1) by ext p; simp [cellNeighbor?]; omega,
        card_slice_fst (by omega) le_rfl]; omega
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          cellNeighbor? p .right = none) = Finset.univ.filter (fun p ↦ p.1.val = 2 * K - 1 ∧
          0 ≤ p.2.val ∧ p.2.val < 2 * K - 1 + 1) by ext p; simp [cellNeighbor?]; omega,
        card_slice_fst (by omega) le_rfl]; omega
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          cellNeighbor? p .bottom = none) = Finset.univ.filter (fun p ↦ p.2.val = 0 ∧ 0 ≤ p.1.val ∧
          p.1.val < 2 * K - 1 + 1) by ext p; simp [cellNeighbor?]; omega,
        card_slice_snd (by omega) le_rfl]; omega
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          cellNeighbor? p .top = none) = Finset.univ.filter (fun p ↦ p.2.val = 2 * K - 1 ∧
          0 ≤ p.1.val ∧ p.1.val < 2 * K - 1 + 1) by ext p; simp [cellNeighbor?]; omega,
        card_slice_snd (by omega) le_rfl]; omega
  rw [Finset.sum_congr rfl fun sd _ ↦ hside sd, Finset.sum_const, Finset.card_univ, card_side2D,
    smul_eq_mul]

/-- Annular layer degree of freedom `l^{\beta}_s = 8 * (2 * K - 1 - 2 * s) * (2 * q)`
(`8 * (I + 1 - 2 * s_paper) * Mbar` for `I = 2 * K`, `main.tex:1137`). -/
theorem annularDecomp2D_lBeta {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (s : Fin (K - 1 + 1)) :
    (annularDecomp2D hK).lBeta q s = 8 * (2 * K - 1 - 2 * s.val) * (2 * q) := by
  rw [LayerDecomp2D.lBeta, annularDecomp2D_card_cellsInLayer hK s]; ring

/-- Annular outermost boundary equation count `l^B_0 = 2 * (2 * K) * (2 * q)`
(`2 * I * Mbar` for `I = 2 * K`, `main.tex:1140`). -/
theorem annularDecomp2D_lB_zero {K : ℕ} (hK : 1 ≤ K) (q : ℕ) :
    (annularDecomp2D hK).lB q 0 = 2 * (2 * K) * (2 * q) := by
  rw [LayerDecomp2D.lB, annularDecomp2D_card_bdySides_zero hK]; ring

/-- Number of inter-layer cell-sides between annular layers `j` and `j + 1` equals
`4 * (2 * K - 2 - 2 * j)` (`4 * (I - 2 * s_paper)` for `I = 2 * K`, `main.tex:1142, 1150`). -/
theorem annularDecomp2D_card_interEdges {K : ℕ} (hK : 1 ≤ K) (j : Fin (K - 1)) :
    ((annularDecomp2D hK).interEdges j).card = 4 * (2 * K - 2 - 2 * j.val) := by
  have hj : j.val + 1 < K := by have := j.isLt; omega
  rw [← (annularDecomp2D hK).card_interMinusSides_succ j]
  let P : (Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1)) × Side2D → Prop := fun e ↦
    (ringIndex K hK e.1).val = j.val + 1 ∧
      ∃ p', cellNeighbor? e.1 e.2 = some p' ∧ (ringIndex K hK p').val = j.val
  have heq : (annularDecomp2D hK).interMinusSides j.succ = Finset.univ.filter P := by
    ext ⟨p, sd⟩
    simp only [LayerDecomp2D.interMinusSides, LayerDecomp2D.sidesOfLayer, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, and_true, true_and, LayerDecomp2D.mem_cellsInLayer, P]
    simp only [annularDecomp2D, Fin.ext_iff, Fin.val_succ]
    exact ⟨fun ⟨h1, p', hp', h2⟩ ↦ ⟨h1, p', hp', by omega⟩,
      fun ⟨h1, p', hp', h2⟩ ↦ ⟨h1, p', hp', by omega⟩⟩
  rw [heq, card_filter_prod_side2D]
  have hside : ∀ sd : Side2D,
      ((Finset.univ : Finset (Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1))).filter
        fun p ↦ P (p, sd)).card = 2 * K - 2 - 2 * j.val := by
    intro sd; cases sd
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          P (p, .left)) = Finset.univ.filter (fun p ↦ p.1.val = j.val + 1 ∧ j.val + 1 ≤ p.2.val ∧
          p.2.val < 2 * K - 1 - j.val) by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, ringIndex_val,
          cellNeighbor?]
        refine ⟨fun ⟨hpv, p', hp', hp'v⟩ ↦ ?_, fun ⟨hc, ha, hb⟩ ↦ ?_⟩
        · split_ifs at hp' with hpos; injection hp' with h; subst h; dsimp only at hp'v; omega
        · refine ⟨by omega, (⟨j.val, by omega⟩, p.2), ?_, by dsimp only; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) rfl),
        card_slice_fst (by omega) (by omega)]; omega
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          P (p, .right)) = Finset.univ.filter (fun p ↦ p.1.val = 2 * K - 2 - j.val ∧
          j.val + 1 ≤ p.2.val ∧ p.2.val < 2 * K - 1 - j.val) by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, ringIndex_val,
          cellNeighbor?]
        refine ⟨fun ⟨hpv, p', hp', hp'v⟩ ↦ ?_, fun ⟨hc, ha, hb⟩ ↦ ?_⟩
        · split_ifs at hp' with hpos; injection hp' with h; subst h; dsimp only at hp'v; omega
        · refine ⟨by omega, (⟨2 * K - 1 - j.val, by omega⟩, p.2), ?_, by dsimp only; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) rfl),
        card_slice_fst (by omega) (by omega)]; omega
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          P (p, .bottom)) = Finset.univ.filter (fun p ↦ p.2.val = j.val + 1 ∧ j.val + 1 ≤ p.1.val ∧
          p.1.val < 2 * K - 1 - j.val) by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, ringIndex_val,
          cellNeighbor?]
        refine ⟨fun ⟨hpv, p', hp', hp'v⟩ ↦ ?_, fun ⟨hc, ha, hb⟩ ↦ ?_⟩
        · split_ifs at hp' with hpos; injection hp' with h; subst h; dsimp only at hp'v; omega
        · refine ⟨by omega, (p.1, ⟨j.val, by omega⟩), ?_, by dsimp only; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega))),
        card_slice_snd (by omega) (by omega)]; omega
    · rw [show Finset.univ.filter (fun p : Fin (2 * K - 1 + 1) × Fin (2 * K - 1 + 1) ↦
          P (p, .top)) = Finset.univ.filter (fun p ↦ p.2.val = 2 * K - 2 - j.val ∧
          j.val + 1 ≤ p.1.val ∧ p.1.val < 2 * K - 1 - j.val) by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, ringIndex_val,
          cellNeighbor?]
        refine ⟨fun ⟨hpv, p', hp', hp'v⟩ ↦ ?_, fun ⟨hc, ha, hb⟩ ↦ ?_⟩
        · split_ifs at hp' with hpos; injection hp' with h; subst h; dsimp only at hp'v; omega
        · refine ⟨by omega, (p.1, ⟨2 * K - 1 - j.val, by omega⟩), ?_, by dsimp only; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega))),
        card_slice_snd (by omega) (by omega)]; omega
  rw [Finset.sum_congr rfl fun sd _ ↦ hside sd, Finset.sum_const, Finset.card_univ, card_side2D,
    smul_eq_mul]

/-- Annular outgoing interface row count `l^{A,+}_s = 4 * (2 * K - 2 - 2 * s) * (2 * q)`
(`4 * (I - 2 * s_paper) * Mbar` for `I = 2 * K`, `main.tex:1150`). -/
theorem annularDecomp2D_lAPlus {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (s : Fin (K - 1 + 1)) :
    (annularDecomp2D hK).lAPlus q s = 4 * (2 * K - 2 - 2 * s.val) * (2 * q) := by
  unfold LayerDecomp2D.lAPlus LayerDecomp2D.lInter; split_ifs with hs
  · rw [annularDecomp2D_card_interEdges hK ⟨s.val, hs⟩]
  · simp [show 2 * K - 2 - 2 * s.val = 0 by omega]

/-- Annular intra-layer edge count `#(intraEdges s) = 4 * (2 * K - 1 - 2 * s)` deduced from the
exact side partition and annular boundary/inter-layer counts. -/
theorem annularDecomp2D_card_intraEdges {K : ℕ} (hK : 1 ≤ K) (s : Fin (K - 1 + 1)) :
    ((annularDecomp2D hK).intraEdges s).card = 4 * (2 * K - 1 - 2 * s.val) := by
  have hpart := (annularDecomp2D hK).card_sidesOfLayer_partition s
  rw [annularDecomp2D_card_cellsInLayer hK s] at hpart
  have hplus : ((annularDecomp2D hK).interPlusSides s).card = 4 * (2 * K - 2 - 2 * s.val) := by
    by_cases hs : s.val < K - 1
    · rw [← show (⟨s.val, hs⟩ : Fin (K - 1)).castSucc = s from Fin.ext rfl]
      exact annularDecomp2D_card_interEdges hK ⟨s.val, hs⟩
    · rw [show s = Fin.last (K - 1) from Fin.ext (by simp; omega),
        (annularDecomp2D hK).interPlusSides_last_eq_empty]
      simp; omega
  by_cases hs0 : s.val = 0
  · have hs_eq : s = 0 := Fin.ext hs0; subst hs_eq
    rw [annularDecomp2D_card_bdySides_zero hK, (annularDecomp2D hK).interMinusSides_zero_eq_empty]
      at hpart
    simp only [Finset.card_empty, Fin.val_zero] at hpart hplus ⊢; omega
  · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
    let j : Fin (K - 1) := ⟨s.val - 1, by omega⟩
    have hminus : ((annularDecomp2D hK).interMinusSides s).card =
        4 * (2 * K - 2 - 2 * (s.val - 1)) := by
      rw [← show j.succ = s from Fin.ext (by simp [j]; omega),
        (annularDecomp2D hK).card_interMinusSides_succ j, annularDecomp2D_card_interEdges hK j]
      simp [j]
    rw [annularDecomp2D_bdySides_of_pos hK hs_pos, hplus, hminus] at hpart
    simp only [Finset.card_empty] at hpart; omega

/-- Annular intra-layer interface row count `l^D_s = 4 * (2 * K - 1 - 2 * s) * (2 * q)`
(`4 * (I + 1 - 2 * s_paper) * Mbar` for `I = 2 * K`, `main.tex:1149, 1181`). -/
theorem annularDecomp2D_lD {K : ℕ} (hK : 1 ≤ K) (q : ℕ) (s : Fin (K - 1 + 1)) :
    (annularDecomp2D hK).lD q s = 4 * (2 * K - 1 - 2 * s.val) * (2 * q) := by
  rw [LayerDecomp2D.lD, annularDecomp2D_card_intraEdges hK s]

end Papers.arxiv_2401_03147
