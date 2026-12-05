module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Operator-difference
   approximations on two-dimensional merged Voronoi-Delaunay grids", arXiv:2409.16151,
   https://arxiv.org/abs/2409.16151. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2409_16151.BoundaryValueProblems

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concrete Hexagonal 2D Merged Voronoi--Delaunay Grid and Non-Vacuity Witness

Constructs an explicit rational-coordinate two-dimensional Merged Voronoi--Delaunay (MVD) grid
`hexagonMVDGrid : MergedVoronoiDelaunayGrid` on the convex hexagon $\Omega \subset \mathbb{R}^2$
with vertices $(\pm 4, 0)$ and $(\pm 2, \pm 3)$:

* **Delaunay nodes** $\omega^D$ (`Fin 7`): interior center $(0, 0)$ and the 6 hexagon vertices.
* **Voronoi nodes** $\omega^V$ (`Fin 12`): 6 interior Delaunay triangle circumcenters
  $(\pm 2, \pm 5/6), (0, \pm 13/6)$ and 6 boundary edge midpoints $(\pm 3, \pm 3/2), (0, \pm 3)$.
* **MVD cells** $\omega^*$ (`Fin 12`): 6 interior orthodiagonal quadrilaterals and 6 boundary
  orthodiagonal triangles, of total area $\mathrm{meas}(\Omega) = 36$.

Using `hexagonMVDGrid`, we prove:
1. Joint satisfiability of all axioms of `MergedVoronoiDelaunayGrid` and non-triviality of the
   constrained boundary-value spaces $H_0(\omega)$, $\mathbf{H}_n(\omega^*)$, and
   $\mathbf{H}_\tau(\omega^*)$.
2. A concrete non-zero counterexample (`hexagonMVDGrid_divHRaw_counterexample`) showing that the
   unnormalized divergence formula $\mathrm{div}_h^{\mathrm{raw}}$ of Eq. (7) (`mvd-2d.tex:282`)
   violates the summation-by-parts identity $(\mathrm{grad}_h y, \mathbf{v})_* +
   (y, \mathrm{div}_h \mathbf{v}) = 0$ (`mvd-2d.tex:390`).

## Main declarations

* `Papers.arxiv_2409_16151.hexagonDomain`
* `Papers.arxiv_2409_16151.hexagonMVDGrid`
* `Papers.arxiv_2409_16151.hexagonMVDGrid_nontrivial_spaces`
* `Papers.arxiv_2409_16151.hexagonMVDGrid_divHRaw_counterexample`
-/

@[expose] public section

noncomputable section

open Finset Filter Metric Module Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2409_16151

/-! ### Planar Vector Helper and Convex Hexagonal Domain -/

/-- Construct a point $(x, y) \in \mathbb{R}^2$. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

@[simp]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

/-- Open convex hexagon $\Omega \subset \mathbb{R}^2$ with vertices $(\pm 4, 0)$ and
$(\pm 2, \pm 3)$, defined by the six strict half-plane inequalities $|y| < 3$,
$|3x + 2y| < 12$, and $|3x - 2y| < 12$. -/
def hexagonDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | -3 < p 1 ∧ p 1 < 3 ∧
        -12 < 3 * p 0 + 2 * p 1 ∧ 3 * p 0 + 2 * p 1 < 12 ∧
        -12 < 3 * p 0 - 2 * p 1 ∧ 3 * p 0 - 2 * p 1 < 12 }

private def coord1LM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := p 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def diagPlusLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := 3 * p 0 + 2 * p 1
  map_add' p q := by simp; ring
  map_smul' c p := by simp; ring

private def diagMinusLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := 3 * p 0 - 2 * p 1
  map_add' p q := by simp; ring
  map_smul' c p := by simp; ring

private theorem hexagonDomain_eq_inter :
    hexagonDomain =
      (coord1LM ⁻¹' Ioo (-3) 3) ∩
      ((diagPlusLM ⁻¹' Ioo (-12) 12) ∩ (diagMinusLM ⁻¹' Ioo (-12) 12)) := by
  ext p
  simp only [hexagonDomain, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
  dsimp [coord1LM, diagPlusLM, diagMinusLM]
  tauto

theorem hexagonDomain_open : IsOpen hexagonDomain := by
  rw [hexagonDomain_eq_inter]
  refine (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _)).inter ?_
  exact (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _)).inter
    (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _))

theorem hexagonDomain_convex : Convex ℝ hexagonDomain := by
  rw [hexagonDomain_eq_inter]
  refine ((convex_Ioo (-3 : ℝ) 3).linear_preimage coord1LM).inter ?_
  exact ((convex_Ioo (-12 : ℝ) 12).linear_preimage diagPlusLM).inter
    ((convex_Ioo (-12 : ℝ) 12).linear_preimage diagMinusLM)

theorem hexagonDomain_isBounded : Bornology.IsBounded hexagonDomain := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨10, fun p hp ↦ ?_⟩
  rcases hp with ⟨h1, h2, h3, h4, _, _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ (10 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg p]

theorem hexagonDomain_nonempty : hexagonDomain.Nonempty := by
  refine ⟨0, ?_⟩
  simp only [hexagonDomain, mem_ofPred_eq, PiLp.zero_apply]
  norm_num

private theorem mem_closure_hexagonDomain_of_le {p : EuclideanSpace ℝ (Fin 2)}
    (h1 : -3 ≤ p 1) (h2 : p 1 ≤ 3)
    (h3 : -12 ≤ 3 * p 0 + 2 * p 1) (h4 : 3 * p 0 + 2 * p 1 ≤ 12)
    (h5 : -12 ≤ 3 * p 0 - 2 * p 1) (h6 : 3 * p 0 - 2 * p 1 ≤ 12) :
    p ∈ closure hexagonDomain := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) • p, fun n ↦ ?_, ?_⟩
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hn]
      linarith
    have hr1 : 1 - 1 / ((n : ℝ) + 1) < 1 := by
      rw [sub_lt_self_iff]
      positivity
    simp only [hexagonDomain, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
    · have : 3 * ((1 - 1 / ((n : ℝ) + 1)) * p 0) + 2 * ((1 - 1 / ((n : ℝ) + 1)) * p 1) =
        (1 - 1 / ((n : ℝ) + 1)) * (3 * p 0 + 2 * p 1) := by ring
      rw [this]; nlinarith
    · have : 3 * ((1 - 1 / ((n : ℝ) + 1)) * p 0) + 2 * ((1 - 1 / ((n : ℝ) + 1)) * p 1) =
        (1 - 1 / ((n : ℝ) + 1)) * (3 * p 0 + 2 * p 1) := by ring
      rw [this]; nlinarith
    · have : 3 * ((1 - 1 / ((n : ℝ) + 1)) * p 0) - 2 * ((1 - 1 / ((n : ℝ) + 1)) * p 1) =
        (1 - 1 / ((n : ℝ) + 1)) * (3 * p 0 - 2 * p 1) := by ring
      rw [this]; nlinarith
    · have : 3 * ((1 - 1 / ((n : ℝ) + 1)) * p 0) - 2 * ((1 - 1 / ((n : ℝ) + 1)) * p 1) =
        (1 - 1 / ((n : ℝ) + 1)) * (3 * p 0 - 2 * p 1) := by ring
      rw [this]; nlinarith
  · have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at ht
    simpa using ht.smul_const p

private theorem mem_frontier_hexagonDomain_of_notMem {p : EuclideanSpace ℝ (Fin 2)}
    (hcl : p ∈ closure hexagonDomain) (hout : p ∉ hexagonDomain) :
    p ∈ frontier hexagonDomain := by
  rw [frontier, hexagonDomain_open.interior_eq]
  exact ⟨hcl, hout⟩

private theorem notMem_frontier_hexagonDomain_of_mem {p : EuclideanSpace ℝ (Fin 2)}
    (hin : p ∈ hexagonDomain) : p ∉ frontier hexagonDomain := by
  rw [frontier, hexagonDomain_open.interior_eq]
  exact fun h ↦ h.2 hin

/-! ### Coordinates, Control Volumes, and Cell Connectivity -/

/-- Coordinates of the 7 Delaunay triangulation nodes $\omega^D$. -/
def hexPosD : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 4 0
  | 2 => pt2 2 3
  | 3 => pt2 (-2) 3
  | 4 => pt2 (-4) 0
  | 5 => pt2 (-2) (-3)
  | 6 => pt2 2 (-3)

/-- Coordinates of the 12 Voronoi partition vertices $\omega^V$ (6 interior triangle
circumcenters and 6 boundary edge midpoints). -/
def hexPosV : Fin 12 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 2 (5 / 6)
  | 1 => pt2 0 (13 / 6)
  | 2 => pt2 (-2) (5 / 6)
  | 3 => pt2 (-2) (-5 / 6)
  | 4 => pt2 0 (-13 / 6)
  | 5 => pt2 2 (-5 / 6)
  | 6 => pt2 3 (3 / 2)
  | 7 => pt2 0 3
  | 8 => pt2 (-3) (3 / 2)
  | 9 => pt2 (-3) (-3 / 2)
  | 10 => pt2 0 (-3)
  | 11 => pt2 3 (-3 / 2)

/-- Coordinates of the 12 MVD cell centers $\omega^*$ (6 interior diagonal intersections and
6 boundary edge midpoints). -/
def hexPosStar : Fin 12 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 2 0
  | 1 => pt2 1 (3 / 2)
  | 2 => pt2 (-1) (3 / 2)
  | 3 => pt2 (-2) 0
  | 4 => pt2 (-1) (-3 / 2)
  | 5 => pt2 1 (-3 / 2)
  | 6 => pt2 3 (3 / 2)
  | 7 => pt2 0 3
  | 8 => pt2 (-3) (3 / 2)
  | 9 => pt2 (-3) (-3 / 2)
  | 10 => pt2 0 (-3)
  | 11 => pt2 3 (-3 / 2)

/-- Voronoi control volume areas $S^D(x_i^D)$ summing to $36$. -/
def hexAreaD : Fin 7 → ℝ
  | 0 => 12
  | 1 => 23 / 6
  | 2 => 49 / 12
  | 3 => 49 / 12
  | 4 => 23 / 6
  | 5 => 49 / 12
  | 6 => 49 / 12

/-- Delaunay control volume areas $S^V(x_j^V)$ summing to $36$. -/
def hexAreaV : Fin 12 → ℝ
  | 0 => 59 / 12
  | 1 => 31 / 6
  | 2 => 59 / 12
  | 3 => 59 / 12
  | 4 => 31 / 6
  | 5 => 59 / 12
  | 6 => 13 / 12
  | 7 => 5 / 6
  | 8 => 13 / 12
  | 9 => 13 / 12
  | 10 => 5 / 6
  | 11 => 13 / 12

/-- MVD cell areas $S^*(x_m^*)$ summing to $36$. -/
def hexAreaStar : Fin 12 → ℝ
  | 0 => 10 / 3
  | 1 => 13 / 3
  | 2 => 13 / 3
  | 3 => 10 / 3
  | 4 => 13 / 3
  | 5 => 13 / 3
  | 6 => 13 / 6
  | 7 => 5 / 3
  | 8 => 13 / 6
  | 9 => 13 / 6
  | 10 => 5 / 3
  | 11 => 13 / 6

/-- Negative-oriented Voronoi endpoint $v^-(m)$ of cell $\Omega_m$. -/
def hexVMinus : Fin 12 → Fin 12
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5

/-- Positive-oriented Voronoi endpoint $v^+(m)$ of cell $\Omega_m$. -/
def hexVPlus : Fin 12 → Fin 12
  | 0 => 5
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11

/-- Negative-oriented Delaunay endpoint $d^-(m)$ of cell $\Omega_m$. -/
def hexDMinus : Fin 12 → Fin 7
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 5
  | 11 => 6

/-- Positive-oriented Delaunay endpoint $d^+(m)$ of cell $\Omega_m$. -/
def hexDPlus : Fin 12 → Fin 7
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 9 => 5
  | 10 => 6
  | 11 => 1

/-- Every Delaunay node of `hexagonMVDGrid` lies in `closure hexagonDomain`. -/
theorem hexPosD_mem_closure (i : Fin 7) : hexPosD i ∈ closure hexagonDomain := by
  fin_cases i <;>
    refine mem_closure_hexagonDomain_of_le ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only; simp only [hexPosD, pt2_zero, pt2_one]; norm_num)

/-- Every Voronoi node of `hexagonMVDGrid` lies in `closure hexagonDomain`. -/
theorem hexPosV_mem_closure (j : Fin 12) : hexPosV j ∈ closure hexagonDomain := by
  fin_cases j <;>
    refine mem_closure_hexagonDomain_of_le ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only; simp only [hexPosV, pt2_zero, pt2_one]; norm_num)

/-- Every MVD cell center of `hexagonMVDGrid` lies in `closure hexagonDomain`. -/
theorem hexPosStar_mem_closure (m : Fin 12) : hexPosStar m ∈ closure hexagonDomain := by
  fin_cases m <;>
    refine mem_closure_hexagonDomain_of_le ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only; simp only [hexPosStar, pt2_zero, pt2_one]; norm_num)

/-- Boundary Delaunay nodes of `hexagonMVDGrid` are precisely `i ≠ 0`. -/
theorem hex_isBoundaryD_iff (i : Fin 7) :
    (i ≠ 0) ↔ hexPosD i ∈ frontier hexagonDomain := by
  fin_cases i
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
    refine notMem_frontier_hexagonDomain_of_mem ?_
    simp only [hexagonDomain, hexPosD, mem_ofPred_eq, pt2_zero, pt2_one]
    norm_num
  all_goals
    refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
    refine mem_frontier_hexagonDomain_of_notMem (hexPosD_mem_closure _) ?_
    simp only [hexagonDomain, hexPosD, mem_ofPred_eq, pt2_zero, pt2_one]
    norm_num

/-- Boundary Voronoi nodes of `hexagonMVDGrid` are precisely `6 ≤ j`. -/
theorem hex_isBoundaryV_iff (j : Fin 12) :
    (6 ≤ j) ↔ hexPosV j ∈ frontier hexagonDomain := by
  fin_cases j
  all_goals first
    | (refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
       refine notMem_frontier_hexagonDomain_of_mem ?_
       simp only [hexagonDomain, hexPosV, mem_ofPred_eq, pt2_zero, pt2_one]
       norm_num)
    | (refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
       refine mem_frontier_hexagonDomain_of_notMem (hexPosV_mem_closure _) ?_
       simp only [hexagonDomain, hexPosV, mem_ofPred_eq, pt2_zero, pt2_one]
       norm_num)

/-- Boundary MVD cell centers of `hexagonMVDGrid` are precisely `6 ≤ m`. -/
theorem hex_isBoundaryCell_iff (m : Fin 12) :
    (6 ≤ m) ↔ hexPosStar m ∈ frontier hexagonDomain := by
  fin_cases m
  all_goals first
    | (refine ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h ?_⟩
       refine notMem_frontier_hexagonDomain_of_mem ?_
       simp only [hexagonDomain, hexPosStar, mem_ofPred_eq, pt2_zero, pt2_one]
       norm_num)
    | (refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
       refine mem_frontier_hexagonDomain_of_notMem (hexPosStar_mem_closure _) ?_
       simp only [hexagonDomain, hexPosStar, mem_ofPred_eq, pt2_zero, pt2_one]
       norm_num)

/-- Orthodiagonal area identity for each cell of `hexagonMVDGrid`. -/
theorem hex_areaStar_eq_half_diag (m : Fin 12) :
    hexAreaStar m = (1 / 2 : ℝ) * ‖hexPosV (hexVPlus m) - hexPosV (hexVMinus m)‖ *
      ‖hexPosD (hexDPlus m) - hexPosD (hexDMinus m)‖ := by
  have hnonneg_l : 0 ≤ hexAreaStar m := by
    fin_cases m <;> simp [hexAreaStar] <;> norm_num
  have hnonneg_r : 0 ≤ (1 / 2 : ℝ) * ‖hexPosV (hexVPlus m) - hexPosV (hexVMinus m)‖ *
      ‖hexPosD (hexDPlus m) - hexPosD (hexDMinus m)‖ := by positivity
  rw [← sq_eq_sq₀ hnonneg_l hnonneg_r]
  have hsq : ((1 / 2 : ℝ) * ‖hexPosV (hexVPlus m) - hexPosV (hexVMinus m)‖ *
      ‖hexPosD (hexDPlus m) - hexPosD (hexDMinus m)‖) ^ 2 =
      (1 / 4 : ℝ) * (‖hexPosV (hexVPlus m) - hexPosV (hexVMinus m)‖ ^ 2) *
      (‖hexPosD (hexDPlus m) - hexPosD (hexDMinus m)‖ ^ 2) := by ring
  rw [hsq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  fin_cases m <;> simp [hexAreaStar, hexVPlus, hexVMinus, hexDPlus, hexDMinus, hexPosV, hexPosD] <;>
    norm_num

/-! ### Explicit `MergedVoronoiDelaunayGrid` Instance -/

/-- Explicit rational-coordinate 2D Merged Voronoi--Delaunay grid on `hexagonDomain`. -/
def hexagonMVDGrid : MergedVoronoiDelaunayGrid where
  domain := hexagonDomain
  domain_convex := hexagonDomain_convex
  domain_isBounded := hexagonDomain_isBounded
  domain_nonempty := hexagonDomain_nonempty
  measOmega := 36
  measOmega_pos := by norm_num
  NodeD := Fin 7
  NodeV := Fin 12
  Cell := Fin 12
  fintypeNodeD := inferInstance
  fintypeNodeV := inferInstance
  fintypeCell := inferInstance
  decidableEqNodeD := inferInstance
  decidableEqNodeV := inferInstance
  decidableEqCell := inferInstance
  nonemptyNodeD := inferInstance
  nonemptyNodeV := inferInstance
  nonemptyCell := inferInstance
  posD := hexPosD
  posV := hexPosV
  posStar := hexPosStar
  posD_mem_closure := hexPosD_mem_closure
  posV_mem_closure := hexPosV_mem_closure
  posStar_mem_closure := hexPosStar_mem_closure
  isBoundaryD := fun i ↦ i ≠ 0
  isBoundaryV := fun j ↦ 6 ≤ j
  isBoundaryCell := fun m ↦ 6 ≤ m
  decidableBoundaryD := inferInstance
  decidableBoundaryV := inferInstance
  decidableBoundaryCell := inferInstance
  isBoundaryD_iff := hex_isBoundaryD_iff
  isBoundaryV_iff := hex_isBoundaryV_iff
  isBoundaryCell_iff := hex_isBoundaryCell_iff
  areaD := hexAreaD
  areaV := hexAreaV
  areaStar := hexAreaStar
  areaD_pos := fun i ↦ by fin_cases i <;> simp [hexAreaD]
  areaV_pos := fun j ↦ by fin_cases j <;> simp [hexAreaV]
  areaStar_pos := fun m ↦ by fin_cases m <;> simp [hexAreaStar]
  sum_areaD := by
    simp [Fin.sum_univ_succ, hexAreaD]
    norm_num
  sum_areaV := by
    simp [Fin.sum_univ_succ, hexAreaV]
    norm_num
  sum_areaStar := by
    simp [Fin.sum_univ_succ, hexAreaStar]
    norm_num
  vMinus := hexVMinus
  vPlus := hexVPlus
  dMinus := hexDMinus
  dPlus := hexDPlus
  posV_vPlus_ne_vMinus := fun m h ↦ by
    have hdiff :
        (hexPosV (hexVPlus m) - hexPosV (hexVMinus m)) 0 ^ 2 +
        (hexPosV (hexVPlus m) - hexPosV (hexVMinus m)) 1 ^ 2 = 0 := by
      rw [h, sub_self]
      simp
    fin_cases m <;>
      (dsimp only at hdiff
       simp only [hexVPlus, hexVMinus, hexPosV, PiLp.sub_apply, pt2_zero, pt2_one] at hdiff
       norm_num at hdiff)
  posD_dPlus_ne_dMinus := fun m h ↦ by
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    fin_cases m <;>
      (dsimp only at h0
       simp only [hexDPlus, hexDMinus, hexPosD, pt2_zero] at h0
       norm_num at h0)
  orthodiagonal := fun m ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.sub_apply]
    fin_cases m <;>
      simp [hexVPlus, hexVMinus, hexDPlus, hexDMinus, hexPosV, hexPosD] <;>
      norm_num
  positive_orientation := fun m ↦ by
    simp only [PiLp.sub_apply]
    fin_cases m <;>
      simp [hexVPlus, hexVMinus, hexDPlus, hexDMinus, hexPosV, hexPosD] <;>
      norm_num
  areaStar_eq_half_diag := hex_areaStar_eq_half_diag
  boundary_cell_vertices := fun m hm ↦ by
    fin_cases m <;> simp at hm ⊢ <;>
      simp [hexDMinus, hexDPlus, hexVPlus]

/-! ### Non-Vacuity of Constrained Spaces and Factor-of-2 Counterexample -/

private def hexNodeD0 : hexagonMVDGrid.NodeD := (0 : Fin 7)

private def hexNodeD1 : hexagonMVDGrid.NodeD := (1 : Fin 7)

private def hexCell0 : hexagonMVDGrid.Cell := (0 : Fin 12)

/-- Non-triviality witness for the boundary-constrained Hilbert subspaces $H_0(\omega)$,
$\mathbf{H}_n(\omega^*)$, and $\mathbf{H}_\tau(\omega^*)$ on `hexagonMVDGrid`. -/
theorem hexagonMVDGrid_nontrivial_spaces :
    Nontrivial hexagonMVDGrid.H0Omega ∧
    Nontrivial hexagonMVDGrid.HnStar ∧
    Nontrivial hexagonMVDGrid.HtauStar := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨{ val := fun x ↦ if x = Sum.inl hexNodeD0 then 1 else 0 }, fun x hx ↦ ?_⟩, 0, ?_⟩
    · rcases x with i | j
      · have hi : i ≠ hexNodeD0 := hx
        simp [hi]
      · simp
    · intro h
      have h0 := congr_arg
        (fun y : hexagonMVDGrid.H0Omega ↦
          (y : hexagonMVDGrid.ScalarGridFun).val (Sum.inl hexNodeD0)) h
      simp at h0
  · refine ⟨⟨{ val := fun m ↦ if m = hexCell0 then pt2 1 0 else 0 }, fun m hm ↦ ?_⟩, 0, ?_⟩
    · have hm0 : m ≠ hexCell0 := by
        intro h
        subst h
        exact absurd hm (by simp [hexagonMVDGrid, hexCell0])
      simp [hm0]
    · intro h
      have h0 := congr_arg
        (fun v : hexagonMVDGrid.HnStar ↦ (v : hexagonMVDGrid.VecGridFun).val hexCell0 0) h
      simp at h0
  · refine ⟨⟨{ val := fun m ↦ if m = hexCell0 then pt2 1 0 else 0 }, fun m hm ↦ ?_⟩, 0, ?_⟩
    · have hm0 : m ≠ hexCell0 := by
        intro h
        subst h
        exact absurd hm (by simp [hexagonMVDGrid, hexCell0])
      simp [hm0]
    · intro h
      have h0 := congr_arg
        (fun v : hexagonMVDGrid.HtauStar ↦ (v : hexagonMVDGrid.VecGridFun).val hexCell0 0) h
      simp at h0

/-- Concrete counterexample on `hexagonMVDGrid` demonstrating that the literal Eq. (7)
formula `divHRaw` (dividing by $S(x) = \frac{1}{2} S_{\mathrm{cv}}(x)$) violates the claimed
identity $(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h \mathbf{v}) = 0$
(`mvd-2d.tex:390`) by a factor of $2$: for the interior tent function $y \in H_0(\omega)$
supported at $x_0^D = (0,0)$ and $\mathbf{v} = \mathrm{grad}_h y$, we have
$(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h^{\mathrm{raw}} \mathbf{v}) \neq 0$. -/
theorem hexagonMVDGrid_divHRaw_counterexample :
    ∃ (y : hexagonMVDGrid.H0Omega) (v : hexagonMVDGrid.VecGridFun),
      ⟪hexagonMVDGrid.gradH (y : hexagonMVDGrid.ScalarGridFun), v⟫ +
        ⟪(y : hexagonMVDGrid.ScalarGridFun), hexagonMVDGrid.divHRaw v⟫ ≠ 0 := by
  let y : hexagonMVDGrid.H0Omega :=
    ⟨{ val := fun x ↦ if x = Sum.inl hexNodeD0 then 1 else 0 }, fun x hx ↦ by
      rcases x with i | j
      · have hi : i ≠ hexNodeD0 := hx
        simp [hi]
      · simp⟩
  let gy : hexagonMVDGrid.VecGridFun := hexagonMVDGrid.gradH (y : hexagonMVDGrid.ScalarGridFun)
  refine ⟨y, gy, ?_⟩
  have hsbp := hexagonMVDGrid.inner_gradH_add_half_inner_divHRaw y gy
  have hgy_ne : gy ≠ 0 := by
    intro h0
    have hcomp := congr_arg
      (fun w : hexagonMVDGrid.VecGridFun ↦ ⟪w.val hexCell0, hexagonMVDGrid.unitD hexCell0⟫) h0
    have hgrad : ⟪gy.val hexCell0, hexagonMVDGrid.unitD hexCell0⟫ =
        ((y : hexagonMVDGrid.ScalarGridFun).val (Sum.inl (hexagonMVDGrid.dPlus hexCell0)) -
         (y : hexagonMVDGrid.ScalarGridFun).val (Sum.inl (hexagonMVDGrid.dMinus hexCell0))) /
        hexagonMVDGrid.lenD hexCell0 := by
      simp only [gy, MergedVoronoiDelaunayGrid.gradH_apply, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, MergedVoronoiDelaunayGrid.inner_unitV_unitD, mul_zero, zero_add,
        MergedVoronoiDelaunayGrid.inner_unitD_self, mul_one]
    rw [hgrad, MergedVoronoiDelaunayGrid.VecGridFun.val_zero, inner_zero_left] at hcomp
    have hd0 : hexagonMVDGrid.dMinus hexCell0 = hexNodeD0 := rfl
    have hd1 : hexagonMVDGrid.dPlus hexCell0 = hexNodeD1 := rfl
    rw [hd0, hd1] at hcomp
    have hlen : hexagonMVDGrid.lenD hexCell0 ≠ 0 := (hexagonMVDGrid.lenD_pos hexCell0).ne'
    have hnum : (y : hexagonMVDGrid.ScalarGridFun).val (Sum.inl hexNodeD1) -
        (y : hexagonMVDGrid.ScalarGridFun).val (Sum.inl hexNodeD0) = 0 :=
      (div_eq_zero_iff.mp hcomp).resolve_right hlen
    have hne : hexNodeD1 ≠ hexNodeD0 := by decide
    simp [y, hne] at hnum
  have hpos : 0 < ⟪gy, gy⟫ := real_inner_self_pos.mpr hgy_ne
  intro heq
  linarith

end Papers.arxiv_2409_16151
