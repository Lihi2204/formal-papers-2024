module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Boolakee, Martin Geier, Laura De
   Lorenzis, "Lattice Boltzmann for linear elastodynamics: periodic problems and Dirichlet
   boundary conditions", arXiv:2408.01081, https://arxiv.org/abs/2408.01081, DOI:
   https://doi.org/10.1016/j.cma.2024.117469. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2408_01081.ContinuumUniqueness

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Vectorial Lattice Boltzmann Formulation for Linear Elastodynamics

standard Lean axioms formalization of Section 3 (`\label{sec:lbm}`) of Oliver Boolakee,
Martin Geier, and Laura De Lorenzis, *Lattice Boltzmann for linear elastodynamics: periodic problems
and Dirichlet boundary conditions* (`arXiv:2408.01081`).

## Main declarations

- Discrete lattices and D2Q4 velocity set (`Elastodynamics`): `VelDir`, `VelDir.equivFin4`,
  `VelDir.ix`, `VelDir.jy`, `VelDir.opp`, `velIndexSet`, `velDirEquivIndex`,
  `velIndexSet_not_subset_nat`, `latticeSpeed`, `microVel`, `latticeNode`, `latticeGridSet`,
  `discreteTime`, `timeGridSet`, `discreteTime_mem_timeGridSet_iff`, `boxGridPoint`, `boxDomain`,
  `boxGridPoint_mem_boxDomain`, `boxGridPoint_injective`, and `latticeGridSet_boxDomain_eq_range`.
- Vectorial BGK LBM, moments, equilibrium, and initialization: `numState`, `equilPop`,
  `equilPop_moments`, `eq_equilPop_iff_moments`, `bgkCollision`, `elastoCollision`,
  `elastoCollision_two`, `sum_elastoCollision_two`, `IsLBEAtStep`, `initPop`, `sum_initPop`,
  `numState_initPop`, `spatialInitPop`, and `numState_spatialInitPop`.
- Boundary sets, wall distance, box streaming bijections, and Dirichlet boundary operator:
  `boundarySet`, `missingIncoming`, `negDirSet`, `wallDist`, `inBoxStep`, `isIncomingBoundary`,
  `isOutgoingBoundary`, `isOutgoingBoundary_iff_isIncomingBoundary_opp`,
  `boxGridPoint_sub_microVel_not_mem_boxDomain_iff`, `boxBoundaryPoint`,
  `boxBoundaryPoint_mem_frontier`, `boxGridPoint_wallDist_eq_half`, `boxInteriorStreamEquiv`,
  `boxBoundaryReflectEquiv`, `bcReflectMat`, `isSymm_bcReflectMat`, `bcReflectMat_mul_self`,
  `bcReflectMat_mul_fluxMatX_mul_bcReflectMat`, `bcReflectMat_mul_fluxMatY_mul_bcReflectMat`,
  `bcSourceVec`, `bcSourceVecLiteral`, `bcSourceVec_eq_scaled_bcSourceMat`,
  `equilPop_sub_bcReflectMat_eq_bcSourceVec_iff`, and `exists_bcSourceVecLiteral_ne_equilPop_diff`.
- Postprocessing and trapezoidal displacement accuracy: `vNum`, `sigmaNum`, `twoStageUStar`,
  `twoStageUNum`, `trapDispStep`, `twoStage_eq_trapDispStep`, `trapDispSeq`,
  `twoStageStateSeq`, `twoStageSeq_eq_trapDispSeq`, `trapDispSeq_eq_u0_add_compositeTrapezoidal`,
  `norm_trapDispSeq_sub_le`, and `euclideanNorm_trapDispSeq_sub_le`.

## Source correspondence

- `main.tex`, Section `\label{sec:lbm}`:
  - `\label{eq:set_vel}`, `\label{eq:index_vel}`: `VelDir`, `VelDir.ix`, `VelDir.jy`, `velIndexSet`,
    `velDirEquivIndex`, `latticeSpeed`, `microVel`, `latticeNode`, `latticeGridSet`, `discreteTime`,
    `timeGridSet`.
  - `\label{eq:lbe}`, `\label{eq:collision}`, `\label{eq:streaming}`: `bgkCollision`,
    `elastoCollision`, `elastoCollision_two`, `sum_elastoCollision_two`, `IsLBEAtStep`.
  - `\label{eq:cond_eq}`, `\label{eq:feq}`: `numState`, `equilPop`, `equilPop_moments`,
    `eq_equilPop_iff_moments`.
  - `\label{eq:ic_second}`: `initPop`, `sum_initPop`, `numState_initPop`, `spatialInitPop`,
    `numState_spatialInitPop`.
  - `\label{eq:448}`–`\label{eq:bc_q}`: `boundarySet`, `missingIncoming`, `negDirSet`, `wallDist`,
    `inBoxStep`, `isIncomingBoundary`, `isOutgoingBoundary`, `boxInteriorStreamEquiv`,
    `boxBoundaryReflectEquiv`, `boxGridPoint_wallDist_eq_half`, `bcReflectMat`, `bcSourceVec`,
    `bcSourceVec_eq_scaled_bcSourceMat`.
  - `\label{eq:trapezoidal}`, `\label{eq:sigma_num}`, Section `\label{sec:summary}`: `vNum`,
    `sigmaNum`, `twoStageUStar`, `twoStageUNum`, `trapDispStep`, `twoStage_eq_trapDispStep`,
    `trapDispSeq`, `trapDispSeq_eq_u0_add_compositeTrapezoidal`, `norm_trapDispSeq_sub_le`.

## Formalization notes

- `\label{eq:set_vel}` and `\label{eq:index_vel}` specify
  `\mathcal{V} = \{(1, 0), (0, 1), (-1, 0), (0, -1)\} \subset \mathbb{Z}^2` (with
  `velIndexSet_not_subset_nat` verifying that `\mathcal{V}` is not a subset of `\mathbb{N}^2`).

### Source discrepancies

- `\label{eq:bc_s}` (`main.tex`, `arXiv:2408.01081`, Section
  `\label{sec:lbm}`): the printed matrix for `\boldsymbol{S}_{ij}` omits the factor `1 / c` on
  rows `2`, `3`, and `4` (corresponding to `c = 1` only). The repaired vector `bcSourceVec`
  restores `1 / c` on those rows (`bcSourceVec_eq_scaled_bcSourceMat`,
  `equilPop_sub_bcReflectMat_eq_bcSourceVec_iff`), while `bcSourceVecLiteral` records the printed
  expression and `exists_bcSourceVecLiteral_ne_equilPop_diff` provides a concrete counterexample
  for `c = 4` (satisfying the CFL bound).
-/

@[expose] public section

namespace Papers.arxiv_2408_01081.Elastodynamics

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### 1. Discrete Space-Time Lattices and D2Q4 Velocity Set -/

section VelocitySet

/-- D2Q4 discrete velocity directions corresponding to `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(0, -1)`. -/
inductive VelDir | posX | posY | negX | negY deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `VelDir` and `Fin 4`. -/
def VelDir.equivFin4 : VelDir ≃ Fin 4 where
  toFun | .posX => 0 | .posY => 1 | .negX => 2 | .negY => 3
  invFun | 0 => .posX | 1 => .posY | 2 => .negX | 3 => .negY
  left_inv d := by cases d <;> rfl
  right_inv k := by fin_cases k <;> rfl

@[simp, grind =] theorem VelDir.equivFin4_posX : VelDir.equivFin4 .posX = 0 := rfl
@[simp, grind =] theorem VelDir.equivFin4_posY : VelDir.equivFin4 .posY = 1 := rfl
@[simp, grind =] theorem VelDir.equivFin4_negX : VelDir.equivFin4 .negX = 2 := rfl
@[simp, grind =] theorem VelDir.equivFin4_negY : VelDir.equivFin4 .negY = 3 := rfl
@[simp, grind =] theorem VelDir.equivFin4_symm_zero : VelDir.equivFin4.symm 0 = .posX := rfl
@[simp, grind =] theorem VelDir.equivFin4_symm_one : VelDir.equivFin4.symm 1 = .posY := rfl
@[simp, grind =] theorem VelDir.equivFin4_symm_two : VelDir.equivFin4.symm 2 = .negX := rfl
@[simp, grind =] theorem VelDir.equivFin4_symm_three : VelDir.equivFin4.symm 3 = .negY := rfl

/-- Canonical `Fintype` instance on `VelDir` via `VelDir.equivFin4`. -/
instance : Fintype VelDir := Fintype.ofEquiv (Fin 4) VelDir.equivFin4.symm

/-- Explicit four-term expansion for sums over `VelDir`. -/
theorem sum_velDir {M : Type*} [AddCommMonoid M] (f : VelDir → M) :
    ∑ d : VelDir, f d = f .posX + f .posY + f .negX + f .negY := by
  rw [Fintype.sum_equiv VelDir.equivFin4 _ (fun k ↦ f (VelDir.equivFin4.symm k)) (by simp)]
  simp [Fin.sum_univ_four]

/-- Horizontal lattice index `i ∈ {-1, 0, 1}` of a D2Q4 velocity direction. -/
def VelDir.ix : VelDir → ℤ | .posX => 1 | .posY => 0 | .negX => -1 | .negY => 0

/-- Vertical lattice index `j ∈ {-1, 0, 1}` of a D2Q4 velocity direction. -/
def VelDir.jy : VelDir → ℤ | .posX => 0 | .posY => 1 | .negX => 0 | .negY => -1

/-- Opposite velocity direction `(\bar{\imath}, \bar{\jmath}) = (-i, -j)`. -/
def VelDir.opp : VelDir → VelDir | .posX => .negX | .posY => .negY | .negX => .posX | .negY => .posY

@[simp, grind =] theorem VelDir.ix_posX : VelDir.ix .posX = 1 := rfl
@[simp, grind =] theorem VelDir.ix_posY : VelDir.ix .posY = 0 := rfl
@[simp, grind =] theorem VelDir.ix_negX : VelDir.ix .negX = -1 := rfl
@[simp, grind =] theorem VelDir.ix_negY : VelDir.ix .negY = 0 := rfl
@[simp, grind =] theorem VelDir.jy_posX : VelDir.jy .posX = 0 := rfl
@[simp, grind =] theorem VelDir.jy_posY : VelDir.jy .posY = 1 := rfl
@[simp, grind =] theorem VelDir.jy_negX : VelDir.jy .negX = 0 := rfl
@[simp, grind =] theorem VelDir.jy_negY : VelDir.jy .negY = -1 := rfl
@[simp, grind =] theorem VelDir.opp_posX : VelDir.opp .posX = .negX := rfl
@[simp, grind =] theorem VelDir.opp_posY : VelDir.opp .posY = .negY := rfl
@[simp, grind =] theorem VelDir.opp_negX : VelDir.opp .negX = .posX := rfl
@[simp, grind =] theorem VelDir.opp_negY : VelDir.opp .negY = .posY := rfl
@[simp, grind =] theorem VelDir.opp_opp (d : VelDir) : d.opp.opp = d := by cases d <;> rfl
@[simp, grind =] theorem VelDir.ix_opp (d : VelDir) : d.opp.ix = -d.ix := by cases d <;> rfl
@[simp, grind =] theorem VelDir.jy_opp (d : VelDir) : d.opp.jy = -d.jy := by cases d <;> rfl

theorem VelDir.ix_sq_add_jy_sq (d : VelDir) : d.ix ^ 2 + d.jy ^ 2 = 1 := by
  cases d <;> norm_num

theorem VelDir.ix_mul_jy (d : VelDir) : d.ix * d.jy = 0 := by cases d <;> norm_num
theorem sum_velDir_one : ∑ _d : VelDir, (1 : ℝ) = 4 := by rw [sum_velDir]; norm_num
theorem sum_velDir_ix : ∑ d : VelDir, (d.ix : ℝ) = 0 := by rw [sum_velDir]; norm_num
theorem sum_velDir_jy : ∑ d : VelDir, (d.jy : ℝ) = 0 := by rw [sum_velDir]; norm_num
theorem sum_velDir_ix_sq : ∑ d : VelDir, (d.ix : ℝ) ^ 2 = 2 := by rw [sum_velDir]; norm_num
theorem sum_velDir_jy_sq : ∑ d : VelDir, (d.jy : ℝ) ^ 2 = 2 := by rw [sum_velDir]; norm_num
theorem sum_velDir_ix_mul_jy : ∑ d : VelDir, (d.ix : ℝ) * (d.jy : ℝ) = 0 := by
  rw [sum_velDir]; norm_num
theorem sum_velDir_two_ix_sq_sub_one : ∑ d : VelDir, (2 * (d.ix : ℝ) ^ 2 - 1) = 0 := by
  rw [sum_velDir]; norm_num
theorem sum_velDir_two_jy_sq_sub_one : ∑ d : VelDir, (2 * (d.jy : ℝ) ^ 2 - 1) = 0 := by
  rw [sum_velDir]; norm_num

/-- D2Q4 velocity index set `\mathcal{V} = {(1, 0), (0, 1), (-1, 0), (0, -1)} ⊂ ℤ²`. -/
def velIndexSet : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}

theorem velIndexSet_def : velIndexSet = {(1, 0), (0, 1), (-1, 0), (0, -1)} := rfl

@[simp, grind =] theorem mem_velIndexSet_iff (v : ℤ × ℤ) :
    v ∈ velIndexSet ↔ v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, 0) ∨ v = (0, -1) := by
  simp [velIndexSet_def]

/-- Equivalence between `VelDir` and `velIndexSet`. -/
def velDirEquivIndex : VelDir ≃ velIndexSet where
  toFun d := ⟨(d.ix, d.jy), by cases d <;> simp⟩
  invFun v := if v.1 = (1, 0) then .posX else if v.1 = (0, 1) then .posY
    else if v.1 = (-1, 0) then .negX else .negY
  left_inv d := by cases d <;> simp
  right_inv v := by
    rcases v with ⟨v, hv⟩
    simp only [mem_velIndexSet_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp

@[simp, grind =] theorem velDirEquivIndex_apply (d : VelDir) :
    (velDirEquivIndex d : ℤ × ℤ) = (d.ix, d.jy) := rfl

/-- `velIndexSet` contains negative indices and therefore lies in `ℤ²` rather than `ℕ²`. -/
theorem velIndexSet_not_subset_nat : ∃ v ∈ velIndexSet, v.1 < 0 ∨ v.2 < 0 :=
  ⟨(-1, 0), by simp, Or.inl (by omega)⟩

end VelocitySet

noncomputable section LatticeGrids

/-- Lattice propagation speed `c = Δx / Δt` (acoustic scaling). -/
def latticeSpeed (dx dt : ℝ) : ℝ := dx / dt

theorem latticeSpeed_def (dx dt : ℝ) : latticeSpeed dx dt = dx / dt := rfl

/-- Microscopic velocity vector `c_{ij} = c (i e_x + j e_y)`. -/
def microVel (c : ℝ) (d : VelDir) : EuclideanSpace ℝ (Fin 2) :=
  c • ((d.ix : ℝ) • dirSpaceX + (d.jy : ℝ) • dirSpaceY)

theorem microVel_def (c : ℝ) (d : VelDir) :
    microVel c d = c • ((d.ix : ℝ) • dirSpaceX + (d.jy : ℝ) • dirSpaceY) := rfl

@[simp, grind =] theorem microVel_apply (c : ℝ) (d : VelDir) (i : Fin 2) :
    microVel c d i = match i with | 0 => c * (d.ix : ℝ) | 1 => c * (d.jy : ℝ) := by
  fin_cases i <;> simp [microVel_def, dirSpaceX_apply, dirSpaceY_apply]

theorem microVel_opp (c : ℝ) (d : VelDir) : microVel c d.opp = -microVel c d := by
  ext i; fin_cases i <;> simp

theorem norm_microVel (c : ℝ) (d : VelDir) : ‖microVel c d‖ = |c| := by
  have hsq : ‖microVel c d‖ ^ 2 = c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, microVel_apply]
    cases d <;> norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- Spatial lattice node `x₀ + (k Δx) e_x + (l Δx) e_y`. -/
def latticeNode (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) (k l : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  x₀ + ((k : ℝ) * dx) • dirSpaceX + ((l : ℝ) * dx) • dirSpaceY

theorem latticeNode_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) (k l : ℤ) :
    latticeNode x₀ dx k l = x₀ + ((k : ℝ) * dx) • dirSpaceX + ((l : ℝ) * dx) • dirSpaceY := rfl

@[simp, grind =] theorem latticeNode_apply (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) (k l : ℤ)
    (i : Fin 2) : latticeNode x₀ dx k l i =
      match i with | 0 => x₀ 0 + (k : ℝ) * dx | 1 => x₀ 1 + (l : ℝ) * dx := by
  fin_cases i <;> simp [latticeNode_def, dirSpaceX_apply, dirSpaceY_apply]

/-- Spatial lattice set `\mathbb{G} = {x ∈ Ω | ∃ k l : ℤ, x = latticeNode x₀ dx k l}`. -/
def latticeGridSet (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ Ω | ∃ k l : ℤ, x = latticeNode x₀ dx k l}

theorem latticeGridSet_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    latticeGridSet x₀ dx Ω = {x ∈ Ω | ∃ k l : ℤ, x = latticeNode x₀ dx k l} := rfl

@[simp, grind =] theorem mem_latticeGridSet_iff (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ latticeGridSet x₀ dx Ω ↔ x ∈ Ω ∧ ∃ k l : ℤ, x = latticeNode x₀ dx k l := Iff.rfl

/-- Discrete time level `t_m = m Δt`. -/
def discreteTime (dt : ℝ) (m : ℕ) : ℝ := (m : ℝ) * dt

theorem discreteTime_def (dt : ℝ) (m : ℕ) : discreteTime dt m = (m : ℝ) * dt := rfl
@[simp, grind =] theorem discreteTime_zero (dt : ℝ) : discreteTime dt 0 = 0 := by
  simp [discreteTime_def]

/-- Discrete time grid `\mathbb{T} = {t ∈ (0, t_f) | ∃ m : ℕ, t = m Δt}`. -/
def timeGridSet (dt tf : ℝ) : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) tf | ∃ m : ℕ, t = (m : ℝ) * dt}

theorem timeGridSet_def (dt tf : ℝ) :
    timeGridSet dt tf = {t ∈ Set.Ioo (0 : ℝ) tf | ∃ m : ℕ, t = (m : ℝ) * dt} := rfl

@[simp, grind =] theorem mem_timeGridSet_iff (dt tf t : ℝ) :
    t ∈ timeGridSet dt tf ↔ t ∈ Set.Ioo (0 : ℝ) tf ∧ ∃ m : ℕ, t = (m : ℝ) * dt := Iff.rfl

theorem discreteTime_mem_timeGridSet_iff {dt tf : ℝ} (hdt : 0 < dt) (m : ℕ) :
    discreteTime dt m ∈ timeGridSet dt tf ↔ 0 < m ∧ (m : ℝ) * dt < tf := by
  rw [mem_timeGridSet_iff, discreteTime_def, Set.mem_Ioo, mul_pos_iff_of_pos_right hdt,
    Nat.cast_pos]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, m, rfl⟩⟩

/-- Canonical box lattice node indexed by `Fin Nx × Fin Ny`. -/
def boxGridPoint (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) {Nx Ny : ℕ}
    (p : Fin Nx × Fin Ny) : EuclideanSpace ℝ (Fin 2) :=
  x₀ + ((p.1 : ℝ) * dx) • dirSpaceX + ((p.2 : ℝ) * dx) • dirSpaceY

theorem boxGridPoint_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) {Nx Ny : ℕ}
    (p : Fin Nx × Fin Ny) :
    boxGridPoint x₀ dx p = x₀ + ((p.1 : ℝ) * dx) • dirSpaceX + ((p.2 : ℝ) * dx) • dirSpaceY :=
  rfl

@[simp, grind =] theorem boxGridPoint_apply (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) (i : Fin 2) : boxGridPoint x₀ dx p i =
      match i with | 0 => x₀ 0 + (p.1 : ℝ) * dx | 1 => x₀ 1 + (p.2 : ℝ) * dx := by
  fin_cases i <;> simp [boxGridPoint_def, dirSpaceX_apply, dirSpaceY_apply]

theorem boxGridPoint_eq_latticeNode (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) {Nx Ny : ℕ}
    (p : Fin Nx × Fin Ny) :
    boxGridPoint x₀ dx p = latticeNode x₀ dx (p.1 : ℤ) (p.2 : ℤ) := by
  ext i; fin_cases i <;> simp

/-- Open rectangular domain aligned with half-cell boundary offsets around an `Nx × Ny` grid. -/
def boxDomain (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) (Nx Ny : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  rectOpen (x₀ 0 - dx / 2) (x₀ 0 + ((Nx : ℝ) - 1 / 2) * dx)
    (x₀ 1 - dx / 2) (x₀ 1 + ((Ny : ℝ) - 1 / 2) * dx)

theorem boxDomain_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) (Nx Ny : ℕ) :
    boxDomain x₀ dx Nx Ny = rectOpen (x₀ 0 - dx / 2) (x₀ 0 + ((Nx : ℝ) - 1 / 2) * dx)
      (x₀ 1 - dx / 2) (x₀ 1 + ((Ny : ℝ) - 1 / 2) * dx) := rfl

@[simp, grind =] theorem mem_boxDomain_iff (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    (Nx Ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ boxDomain x₀ dx Nx Ny ↔
      x 0 ∈ Set.Ioo (x₀ 0 - dx / 2) (x₀ 0 + ((Nx : ℝ) - 1 / 2) * dx) ∧
      x 1 ∈ Set.Ioo (x₀ 1 - dx / 2) (x₀ 1 + ((Ny : ℝ) - 1 / 2) * dx) := by
  rw [boxDomain_def, mem_rectOpen_iff]

theorem boxGridPoint_mem_boxDomain {x₀ : EuclideanSpace ℝ (Fin 2)} {dx : ℝ} (hdx : 0 < dx)
    {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) : boxGridPoint x₀ dx p ∈ boxDomain x₀ dx Nx Ny := by
  have hx1 : ((p.1 : ℕ) : ℝ) + 1 ≤ Nx := by exact_mod_cast p.1.isLt
  have hy1 : ((p.2 : ℕ) : ℝ) + 1 ≤ Ny := by exact_mod_cast p.2.isLt
  rw [mem_boxDomain_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [boxGridPoint_apply] <;>
    nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1, Nat.cast_nonneg (α := ℝ) p.2.1]

theorem boxGridPoint_injective {x₀ : EuclideanSpace ℝ (Fin 2)} {dx : ℝ} (hdx : dx ≠ 0)
    (Nx Ny : ℕ) : Function.Injective (boxGridPoint x₀ dx (Nx := Nx) (Ny := Ny)) := by
  intro p q hpq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
  simp only [boxGridPoint_apply, add_right_inj, mul_eq_mul_right_iff, hdx, or_false,
    Nat.cast_inj, Fin.val_inj] at h0 h1
  exact Prod.ext h0 h1

theorem latticeGridSet_boxDomain_eq_range (x₀ : EuclideanSpace ℝ (Fin 2)) {dx : ℝ}
    (hdx : 0 < dx) (Nx Ny : ℕ) :
    latticeGridSet x₀ dx (boxDomain x₀ dx Nx Ny) =
      Set.range (boxGridPoint x₀ dx (Nx := Nx) (Ny := Ny)) := by
  ext x
  constructor
  · rintro ⟨hx_dom, k, l, rfl⟩
    rw [mem_boxDomain_iff] at hx_dom
    simp only [latticeNode_apply, Set.mem_Ioo] at hx_dom
    have hkl : ∀ {N : ℕ} {z : ℤ} {a : ℝ},
        a - dx / 2 < a + (z : ℝ) * dx → a + (z : ℝ) * dx < a + ((N : ℝ) - 1 / 2) * dx →
        0 ≤ z ∧ z.toNat < N := by
      intro N z a hlo hhi
      have h1' : -(1 / 2 : ℝ) < (z : ℝ) := lt_of_mul_lt_mul_right (by linarith) hdx.le
      have h2' : (z : ℝ) < (N : ℝ) - 1 / 2 := lt_of_mul_lt_mul_right (by linarith) hdx.le
      have hz0 : 0 ≤ z := by
        by_contra hneg
        have hzle_int : z ≤ -1 := by omega
        have hzle : (z : ℝ) ≤ -1 := by exact_mod_cast hzle_int
        linarith
      have hzn : z < N := by
        by_contra hge
        have hzge : (N : ℝ) ≤ (z : ℝ) := by exact_mod_cast not_lt.mp hge
        linarith
      exact ⟨hz0, by omega⟩
    obtain ⟨hk0, hkN⟩ := hkl hx_dom.1.1 hx_dom.1.2
    obtain ⟨hl0, hlN⟩ := hkl hx_dom.2.1 hx_dom.2.2
    refine ⟨(⟨k.toNat, hkN⟩, ⟨l.toNat, hlN⟩), ?_⟩
    rw [boxGridPoint_eq_latticeNode]
    congr 1 <;> exact Int.toNat_of_nonneg ‹_›
  · rintro ⟨p, rfl⟩
    exact ⟨boxGridPoint_mem_boxDomain hdx p, (p.1 : ℤ), (p.2 : ℤ),
      boxGridPoint_eq_latticeNode x₀ dx p⟩

end LatticeGrids

/-! ### 2. Vectorial BGK LBM, Moments, Equilibrium, and Initialization -/

noncomputable section CollisionAndInit

/-- Discrete primary solution vector `U^{num} = ∑_d f_d + (Δt / 2) B`. -/
def numState (dt : ℝ) (B : EuclideanSpace ℝ (Fin 5))
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  (∑ d : VelDir, f d) + (dt / 2) • B

theorem numState_def (dt : ℝ) (B : EuclideanSpace ℝ (Fin 5))
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) :
    numState dt B f = (∑ d : VelDir, f d) + (dt / 2) • B := rfl

@[simp, grind =] theorem numState_apply (dt : ℝ) (B : EuclideanSpace ℝ (Fin 5))
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    numState dt B f k = (f .posX k + f .posY k + f .negX k + f .negY k) + (dt / 2) * B k := by
  simp [numState_def, sum_velDir]

theorem numState_add (dt : ℝ) (B₁ B₂ : EuclideanSpace ℝ (Fin 5))
    (f₁ f₂ : VelDir → EuclideanSpace ℝ (Fin 5)) :
    numState dt (B₁ + B₂) (fun d ↦ f₁ d + f₂ d) = numState dt B₁ f₁ + numState dt B₂ f₂ := by
  ext k; simp; ring

theorem numState_smul (dt a : ℝ) (B : EuclideanSpace ℝ (Fin 5))
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) :
    numState dt (a • B) (fun d ↦ a • f d) = a • numState dt B f := by
  ext k; simp; ring

@[simp] theorem numState_zero_zero (dt : ℝ) : numState dt 0 0 = 0 := by ext k; simp

/-- D2Q4⁵ equilibrium population `f_{ij}^{eq} = (1 / 4) [U + (2 / c)(i Φ_x(U) + j Φ_y(U))]`. -/
def equilPop (cK cMu c : ℝ) (U : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    EuclideanSpace ℝ (Fin 5) :=
  (1 / 4 : ℝ) • (U + (2 / c) • ((d.ix : ℝ) • fluxX cK cMu U + (d.jy : ℝ) • fluxY cK cMu U))

theorem equilPop_def (cK cMu c : ℝ) (U : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    equilPop cK cMu c U d = (1 / 4 : ℝ) •
      (U + (2 / c) • ((d.ix : ℝ) • fluxX cK cMu U + (d.jy : ℝ) • fluxY cK cMu U)) := rfl

@[simp, grind =] theorem equilPop_apply (cK cMu c : ℝ) (U : EuclideanSpace ℝ (Fin 5))
    (d : VelDir) (k : Fin 5) : equilPop cK cMu c U d k = (1 / 4 : ℝ) *
      (U k + (2 / c) * ((d.ix : ℝ) * fluxX cK cMu U k + (d.jy : ℝ) * fluxY cK cMu U k)) := rfl

private lemma fluxX_add (cK cMu : ℝ) (U V : EuclideanSpace ℝ (Fin 5)) :
    fluxX cK cMu (U + V) = fluxX cK cMu U + fluxX cK cMu V := by
  ext k; fin_cases k <;> simp <;> ring

private lemma fluxY_add (cK cMu : ℝ) (U V : EuclideanSpace ℝ (Fin 5)) :
    fluxY cK cMu (U + V) = fluxY cK cMu U + fluxY cK cMu V := by
  ext k; fin_cases k <;> simp <;> ring

private lemma fluxX_smul (cK cMu a : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxX cK cMu (a • U) = a • fluxX cK cMu U := by
  ext k; fin_cases k <;> simp <;> ring

private lemma fluxY_smul (cK cMu a : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    fluxY cK cMu (a • U) = a • fluxY cK cMu U := by
  ext k; fin_cases k <;> simp <;> ring

theorem equilPop_add (cK cMu c : ℝ) (U V : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    equilPop cK cMu c (U + V) d = equilPop cK cMu c U d + equilPop cK cMu c V d := by
  ext k; simp only [equilPop_apply, PiLp.add_apply, fluxX_add, fluxY_add]; ring

theorem equilPop_smul (cK cMu c a : ℝ) (U : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    equilPop cK cMu c (a • U) d = a • equilPop cK cMu c U d := by
  ext k; simp only [equilPop_apply, PiLp.smul_apply, smul_eq_mul, fluxX_smul, fluxY_smul]; ring

theorem sum_equilPop (cK cMu c : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    ∑ d : VelDir, equilPop cK cMu c U d = U := by
  ext k; rw [sum_velDir]
  simp only [PiLp.add_apply, equilPop_apply, VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX,
    VelDir.ix_negY, VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY]
  norm_num; ring

/-- Moment identities (zeroth, `x`-flux, `y`-flux, and vanishing second-order difference) satisfied
by `equilPop`. -/
theorem equilPop_moments (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0) (U : EuclideanSpace ℝ (Fin 5)) :
    (∑ d : VelDir, equilPop cK cMu c U d = U) ∧
    (∑ d : VelDir, (c * (d.ix : ℝ)) • equilPop cK cMu c U d = fluxX cK cMu U) ∧
    (∑ d : VelDir, (c * (d.jy : ℝ)) • equilPop cK cMu c U d = fluxY cK cMu U) ∧
    (∑ d : VelDir, (c ^ 2 * ((d.ix : ℝ) ^ 2 - (d.jy : ℝ) ^ 2)) • equilPop cK cMu c U d = 0) := by
  refine ⟨sum_equilPop cK cMu c U, ?_, ?_, ?_⟩ <;>
  · ext k; rw [sum_velDir]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, equilPop_apply,
      VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY, VelDir.jy_posX,
      VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY]
    field_simp; ring

/-- Uniqueness characterization of `equilPop` via its four discrete velocity moments. -/
theorem eq_equilPop_iff_moments (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (U : EuclideanSpace ℝ (Fin 5)) (feq : VelDir → EuclideanSpace ℝ (Fin 5)) :
    feq = equilPop cK cMu c U ↔
      (∑ d : VelDir, feq d = U) ∧
      (∑ d : VelDir, (c * (d.ix : ℝ)) • feq d = fluxX cK cMu U) ∧
      (∑ d : VelDir, (c * (d.jy : ℝ)) • feq d = fluxY cK cMu U) ∧
      (∑ d : VelDir, (c ^ 2 * ((d.ix : ℝ) ^ 2 - (d.jy : ℝ) ^ 2)) • feq d = 0) := by
  constructor
  · rintro rfl; exact equilPop_moments cK cMu hc U
  · rintro ⟨h0, hx, hy, h2⟩; funext d; ext k
    have h0k := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) h0
    have hxk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) hx
    have hyk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) hy
    have h2k := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) h2
    rw [sum_velDir] at h0k hxk hyk h2k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, VelDir.ix_posX,
      VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY, VelDir.jy_posX, VelDir.jy_posY,
      VelDir.jy_negX, VelDir.jy_negY, Int.cast_one, Int.cast_zero, Int.cast_neg] at h0k hxk hyk h2k
    have hdiff_x : c * (feq .posX k - feq .negX k) = fluxX cK cMu U k := by linarith
    have hdiff_y : c * (feq .posY k - feq .negY k) = fluxY cK cMu U k := by linarith
    have hbal : (feq .posX k + feq .negX k) - (feq .posY k + feq .negY k) = 0 := by
      have hmul : c ^ 2 * ((feq .posX k + feq .negX k) - (feq .posY k + feq .negY k)) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hc)
    have hc0k : c * feq .posX k + c * feq .posY k + c * feq .negX k + c * feq .negY k =
        c * U k := by linear_combination c * h0k
    have hcbal : c * feq .posX k + c * feq .negX k - (c * feq .posY k + c * feq .negY k) = 0 := by
      linear_combination c * hbal
    have heq : ∀ d', c * equilPop cK cMu c U d' k =
        (1 / 4 : ℝ) * (c * U k + 2 * ((d'.ix : ℝ) * fluxX cK cMu U k +
          (d'.jy : ℝ) * fluxY cK cMu U k)) := fun d' ↦ by
      rw [equilPop_apply]; ring_nf; rw [show c * c⁻¹ = 1 by field_simp]; ring
    apply mul_left_cancel₀ hc
    rw [heq d]
    cases d <;> simp only [VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
      VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one, Int.cast_zero,
      Int.cast_neg] <;> linarith

/-- General vectorial BGK collision operator with forcing weights `W`. -/
def bgkCollision (ω dt : ℝ) (W : VelDir → ℝ) (feq f : VelDir → EuclideanSpace ℝ (Fin 5))
    (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir) : EuclideanSpace ℝ (Fin 5) :=
  ω • feq d + (1 - ω) • f d + (dt * (2 - ω) * W d) • B

theorem bgkCollision_def (ω dt : ℝ) (W : VelDir → ℝ) (feq f : VelDir → EuclideanSpace ℝ (Fin 5))
    (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    bgkCollision ω dt W feq f B d = ω • feq d + (1 - ω) • f d + (dt * (2 - ω) * W d) • B := rfl

@[simp, grind =] theorem bgkCollision_apply (ω dt : ℝ) (W : VelDir → ℝ)
    (feq f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir)
    (k : Fin 5) : bgkCollision ω dt W feq f B d k =
      ω * feq d k + (1 - ω) * f d k + dt * (2 - ω) * W d * B k := rfl

/-- Elastodynamic vectorial BGK collision operator using `equilPop` and `numState`. -/
def elastoCollision (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    EuclideanSpace ℝ (Fin 5) :=
  bgkCollision ω dt W (equilPop cK cMu c (numState dt B f)) f B d

theorem elastoCollision_def (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    elastoCollision cK cMu c ω dt W f B d =
      bgkCollision ω dt W (equilPop cK cMu c (numState dt B f)) f B d := rfl

@[simp, grind =] theorem elastoCollision_apply (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir)
    (k : Fin 5) : elastoCollision cK cMu c ω dt W f B d k =
      ω * equilPop cK cMu c (numState dt B f) d k + (1 - ω) * f d k +
        dt * (2 - ω) * W d * B k := rfl

/-- At `ω = 2`, the forcing weights `W` cancel from `elastoCollision`. -/
theorem elastoCollision_two (cK cMu c dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    elastoCollision cK cMu c 2 dt W f B d =
      (2 : ℝ) • equilPop cK cMu c (numState dt B f) d - f d := by
  ext k; simp; ring

/-- Total post-collision moment conservation at `ω = 2`: `∑_d f^*_d = ∑_d f_d + Δt B`. -/
theorem sum_elastoCollision_two (cK cMu c dt : ℝ) (W : VelDir → ℝ)
    (f : VelDir → EuclideanSpace ℝ (Fin 5)) (B : EuclideanSpace ℝ (Fin 5)) :
    (∑ d : VelDir, elastoCollision cK cMu c 2 dt W f B d) = (∑ d : VelDir, f d) + dt • B := by
  simp only [elastoCollision_two, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_equilPop,
    numState_def]
  ext k; simp; ring

/-- One lattice Boltzmann collision-streaming step at spacetime point `(x, t)` and direction `d`. -/
def IsLBEAtStep (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (d : VelDir) : Prop :=
  f (x + dt • microVel c d, t + dt) d = elastoCollision cK cMu c ω dt W (f (x, t)) (B (x, t)) d

theorem isLBEAtStep_iff (cK cMu c ω dt : ℝ) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (d : VelDir) :
    IsLBEAtStep cK cMu c ω dt W B f x t d ↔
      f (x + dt • microVel c d, t + dt) d =
        elastoCollision cK cMu c ω dt W (f (x, t)) (B (x, t)) d := Iff.rfl

theorem isLBEAtStep_two_iff (cK cMu c dt : ℝ) (W : VelDir → ℝ)
    (B : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 5))
    (f : EuclideanSpace ℝ (Fin 2) × ℝ → VelDir → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (d : VelDir) :
    IsLBEAtStep cK cMu c 2 dt W B f x t d ↔
      f (x + dt • microVel c d, t + dt) d =
        (2 : ℝ) • equilPop cK cMu c (numState dt (B (x, t)) (f (x, t))) d - f (x, t) d := by
  rw [isLBEAtStep_iff, elastoCollision_two]

/-- Second-order consistent initial population formula for the vectorial LBM. -/
def initPop (cK cMu c dt : ℝ) (U₀ dUx dUy B₀ : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    EuclideanSpace ℝ (Fin 5) :=
  equilPop cK cMu c U₀ d - (dt / 8 : ℝ) •
    ((B₀ + (2 / c) • ((d.ix : ℝ) • fluxX cK cMu B₀ + (d.jy : ℝ) • fluxY cK cMu B₀)) +
      c • ((d.ix : ℝ) • dUx + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) • fluxX cK cMu dUx -
        (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxX cK cMu dUx) +
          (d.jy : ℝ) • fluxY cK cMu (fluxX cK cMu dUx))) +
      c • ((d.jy : ℝ) • dUy + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) • fluxY cK cMu dUy -
        (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxY cK cMu dUy) +
          (d.jy : ℝ) • fluxY cK cMu (fluxY cK cMu dUy))))

theorem initPop_def (cK cMu c dt : ℝ) (U₀ dUx dUy B₀ : EuclideanSpace ℝ (Fin 5)) (d : VelDir) :
    initPop cK cMu c dt U₀ dUx dUy B₀ d = equilPop cK cMu c U₀ d - (dt / 8 : ℝ) •
      ((B₀ + (2 / c) • ((d.ix : ℝ) • fluxX cK cMu B₀ + (d.jy : ℝ) • fluxY cK cMu B₀)) +
        c • ((d.ix : ℝ) • dUx + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) • fluxX cK cMu dUx -
          (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxX cK cMu dUx) +
            (d.jy : ℝ) • fluxY cK cMu (fluxX cK cMu dUx))) +
        c • ((d.jy : ℝ) • dUy + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) • fluxY cK cMu dUy -
          (2 / c ^ 2) • ((d.ix : ℝ) • fluxX cK cMu (fluxY cK cMu dUy) +
            (d.jy : ℝ) • fluxY cK cMu (fluxY cK cMu dUy)))) := rfl

@[simp, grind =] theorem initPop_apply (cK cMu c dt : ℝ)
    (U₀ dUx dUy B₀ : EuclideanSpace ℝ (Fin 5)) (d : VelDir) (k : Fin 5) :
    initPop cK cMu c dt U₀ dUx dUy B₀ d k = equilPop cK cMu c U₀ d k - (dt / 8 : ℝ) *
      ((B₀ k + (2 / c) * ((d.ix : ℝ) * fluxX cK cMu B₀ k + (d.jy : ℝ) * fluxY cK cMu B₀ k)) +
        c * ((d.ix : ℝ) * dUx k + ((2 * (d.ix : ℝ) ^ 2 - 1) / c) * fluxX cK cMu dUx k -
          (2 / c ^ 2) * ((d.ix : ℝ) * fluxX cK cMu (fluxX cK cMu dUx) k +
            (d.jy : ℝ) * fluxY cK cMu (fluxX cK cMu dUx) k)) +
        c * ((d.jy : ℝ) * dUy k + ((2 * (d.jy : ℝ) ^ 2 - 1) / c) * fluxY cK cMu dUy k -
          (2 / c ^ 2) * ((d.ix : ℝ) * fluxX cK cMu (fluxY cK cMu dUy) k +
            (d.jy : ℝ) * fluxY cK cMu (fluxY cK cMu dUy) k))) := rfl

theorem sum_initPop (cK cMu c dt : ℝ) (U₀ dUx dUy B₀ : EuclideanSpace ℝ (Fin 5)) :
    (∑ d : VelDir, initPop cK cMu c dt U₀ dUx dUy B₀ d) = U₀ - (dt / 2) • B₀ := by
  ext k; rw [sum_velDir]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, initPop_apply,
    equilPop_apply, VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
    VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one, Int.cast_zero,
    Int.cast_neg]
  norm_num; ring

theorem numState_initPop (cK cMu c dt : ℝ) (U₀ dUx dUy B₀ : EuclideanSpace ℝ (Fin 5)) :
    numState dt B₀ (initPop cK cMu c dt U₀ dUx dUy B₀) = U₀ := by
  rw [numState_def, sum_initPop, sub_add_cancel]

/-- Spatial initial population field constructed from continuum initial data `(u₀, v₀, B₀)`. -/
def spatialInitPop (cK cMu c dt : ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) (d : VelDir) : EuclideanSpace ℝ (Fin 5) :=
  let U₀ := hyperbolicInit cK cMu u₀ v₀
  initPop cK cMu c dt (U₀ x) (spatialX U₀ x) (spatialY U₀ x) (B₀ x) d

theorem spatialInitPop_def (cK cMu c dt : ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) (d : VelDir) :
    spatialInitPop cK cMu c dt u₀ v₀ B₀ x d =
      let U₀ := hyperbolicInit cK cMu u₀ v₀
      initPop cK cMu c dt (U₀ x) (spatialX U₀ x) (spatialY U₀ x) (B₀ x) d := rfl

theorem numState_spatialInitPop (cK cMu c dt : ℝ)
    (u₀ v₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
    (x : EuclideanSpace ℝ (Fin 2)) :
    numState dt (B₀ x) (spatialInitPop cK cMu c dt u₀ v₀ B₀ x) =
      hyperbolicInit cK cMu u₀ v₀ x :=
  numState_initPop cK cMu c dt _ _ _ (B₀ x)

end CollisionAndInit

/-! ### 3. Boundary Sets, Wall Distance, Box Bijections, and Dirichlet Formulation -/

section BoxBoundaries

/-- Computable single-step streaming target on an `Nx × Ny` grid. -/
def inBoxStep (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) (d : VelDir) : Option (Fin Nx × Fin Ny) :=
  match d with
  | .posX => if h : p.1.1 + 1 < Nx then some (⟨p.1.1 + 1, h⟩, p.2) else none
  | .posY => if h : p.2.1 + 1 < Ny then some (p.1, ⟨p.2.1 + 1, h⟩) else none
  | .negX => if h : 0 < p.1.1 then some (⟨p.1.1 - 1, by omega⟩, p.2) else none
  | .negY => if h : 0 < p.2.1 then some (p.1, ⟨p.2.1 - 1, by omega⟩) else none

@[simp, grind =] theorem inBoxStep_posX (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) :
    inBoxStep Nx Ny p .posX =
      if h : p.1.1 + 1 < Nx then some (⟨p.1.1 + 1, h⟩, p.2) else none := rfl
@[simp, grind =] theorem inBoxStep_posY (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) :
    inBoxStep Nx Ny p .posY =
      if h : p.2.1 + 1 < Ny then some (p.1, ⟨p.2.1 + 1, h⟩) else none := rfl
@[simp, grind =] theorem inBoxStep_negX (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) :
    inBoxStep Nx Ny p .negX =
      if h : 0 < p.1.1 then some (⟨p.1.1 - 1, by omega⟩, p.2) else none := rfl
@[simp, grind =] theorem inBoxStep_negY (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) :
    inBoxStep Nx Ny p .negY =
      if h : 0 < p.2.1 then some (p.1, ⟨p.2.1 - 1, by omega⟩) else none := rfl

/-- Predicate that `d` is a missing incoming direction at box node `p` (`d ∈ \mathcal{D}_p`). -/
def isIncomingBoundary (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) (d : VelDir) : Prop :=
  inBoxStep Nx Ny p d.opp = none

theorem isIncomingBoundary_def (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) (d : VelDir) :
    isIncomingBoundary Nx Ny p d = (inBoxStep Nx Ny p d.opp = none) := rfl

/-- Predicate that `d` is an outgoing boundary direction at box node `p` (`d ∈ -\mathcal{D}_p`). -/
def isOutgoingBoundary (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) (d : VelDir) : Prop :=
  inBoxStep Nx Ny p d = none

theorem isOutgoingBoundary_def (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) (d : VelDir) :
    isOutgoingBoundary Nx Ny p d = (inBoxStep Nx Ny p d = none) := rfl

instance (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) : DecidablePred (isIncomingBoundary Nx Ny p) :=
  fun d ↦ inferInstanceAs (Decidable (inBoxStep Nx Ny p d.opp = none))

instance (Nx Ny : ℕ) (p : Fin Nx × Fin Ny) : DecidablePred (isOutgoingBoundary Nx Ny p) :=
  fun d ↦ inferInstanceAs (Decidable (inBoxStep Nx Ny p d = none))

theorem isOutgoingBoundary_iff_isIncomingBoundary_opp (Nx Ny : ℕ) (p : Fin Nx × Fin Ny)
    (d : VelDir) : isOutgoingBoundary Nx Ny p d ↔ isIncomingBoundary Nx Ny p d.opp := by
  simp [isOutgoingBoundary_def, isIncomingBoundary_def]

private lemma inBoxStep_eq_some_iff (Nx Ny : ℕ) (p q : Fin Nx × Fin Ny) (d : VelDir) :
    inBoxStep Nx Ny p d = some q ↔ inBoxStep Nx Ny q d.opp = some p := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  cases d <;> simp only [inBoxStep_posX, inBoxStep_posY, inBoxStep_negX, inBoxStep_negY,
    VelDir.opp_posX, VelDir.opp_posY, VelDir.opp_negX, VelDir.opp_negY]
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all
    · constructor <;> intro h <;> cases h; simp_all; omega
    · simp
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all
    · constructor <;> intro h <;> cases h; simp_all; omega
    · simp
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all; omega
    · constructor <;> intro h <;> cases h; simp_all
    · simp
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]; omega
    · constructor <;> intro h <;> cases h; simp_all; omega
    · constructor <;> intro h <;> cases h; simp_all
    · simp

/-- Bijection `\chi` of interior streaming on an `Nx × Ny` grid. -/
def boxInteriorStreamEquiv (Nx Ny : ℕ) :
    {s : (Fin Nx × Fin Ny) × VelDir // ¬ isOutgoingBoundary Nx Ny s.1 s.2} ≃
      {t : (Fin Nx × Fin Ny) × VelDir // ¬ isIncomingBoundary Nx Ny t.1 t.2} where
  toFun s :=
    let q := (inBoxStep Nx Ny s.1.1 s.1.2).get (Option.isSome_iff_ne_none.mpr s.2)
    ⟨(q, s.1.2), by
      have hq : inBoxStep Nx Ny s.1.1 s.1.2 = some q := (Option.some_get _).symm
      rw [isIncomingBoundary_def, (inBoxStep_eq_some_iff Nx Ny s.1.1 q s.1.2).mp hq]
      simp⟩
  invFun t :=
    let p := (inBoxStep Nx Ny t.1.1 t.1.2.opp).get (Option.isSome_iff_ne_none.mpr t.2)
    ⟨(p, t.1.2), by
      have hp : inBoxStep Nx Ny t.1.1 t.1.2.opp = some p := (Option.some_get _).symm
      rw [isOutgoingBoundary_def, (inBoxStep_eq_some_iff Nx Ny p t.1.1 t.1.2).mpr hp]
      simp⟩
  left_inv s := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    have hq : inBoxStep Nx Ny s.1.1 s.1.2 =
        some ((inBoxStep Nx Ny s.1.1 s.1.2).get (Option.isSome_iff_ne_none.mpr s.2)) :=
      (Option.some_get _).symm
    have hp := (inBoxStep_eq_some_iff Nx Ny s.1.1 _ s.1.2).mp hq
    dsimp only; simp [hp]
  right_inv t := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    have hp : inBoxStep Nx Ny t.1.1 t.1.2.opp =
        some ((inBoxStep Nx Ny t.1.1 t.1.2.opp).get (Option.isSome_iff_ne_none.mpr t.2)) :=
      (Option.some_get _).symm
    have hq := (inBoxStep_eq_some_iff Nx Ny _ t.1.1 t.1.2).mpr hp
    dsimp only; simp [hq]

@[simp, grind =] theorem boxInteriorStreamEquiv_dir (Nx Ny : ℕ)
    (s : {s : (Fin Nx × Fin Ny) × VelDir // ¬ isOutgoingBoundary Nx Ny s.1 s.2}) :
    (boxInteriorStreamEquiv Nx Ny s).1.2 = s.1.2 := rfl

theorem boxInteriorStreamEquiv_step (Nx Ny : ℕ)
    (s : {s : (Fin Nx × Fin Ny) × VelDir // ¬ isOutgoingBoundary Nx Ny s.1 s.2}) :
    inBoxStep Nx Ny s.1.1 s.1.2 = some (boxInteriorStreamEquiv Nx Ny s).1.1 :=
  (Option.some_get _).symm

/-- Bijection `\psi` pairing outgoing and missing incoming directions at box boundary nodes. -/
def boxBoundaryReflectEquiv (Nx Ny : ℕ) :
    {s : (Fin Nx × Fin Ny) × VelDir // isOutgoingBoundary Nx Ny s.1 s.2} ≃
      {t : (Fin Nx × Fin Ny) × VelDir // isIncomingBoundary Nx Ny t.1 t.2} where
  toFun s := ⟨(s.1.1, s.1.2.opp), (isOutgoingBoundary_iff_isIncomingBoundary_opp _ _ _ _).mp s.2⟩
  invFun t := ⟨(t.1.1, t.1.2.opp), by
    simpa [isOutgoingBoundary_iff_isIncomingBoundary_opp] using t.2⟩
  left_inv s := by ext <;> simp
  right_inv t := by ext <;> simp

@[simp, grind =] theorem boxBoundaryReflectEquiv_apply (Nx Ny : ℕ)
    (s : {s : (Fin Nx × Fin Ny) × VelDir // isOutgoingBoundary Nx Ny s.1 s.2}) :
    (boxBoundaryReflectEquiv Nx Ny s).1 = (s.1.1, s.1.2.opp) := rfl

@[simp, grind =] theorem boxBoundaryReflectEquiv_symm_apply (Nx Ny : ℕ)
    (t : {t : (Fin Nx × Fin Ny) × VelDir // isIncomingBoundary Nx Ny t.1 t.2}) :
    ((boxBoundaryReflectEquiv Nx Ny).symm t).1 = (t.1.1, t.1.2.opp) := rfl

end BoxBoundaries

noncomputable section BoundaryFormulation

/-- Index set `\mathcal{D}_x` of missing incoming populations at `x`. -/
def missingIncoming (x₀ : EuclideanSpace ℝ (Fin 2)) (dx c dt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : Set VelDir :=
  {d : VelDir | x - dt • microVel c d ∉ latticeGridSet x₀ dx Ω}

theorem missingIncoming_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx c dt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    missingIncoming x₀ dx c dt Ω x =
      {d : VelDir | x - dt • microVel c d ∉ latticeGridSet x₀ dx Ω} := rfl

@[simp, grind =] theorem mem_missingIncoming_iff (x₀ : EuclideanSpace ℝ (Fin 2)) (dx c dt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) (d : VelDir) :
    d ∈ missingIncoming x₀ dx c dt Ω x ↔ x - dt • microVel c d ∉ latticeGridSet x₀ dx Ω :=
  Iff.rfl

/-- Boundary node set `\mathbb{B} ⊂ \mathbb{G}` having at least one missing incoming link. -/
def boundarySet (x₀ : EuclideanSpace ℝ (Fin 2)) (dx c dt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ latticeGridSet x₀ dx Ω | (missingIncoming x₀ dx c dt Ω x).Nonempty}

theorem boundarySet_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx c dt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    boundarySet x₀ dx c dt Ω =
      {x ∈ latticeGridSet x₀ dx Ω | (missingIncoming x₀ dx c dt Ω x).Nonempty} := rfl

@[simp, grind =] theorem mem_boundarySet_iff (x₀ : EuclideanSpace ℝ (Fin 2)) (dx c dt : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ boundarySet x₀ dx c dt Ω ↔
      x ∈ latticeGridSet x₀ dx Ω ∧ (missingIncoming x₀ dx c dt Ω x).Nonempty := Iff.rfl

/-- Negation `-S` of a direction set `S ⊂ \mathcal{V}`. -/
def negDirSet (S : Set VelDir) : Set VelDir := {d : VelDir | d.opp ∈ S}

theorem negDirSet_def (S : Set VelDir) : negDirSet S = {d : VelDir | d.opp ∈ S} := rfl

@[simp, grind =] theorem mem_negDirSet_iff (S : Set VelDir) (d : VelDir) :
    d ∈ negDirSet S ↔ d.opp ∈ S := Iff.rfl

@[simp] theorem negDirSet_empty : negDirSet ∅ = ∅ := rfl

@[simp] theorem negDirSet_negDirSet (S : Set VelDir) : negDirSet (negDirSet S) = S := by
  ext d; simp

/-- Normalized wall distance `q_{ij} = ‖x - x_b‖ / ‖Δt c_{ij}‖`. -/
def wallDist (x xb : EuclideanSpace ℝ (Fin 2)) (c dt : ℝ) (d : VelDir) : ℝ :=
  ‖x - xb‖ / ‖dt • microVel c d‖

theorem wallDist_def (x xb : EuclideanSpace ℝ (Fin 2)) (c dt : ℝ) (d : VelDir) :
    wallDist x xb c dt d = ‖x - xb‖ / ‖dt • microVel c d‖ := rfl

theorem wallDist_nonneg (x xb : EuclideanSpace ℝ (Fin 2)) (c dt : ℝ) (d : VelDir) :
    0 ≤ wallDist x xb c dt d :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem boxGridPoint_boxInteriorStreamEquiv (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) {Nx Ny : ℕ}
    (s : {s : (Fin Nx × Fin Ny) × VelDir // ¬ isOutgoingBoundary Nx Ny s.1 s.2}) :
    boxGridPoint x₀ dx (boxInteriorStreamEquiv Nx Ny s).1.1 =
      boxGridPoint x₀ dx s.1.1 + dt • microVel (latticeSpeed dx dt) s.1.2 := by
  have hstep := boxInteriorStreamEquiv_step Nx Ny s
  rcases s with ⟨⟨p, d⟩, hs⟩
  dsimp only at hstep ⊢
  cases d <;>
    simp only [inBoxStep_posX, inBoxStep_posY, inBoxStep_negX, inBoxStep_negY] at hstep <;>
  · split_ifs at hstep with h
    rw [← Option.some.inj hstep]
    ext i; fin_cases i <;>
    · simp only [boxGridPoint_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, microVel_apply,
        latticeSpeed_def, VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY,
        VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one,
        Int.cast_zero, Int.cast_neg]
      try rw [Nat.cast_sub (Nat.succ_le_of_lt h)]
      push_cast; field_simp; ring

private lemma isIncomingBoundary_cases {Nx Ny : ℕ} {p : Fin Nx × Fin Ny} {d : VelDir}
    (hin : isIncomingBoundary Nx Ny p d) :
    (d = .posX ∧ (p.1 : ℝ) = 0) ∨ (d = .negX ∧ ((p.1 : ℕ) : ℝ) + 1 = Nx) ∨
      (d = .posY ∧ (p.2 : ℝ) = 0) ∨ (d = .negY ∧ ((p.2 : ℕ) : ℝ) + 1 = Ny) := by
  rw [isIncomingBoundary_def] at hin
  cases d <;> simp only [VelDir.opp_posX, VelDir.opp_posY, VelDir.opp_negX, VelDir.opp_negY,
    inBoxStep_posX, inBoxStep_posY, inBoxStep_negX, inBoxStep_negY] at hin
  · split_ifs at hin with h; simp at hin
    exact Or.inl ⟨rfl, by exact_mod_cast Nat.eq_zero_of_not_pos h⟩
  · split_ifs at hin with h; simp at hin
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by exact_mod_cast Nat.eq_zero_of_not_pos h⟩))
  · split_ifs at hin with h; simp at hin
    exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast le_antisymm p.1.isLt (not_lt.mp h)⟩)
  · split_ifs at hin with h; simp at hin
    exact Or.inr (Or.inr (Or.inr ⟨rfl, by exact_mod_cast le_antisymm p.2.isLt (not_lt.mp h)⟩))

theorem boxGridPoint_sub_microVel_not_mem_boxDomain_iff (x₀ : EuclideanSpace ℝ (Fin 2))
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) (d : VelDir) :
    boxGridPoint x₀ dx p - dt • microVel (latticeSpeed dx dt) d ∉ boxDomain x₀ dx Nx Ny ↔
      isIncomingBoundary Nx Ny p d := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  have hmul : dt * (dx / dt) = dx := by field_simp
  have hp1 : ((p.1 : ℕ) : ℝ) + 1 ≤ Nx := by exact_mod_cast p.1.isLt
  have hp2 : ((p.2 : ℕ) : ℝ) + 1 ≤ Ny := by exact_mod_cast p.2.isLt
  rw [isIncomingBoundary_def, mem_boxDomain_iff]
  cases d <;> simp only [VelDir.opp_posX, VelDir.opp_posY, VelDir.opp_negX, VelDir.opp_negY,
    inBoxStep_posX, inBoxStep_posY, inBoxStep_negX, inBoxStep_negY, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, boxGridPoint_apply, microVel_apply, latticeSpeed_def,
    VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY, VelDir.jy_posX,
    VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one, Int.cast_zero, Int.cast_neg,
    mul_one, mul_zero, mul_neg, hmul, sub_zero, sub_neg_eq_add, Set.mem_Ioo]
  · split_ifs with h
    · have hge1 : (1 : ℝ) ≤ p.1.1 := by exact_mod_cast h
      simp only [iff_false, not_not]
      refine ⟨⟨by nlinarith, by nlinarith⟩,
        ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1], by nlinarith⟩⟩
    · simp only [iff_true]; intro ⟨hx0, _⟩
      have : (p.1 : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h
      nlinarith [hx0.1]
  · split_ifs with h
    · have hge1 : (1 : ℝ) ≤ p.2.1 := by exact_mod_cast h
      simp only [iff_false, not_not]
      refine ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1], by nlinarith⟩,
        ⟨by nlinarith, by nlinarith⟩⟩
    · simp only [iff_true]; intro ⟨_, hx1⟩
      have : (p.2 : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h
      nlinarith [hx1.1]
  · split_ifs with h
    · have hlt : (p.1.1 : ℝ) + 2 ≤ Nx := by exact_mod_cast h
      simp only [iff_false, not_not]
      refine ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1], by nlinarith⟩,
        ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1], by nlinarith⟩⟩
    · simp only [iff_true]; intro ⟨hx0, _⟩
      have hpeq : ((p.1 : ℕ) : ℝ) + 1 = Nx := by exact_mod_cast le_antisymm p.1.isLt (not_lt.mp h)
      nlinarith [hx0.2]
  · split_ifs with h
    · have hlt : (p.2.1 : ℝ) + 2 ≤ Ny := by exact_mod_cast h
      simp only [iff_false, not_not]
      refine ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1], by nlinarith⟩,
        ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1], by nlinarith⟩⟩
    · simp only [iff_true]; intro ⟨_, hx1⟩
      have hpeq : ((p.2 : ℕ) : ℝ) + 1 = Ny := by exact_mod_cast le_antisymm p.2.isLt (not_lt.mp h)
      nlinarith [hx1.2]

theorem mem_missingIncoming_boxDomain_iff (x₀ : EuclideanSpace ℝ (Fin 2))
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) (d : VelDir) :
    d ∈ missingIncoming x₀ dx (latticeSpeed dx dt) dt (boxDomain x₀ dx Nx Ny)
        (boxGridPoint x₀ dx p) ↔
      isIncomingBoundary Nx Ny p d := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [mem_missingIncoming_iff, ← boxGridPoint_sub_microVel_not_mem_boxDomain_iff x₀ hdx hdt p d,
    not_iff_not]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, (p.1 : ℤ) - d.ix, (p.2 : ℤ) - d.jy, ?_⟩⟩
  ext i; fin_cases i <;>
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, boxGridPoint_apply, microVel_apply,
      latticeSpeed_def, latticeNode_apply, Int.cast_sub, Int.cast_natCast]
    field_simp; ring

/-- Boundary intersection point `x_b` of the missing link `(p, d)` on `boxDomain`. -/
def boxBoundaryPoint (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) {Nx Ny : ℕ}
    (p : Fin Nx × Fin Ny) (d : VelDir) : EuclideanSpace ℝ (Fin 2) :=
  boxGridPoint x₀ dx p - (dx / 2) • ((d.ix : ℝ) • dirSpaceX + (d.jy : ℝ) • dirSpaceY)

theorem boxBoundaryPoint_def (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) {Nx Ny : ℕ}
    (p : Fin Nx × Fin Ny) (d : VelDir) :
    boxBoundaryPoint x₀ dx p d =
      boxGridPoint x₀ dx p - (dx / 2) • ((d.ix : ℝ) • dirSpaceX + (d.jy : ℝ) • dirSpaceY) := rfl

@[simp, grind =] theorem boxBoundaryPoint_apply (x₀ : EuclideanSpace ℝ (Fin 2)) (dx : ℝ)
    {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) (d : VelDir) (i : Fin 2) :
    boxBoundaryPoint x₀ dx p d i = match i with
      | 0 => x₀ 0 + (p.1 : ℝ) * dx - (dx / 2) * (d.ix : ℝ)
      | 1 => x₀ 1 + (p.2 : ℝ) * dx - (dx / 2) * (d.jy : ℝ) := by
  fin_cases i <;> simp [boxBoundaryPoint_def, dirSpaceX_apply, dirSpaceY_apply]

theorem boxBoundaryPoint_mem_frontier (x₀ : EuclideanSpace ℝ (Fin 2)) {dx : ℝ} (hdx : 0 < dx)
    {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) (d : VelDir) (hin : isIncomingBoundary Nx Ny p d) :
    boxBoundaryPoint x₀ dx p d ∈ frontier (boxDomain x₀ dx Nx Ny) := by
  have hp1 : ((p.1 : ℕ) : ℝ) + 1 ≤ Nx := by exact_mod_cast p.1.isLt
  have hp2 : ((p.2 : ℕ) : ℝ) + 1 ≤ Ny := by exact_mod_cast p.2.isLt
  have hcase := isIncomingBoundary_cases hin
  have hnout : boxBoundaryPoint x₀ dx p d ∉ boxDomain x₀ dx Nx Ny := by
    rw [mem_boxDomain_iff]
    intro ⟨hx0, hx1⟩
    rcases hcase with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
    · simp only [boxBoundaryPoint_apply, VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX,
        VelDir.ix_negY, VelDir.jy_posX, VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY,
        Int.cast_one, Int.cast_zero, Int.cast_neg, Set.mem_Ioo] at hx0 hx1
      nlinarith
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hint ↦ hnout (interior_subset hint)⟩
  let δ : ℝ := min (ε / 2) (dx / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_dx : δ ≤ dx / 4 := min_le_right _ _
  let u : EuclideanSpace ℝ (Fin 2) := (d.ix : ℝ) • dirSpaceX + (d.jy : ℝ) • dirSpaceY
  have hu0 : u 0 = (d.ix : ℝ) := by simp [u, dirSpaceX_apply, dirSpaceY_apply]
  have hu1 : u 1 = (d.jy : ℝ) := by simp [u, dirSpaceX_apply, dirSpaceY_apply]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, hu0, hu1, Real.norm_eq_abs, sq_abs]
      cases d <;> norm_num
    rw [← Real.sqrt_sq (norm_nonneg u), hsq, Real.sqrt_one]
  refine ⟨boxBoundaryPoint x₀ dx p d + δ • u, ?_, ?_⟩
  · rw [mem_boxDomain_iff]
    rcases hcase with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, boxBoundaryPoint_apply, hu0, hu1,
        VelDir.ix_posX, VelDir.ix_posY, VelDir.ix_negX, VelDir.ix_negY, VelDir.jy_posX,
        VelDir.jy_posY, VelDir.jy_negX, VelDir.jy_negY, Int.cast_one, Int.cast_zero, Int.cast_neg,
        Set.mem_Ioo]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1, Nat.cast_nonneg (α := ℝ) p.2.1]
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      hu_norm, mul_one]
    linarith

/-- Normalized wall distance `q_{ij}` equals `1 / 2` on `boxDomain`. -/
theorem boxGridPoint_wallDist_eq_half (x₀ : EuclideanSpace ℝ (Fin 2)) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) {Nx Ny : ℕ} (p : Fin Nx × Fin Ny) (d : VelDir)
    (_hin : isIncomingBoundary Nx Ny p d) :
    wallDist (boxGridPoint x₀ dx p) (boxBoundaryPoint x₀ dx p d) (latticeSpeed dx dt) dt d =
      1 / 2 := by
  have hdt0 : dt ≠ 0 := hdt.ne'
  rw [wallDist_def]
  have hdiff : boxGridPoint x₀ dx p - boxBoundaryPoint x₀ dx p d =
      (1 / 2 : ℝ) • (dt • microVel (latticeSpeed dx dt) d) := by
    ext i; fin_cases i <;>
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, boxGridPoint_apply,
        boxBoundaryPoint_apply, microVel_apply, latticeSpeed_def]
      field_simp; ring
  have hpos : 0 < ‖dt • microVel (latticeSpeed dx dt) d‖ := by
    rw [norm_smul, norm_microVel, latticeSpeed_def, Real.norm_of_nonneg hdt.le,
      abs_of_pos (div_pos hdx hdt)]
    field_simp; exact hdx
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  field_simp

/-- Reflection matrix `D = diag(-1, -1, 1, 1, 1)` for the Dirichlet boundary update. -/
def bcReflectMat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), -1, 1, 1, 1]

theorem bcReflectMat_def : bcReflectMat = Matrix.diagonal ![(-1 : ℝ), -1, 1, 1, 1] := rfl

@[simp, grind =] theorem bcReflectMat_apply (i j : Fin 5) :
    bcReflectMat i j = if i = j then (match i with | 0 => -1 | 1 => -1 | _ => 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bcReflectMat_def]

theorem isSymm_bcReflectMat : bcReflectMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bcReflectMat_mul_self : bcReflectMat * bcReflectMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem bcReflectMat_mul_fluxMatX_mul_bcReflectMat (cK cMu : ℝ) :
    bcReflectMat * fluxMatX cK cMu * bcReflectMat = -fluxMatX cK cMu := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem bcReflectMat_mul_fluxMatY_mul_bcReflectMat (cK cMu : ℝ) :
    bcReflectMat * fluxMatY cK cMu * bcReflectMat = -fluxMatY cK cMu := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Repaired Dirichlet boundary source vector `S_{ij}` with the `1 / c` factor on rows `2, 3, 4`. -/
def bcSourceVec (cK cMu c : ℝ) (d : VelDir) (duD : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with
    | 0 => (1 / 2 : ℝ) * duD 0
    | 1 => (1 / 2 : ℝ) * duD 1
    | 2 => (1 / c) * ((d.ix : ℝ) * cK * duD 0 + (d.jy : ℝ) * cK * duD 1)
    | 3 => (1 / c) * ((d.ix : ℝ) * cMu * duD 0 - (d.jy : ℝ) * cMu * duD 1)
    | 4 => (1 / c) * ((d.jy : ℝ) * cMu * duD 0 + (d.ix : ℝ) * cMu * duD 1)

theorem bcSourceVec_def (cK cMu c : ℝ) (d : VelDir) (duD : EuclideanSpace ℝ (Fin 2)) :
    bcSourceVec cK cMu c d duD = WithLp.toLp 2 fun k ↦ match k with
      | 0 => (1 / 2 : ℝ) * duD 0
      | 1 => (1 / 2 : ℝ) * duD 1
      | 2 => (1 / c) * ((d.ix : ℝ) * cK * duD 0 + (d.jy : ℝ) * cK * duD 1)
      | 3 => (1 / c) * ((d.ix : ℝ) * cMu * duD 0 - (d.jy : ℝ) * cMu * duD 1)
      | 4 => (1 / c) * ((d.jy : ℝ) * cMu * duD 0 + (d.ix : ℝ) * cMu * duD 1) := rfl

@[simp, grind =] theorem bcSourceVec_apply (cK cMu c : ℝ) (d : VelDir)
    (duD : EuclideanSpace ℝ (Fin 2)) (k : Fin 5) : bcSourceVec cK cMu c d duD k = match k with
      | 0 => (1 / 2 : ℝ) * duD 0
      | 1 => (1 / 2 : ℝ) * duD 1
      | 2 => (1 / c) * ((d.ix : ℝ) * cK * duD 0 + (d.jy : ℝ) * cK * duD 1)
      | 3 => (1 / c) * ((d.ix : ℝ) * cMu * duD 0 - (d.jy : ℝ) * cMu * duD 1)
      | 4 => (1 / c) * ((d.jy : ℝ) * cMu * duD 0 + (d.ix : ℝ) * cMu * duD 1) := rfl

/-- Literal printed Dirichlet boundary source vector without the `1 / c` factor on rows
`2, 3, 4`. -/
def bcSourceVecLiteral (cK cMu : ℝ) (d : VelDir) (duD : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun k ↦ match k with
    | 0 => (1 / 2 : ℝ) * duD 0
    | 1 => (1 / 2 : ℝ) * duD 1
    | 2 => (d.ix : ℝ) * cK * duD 0 + (d.jy : ℝ) * cK * duD 1
    | 3 => (d.ix : ℝ) * cMu * duD 0 - (d.jy : ℝ) * cMu * duD 1
    | 4 => (d.jy : ℝ) * cMu * duD 0 + (d.ix : ℝ) * cMu * duD 1

theorem bcSourceVecLiteral_def (cK cMu : ℝ) (d : VelDir) (duD : EuclideanSpace ℝ (Fin 2)) :
    bcSourceVecLiteral cK cMu d duD = WithLp.toLp 2 fun k ↦ match k with
      | 0 => (1 / 2 : ℝ) * duD 0
      | 1 => (1 / 2 : ℝ) * duD 1
      | 2 => (d.ix : ℝ) * cK * duD 0 + (d.jy : ℝ) * cK * duD 1
      | 3 => (d.ix : ℝ) * cMu * duD 0 - (d.jy : ℝ) * cMu * duD 1
      | 4 => (d.jy : ℝ) * cMu * duD 0 + (d.ix : ℝ) * cMu * duD 1 := rfl

@[simp, grind =] theorem bcSourceVecLiteral_apply (cK cMu : ℝ) (d : VelDir)
    (duD : EuclideanSpace ℝ (Fin 2)) (k : Fin 5) :
    bcSourceVecLiteral cK cMu d duD k = match k with
      | 0 => (1 / 2 : ℝ) * duD 0
      | 1 => (1 / 2 : ℝ) * duD 1
      | 2 => (d.ix : ℝ) * cK * duD 0 + (d.jy : ℝ) * cK * duD 1
      | 3 => (d.ix : ℝ) * cMu * duD 0 - (d.jy : ℝ) * cMu * duD 1
      | 4 => (d.jy : ℝ) * cMu * duD 0 + (d.ix : ℝ) * cMu * duD 1 := rfl

private lemma scaled_bc_apply (c : ℝ) (w : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    ((1 / 2 : ℝ) • projUMat - (1 / c) • projPhiMat).toEuclideanLin w k =
      match k with
      | 0 => (1 / 2 : ℝ) * w 0
      | 1 => (1 / 2 : ℝ) * w 1
      | 2 => -(1 / c) * w 2
      | 3 => -(1 / c) * w 3
      | 4 => -(1 / c) * w 4 := by
  fin_cases k <;>
  · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, projUMat_apply, projPhiMat_apply]
    norm_num

/-- Exact relation between `bcSourceVec` and `bcSourceMat` for outward normal `(-i, -j)`. -/
theorem bcSourceVec_eq_scaled_bcSourceMat (cK cMu c : ℝ) (d : VelDir)
    (duD : EuclideanSpace ℝ (Fin 2)) :
    bcSourceVec cK cMu c d duD =
      ((1 / 2 : ℝ) • projUMat - (1 / c) • projPhiMat).toEuclideanLin
        ((bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin duD) := by
  ext k
  rw [scaled_bc_apply]
  fin_cases k <;>
  · simp only [bcSourceVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, bcSourceMat_apply]
    ring

/-- Leading-order anti-bounce-back / bounce-back boundary condition equals the continuum mixed
Dirichlet condition `bcOperator U = S_{bc} ∂_t u_D` iff `bcSourceVec` includes the `1 / c` scaling.
-/
theorem equilPop_sub_bcReflectMat_eq_bcSourceVec_iff (cK cMu : ℝ) {c : ℝ} (hc : c ≠ 0)
    (d : VelDir) (U : EuclideanSpace ℝ (Fin 5)) (duD : EuclideanSpace ℝ (Fin 2)) :
    equilPop cK cMu c U d - bcReflectMat.toEuclideanLin (equilPop cK cMu c U d.opp) =
        bcSourceVec cK cMu c d duD ↔
      bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) U =
        (bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin duD := by
  have h_lhs :
      equilPop cK cMu c U d - bcReflectMat.toEuclideanLin (equilPop cK cMu c U d.opp) =
        ((1 / 2 : ℝ) • projUMat - (1 / c) • projPhiMat).toEuclideanLin
          (bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) U) := by
    ext k
    rw [scaled_bc_apply]
    fin_cases k <;>
    · simp only [PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, bcReflectMat_apply, equilPop_apply, fluxX_apply, fluxY_apply,
        bcOperator_apply, VelDir.ix_opp, VelDir.jy_opp, Int.cast_neg]
      norm_num; field_simp; ring
  rw [h_lhs, bcSourceVec_eq_scaled_bcSourceMat]
  constructor
  · intro h; ext k
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v k) h
    rw [scaled_bc_apply, scaled_bc_apply] at hk
    have hneg : -(1 / c) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hc)
    fin_cases k
    · dsimp at hk ⊢; linarith
    · dsimp at hk ⊢; linarith
    · exact mul_left_cancel₀ hneg hk
    · exact mul_left_cancel₀ hneg hk
    · exact mul_left_cancel₀ hneg hk
  · intro h; rw [h]

/-- Counterexample showing `bcSourceVecLiteral` fails leading-order consistency when `c ≠ 1`
(here `c = 4`, satisfying `2 √(c_K² + c_μ²) < c`). -/
theorem exists_bcSourceVecLiteral_ne_equilPop_diff :
    ∃ (cK cMu c : ℝ) (d : VelDir) (U : EuclideanSpace ℝ (Fin 5))
      (duD : EuclideanSpace ℝ (Fin 2)),
      0 < cK ∧ 0 < cMu ∧ 0 < c ∧ 2 * Real.sqrt (cK ^ 2 + cMu ^ 2) < c ∧
      bcOperator cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ)) U =
        (bcSourceMat cK cMu (-(d.ix : ℝ)) (-(d.jy : ℝ))).toEuclideanLin duD ∧
      equilPop cK cMu c U d - bcReflectMat.toEuclideanLin (equilPop cK cMu c U d.opp) ≠
        bcSourceVecLiteral cK cMu d duD := by
  let U : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 0, 0, 0]
  let duD : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨1, 1, 4, .posX, U, duD, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hlt : (2 * Real.sqrt (1 ^ 2 + 1 ^ 2)) ^ 2 < 4 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 ^ 2 + 1 ^ 2)]
  · ext k; fin_cases k <;>
    · simp [U, duD, bcOperator_apply, bcSourceMat_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  · intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h
    simp [U, duD, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h2
    norm_num at h2

end BoundaryFormulation

/-! ### 4. Postprocessing and Two-Stage Trapezoidal Displacement Accuracy -/

noncomputable section Postprocessing

/-- Numerical velocity approximation `v^{num} = V (U_0, U_1)`. -/
def vNum (V : ℝ) (U : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) := V • dispVel U

theorem vNum_def (V : ℝ) (U : EuclideanSpace ℝ (Fin 5)) : vNum V U = V • dispVel U := rfl

@[simp, grind =] theorem vNum_apply (V : ℝ) (U : EuclideanSpace ℝ (Fin 5)) (i : Fin 2) :
    vNum V U i = V * dispVel U i := rfl

theorem vNum_eq_toEuclideanLin (V : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    vNum V U = V • dispVelMat.toEuclideanLin U := by
  rw [vNum_def, dispVel_eq_toEuclideanLin]

/-- Numerical Cauchy stress approximation `\boldsymbol{\sigma}^{num}` in Voigt form. -/
def sigmaNum (V cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 3) :=
  V • stressOfHyperbolic cK cMu U

theorem sigmaNum_def (V cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5)) :
    sigmaNum V cK cMu U = V • stressOfHyperbolic cK cMu U := rfl

@[simp, grind =] theorem sigmaNum_apply (V cK cMu : ℝ) (U : EuclideanSpace ℝ (Fin 5))
    (i : Fin 3) : sigmaNum V cK cMu U i = V * stressOfHyperbolic cK cMu U i := rfl

theorem sigmaNum_one_hyperbolicOfDisp (cK cMu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    sigmaNum 1 cK cMu (hyperbolicOfDisp cK cMu u p) = cauchyStressVec cK cMu u p := by
  rw [sigmaNum_def, one_smul, stressOfHyperbolic_hyperbolicOfDisp]

/-- Streaming-stage displacement half-step `u^* = u^{num} + (Δt / 2) v^{num}`. -/
def twoStageUStar (dt : ℝ) (uNum vCurr : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  uNum + (dt / 2) • vCurr

theorem twoStageUStar_def (dt : ℝ) (uNum vCurr : EuclideanSpace ℝ (Fin 2)) :
    twoStageUStar dt uNum vCurr = uNum + (dt / 2) • vCurr := rfl

@[simp, grind =] theorem twoStageUStar_apply (dt : ℝ) (uNum vCurr : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : twoStageUStar dt uNum vCurr i = uNum i + (dt / 2) * vCurr i := rfl

/-- Collision-stage displacement half-step `u^{num} = u^* + (Δt / 2) v^{num}`. -/
def twoStageUNum (dt : ℝ) (uStar vCurr : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  uStar + (dt / 2) • vCurr

theorem twoStageUNum_def (dt : ℝ) (uStar vCurr : EuclideanSpace ℝ (Fin 2)) :
    twoStageUNum dt uStar vCurr = uStar + (dt / 2) • vCurr := rfl

@[simp, grind =] theorem twoStageUNum_apply (dt : ℝ) (uStar vCurr : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : twoStageUNum dt uStar vCurr i = uStar i + (dt / 2) * vCurr i := rfl

/-- Single-step trapezoidal displacement update `u_{k+1} = u_k + (Δt / 2)(v_k + v_{k+1})`. -/
def trapDispStep (dt : ℝ) (uPrev vPrev vCurr : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  uPrev + (dt / 2) • (vPrev + vCurr)

theorem trapDispStep_def (dt : ℝ) (uPrev vPrev vCurr : EuclideanSpace ℝ (Fin 2)) :
    trapDispStep dt uPrev vPrev vCurr = uPrev + (dt / 2) • (vPrev + vCurr) := rfl

@[simp, grind =] theorem trapDispStep_apply (dt : ℝ) (uPrev vPrev vCurr : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : trapDispStep dt uPrev vPrev vCurr i =
      uPrev i + (dt / 2) * (vPrev i + vCurr i) := rfl

/-- Composition of the streaming and collision displacement half-steps equals `trapDispStep`. -/
theorem twoStage_eq_trapDispStep (dt : ℝ) (uPrev vPrev vCurr : EuclideanSpace ℝ (Fin 2)) :
    twoStageUNum dt (twoStageUStar dt uPrev vPrev) vCurr =
      trapDispStep dt uPrev vPrev vCurr := by
  rw [twoStageUNum_def, twoStageUStar_def, trapDispStep_def, add_assoc, ← smul_add]

/-- Iterated trapezoidal displacement sequence from `u₀` and velocity sequence `vseq`. -/
def trapDispSeq (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => u₀
  | k + 1 => trapDispStep dt (trapDispSeq dt u₀ vseq k) (vseq k) (vseq (k + 1))

@[simp, grind =] theorem trapDispSeq_zero (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) : trapDispSeq dt u₀ vseq 0 = u₀ := rfl

@[simp, grind =] theorem trapDispSeq_succ (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) : trapDispSeq dt u₀ vseq (k + 1) =
      trapDispStep dt (trapDispSeq dt u₀ vseq k) (vseq k) (vseq (k + 1)) := rfl

/-- Two-stage `(u^{num}, u^*)` displacement update sequence. -/
def twoStageStateSeq (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (u₀, twoStageUStar dt u₀ (vseq 0))
  | k + 1 =>
    let uNext := twoStageUNum dt (twoStageStateSeq dt u₀ vseq k).2 (vseq (k + 1))
    (uNext, twoStageUStar dt uNext (vseq (k + 1)))

@[simp, grind =] theorem twoStageStateSeq_zero (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) :
    twoStageStateSeq dt u₀ vseq 0 = (u₀, twoStageUStar dt u₀ (vseq 0)) := rfl

@[simp, grind =] theorem twoStageStateSeq_succ (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    twoStageStateSeq dt u₀ vseq (k + 1) =
      let uNext := twoStageUNum dt (twoStageStateSeq dt u₀ vseq k).2 (vseq (k + 1))
      (uNext, twoStageUStar dt uNext (vseq (k + 1))) := rfl

theorem twoStageSeq_eq_trapDispSeq (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (twoStageStateSeq dt u₀ vseq k).1 = trapDispSeq dt u₀ vseq k ∧
      (twoStageStateSeq dt u₀ vseq k).2 =
        twoStageUStar dt (trapDispSeq dt u₀ vseq k) (vseq k) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : (twoStageStateSeq dt u₀ vseq (k + 1)).1 = trapDispSeq dt u₀ vseq (k + 1) := by
      simp only [twoStageStateSeq_succ, ih.2, twoStage_eq_trapDispStep, trapDispSeq_succ]
    refine ⟨h1, ?_⟩
    simp only [twoStageStateSeq_succ, ← h1]

theorem trapDispSeq_eq_u0_add_sum (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) (i : Fin 2) :
    trapDispSeq dt u₀ vseq m i =
      u₀ i + ∑ k ∈ Finset.range m, (dt / 2) * (vseq k i + vseq (k + 1) i) := by
  induction m with
  | zero => simp
  | succ k ih => rw [trapDispSeq_succ, trapDispStep_apply, ih, Finset.sum_range_succ, add_assoc]

private lemma trapDispSeq_eq_u0_add_sum_Ico (dt : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2))
    (vseq : ℕ → EuclideanSpace ℝ (Fin 2)) {m : ℕ} (hm : 0 < m) (i : Fin 2) :
    trapDispSeq dt u₀ vseq m i =
      u₀ i + dt * ((vseq 0 i + vseq m i) / 2 + ∑ k ∈ Finset.Ico 1 m, vseq k i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [trapDispSeq_eq_u0_add_sum]
  have hsplit : ∑ k ∈ Finset.range (n + 1), (dt / 2) * (vseq k i + vseq (k + 1) i) =
      (dt / 2) * ((∑ k ∈ Finset.range (n + 1), vseq k i) +
        ∑ k ∈ Finset.range (n + 1), vseq (k + 1) i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hshift : ∑ k ∈ Finset.range n, vseq (k + 1) i =
      ∑ k ∈ Finset.Ico 1 (n + 1), vseq k i := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
        Nat.succ_lt_succ (Finset.mem_range.mp hk)⟩
    · intro _ _ _ _ h; exact Nat.succ.inj h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hsplit, Finset.sum_range_succ' (fun k ↦ vseq k i) n,
    Finset.sum_range_succ (fun k ↦ vseq (k + 1) i) n, hshift]
  ring

/-- Exact bridge between `trapDispSeq` and `intervalIntegral.compositeTrapezoidal`. -/
theorem trapDispSeq_eq_u0_add_compositeTrapezoidal {T dt : ℝ} {m : ℕ} (hm : 0 < m)
    (hdt : dt = T / (m : ℝ)) (u₀ : EuclideanSpace ℝ (Fin 2))
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    trapDispSeq dt u₀ (fun k ↦ v ((k : ℝ) * dt)) m i =
      u₀ i + intervalIntegral.compositeTrapezoidal (fun t ↦ v t i) 0 T m := by
  rw [trapDispSeq_eq_u0_add_sum_Ico dt u₀ _ hm i,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico (fun t ↦ v t i) 0 T hm.ne',
    intervalIntegral.trapezoidalStep_def]
  have hstep : (T - 0) / (m : ℝ) = dt := by rw [sub_zero, hdt]
  have hnodes : ∀ k ∈ Finset.Ico 1 m,
      intervalIntegral.trapezoidalNode 0 T m k = (k : ℝ) * dt := fun k _ ↦ by
    rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, zero_add,
      sub_zero, hdt]
  rw [hstep, Nat.cast_zero, zero_mul, show (m : ℝ) * dt = T by rw [hdt]; field_simp [hm.ne']]
  congr 2
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [hnodes k hk]

/-- Componentwise `O(Δt²)` displacement accuracy bound combining composite trapezoidal quadrature
error and `O(Δt²)` velocity approximation error. -/
theorem norm_trapDispSeq_sub_le {T dt M Cᵥ : ℝ} {m : ℕ} (hT : 0 ≤ T) (hm : 0 < m)
    (hdt : dt = T / (m : ℝ)) {u v v' v'' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt v (v' s) s)
    (hv' : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt v' (v'' s) s)
    (hv'' : ∀ i : Fin 2, IntervalIntegrable (fun s ↦ v'' s i) volume 0 T)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin 2, |v'' s i| ≤ M)
    {vseq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hv_err : ∀ k ≤ m, ∀ i : Fin 2, |vseq k i - v ((k : ℝ) * dt) i| ≤ Cᵥ * dt ^ 2) :
    ∀ i : Fin 2, |trapDispSeq dt (u 0) vseq m i - u T i| ≤
      M * T ^ 3 / (12 * (m : ℝ) ^ 2) + Cᵥ * T * dt ^ 2 := by
  intro i
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdt_nn : 0 ≤ dt := hdt ▸ div_nonneg hT (Nat.cast_nonneg m)
  have hu_i : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun r ↦ u r i) (v s i) s := fun s hs ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hu s hs)
  have hv_i : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun r ↦ v r i) (v' s i) s := fun s hs ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hv s hs)
  have hv'_i : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun r ↦ v' r i) (v'' s i) s := fun s hs ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hv' s hs)
  have hv_cont : ContinuousOn (fun s ↦ v s i) (Set.uIcc (0 : ℝ) T) := fun s hs ↦
    (hv_i s (Set.uIcc_of_le hT ▸ hs)).continuousAt.continuousWithinAt
  have hftc : ∫ s in (0 : ℝ)..T, v s i = u T i - u 0 i :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hu_i s (Set.uIcc_of_le hT ▸ hs))
      hv_cont.intervalIntegrable
  have hquad : |trapDispSeq dt (u 0) (fun k ↦ v ((k : ℝ) * dt)) m i - u T i| ≤
      M * T ^ 3 / (12 * (m : ℝ) ^ 2) := by
    rw [trapDispSeq_eq_u0_add_compositeTrapezoidal hm hdt (u 0) v i]
    have hdiff : u 0 i + intervalIntegral.compositeTrapezoidal (fun t ↦ v t i) 0 T m - u T i =
        -((∫ s in (0 : ℝ)..T, v s i) -
          intervalIntegral.compositeTrapezoidal (fun t ↦ v t i) 0 T m) := by
      rw [hftc]; ring
    rw [hdiff, abs_neg]
    simpa only [sub_zero] using intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hT hm
      hv_i hv'_i (hv'' i) (fun s hs ↦ hM s hs i)
  have hvel : |trapDispSeq dt (u 0) vseq m i -
      trapDispSeq dt (u 0) (fun k ↦ v ((k : ℝ) * dt)) m i| ≤ Cᵥ * T * dt ^ 2 := by
    rw [trapDispSeq_eq_u0_add_sum, trapDispSeq_eq_u0_add_sum, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    have hpanel : ∀ k ∈ Finset.range m,
        |(dt / 2) * (vseq k i + vseq (k + 1) i) -
            (dt / 2) * (v ((k : ℝ) * dt) i + v (((k + 1 : ℕ) : ℝ) * dt) i)| ≤
          dt * (Cᵥ * dt ^ 2) := fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      have hdiff : (dt / 2) * (vseq k i + vseq (k + 1) i) -
          (dt / 2) * (v ((k : ℝ) * dt) i + v (((k + 1 : ℕ) : ℝ) * dt) i) =
          (dt / 2) * ((vseq k i - v ((k : ℝ) * dt) i) +
            (vseq (k + 1) i - v (((k + 1 : ℕ) : ℝ) * dt) i)) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hdt_nn zero_le_two)]
      calc (dt / 2) * |(vseq k i - v ((k : ℝ) * dt) i) +
              (vseq (k + 1) i - v (((k + 1 : ℕ) : ℝ) * dt) i)|
          ≤ (dt / 2) * (|vseq k i - v ((k : ℝ) * dt) i| +
              |vseq (k + 1) i - v (((k + 1 : ℕ) : ℝ) * dt) i|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (div_nonneg hdt_nn zero_le_two)
        _ ≤ (dt / 2) * (Cᵥ * dt ^ 2 + Cᵥ * dt ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add (hv_err k hkm.le i) (hv_err (k + 1) hkm i))
              (div_nonneg hdt_nn zero_le_two)
        _ = dt * (Cᵥ * dt ^ 2) := by ring
    calc |∑ k ∈ Finset.range m, ((dt / 2) * (vseq k i + vseq (k + 1) i) -
            (dt / 2) * (v ((k : ℝ) * dt) i + v (((k + 1 : ℕ) : ℝ) * dt) i))|
        ≤ ∑ k ∈ Finset.range m, |(dt / 2) * (vseq k i + vseq (k + 1) i) -
            (dt / 2) * (v ((k : ℝ) * dt) i + v (((k + 1 : ℕ) : ℝ) * dt) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, (dt * (Cᵥ * dt ^ 2)) := Finset.sum_le_sum hpanel
      _ = Cᵥ * T * dt ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdt]; field_simp
  calc |trapDispSeq dt (u 0) vseq m i - u T i|
      = |(trapDispSeq dt (u 0) vseq m i - trapDispSeq dt (u 0) (fun k ↦ v ((k : ℝ) * dt)) m i) +
          (trapDispSeq dt (u 0) (fun k ↦ v ((k : ℝ) * dt)) m i - u T i)| := by
        rw [sub_add_sub_cancel]
    _ ≤ |trapDispSeq dt (u 0) vseq m i - trapDispSeq dt (u 0) (fun k ↦ v ((k : ℝ) * dt)) m i| +
          |trapDispSeq dt (u 0) (fun k ↦ v ((k : ℝ) * dt)) m i - u T i| := abs_add_le _ _
    _ ≤ Cᵥ * T * dt ^ 2 + M * T ^ 3 / (12 * (m : ℝ) ^ 2) := add_le_add hvel hquad
    _ = M * T ^ 3 / (12 * (m : ℝ) ^ 2) + Cᵥ * T * dt ^ 2 := add_comm _ _

/-- Euclidean `L²` norm bound corresponding to `norm_trapDispSeq_sub_le`. -/
theorem euclideanNorm_trapDispSeq_sub_le {T dt M Cᵥ : ℝ} {m : ℕ} (hT : 0 ≤ T) (hm : 0 < m)
    (hdt : dt = T / (m : ℝ)) {u v v' v'' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt v (v' s) s)
    (hv' : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt v' (v'' s) s)
    (hv'' : ∀ i : Fin 2, IntervalIntegrable (fun s ↦ v'' s i) volume 0 T)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin 2, |v'' s i| ≤ M)
    {vseq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hv_err : ∀ k ≤ m, ∀ i : Fin 2, |vseq k i - v ((k : ℝ) * dt) i| ≤ Cᵥ * dt ^ 2) :
    ‖trapDispSeq dt (u 0) vseq m - u T‖ ≤
      Real.sqrt 2 * (M * T ^ 3 / (12 * (m : ℝ) ^ 2) + Cᵥ * T * dt ^ 2) := by
  have hcomp := norm_trapDispSeq_sub_le hT hm hdt hu hv hv' hv'' hM hv_err
  let B : ℝ := M * T ^ 3 / (12 * (m : ℝ) ^ 2) + Cᵥ * T * dt ^ 2
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hcomp 0)
  have hsq : ‖trapDispSeq dt (u 0) vseq m - u T‖ ^ 2 ≤ (Real.sqrt 2 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    have hbd : ∀ i : Fin 2, ‖(trapDispSeq dt (u 0) vseq m - u T) i‖ ^ 2 ≤ B ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact sq_le_sq' (by linarith [abs_nonneg (trapDispSeq dt (u 0) vseq m i - u T i), hcomp i])
        (hcomp i)
    linarith [hbd 0, hbd 1]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hB)]
  exact Real.sqrt_le_sqrt hsq

end Postprocessing

end Papers.arxiv_2408_01081.Elastodynamics

end
