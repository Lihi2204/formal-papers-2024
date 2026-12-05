module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_09311.MHDSystem
public import Papers.arxiv_2404_09311.MeshExamples
public import Papers.arxiv_2404_09311.SimplicialMesh

import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Order.Compact

/-!
# Nodal Artificial Viscosity, Residual Smoothing, and Runge–Kutta Time-Stepping for Ideal MHD

Formalization of the nonlinear nodal artificial viscosity stabilization, elliptic-smoothed PDE
residual projection, smoothness-weighted normalization, mass-matrix Runge–Kutta time integration,
CFL scaling, and boundary/divergence-cleaning step from Dao–Nazarov (`arXiv:2404.09311v1`,
2024-04-14), proved under standard Lean axioms:

1. **Semi-discrete viscous MHD Galerkin system and first-order nodal viscosity** (Section 3,
Section 3.1.1, Remark 3.1): `stateInner`, `mhdEvalOnCell`, `mhdViscousForm`,
   `SolvesViscousMHDGalerkin`, `localMaxWaveSpeed`, `mhdLocalMaxWaveSpeed`,
   `firstOrderNodalViscosity` (`SimplicialP1Mesh` and `ConformingLagrangeMesh`),
   `firstOrderNodalViscosity_uniformMesh_eq`, `firstOrderNodalViscosity_uniformMesh_laxFriedrichs`.
2. **Elliptic-smoothed residual projection and high-order residual viscosity** (Section 3.1.2,
   line 359, Remark 3.2):
   `smoothedResidualBilinear`, `SolvesSmoothedResidualProjection`, `smoothnessIndicator_mem_Icc`,
   `meshDomainVol`, `feDomainMean`, `feSupNorm`, `feMeanDevNorm`, `feMeanDevNorm_eq_sup_abs_sub`,
   `residualNormalization`, `mhdMaxScaledResidual`, `residualNodalViscosity`, and 1D advection
   residual scaling bounds on `uniformIntervalMesh` (`advection1D_scaledResidual_le`).
3. **Explicit Runge–Kutta mass-matrix time-stepping, CFL scaling, and stabilization step**
   (Sections 3.2 and 3.4):
   `IsMassRKStageSolution`, `existsUnique_isMassRKStageSolution`, `explicitRKStep`,
   `printedCflFormula_vs_inverseCflTimeStep`, `mhdCleanMagneticNodes`,
   `mhdCleanMagneticPreservePressure`, `mhdEnforceBoundaryNodes`.

## Source correspondence

* `mhd2.tex` (`arXiv:2404.09311v1`): Section 3, Section 3.1.1 (`\label{eq:Phi}`, Remark 3.1),
  Section 3.1.2 (line 359, Remark 3.2), Section 3.2 (line 451), and Section 3.4.

## Formalization Notes

In Section 3.2 equation `\label{eq:cfl}`, `τ_n = CFL * max_i λ_{max,i} Φ_i^{fine}` is printed
with units of inverse time rather than `τ_n = CFL / max_i (λ_{max,i} Φ_i^{fine})` of Appendix A
Remark A.1; see `printedCflFormula_vs_inverseCflTimeStep` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory FiniteElement
open scoped Matrix RealInnerProductSpace

noncomputable section

/-! ### 1. Semi-Discrete Viscous MHD Galerkin System and First-Order Nodal Viscosity -/

section FirstOrderViscosity

/-- Euclidean inner product of two conserved ideal-MHD state vectors `(ρ, m, E, B)`. -/
def stateInner {d : ℕ} (U V : State d) : ℝ := U.ρ * V.ρ + ⟪U.m, V.m⟫ + U.E * V.E + ⟪U.B, V.B⟫
theorem stateInner_def {d : ℕ} (U V : State d) :
    stateInner U V = U.ρ * V.ρ + ⟪U.m, V.m⟫ + U.E * V.E + ⟪U.B, V.B⟫ := by rfl
theorem stateInner_comm {d : ℕ} (U V : State d) : stateInner U V = stateInner V U := by
  rw [stateInner_def, stateInner_def, mul_comm U.ρ V.ρ, mul_comm U.E V.E,
    real_inner_comm U.m V.m, real_inner_comm U.B V.B]
theorem stateInner_self_nonneg {d : ℕ} (U : State d) : 0 ≤ stateInner U U := by
  rw [stateInner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg U.ρ, sq_nonneg U.E, sq_nonneg ‖U.m‖, sq_nonneg ‖U.B‖]

section MeshOperators

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

private lemma cellClosedInterior_measurableSet (M : SimplicialP1Mesh d κ ι) (K : κ) :
    MeasurableSet (M.cell K).closedInterior :=
  (M.cellClosedInterior_isCompact K).isClosed.measurableSet

/-- Cellwise piecewise-linear MHD state field on cell `K` from nodal states `U : ι → State d`. -/
def mhdEvalOnCell (M : SimplicialP1Mesh d κ ι) (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) : State d :=
  { ρ := M.evalOnCell K (fun j ↦ (U j).ρ) x
    m := WithLp.toLp 2 fun a ↦ M.evalOnCell K (fun j ↦ (U j).m a) x
    E := M.evalOnCell K (fun j ↦ (U j).E) x
    B := WithLp.toLp 2 fun a ↦ M.evalOnCell K (fun j ↦ (U j).B a) x }
@[simp, grind =] theorem mhdEvalOnCell_ρ (M : SimplicialP1Mesh d κ ι) (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mhdEvalOnCell M K U x).ρ = M.evalOnCell K (fun j ↦ (U j).ρ) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_m_apply (M : SimplicialP1Mesh d κ ι) (K : κ)
    (U : ι → State d) (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (mhdEvalOnCell M K U x).m a = M.evalOnCell K (fun j ↦ (U j).m a) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_E (M : SimplicialP1Mesh d κ ι) (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (mhdEvalOnCell M K U x).E = M.evalOnCell K (fun j ↦ (U j).E) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_B_apply (M : SimplicialP1Mesh d κ ι) (K : κ)
    (U : ι → State d) (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (mhdEvalOnCell M K U x).B a = M.evalOnCell K (fun j ↦ (U j).B a) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_vertex (M : SimplicialP1Mesh d κ ι) (K : κ)
    (U : ι → State d) (b : Fin (d + 1)) :
    mhdEvalOnCell M K U ((M.cell K).points b) = U (M.vert K b) := by ext <;> simp

/-- Componentwise Guermond–Nazarov viscous bilinear form `b(U_h, V_h)` for conserved MHD states. -/
def mhdViscousForm (M : SimplicialP1Mesh d κ ι) (ε : ι → ℝ) (U V : ι → State d) : ℝ :=
  M.viscousForm ε (fun j ↦ (U j).ρ) (fun j ↦ (V j).ρ) +
    (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (V j).m a)) +
    M.viscousForm ε (fun j ↦ (U j).E) (fun j ↦ (V j).E) +
    ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (V j).B a)
theorem mhdViscousForm_def (M : SimplicialP1Mesh d κ ι) (ε : ι → ℝ) (U V : ι → State d) :
    mhdViscousForm M ε U V = M.viscousForm ε (fun j ↦ (U j).ρ) (fun j ↦ (V j).ρ) +
      (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (V j).m a)) +
      M.viscousForm ε (fun j ↦ (U j).E) (fun j ↦ (V j).E) +
      ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (V j).B a) := by rfl

private theorem viscousForm_symm (M : SimplicialP1Mesh d κ ι) (ε u v : ι → ℝ) :
    M.viscousForm ε u v = M.viscousForm ε v u := by
  simp_rw [M.viscousForm_def, M.cellViscousForm_def]
  refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 1; ext x; rw [real_inner_comm]
private theorem viscousForm_self_nonneg (M : SimplicialP1Mesh d κ ι) {ε : ι → ℝ}
    (hε : ∀ j, 0 ≤ ε j) (u : ι → ℝ) : 0 ≤ M.viscousForm ε u u := by
  rw [M.viscousForm_def]; refine Finset.sum_nonneg fun K _ ↦ ?_; rw [M.cellViscousForm_def]
  refine setIntegral_nonneg (cellClosedInterior_measurableSet M K) fun x hx ↦ ?_
  rw [M.evalOnCell_apply, real_inner_self_eq_norm_sq]
  exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hε j) (M.cellShape_nonneg K j hx))
    (sq_nonneg _)

/-- Symmetry of the vector-valued MHD viscous bilinear form `b(U_h, V_h) = b(V_h, U_h)`. -/
theorem mhdViscousForm_symm (M : SimplicialP1Mesh d κ ι) (ε : ι → ℝ) (U V : ι → State d) :
    mhdViscousForm M ε U V = mhdViscousForm M ε V U := by
  have hm : (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (V j).m a)) =
      ∑ a : Fin d, M.viscousForm ε (fun j ↦ (V j).m a) (fun j ↦ (U j).m a) :=
    Finset.sum_congr rfl fun a _ ↦ viscousForm_symm M ε _ _
  have hB : (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (V j).B a)) =
      ∑ a : Fin d, M.viscousForm ε (fun j ↦ (V j).B a) (fun j ↦ (U j).B a) :=
    Finset.sum_congr rfl fun a _ ↦ viscousForm_symm M ε _ _
  rw [mhdViscousForm_def, mhdViscousForm_def, viscousForm_symm M ε _ (fun j ↦ (V j).ρ),
    viscousForm_symm M ε _ (fun j ↦ (V j).E), hm, hB]

/-- Coercive nonnegativity `0 ≤ b(U_h, U_h)` whenever all nodal viscosity values are nonnegative. -/
theorem mhdViscousForm_self_nonneg (M : SimplicialP1Mesh d κ ι) {ε : ι → ℝ} (hε : ∀ j, 0 ≤ ε j)
    (U : ι → State d) : 0 ≤ mhdViscousForm M ε U U := by
  rw [mhdViscousForm_def]
  have hm : 0 ≤ ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (U j).m a) :=
    Finset.sum_nonneg fun a _ ↦ viscousForm_self_nonneg M hε _
  have hB : 0 ≤ ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (U j).B a) :=
    Finset.sum_nonneg fun a _ ↦ viscousForm_self_nonneg M hε _
  linarith [viscousForm_self_nonneg M hε (fun j ↦ (U j).ρ),
    viscousForm_self_nonneg M hε (fun j ↦ (U j).E), hm, hB]

/-- Semi-discrete viscosity-regularized MHD Galerkin formulation on `[0, tHat]`. -/
def SolvesViscousMHDGalerkin (M : SimplicialP1Mesh d κ ι) (γ tHat : ℝ)
    (ε : ℝ → ι → ℝ) (U : ℝ → ι → State d) : Prop :=
  ∀ t ∈ Set.Icc 0 tHat, ∀ V : ι → State d,
    (∑ K : κ, ∫ x in (M.cell K).closedInterior,
      stateInner (timeDeriv (fun s y ↦ mhdEvalOnCell M K (U s) y) t x)
        (mhdEvalOnCell M K V x) ∂volume) +
    (∑ K : κ, ∫ x in (M.cell K).closedInterior,
      stateInner (divFlux γ (fun s y ↦ mhdEvalOnCell M K (U s) y) t x)
        (mhdEvalOnCell M K V x) ∂volume) + mhdViscousForm M (ε t) (U t) V = 0
@[simp, grind =] theorem solvesViscousMHDGalerkin_iff (M : SimplicialP1Mesh d κ ι) (γ tHat : ℝ)
    (ε : ℝ → ι → ℝ) (U : ℝ → ι → State d) :
    SolvesViscousMHDGalerkin M γ tHat ε U ↔ ∀ t ∈ Set.Icc 0 tHat, ∀ V : ι → State d,
      (∑ K : κ, ∫ x in (M.cell K).closedInterior,
        stateInner (timeDeriv (fun s y ↦ mhdEvalOnCell M K (U s) y) t x)
          (mhdEvalOnCell M K V x) ∂volume) +
      (∑ K : κ, ∫ x in (M.cell K).closedInterior,
        stateInner (divFlux γ (fun s y ↦ mhdEvalOnCell M K (U s) y) t x)
          (mhdEvalOnCell M K V x) ∂volume) + mhdViscousForm M (ε t) (U t) V = 0 := Iff.rfl

/-- Evaluation of `patchGradIndicator` when every neighbor shape function has gradient norm `g`. -/
theorem patchGradIndicator_eq_of_shapeGradNorm_eq (Mfine : SimplicialP1Mesh d κ ι) (i : ι) {g : ℝ}
    (hg : ∀ j ∈ Mfine.patchNeighbors i, Mfine.shapeGradNorm j = g) :
    patchGradIndicator Mfine i = g := by
  rw [patchGradIndicator_def]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j hj ↦ (hg j hj).le) ?_
  obtain ⟨j, hj⟩ := Mfine.patchNeighbors_nonempty i
  exact (hg j hj).symm.le.trans (Finset.le_sup' Mfine.shapeGradNorm hj)

/-- Local maximum wave speed over neighbor nodes `j ∈ I(S_i^{fine}) \ {i}`. -/
def localMaxWaveSpeed (Mfine : SimplicialP1Mesh d κ ι) (speed : ι → ℝ) (i : ι) : ℝ :=
  (Mfine.patchNeighbors i).sup' (Mfine.patchNeighbors_nonempty i) speed
theorem localMaxWaveSpeed_def (Mfine : SimplicialP1Mesh d κ ι) (speed : ι → ℝ) (i : ι) :
    localMaxWaveSpeed Mfine speed i =
      (Mfine.patchNeighbors i).sup' (Mfine.patchNeighbors_nonempty i) speed := by rfl
theorem speed_le_localMaxWaveSpeed (Mfine : SimplicialP1Mesh d κ ι) (speed : ι → ℝ) {i j : ι}
    (hj : j ∈ Mfine.patchNeighbors i) : speed j ≤ localMaxWaveSpeed Mfine speed i :=
  Finset.le_sup' speed hj
theorem localMaxWaveSpeed_nonneg (Mfine : SimplicialP1Mesh d κ ι) {speed : ι → ℝ}
    (hs : ∀ j, 0 ≤ speed j) (i : ι) : 0 ≤ localMaxWaveSpeed Mfine speed i := by
  obtain ⟨j, hj⟩ := Mfine.patchNeighbors_nonempty i
  exact (hs j).trans (speed_le_localMaxWaveSpeed Mfine speed hj)

/-- Local maximum ideal-MHD fast magnetosonic wave speed over `j ∈ I(S_i^{fine}) \ {i}`. -/
def mhdLocalMaxWaveSpeed (Mfine : SimplicialP1Mesh d κ ι) (γ : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (U : ι → State d) (i : ι) : ℝ :=
  localMaxWaveSpeed Mfine (fun j ↦ maxWaveSpeed (acousticSpeedSq γ (pressure γ (U j)) (U j).ρ)
    (velocity (U j)) (U j).B e (U j).ρ) i
theorem mhdLocalMaxWaveSpeed_def (Mfine : SimplicialP1Mesh d κ ι) (γ : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (U : ι → State d) (i : ι) :
    mhdLocalMaxWaveSpeed Mfine γ e U i = localMaxWaveSpeed Mfine
      (fun j ↦ maxWaveSpeed (acousticSpeedSq γ (pressure γ (U j)) (U j).ρ)
        (velocity (U j)) (U j).B e (U j).ρ) i := by rfl
theorem mhdLocalMaxWaveSpeed_nonneg (Mfine : SimplicialP1Mesh d κ ι) (γ : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (U : ι → State d) (i : ι) :
    0 ≤ mhdLocalMaxWaveSpeed Mfine γ e U i := by
  rw [mhdLocalMaxWaveSpeed_def]
  exact localMaxWaveSpeed_nonneg Mfine
    (fun j ↦ by rw [maxWaveSpeed_def]; exact le_max_of_le_left (abs_nonneg _)) i
theorem mhdLocalMaxWaveSpeed_eq_sup_add_fastSpeed (Mfine : SimplicialP1Mesh d κ ι) {γ : ℝ}
    {e : EuclideanSpace ℝ (Fin d)} {U : ι → State d} {i : ι} (he : ‖e‖ = 1)
    (hU : ∀ j ∈ Mfine.patchNeighbors i,
      0 ≤ acousticSpeedSq γ (pressure γ (U j)) (U j).ρ ∧ 0 < (U j).ρ) :
    mhdLocalMaxWaveSpeed Mfine γ e U i = (Mfine.patchNeighbors i).sup'
      (Mfine.patchNeighbors_nonempty i) fun j ↦ |⟪velocity (U j), e⟫| +
        fastSpeed (acousticSpeedSq γ (pressure γ (U j)) (U j).ρ) (U j).B e (U j).ρ := by
  rw [mhdLocalMaxWaveSpeed_def, localMaxWaveSpeed_def]
  exact Finset.sup'_congr (Mfine.patchNeighbors_nonempty i) rfl fun j hj ↦
    (sup_abs_eigenvalue_eq_maxWaveSpeed (hU j hj).1 (hU j hj).2 he).2

/-- First-order nodal artificial viscosity `ε_i^L = C_i * m_i^{fine} * λ_{max,i} * Φ_i^{fine}`. -/
def firstOrderNodalViscosity {κf : Type*} [Fintype κf] [DecidableEq κf]
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι) (lamMax : ι → ℝ) (i : ι) : ℝ :=
  nodalViscosityConst M i * Mfine.lumpedMass i * lamMax i * patchGradIndicator Mfine i
theorem firstOrderNodalViscosity_def {κf : Type*} [Fintype κf] [DecidableEq κf]
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι) (lamMax : ι → ℝ) (i : ι) :
    firstOrderNodalViscosity M Mfine lamMax i =
      nodalViscosityConst M i * Mfine.lumpedMass i * lamMax i * patchGradIndicator Mfine i := by rfl
theorem firstOrderNodalViscosity_nonneg {κf : Type*} [Fintype κf] [DecidableEq κf]
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι)
    {lamMax : ι → ℝ} (i : ι) (hlam : 0 ≤ lamMax i) :
    0 ≤ firstOrderNodalViscosity M Mfine lamMax i := by
  rw [firstOrderNodalViscosity_def]
  have := (nodalViscosityConst_pos M i).le; have := (Mfine.lumpedMass_pos i).le
  have := patchGradIndicator_nonneg Mfine i; positivity

/-- On any `P₁` patch where every cell has volume `V > 0` and every neighbor shape function has
gradient norm `h⁻¹`, `firstOrderNodalViscosity` equals `(1 / 2) * λ_{max,i} * h⁻¹`. -/
theorem firstOrderNodalViscosity_uniformMesh_eq (M : SimplicialP1Mesh d κ ι) (lamMax : ι → ℝ)
    (i : ι) {V h : ℝ} (hV : 0 < V) (hvol : ∀ K ∈ M.patchCells i, M.cellVol K = V)
    (hgrad : ∀ j ∈ M.patchNeighbors i, M.shapeGradNorm j = h⁻¹) :
    firstOrderNodalViscosity M M lamMax i = (1 / 2 : ℝ) * lamMax i * h⁻¹ := by
  have hmin : M.minPatchVol i = V := by
    refine le_antisymm ?_ ((M.le_minPatchVol_iff).mpr fun K hK ↦ (hvol K hK).symm.le)
    obtain ⟨K, hK⟩ := M.patchCells_nonempty i
    exact (M.minPatchVol_le_cellVol hK).trans (hvol K hK).le
  have hmass : M.lumpedMass i = (M.nel i : ℝ) * (V / ((d : ℝ) + 1)) := by
    rw [M.lumpedMass_eq_sum_cellVol_div, M.nel_def]
    refine (Finset.sum_congr rfl fun K hK ↦ by rw [hvol K hK]).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [firstOrderNodalViscosity_def, nodalViscosityConst_eq_inv_gnAlpha, gnAlpha_def, hmin, hmass,
    patchGradIndicator_eq_of_shapeGradNorm_eq M i hgrad]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hnel : (M.nel i : ℝ) ≠ 0 := (M.nel_cast_pos i).ne'
  field_simp [hd1, hnel, hV.ne']

/-- Multiplying the uniform-patch `P₁` first-order nodal viscosity by `h²` recovers the exact
Lax–Friedrichs viscous flux coefficient `(1 / 2) * h * λ_{max,i}`. -/
theorem firstOrderNodalViscosity_uniformMesh_laxFriedrichs (M : SimplicialP1Mesh d κ ι)
    (lamMax : ι → ℝ) (i : ι) {V h : ℝ} (hh : 0 < h) (hV : 0 < V)
    (hvol : ∀ K ∈ M.patchCells i, M.cellVol K = V)
    (hgrad : ∀ j ∈ M.patchNeighbors i, M.shapeGradNorm j = h⁻¹) :
    firstOrderNodalViscosity M M lamMax i * h ^ 2 = (1 / 2 : ℝ) * h * lamMax i := by
  rw [firstOrderNodalViscosity_uniformMesh_eq M lamMax i hV hvol hgrad]; field_simp [hh.ne']

end MeshOperators

end FirstOrderViscosity

/-! ### 2. Elliptic-Smoothed Residual Projection, Normalization, and Residual Viscosity -/

/-- Global nodal oscillation `max_{j ∈ V} x_j - min_{j ∈ V} x_j`. -/
def globalOscillation {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x
theorem globalOscillation_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    globalOscillation x =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by rfl

section ResidualViscosity

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Elliptic-smoothed `L² + H¹` residual projection bilinear form on `SimplicialP1Mesh`. -/
def smoothedResidualBilinear (M : SimplicialP1Mesh d κ ι) (p : ℝ) (u v : ι → ℝ) : ℝ :=
  (∑ K : κ, ∫ x in (M.cell K).closedInterior, M.evalOnCell K u x * M.evalOnCell K v x ∂volume) +
    ∑ K : κ, ((M.cellVol K) ^ ((2 : ℝ) / (d : ℝ)) / p) *
      ∫ _x in (M.cell K).closedInterior, ⟪M.gradOnCell K u, M.gradOnCell K v⟫ ∂volume
theorem smoothedResidualBilinear_def (M : SimplicialP1Mesh d κ ι) (p : ℝ) (u v : ι → ℝ) :
    smoothedResidualBilinear M p u v =
      (∑ K : κ, ∫ x in (M.cell K).closedInterior, M.evalOnCell K u x * M.evalOnCell K v x ∂volume) +
        ∑ K : κ, ((M.cellVol K) ^ ((2 : ℝ) / (d : ℝ)) / p) *
          ∫ _x in (M.cell K).closedInterior, ⟪M.gradOnCell K u, M.gradOnCell K v⟫ ∂volume := by rfl
theorem smoothedResidualBilinear_symm (M : SimplicialP1Mesh d κ ι) (p : ℝ) (u v : ι → ℝ) :
    smoothedResidualBilinear M p u v = smoothedResidualBilinear M p v u := by
  rw [smoothedResidualBilinear_def, smoothedResidualBilinear_def]; congr 1
  · refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 1; ext x; exact mul_comm _ _
  · refine Finset.sum_congr rfl fun K _ ↦ ?_; congr 2; ext _x; exact real_inner_comm _ _
theorem sum_l2_sq_nonneg (M : SimplicialP1Mesh d κ ι) (u : ι → ℝ) :
    0 ≤ ∑ K : κ, ∫ x in (M.cell K).closedInterior, (M.evalOnCell K u x) ^ 2 ∂volume :=
  Finset.sum_nonneg fun K _ ↦ setIntegral_nonneg (cellClosedInterior_measurableSet M K)
    fun x _ ↦ sq_nonneg (M.evalOnCell K u x)

/-- For `p > 0`, `smoothedResidualBilinear M p u u` dominates `∑_K ∫_K (u_h)² dx`. -/
theorem sum_l2_sq_le_smoothedResidualBilinear (M : SimplicialP1Mesh d κ ι) {p : ℝ} (hp : 0 < p)
    (u : ι → ℝ) :
    (∑ K : κ, ∫ x in (M.cell K).closedInterior, (M.evalOnCell K u x) ^ 2 ∂volume) ≤
      smoothedResidualBilinear M p u u := by
  rw [smoothedResidualBilinear_def]
  have h1 : (∑ K : κ, ∫ x in (M.cell K).closedInterior, (M.evalOnCell K u x) ^ 2 ∂volume) =
      ∑ K : κ, ∫ x in (M.cell K).closedInterior, M.evalOnCell K u x * M.evalOnCell K u x ∂volume :=
    Finset.sum_congr rfl fun K _ ↦ by congr 1; ext x; exact sq (M.evalOnCell K u x)
  have hsmooth : 0 ≤ ∑ K : κ, ((M.cellVol K) ^ ((2 : ℝ) / (d : ℝ)) / p) *
      ∫ _x in (M.cell K).closedInterior, ⟪M.gradOnCell K u, M.gradOnCell K u⟫ ∂volume :=
    Finset.sum_nonneg fun K _ ↦ mul_nonneg (div_nonneg (Real.rpow_nonneg (M.cellVol_nonneg K) _)
      hp.le) (setIntegral_nonneg (cellClosedInterior_measurableSet M K) fun _ _ ↦ by
        rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
  linarith
theorem smoothedResidualBilinear_self_nonneg (M : SimplicialP1Mesh d κ ι) {p : ℝ} (hp : 0 < p)
    (u : ι → ℝ) : 0 ≤ smoothedResidualBilinear M p u u :=
  (sum_l2_sq_nonneg M u).trans (sum_l2_sq_le_smoothedResidualBilinear M hp u)

/-- Variational characterization of the elliptic-smoothed finite element PDE residual `R : ι → ℝ`.
-/
def SolvesSmoothedResidualProjection (M : SimplicialP1Mesh d κ ι) (p : ℝ)
    (rawRes : κ → EuclideanSpace ℝ (Fin d) → ℝ) (R : ι → ℝ) : Prop :=
  ∀ v : ι → ℝ, smoothedResidualBilinear M p R v =
    ∑ K : κ, ∫ x in (M.cell K).closedInterior, rawRes K x * M.evalOnCell K v x ∂volume
@[simp, grind =] theorem solvesSmoothedResidualProjection_iff (M : SimplicialP1Mesh d κ ι) (p : ℝ)
    (rawRes : κ → EuclideanSpace ℝ (Fin d) → ℝ) (R : ι → ℝ) :
    SolvesSmoothedResidualProjection M p rawRes R ↔ ∀ v : ι → ℝ,
      smoothedResidualBilinear M p R v =
        ∑ K : κ, ∫ x in (M.cell K).closedInterior, rawRes K x * M.evalOnCell K v x ∂volume :=
  Iff.rfl

/-- Local patch oscillation `max_{j ∈ I(S_i)} x_j - min_{j ∈ I(S_i)} x_j`. -/
def localOscillation (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) (i : ι) : ℝ :=
  (M.patchVerts i).sup' (M.patchVerts_nonempty i) x -
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) x
theorem localOscillation_def (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) (i : ι) :
    localOscillation M x i = (M.patchVerts i).sup' (M.patchVerts_nonempty i) x -
      (M.patchVerts i).inf' (M.patchVerts_nonempty i) x := by rfl
theorem localOscillation_nonneg (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) (i : ι) :
    0 ≤ localOscillation M x i := by
  rw [localOscillation_def]
  linarith [Finset.inf'_le x (M.mem_patchVerts_self i), Finset.le_sup' x (M.mem_patchVerts_self i)]
theorem localOscillation_le_globalOscillation [Nonempty ι] (M : SimplicialP1Mesh d κ ι)
    (x : ι → ℝ) (i : ι) : localOscillation M x i ≤ globalOscillation x := by
  rw [localOscillation_def, globalOscillation_def]
  have hsup : (M.patchVerts i).sup' (M.patchVerts_nonempty i) x ≤
      Finset.univ.sup' Finset.univ_nonempty x :=
    (Finset.sup'_le_iff _ _).mpr fun j _ ↦ Finset.le_sup' x (Finset.mem_univ j)
  have hinf : Finset.univ.inf' Finset.univ_nonempty x ≤
      (M.patchVerts i).inf' (M.patchVerts_nonempty i) x :=
    (Finset.le_inf'_iff _ _).mpr fun j _ ↦ Finset.inf'_le x (Finset.mem_univ j)
  linarith

/-- Nodal smoothness indicator `θ_i = localOscillation M x i / globalOscillation x ∈ [0, 1]`. -/
def smoothnessIndicator [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) (i : ι) : ℝ :=
  localOscillation M x i / globalOscillation x
theorem smoothnessIndicator_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) (i : ι) :
    smoothnessIndicator M x i = localOscillation M x i / globalOscillation x := by rfl
theorem smoothnessIndicator_mem_Icc [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) (i : ι) :
    smoothnessIndicator M x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [smoothnessIndicator_def]
  have hloc := localOscillation_nonneg M x i
  have hle := localOscillation_le_globalOscillation M x i
  rcases (hloc.trans hle).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg hloc hpos.le, (div_le_one hpos).mpr hle⟩

/-- Total `d`-dimensional Lebesgue measure `|Ω| = ∑_{K ∈ T_h} |K|` of a simplicial `P₁` mesh. -/
def meshDomainVol (M : SimplicialP1Mesh d κ ι) : ℝ := ∑ K : κ, M.cellVol K
theorem meshDomainVol_def (M : SimplicialP1Mesh d κ ι) :
    meshDomainVol M = ∑ K : κ, M.cellVol K := by rfl
theorem meshDomainVol_pos [Nonempty ι] (M : SimplicialP1Mesh d κ ι) : 0 < meshDomainVol M := by
  have := M.nonempty_cell_of_nonempty_node
  rw [meshDomainVol_def]
  exact Finset.sum_pos (fun K _ ↦ M.cellVol_pos' K) Finset.univ_nonempty

/-- Domain mean `x̄_h = (1 / |Ω|) ∑_{K ∈ T_h} ∫_K x_h(y) dy` of a `P₁` finite element field `x_h`.
-/
def feDomainMean (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) : ℝ :=
  (∑ K : κ, ∫ y in (M.cell K).closedInterior, M.evalOnCell K x y ∂volume) / meshDomainVol M
theorem feDomainMean_def (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    feDomainMean M x =
      (∑ K : κ, ∫ y in (M.cell K).closedInterior, M.evalOnCell K x y ∂volume) /
        meshDomainVol M := by rfl

/-- Global `L^∞(Ω)` supremum norm `‖x_h‖_{L^∞(Ω)} = max_{K ∈ T_h} sup_{y ∈ K} |x_h(y)|` of a `P₁`
finite element field `x_h`. -/
def feSupNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
    fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y|) '' (M.cell K).closedInterior)
theorem feSupNorm_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    feSupNorm M x = Finset.univ.sup'
      (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
      fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y|) '' (M.cell K).closedInterior) := by rfl

/-- Global `L^∞(Ω)` mean-deviation norm `‖x_h - x̄_h‖_{L^∞(Ω)}` of a `P₁` finite element field
`x_h`. -/
def feMeanDevNorm [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
    fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y - feDomainMean M x|) '' (M.cell K).closedInterior)
theorem feMeanDevNorm_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    feMeanDevNorm M x = Finset.univ.sup'
      (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
      fun K ↦
        sSup ((fun y ↦ |M.evalOnCell K x y - feDomainMean M x|) '' (M.cell K).closedInterior) := by
  rfl

private theorem sup_cell_sSup_abs_sub_eq [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ)
    (c : ℝ) :
    Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
      (fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y - c|) '' (M.cell K).closedInterior)) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j - c|) := by
  have := M.nonempty_cell_of_nonempty_node
  let D := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |x j - c|
  have hD_nn : 0 ≤ D := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun j ↦ |x j - c|) (Finset.mem_univ j₀))
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro K _
    refine csSup_le ((M.cellClosedInterior_nonempty K).image _) fun _ ⟨y, hy, hr⟩ ↦ ?_
    rw [← hr]
    have hsh : M.evalOnCell K (fun j ↦ x j - c) y = M.evalOnCell K x y - c := by
      simp_rw [M.evalOnCell_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        M.sum_cellShape_cellVerts, mul_one]
    have hmem := M.evalOnCell_mem_Icc K (Q := fun j ↦ x j - c) (qMin := -D) (qMax := D)
      (fun j _ ↦ abs_le.mp (Finset.le_sup' (fun l ↦ |x l - c|) (Finset.mem_univ j))) hy
    rw [hsh] at hmem
    exact abs_le.mpr hmem
  · rw [Finset.sup'_le_iff]
    intro j _
    obtain ⟨K, a, ha⟩ := M.vertex_covered j
    have hpt : (M.cell K).points a ∈ (M.cell K).closedInterior := by
      rw [← (M.cell K).convexHull_eq_closedInterior]
      exact subset_convexHull ℝ _ (Set.mem_range_self a)
    have hcont : Continuous fun y ↦ |M.evalOnCell K x y - c| :=
      ((M.evalOnCell K x).continuous_of_finiteDimensional.sub continuous_const).abs
    have hbdd := (M.cellClosedInterior_isCompact K).bddAbove_image hcont.continuousOn
    have hev : |M.evalOnCell K x ((M.cell K).points a) - c| = |x j - c| := by
      rw [M.evalOnCell_vertex, ha]
    exact (hev ▸ le_csSup hbdd (Set.mem_image_of_mem _ hpt)).trans
      (Finset.le_sup'
        (fun K' ↦ sSup ((fun y ↦ |M.evalOnCell K' x y - c|) '' (M.cell K').closedInterior))
        (Finset.mem_univ K))

/-- For any piecewise-linear field `x_h` on `M`, `feSupNorm M x = max_{j ∈ V} |x_j|`. -/
theorem feSupNorm_eq_sup_abs [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    feSupNorm M x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j|) := by
  simpa [feSupNorm_def, sub_zero] using sup_cell_sSup_abs_sub_eq M x 0

/-- For any piecewise-linear field `x_h` on `M`,
`feMeanDevNorm M x = max_{j ∈ V} |x_j - feDomainMean M x|` (`mhd2.tex` line 430). -/
theorem feMeanDevNorm_eq_sup_abs_sub [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    feMeanDevNorm M x =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |x j - feDomainMean M x|) :=
  sup_cell_sSup_abs_sub_eq M x (feDomainMean M x)

theorem feSupNorm_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    0 ≤ feSupNorm M x := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [feSupNorm_eq_sup_abs]
  exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ j₀))

theorem feMeanDevNorm_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ) :
    0 ≤ feMeanDevNorm M x := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [feMeanDevNorm_eq_sup_abs_sub]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun j ↦ |x j - feDomainMean M x|) (Finset.mem_univ j₀))

/-- Residual normalization `Ψ_i(x_h) = (1 / 4) ‖x_h - x̄_h‖_{L^∞(Ω)} (1 - θ_i) + ε
‖x_h‖_{L^∞(Ω)}` computed directly from `feMeanDevNorm`, `smoothnessIndicator`, and `feSupNorm`.
-/
def residualNormalization [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ)
    (epsSafety : ℝ) (i : ι) : ℝ :=
  (1 / 4 : ℝ) * feMeanDevNorm M x * (1 - smoothnessIndicator M x i) + epsSafety * feSupNorm M x
theorem residualNormalization_def [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ)
    (epsSafety : ℝ) (i : ι) :
    residualNormalization M x epsSafety i =
      (1 / 4 : ℝ) * feMeanDevNorm M x * (1 - smoothnessIndicator M x i) +
        epsSafety * feSupNorm M x := by rfl
theorem residualNormalization_nonneg [Nonempty ι] (M : SimplicialP1Mesh d κ ι) (x : ι → ℝ)
    {epsSafety : ℝ} (he : 0 ≤ epsSafety) (i : ι) :
    0 ≤ residualNormalization M x epsSafety i := by
  rw [residualNormalization_def]
  have := feMeanDevNorm_nonneg M x; have := feSupNorm_nonneg M x
  have : 0 ≤ 1 - smoothnessIndicator M x i := sub_nonneg.mpr (smoothnessIndicator_mem_Icc M x i).2
  positivity
theorem residualNormalization_pos [Nonempty ι] (M : SimplicialP1Mesh d κ ι) {x : ι → ℝ}
    {epsSafety : ℝ} (hx : ∃ j : ι, x j ≠ 0) (he : 0 < epsSafety) (i : ι) :
    0 < residualNormalization M x epsSafety i := by
  obtain ⟨j₀, hj₀⟩ := hx
  have hsup : 0 < feSupNorm M x := by
    rw [feSupNorm_eq_sup_abs]
    exact (abs_pos.mpr hj₀).trans_le (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ j₀))
  rw [residualNormalization_def]
  have h1 : 0 ≤ (1 / 4 : ℝ) * feMeanDevNorm M x * (1 - smoothnessIndicator M x i) :=
    mul_nonneg (mul_nonneg (by norm_num) (feMeanDevNorm_nonneg M x))
      (sub_nonneg.mpr (smoothnessIndicator_mem_Icc M x i).2)
  linarith [mul_pos he hsup]

/-- High-order residual-based nodal artificial viscosity on `SimplicialP1Mesh`. -/
def residualNodalViscosity {κf : Type*} [Fintype κf] [DecidableEq κf]
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι)
    (lamMax scaledRes : ι → ℝ) (i : ι) : ℝ :=
  nodalViscosityConst M i *
    min (lamMax i * patchGradIndicator Mfine i) (scaledRes i) * Mfine.lumpedMass i
theorem residualNodalViscosity_def {κf : Type*} [Fintype κf] [DecidableEq κf]
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι)
    (lamMax scaledRes : ι → ℝ) (i : ι) :
    residualNodalViscosity M Mfine lamMax scaledRes i = nodalViscosityConst M i *
      min (lamMax i * patchGradIndicator Mfine i) (scaledRes i) * Mfine.lumpedMass i := by rfl
theorem residualNodalViscosity_bounds {κf : Type*} [Fintype κf] [DecidableEq κf]
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι)
    {lamMax scaledRes : ι → ℝ} (i : ι) (hlam : 0 ≤ lamMax i) (hres : 0 ≤ scaledRes i) :
    0 ≤ residualNodalViscosity M Mfine lamMax scaledRes i ∧
      residualNodalViscosity M Mfine lamMax scaledRes i ≤
        firstOrderNodalViscosity M Mfine lamMax i := by
  have hC := (nodalViscosityConst_pos M i).le; have hm := (Mfine.lumpedMass_pos i).le
  have hPhi := patchGradIndicator_nonneg Mfine i
  rw [residualNodalViscosity_def, firstOrderNodalViscosity_def]
  refine ⟨mul_nonneg (mul_nonneg hC (le_min (mul_nonneg hlam hPhi) hres)) hm, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_left (lamMax i * patchGradIndicator Mfine i) (scaledRes i)) hC) hm
  linarith

end ResidualViscosity

section AdvectionScaling1D

open SimplicialP1Mesh

/-- Steady one-dimensional linear-advection residual `R_i(ρ_h) = β (ρ_{i+1} - ρ_{i-1}) / (2 h)` at
an interior node `0 < i < n` of `uniformIntervalMesh hh n` (Remark 3.2). -/
def advection1DSteadyResidual {n : ℕ} (β h : ℝ) (ρ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (_hi0 : 0 < i.val) (hin : i.val < n) : ℝ :=
  β * (ρ ⟨i.val + 1, Nat.succ_lt_succ hin⟩ - ρ ⟨i.val - 1, by omega⟩) / (2 * h)
theorem advection1DSteadyResidual_def {n : ℕ} (β h : ℝ) (ρ : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (hi0 : 0 < i.val) (hin : i.val < n) :
    advection1DSteadyResidual β h ρ i hi0 hin =
      β * (ρ ⟨i.val + 1, Nat.succ_lt_succ hin⟩ - ρ ⟨i.val - 1, by omega⟩) / (2 * h) := by rfl

/-- **One-dimensional advection residual scaling bound (Remark 3.2)**: on `uniformIntervalMesh hh n`
at any interior node `0 < i < n` with `0 < feMeanDevNorm M ρ` and `θ_i < 1`, the zero-safety scaled
residual `|R_i(ρ_h)| / Ψ_i(ρ_h)` is bounded above by `(4 / (1 - θ_i)) * (β * Φ_i)`. -/
theorem advection1D_scaledResidual_le {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    {n : ℕ} [NeZero n] (ρ : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n)
    (hdev : 0 < feMeanDevNorm (uniformIntervalMesh hh n) ρ)
    (hθ : smoothnessIndicator (uniformIntervalMesh hh n) ρ i < 1) :
    |advection1DSteadyResidual β h ρ i hi0 hin| /
        residualNormalization (uniformIntervalMesh hh n) ρ 0 i ≤
      (4 / (1 - smoothnessIndicator (uniformIntervalMesh hh n) ρ i)) *
        (β * patchGradIndicator (uniformIntervalMesh hh n) i) := by
  let M := uniformIntervalMesh hh n
  let devMax := feMeanDevNorm M ρ
  let ρMean := feDomainMean M ρ
  let θ := smoothnessIndicator M ρ i
  let jNext : Fin (n + 1) := ⟨i.val + 1, Nat.succ_lt_succ hin⟩
  let jPrev : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hdenom_pos : 0 < (1 / 4 : ℝ) * devMax * (1 - θ) := by positivity
  have hPrev : |ρ jPrev - ρMean| ≤ devMax := by
    rw [show devMax = feMeanDevNorm M ρ from rfl, feMeanDevNorm_eq_sup_abs_sub]
    exact Finset.le_sup' (fun j ↦ |ρ j - ρMean|) (Finset.mem_univ jPrev)
  have hNext : |ρ jNext - ρMean| ≤ devMax := by
    rw [show devMax = feMeanDevNorm M ρ from rfl, feMeanDevNorm_eq_sup_abs_sub]
    exact Finset.le_sup' (fun j ↦ |ρ j - ρMean|) (Finset.mem_univ jNext)
  have hdiff : |ρ jNext - ρ jPrev| ≤ 2 * devMax := by
    rw [show ρ jNext - ρ jPrev = (ρ jNext - ρMean) - (ρ jPrev - ρMean) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hnum : |advection1DSteadyResidual β h ρ i hi0 hin| ≤ β * devMax / h := by
    rw [advection1DSteadyResidual_def, abs_div, abs_mul, abs_of_pos hβ,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hβ.le)
      (by positivity)).trans_eq (by field_simp [hh.ne'])
  rw [residualNormalization_def, zero_mul, add_zero, uniformIntervalMesh_patchGradIndicator hh n i]
  exact (div_le_div_of_nonneg_right hnum hdenom_pos.le).trans_eq
    (by dsimp only [M, devMax, θ]; field_simp [hh.ne', hdev.ne', h1θ.ne'])

/-- Smooth-region specialization of `advection1D_scaledResidual_le`: when `ρ` is constant across the
local patch `patchVerts i` (`θ_i = 0`) and globally nonconstant (`0 < feMeanDevNorm M ρ`), the
scaled residual satisfies `|R_i(ρ_h)| / Ψ_i(ρ_h) ≤ 4 * (β * Φ_i)`. -/
theorem advection1D_scaledResidual_smooth_le {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    {n : ℕ} [NeZero n] (ρ : Fin (n + 1) → ℝ) {i : Fin (n + 1)} (hi0 : 0 < i.val) (hin : i.val < n)
    (hdev : 0 < feMeanDevNorm (uniformIntervalMesh hh n) ρ)
    (hflat : ∀ j ∈ (uniformIntervalMesh hh n).patchVerts i, ρ j = ρ i) :
    smoothnessIndicator (uniformIntervalMesh hh n) ρ i = 0 ∧
      |advection1DSteadyResidual β h ρ i hi0 hin| /
          residualNormalization (uniformIntervalMesh hh n) ρ 0 i ≤
        4 * (β * patchGradIndicator (uniformIntervalMesh hh n) i) := by
  let M := uniformIntervalMesh hh n
  have hsup : (M.patchVerts i).sup' (M.patchVerts_nonempty i) ρ = ρ i :=
    le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j hj ↦ (hflat j hj).le)
      (Finset.le_sup' ρ (M.mem_patchVerts_self i))
  have hinf : (M.patchVerts i).inf' (M.patchVerts_nonempty i) ρ = ρ i :=
    le_antisymm (Finset.inf'_le ρ (M.mem_patchVerts_self i))
      ((Finset.le_inf'_iff _ _).mpr fun j hj ↦ (hflat j hj).symm.le)
  have hθ : smoothnessIndicator M ρ i = 0 := by
    rw [smoothnessIndicator_def, localOscillation_def, hsup, hinf, sub_self, zero_div]
  refine ⟨hθ, ?_⟩
  have hle := advection1D_scaledResidual_le hβ hh ρ hi0 hin hdev (by rw [hθ]; norm_num)
  simpa [M, hθ] using hle

end AdvectionScaling1D

/-- Four-field MHD maximum scaled residual across `(ρ, E, m, B)`. -/
def mhdMaxScaledResidual {d : ℕ} {ι : Type*} (R : ι → State d) (psiρ psiE psim psiB : ι → ℝ)
    (i : ι) : ℝ :=
  max (max (|(R i).ρ| / psiρ i) (|(R i).E| / psiE i))
    (max (‖(R i).m‖ / psim i) (‖(R i).B‖ / psiB i))
theorem mhdMaxScaledResidual_def {d : ℕ} {ι : Type*} (R : ι → State d)
    (psiρ psiE psim psiB : ι → ℝ) (i : ι) :
    mhdMaxScaledResidual R psiρ psiE psim psiB i =
      max (max (|(R i).ρ| / psiρ i) (|(R i).E| / psiE i))
        (max (‖(R i).m‖ / psim i) (‖(R i).B‖ / psiB i)) := by rfl
theorem mhdMaxScaledResidual_nonneg {d : ℕ} {ι : Type*} (R : ι → State d)
    {psiρ psiE psim psiB : ι → ℝ} {i : ι} (hρ : 0 ≤ psiρ i) :
    0 ≤ mhdMaxScaledResidual R psiρ psiE psim psiB i := by
  rw [mhdMaxScaledResidual_def]
  exact le_max_of_le_left (le_max_of_le_left (div_nonneg (abs_nonneg _) hρ))

namespace ConformingLagrangeMesh

variable {d k : ℕ} [NeZero d] [NeZero k] {κ κf ι : Type*} [Fintype κ] [Fintype κf] [Fintype ι]
  [DecidableEq κ] [DecidableEq κf] [DecidableEq ι]

/-- High-order first-order nodal artificial viscosity on `M : ConformingLagrangeMesh d k κ ι`. -/
def firstOrderNodalViscosity (M : ConformingLagrangeMesh d k κ ι)
    (Mfine : SimplicialP1Mesh d κf ι) (lamMax : ι → ℝ) (i : ι) : ℝ :=
  M.nodalViscosityConst i * Mfine.lumpedMass i * lamMax i * patchGradIndicator Mfine i
theorem firstOrderNodalViscosity_def (M : ConformingLagrangeMesh d k κ ι)
    (Mfine : SimplicialP1Mesh d κf ι) (lamMax : ι → ℝ) (i : ι) :
    M.firstOrderNodalViscosity Mfine lamMax i =
      M.nodalViscosityConst i * Mfine.lumpedMass i * lamMax i * patchGradIndicator Mfine i := by rfl
theorem firstOrderNodalViscosity_nonneg (M : ConformingLagrangeMesh d k κ ι)
    (Mfine : SimplicialP1Mesh d κf ι) {lamMax : ι → ℝ} (i : ι) (hlam : 0 ≤ lamMax i) :
    0 ≤ M.firstOrderNodalViscosity Mfine lamMax i := by
  rw [firstOrderNodalViscosity_def]
  have := (M.nodalViscosityConst_pos i).le; have := (Mfine.lumpedMass_pos i).le
  have := patchGradIndicator_nonneg Mfine i; positivity

/-- High-order residual-based nodal artificial viscosity on `M : ConformingLagrangeMesh d k κ ι`. -/
def residualNodalViscosity (M : ConformingLagrangeMesh d k κ ι)
    (Mfine : SimplicialP1Mesh d κf ι) (lamMax scaledRes : ι → ℝ) (i : ι) : ℝ :=
  M.nodalViscosityConst i *
    min (lamMax i * patchGradIndicator Mfine i) (scaledRes i) * Mfine.lumpedMass i
theorem residualNodalViscosity_def (M : ConformingLagrangeMesh d k κ ι)
    (Mfine : SimplicialP1Mesh d κf ι) (lamMax scaledRes : ι → ℝ) (i : ι) :
    M.residualNodalViscosity Mfine lamMax scaledRes i = M.nodalViscosityConst i *
      min (lamMax i * patchGradIndicator Mfine i) (scaledRes i) * Mfine.lumpedMass i := by rfl
theorem residualNodalViscosity_bounds (M : ConformingLagrangeMesh d k κ ι)
    (Mfine : SimplicialP1Mesh d κf ι) {lamMax scaledRes : ι → ℝ} (i : ι)
    (hlam : 0 ≤ lamMax i) (hres : 0 ≤ scaledRes i) :
    0 ≤ M.residualNodalViscosity Mfine lamMax scaledRes i ∧
      M.residualNodalViscosity Mfine lamMax scaledRes i ≤
        M.firstOrderNodalViscosity Mfine lamMax i := by
  have hC := (M.nodalViscosityConst_pos i).le; have hm := (Mfine.lumpedMass_pos i).le
  have hPhi := patchGradIndicator_nonneg Mfine i
  rw [residualNodalViscosity_def, firstOrderNodalViscosity_def]
  refine ⟨mul_nonneg (mul_nonneg hC (le_min (mul_nonneg hlam hPhi) hres)) hm, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_left (lamMax i * patchGradIndicator Mfine i) (scaledRes i)) hC) hm
  linarith

end ConformingLagrangeMesh

namespace SimplicialP1Mesh

variable {d : ℕ} [NeZero d] {κ κf ι : Type*} [Fintype κ] [Fintype κf] [Fintype ι]
  [DecidableEq κ] [DecidableEq κf] [DecidableEq ι]

@[simp, grind =] theorem toConformingLagrangeMesh_firstOrderNodalViscosity
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι) (lamMax : ι → ℝ) (i : ι) :
    M.toConformingLagrangeMesh.firstOrderNodalViscosity Mfine lamMax i =
      Papers.arxiv_2404_09311.firstOrderNodalViscosity M Mfine lamMax i := by
  rw [ConformingLagrangeMesh.firstOrderNodalViscosity_def,
    Papers.arxiv_2404_09311.firstOrderNodalViscosity_def,
    M.toConformingLagrangeMesh_nodalViscosityConst]
@[simp, grind =] theorem toConformingLagrangeMesh_residualNodalViscosity
    (M : SimplicialP1Mesh d κ ι) (Mfine : SimplicialP1Mesh d κf ι) (lamMax scaledRes : ι → ℝ)
    (i : ι) :
    M.toConformingLagrangeMesh.residualNodalViscosity Mfine lamMax scaledRes i =
      Papers.arxiv_2404_09311.residualNodalViscosity M Mfine lamMax scaledRes i := by
  rw [ConformingLagrangeMesh.residualNodalViscosity_def,
    Papers.arxiv_2404_09311.residualNodalViscosity_def,
    M.toConformingLagrangeMesh_nodalViscosityConst]

end SimplicialP1Mesh

/-! ### 3. Mass-Matrix Explicit Runge–Kutta Time-Stepping, CFL Scaling, and Stabilization Step -/

section TimeStepping

/-- Coupled `r`-stage Runge–Kutta stage equations `W_l = U + τ ∑_m a_{lm} K_m` and consistent
mass-matrix linear systems `M K_l = F(W_l)` with frozen artificial viscosity in `rhs`. -/
def IsMassRKStageSolution {r : ℕ} {ι : Type*} [Fintype ι]
    (bt : ButcherTableau r) (massMat : Matrix ι ι ℝ) (rhs : (ι → ℝ) → (ι → ℝ))
    (τ : ℝ) (U : ι → ℝ) (W K : Fin r → (ι → ℝ)) : Prop :=
  ∀ l : Fin r, W l = U + τ • ∑ m : Fin r, bt.matrix l m • K m ∧ massMat *ᵥ K l = rhs (W l)
@[simp, grind =] theorem isMassRKStageSolution_iff {r : ℕ} {ι : Type*} [Fintype ι]
    {bt : ButcherTableau r} {massMat : Matrix ι ι ℝ} {rhs : (ι → ℝ) → (ι → ℝ)}
    {τ : ℝ} {U : ι → ℝ} {W K : Fin r → (ι → ℝ)} :
    IsMassRKStageSolution bt massMat rhs τ U W K ↔
      ∀ l : Fin r, W l = U + τ • ∑ m : Fin r, bt.matrix l m • K m ∧ massMat *ᵥ K l = rhs (W l) :=
  Iff.rfl
theorem isMassRKStageSolution_stage_zero {r : ℕ} {ι : Type*} [Fintype ι]
    {bt : ButcherTableau r} (hbt : bt.IsExplicit) (hr : 0 < r)
    {massMat : Matrix ι ι ℝ} {rhs : (ι → ℝ) → (ι → ℝ)} {τ : ℝ} {U : ι → ℝ}
    {W K : Fin r → (ι → ℝ)} (hsol : IsMassRKStageSolution bt massMat rhs τ U W K) :
    W ⟨0, hr⟩ = U ∧ massMat *ᵥ K ⟨0, hr⟩ = rhs U := by
  obtain ⟨hW0, hK0⟩ := hsol ⟨0, hr⟩
  have hsum : (∑ m : Fin r, bt.matrix ⟨0, hr⟩ m • K m) = 0 := Finset.sum_eq_zero fun m _ ↦ by
    rw [ButcherTableau.isExplicit_iff.mp hbt ⟨0, hr⟩ m (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)),
      zero_smul]
  rw [hsum, smul_zero, add_zero] at hW0; exact ⟨hW0, hW0 ▸ hK0⟩

/-- Exact existence and uniqueness of the coupled stage states and slopes `(W, K)` for any explicit
`r`-stage Butcher tableau `bt.IsExplicit` and invertible mass matrix `IsUnit massMat`. -/
theorem existsUnique_isMassRKStageSolution {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bt : ButcherTableau r} (hbt : bt.IsExplicit) {massMat : Matrix ι ι ℝ} (hM : IsUnit massMat)
    (rhs : (ι → ℝ) → (ι → ℝ)) (τ : ℝ) (U : ι → ℝ) :
    ∃! WK : (Fin r → ι → ℝ) × (Fin r → ι → ℝ),
      IsMassRKStageSolution bt massMat rhs τ U WK.1 WK.2 := by
  let uM : (Matrix ι ι ℝ)ˣ := hM.unit; have huM : (uM : Matrix ι ι ℝ) = massMat := hM.unit_spec
  let invM : Matrix ι ι ℝ := ↑uM⁻¹
  have hmul_inv : massMat * invM = 1 := by rw [← huM]; exact Units.mul_inv uM
  have hinv_mul : invM * massMat = 1 := by rw [← huM]; exact Units.inv_mul uM
  have hexp := ButcherTableau.isExplicit_iff.mp hbt
  let stepK : (n : ℕ) → ((m : ℕ) → m < n → (ι → ℝ)) → (ι → ℝ) := fun n rec ↦
    if hn : n < r then invM *ᵥ rhs (U + τ • ∑ m : Fin r,
      if hmn : m.val < n then bt.matrix ⟨n, hn⟩ m • rec m.val hmn else 0) else 0
  let rawK : ℕ → (ι → ℝ) := WellFounded.fix Nat.lt_wfRel.wf stepK
  let K : Fin r → (ι → ℝ) := fun l ↦ rawK l.val
  let W : Fin r → (ι → ℝ) := fun l ↦ U + τ • ∑ m : Fin r, bt.matrix l m • K m
  have hK_eq : ∀ l : Fin r, K l = invM *ᵥ rhs (W l) := fun l ↦ by
    have hfix : rawK l.val = stepK l.val (fun m _ ↦ rawK m) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf stepK l.val
    change rawK l.val = invM *ᵥ rhs (W l); rw [hfix]; simp only [stepK, l.isLt, ↓reduceDIte]
    refine congrArg (fun x ↦ invM *ᵥ rhs (U + τ • x)) (Finset.sum_congr rfl fun m _ ↦ ?_)
    split_ifs with hml
    · rfl
    · rw [hexp l m (Nat.le_of_not_lt hml), zero_smul]
  have hsol : IsMassRKStageSolution bt massMat rhs τ U W K := fun l ↦
    ⟨rfl, by rw [hK_eq l, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]⟩
  refine ⟨(W, K), hsol, ?_⟩
  rintro ⟨W', K'⟩ (hsol' : IsMassRKStageSolution bt massMat rhs τ U W' K')
  have hK'_inv : ∀ l : Fin r, K' l = invM *ᵥ rhs (W' l) := fun l ↦ by
    rw [← Matrix.one_mulVec (K' l), ← hinv_mul, ← Matrix.mulVec_mulVec, (hsol' l).2]
  have hind : ∀ n : ℕ, (hn : n < r) → K' ⟨n, hn⟩ = K ⟨n, hn⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; let l : Fin r := ⟨n, hn⟩
      have hWl : W' l = W l := by
        rw [(hsol' l).1]; congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmn : m.val < n
        · rw [ih m.val hmn m.isLt]
        · rw [hexp l m (Nat.le_of_not_lt hmn), zero_smul, zero_smul]
      change K' l = K l; rw [hK'_inv l, hK_eq l, hWl]
  have hKeq : K' = K := funext fun l ↦ hind l.val l.isLt
  have hWeq : W' = W := funext fun l ↦ by rw [(hsol' l).1, hKeq]
  exact Prod.ext hWeq hKeq

/-- Three-stage specialization of `existsUnique_isMassRKStageSolution` to `shuOsherRK3Tableau`. -/
theorem existsUnique_shuOsherRK3_stageSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {massMat : Matrix ι ι ℝ} (hM : IsUnit massMat) (rhs : (ι → ℝ) → (ι → ℝ)) (τ : ℝ) (U : ι → ℝ) :
    ∃! WK : (Fin 3 → ι → ℝ) × (Fin 3 → ι → ℝ),
      IsMassRKStageSolution shuOsherRK3Tableau massMat rhs τ U WK.1 WK.2 :=
  existsUnique_isMassRKStageSolution shuOsherRK3Tableau_isExplicit hM rhs τ U

/-- Explicit `r`-stage Runge–Kutta update `U^{n+1} = U^n + τ ∑_l b_l K_l`. -/
def explicitRKStep {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (bt : ButcherTableau r) (τ : ℝ) (U : E) (K : Fin r → E) : E :=
  U + τ • ∑ l : Fin r, bt.weights l • K l
theorem explicitRKStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (bt : ButcherTableau r) (τ : ℝ) (U : E) (K : Fin r → E) :
    explicitRKStep bt τ U K = U + τ • ∑ l : Fin r, bt.weights l • K l := by rfl
theorem explicitRKStep_forwardEuler {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (U : E) (K : Fin 1 → E) : explicitRKStep forwardEulerTableau τ U K = U + τ • K 0 := by
  rw [explicitRKStep_def, Fin.sum_univ_one, forwardEulerTableau_weights_apply, one_smul]

section CFLFormulas

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  [Nonempty ι]

/-- Printed CFL expression `cfl * max_i (λ_{max,i} * Φ_i^{fine})` carrying units of inverse time. -/
def printedCflFormula (Mfine : SimplicialP1Mesh d κ ι) (cfl : ℝ) (lamMax : ι → ℝ) : ℝ :=
  cfl * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lamMax i * patchGradIndicator Mfine i)
theorem printedCflFormula_def (Mfine : SimplicialP1Mesh d κ ι) (cfl : ℝ) (lamMax : ι → ℝ) :
    printedCflFormula Mfine cfl lamMax = cfl * Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ lamMax i * patchGradIndicator Mfine i) := by rfl

/-- Dimensionally consistent inverse CFL time step `τ_n = cfl / max_i (λ_{max,i} * Φ_i^{fine})`. -/
def inverseCflTimeStep (Mfine : SimplicialP1Mesh d κ ι) (cfl : ℝ) (lamMax : ι → ℝ) : ℝ :=
  cfl / Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lamMax i * patchGradIndicator Mfine i)
theorem inverseCflTimeStep_def (Mfine : SimplicialP1Mesh d κ ι) (cfl : ℝ) (lamMax : ι → ℝ) :
    inverseCflTimeStep Mfine cfl lamMax = cfl / Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ lamMax i * patchGradIndicator Mfine i) := by rfl
theorem inverseCflTimeStep_pos (Mfine : SimplicialP1Mesh d κ ι) {cfl : ℝ} {lamMax : ι → ℝ}
    (hcfl : 0 < cfl) (hlam : ∃ i : ι, 0 < lamMax i) :
    0 < inverseCflTimeStep Mfine cfl lamMax := by
  obtain ⟨i₀, hi₀⟩ := hlam; rw [inverseCflTimeStep_def]
  refine div_pos hcfl (lt_of_lt_of_le (mul_pos hi₀ (patchGradIndicator_pos Mfine i₀)) ?_)
  exact Finset.le_sup' (fun i ↦ lamMax i * patchGradIndicator Mfine i) (Finset.mem_univ i₀)

/-- General uniform-gradient CFL comparison: when `patchGradIndicator = h⁻¹` (`h > 0`), `β > 0`,
and `cfl > 0`, `printedCflFormula = cfl * (β / h)`, `inverseCflTimeStep = cfl * (h / β)`, and they
differ whenever `β ≠ h`. -/
theorem printedCflFormula_vs_inverseCflTimeStep (Mfine : SimplicialP1Mesh d κ ι)
    {h β cfl : ℝ} (hh : 0 < h) (hβ : 0 < β) (hcfl : 0 < cfl)
    (hPhi : ∀ i : ι, patchGradIndicator Mfine i = h⁻¹) :
    printedCflFormula Mfine cfl (fun _ ↦ β) = cfl * (β / h) ∧
      inverseCflTimeStep Mfine cfl (fun _ ↦ β) = cfl * (h / β) ∧
      (β ≠ h → printedCflFormula Mfine cfl (fun _ ↦ β) ≠ cfl * (h / β)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι ↦ β * patchGradIndicator Mfine i) = β * h⁻¹ := by
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ by rw [hPhi i]) ?_
    exact (by rw [hPhi i₀] : β * h⁻¹ ≤ β * patchGradIndicator Mfine i₀).trans
      (Finset.le_sup' (fun i : ι ↦ β * patchGradIndicator Mfine i) (Finset.mem_univ i₀))
  have hp : printedCflFormula Mfine cfl (fun _ ↦ β) = cfl * (β / h) := by
    rw [printedCflFormula_def, hsup, div_eq_mul_inv]
  have hi : inverseCflTimeStep Mfine cfl (fun _ ↦ β) = cfl * (h / β) := by
    rw [inverseCflTimeStep_def, hsup]; field_simp [hh.ne', hβ.ne']
  refine ⟨hp, hi, fun hne heq ↦ ?_⟩
  have hbh : β / h = h / β := mul_left_cancel₀ hcfl.ne' (hp ▸ heq)
  have hsq : β ^ 2 = h ^ 2 := by field_simp [hh.ne', hβ.ne'] at hbh; nlinarith
  exact hne (by nlinarith)

end CFLFormulas

section NodalBoundaryAndCleaning

variable {d : ℕ} {ι : Type*}

/-- Nodal Brackbill–Barnes magnetic divergence-cleaning update replacing `B_j` by `B_j - gradPsi j`.
-/
def mhdCleanMagneticNodes (U : ι → State d) (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    State d := { ρ := (U j).ρ, m := (U j).m, E := (U j).E, B := (U j).B - gradPsi j }
@[simp, grind =] theorem mhdCleanMagneticNodes_ρ (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticNodes U gradPsi j).ρ = (U j).ρ := by rfl
@[simp, grind =] theorem mhdCleanMagneticNodes_m (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticNodes U gradPsi j).m = (U j).m := by rfl
@[simp, grind =] theorem mhdCleanMagneticNodes_E (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticNodes U gradPsi j).E = (U j).E := by rfl
@[simp, grind =] theorem mhdCleanMagneticNodes_B (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticNodes U gradPsi j).B = (U j).B - gradPsi j := by rfl

/-- Consistent Brackbill–Barnes nodal magnetic correction (`mhd2.tex` line 203) updating total
energy `E` alongside `B ↦ B - gradPsi` so density, momentum, velocity, and thermodynamic pressure
remain unchanged. -/
def mhdCleanMagneticPreservePressure (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) : State d :=
  { ρ := (U j).ρ
    m := (U j).m
    E := (U j).E - (1 / 2 : ℝ) * ‖(U j).B‖ ^ 2 + (1 / 2 : ℝ) * ‖(U j).B - gradPsi j‖ ^ 2
    B := (U j).B - gradPsi j }
@[simp, grind =] theorem mhdCleanMagneticPreservePressure_ρ (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticPreservePressure U gradPsi j).ρ = (U j).ρ := by rfl
@[simp, grind =] theorem mhdCleanMagneticPreservePressure_m (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticPreservePressure U gradPsi j).m = (U j).m := by rfl
@[simp, grind =] theorem mhdCleanMagneticPreservePressure_E (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticPreservePressure U gradPsi j).E =
      (U j).E - (1 / 2 : ℝ) * ‖(U j).B‖ ^ 2 + (1 / 2 : ℝ) * ‖(U j).B - gradPsi j‖ ^ 2 := by rfl
@[simp, grind =] theorem mhdCleanMagneticPreservePressure_B (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    (mhdCleanMagneticPreservePressure U gradPsi j).B = (U j).B - gradPsi j := by rfl
@[simp, grind =] theorem velocity_mhdCleanMagneticPreservePressure (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    velocity (mhdCleanMagneticPreservePressure U gradPsi j) = velocity (U j) := by
  rw [velocity_def, velocity_def]; rfl
@[simp, grind =] theorem pressure_mhdCleanMagneticPreservePressure (γ : ℝ) (U : ι → State d)
    (gradPsi : ι → EuclideanSpace ℝ (Fin d)) (j : ι) :
    pressure γ (mhdCleanMagneticPreservePressure U gradPsi j) = pressure γ (U j) := by
  rw [pressure_def, pressure_def]
  change (γ - 1) *
    (((U j).E - 1 / 2 * ‖(U j).B‖ ^ 2 + 1 / 2 * ‖(U j).B - gradPsi j‖ ^ 2 -
        1 / 2 * ‖(U j).B - gradPsi j‖ ^ 2) - ‖(U j).m‖ ^ 2 / (2 * (U j).ρ)) = _
  ring

/-- Strong nodal boundary enforcement imposing prescribed Dirichlet states on `dirichletNodes` and
slip momentum projection `m_j - ⟪m_j, n_j⟫ n_j` on `slipNodes \ dirichletNodes`. -/
def mhdEnforceBoundaryNodes [DecidableEq ι] (slipNodes dirichletNodes : Finset ι)
    (normal : ι → EuclideanSpace ℝ (Fin d)) (bcVal U : ι → State d) (j : ι) : State d :=
  if j ∈ dirichletNodes then bcVal j else if j ∈ slipNodes then
    ⟨(U j).ρ, slipProj (normal j) (U j).m, (U j).E, (U j).B⟩ else U j
theorem mhdEnforceBoundaryNodes_def [DecidableEq ι] (slipNodes dirichletNodes : Finset ι)
    (normal : ι → EuclideanSpace ℝ (Fin d)) (bcVal U : ι → State d) (j : ι) :
    mhdEnforceBoundaryNodes slipNodes dirichletNodes normal bcVal U j =
      if j ∈ dirichletNodes then bcVal j else if j ∈ slipNodes then
        ⟨(U j).ρ, slipProj (normal j) (U j).m, (U j).E, (U j).B⟩ else U j := by rfl
@[simp, grind =] theorem mhdEnforceBoundaryNodes_of_mem_dirichlet [DecidableEq ι]
    {slipNodes dirichletNodes : Finset ι} {normal : ι → EuclideanSpace ℝ (Fin d)}
    {bcVal U : ι → State d} {j : ι} (hj : j ∈ dirichletNodes) :
    mhdEnforceBoundaryNodes slipNodes dirichletNodes normal bcVal U j = bcVal j := by
  rw [mhdEnforceBoundaryNodes_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
theorem mhdEnforceBoundaryNodes_slip_impermeable [DecidableEq ι]
    {slipNodes dirichletNodes : Finset ι} {normal : ι → EuclideanSpace ℝ (Fin d)}
    {bcVal U : ι → State d} {j : ι}
    (hnd : j ∉ dirichletNodes) (hs : j ∈ slipNodes) (hn : ‖normal j‖ = 1) :
    ⟪(mhdEnforceBoundaryNodes slipNodes dirichletNodes normal bcVal U j).m, normal j⟫ = 0 ∧
      ‖(mhdEnforceBoundaryNodes slipNodes dirichletNodes normal bcVal U j).m‖ ≤ ‖(U j).m‖ := by
  rw [mhdEnforceBoundaryNodes_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnd,
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  exact ⟨inner_slipProj_unit_normal hn (U j).m, norm_slipProj_le hn (U j).m⟩

end NodalBoundaryAndCleaning

end TimeStepping

end

end Papers.arxiv_2404_09311
