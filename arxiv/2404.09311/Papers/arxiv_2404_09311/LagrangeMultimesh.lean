module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Papers.arxiv_2404_09311.NodalViscosity

import Mathlib.Analysis.Convex.Hull
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact

/-!
# High-Order Lagrange Finite Elements, Multimesh MHD Stabilization, and Algorithm 1

Formalizes the arbitrary-degree (`P_k`, `k ≥ 1`) conforming simplicial Lagrange finite element
operators, high-order Guermond–Nazarov viscous MHD Galerkin discretization, elliptic-smoothed PDE
residual projection, composite four-field residual artificial viscosity, single time-step
transition of the high-order MHD solver, and concrete `P_k` (`P_2`, `P_3`) multimesh witnesses
from Dao–Nazarov (`arXiv:2404.09311v1`, 2024-04-14), proved under standard Lean axioms:

1. **Cellwise `P_k` Lagrange basis, partition of unity, and mass matrices** (Section 2.1, line
146): `cellDofs`, `card_cellDofs`, `patchVerts`, `cellShape`,
   `cellShape_dof`, `cellShape_mem_polyFunSubmodule`, `cellShape_dof_node`,
   `sum_cellShape_cellDofs`, `sum_cellShape_univ`, `evalOnCell`, `gradOnCell`, `consistentMass`,
   `lumpedMass`, and `lumpedMass_eq_sum_consistentMass`.
2. **High-order `P_k` viscous MHD Galerkin formulation, residual projection, and solver step**
   (Section 3, line 324, Section 3.1.2, line 359, Section 3.4): `cellViscousForm`,
   `viscousForm`, `mhdEvalOnCell`, `mhdViscousForm`, `SolvesViscousMHDGalerkin`,
   `smoothedResidualBilinear`, `SolvesSmoothedResidualProjection`, `localOscillation`,
   `smoothnessIndicator`, `residualNormalization`, `mhdResidualViscosity`,
   `SolvesDivCleaningPoisson`, `SolvesGradientProjection`, and `IsAlgorithm1Step`.
3. **Concrete 1D high-order `P_k` (`P_2`, `P_3`) multimesh witnesses** (Section 2.1, Figure 1,
lines 125–128, 154, 598):
   `uniformIntervalLagrangeMesh` and `uniformIntervalFineMesh`, proving exact node coincidence and
   `k`-independent interior first-order viscosity `(1 / 2) * lamMax i / h`.

## Source correspondence

* `mhd2.tex` (`arXiv:2404.09311v1`): Sections 2.1, 3, 3.1.2, 3.2,
  3.4, and 4.2.

## Formalization Notes

In Section 3.2 equation `\label{eq:cfl}`, the step-size update of the time-stepping loop is
formalized with `inverseCflTimeStep`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory Set FiniteElement
open scoped Matrix RealInnerProductSpace

noncomputable section

private lemma one_mem_polyFunSubmodule_euclidean (d k : ℕ) :
    (1 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨1, by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_one]; exact Nat.zero_le k,
    fun _ ↦ by simp⟩

private lemma continuous_of_mem_polyFunSubmodule_euclidean {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) : Continuous f := by
  obtain ⟨p, _, hfp⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
  rw [show f = (fun y ↦ MvPolynomial.eval y p) ∘ WithLp.ofLp from funext hfp]
  exact Continuous.comp (MvPolynomial.continuous_eval p)
    (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)

/-- Component index `Fin 2 ⊕ (Fin 2 × Fin d)` of the `2 d + 2` scalar conserved MHD variables. -/
abbrev MHDComp (d : ℕ) : Type := Fin 2 ⊕ (Fin 2 × Fin d)

/-- Bijection between nodal conserved MHD states `ι → State d` and scalar degree-of-freedom
vectors `(ι × MHDComp d) → ℝ`. -/
def mhdStateEquivVec {d : ℕ} {ι : Type*} : (ι → State d) ≃ (ι × MHDComp d → ℝ) where
  toFun U p := match p.2 with
    | Sum.inl 0 => (U p.1).ρ | Sum.inl 1 => (U p.1).E
    | Sum.inr (0, a) => (U p.1).m a | Sum.inr (1, a) => (U p.1).B a
  invFun v i :=
    { ρ := v (i, Sum.inl 0), m := WithLp.toLp 2 fun a ↦ v (i, Sum.inr (0, a))
      E := v (i, Sum.inl 1), B := WithLp.toLp 2 fun a ↦ v (i, Sum.inr (1, a)) }
  left_inv _ := by ext i <;> rfl
  right_inv v := by ext ⟨i, c⟩; rcases c with s | ⟨s, _⟩ <;> fin_cases s <;> rfl

namespace ConformingLagrangeMesh

theorem nonempty_cell_of_nonempty_node {d k : ℕ} [NeZero d] [NeZero k] {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] [Nonempty ι]
    (M : ConformingLagrangeMesh d k κ ι) : Nonempty κ := by
  obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨K, _, _⟩ := M.node_covered i; exact ⟨K⟩

variable {d k : ℕ} [NeZero d] [NeZero k] {κ ι : Type*} [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι] (M : ConformingLagrangeMesh d k κ ι)

/-! ### 1. Cellwise `P_k` Lagrange Basis, Partition of Unity, Evaluation, and Mass Matrices -/

theorem cellClosedInterior_isCompact (K : κ) : IsCompact (M.cell K).closedInterior := by
  rw [← (M.cell K).convexHull_eq_closedInterior]
  exact (Set.finite_range (M.cell K).points).isCompact_convexHull ℝ
private lemma cellClosedInterior_measurableSet (K : κ) :
    MeasurableSet (M.cell K).closedInterior :=
  (M.cellClosedInterior_isCompact K).isClosed.measurableSet

/-- Set `I(K)` of global Lagrange degree-of-freedom indices supported on cell `K`. -/
def cellDofs (K : κ) : Finset ι := Finset.univ.image (M.dof K)
theorem cellDofs_def (K : κ) : M.cellDofs K = Finset.univ.image (M.dof K) := by rfl
@[simp, grind =] theorem mem_cellDofs_iff {K : κ} {i : ι} :
    i ∈ M.cellDofs K ↔ ∃ α : MvPolynomial.PrincipalLattice d k, M.dof K α = i := by
  simp [cellDofs]
@[simp] theorem card_cellDofs (K : κ) : (M.cellDofs K).card = (d + k).choose k := by
  rw [cellDofs, Finset.card_image_of_injective _ (M.dof_injective K), Finset.card_univ,
    MvPolynomial.card_principalLattice]

/-- Set `I(S_i)` of global Lagrange nodes belonging to at least one cell of the patch `S_i`. -/
def patchVerts (i : ι) : Finset ι := (M.patchCells i).biUnion M.cellDofs
theorem patchVerts_def (i : ι) : M.patchVerts i = (M.patchCells i).biUnion M.cellDofs := by rfl
@[simp, grind =] theorem mem_patchVerts_iff {i j : ι} :
    j ∈ M.patchVerts i ↔ ∃ K ∈ M.patchCells i, j ∈ M.cellDofs K := by simp [patchVerts]
theorem mem_patchVerts_self (i : ι) : i ∈ M.patchVerts i := by
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (M.mem_patchVerts_iff).mpr
    ⟨K, hK, (M.mem_cellDofs_iff).mpr ((M.mem_patchCells_iff).mp hK)⟩
theorem patchVerts_nonempty (i : ι) : (M.patchVerts i).Nonempty := ⟨i, M.mem_patchVerts_self i⟩

/-- Local degree-`k` polynomial restriction `φ_i|_K : ℝ^d → ℝ` via Bos's nodal basis. -/
def cellShape (K : κ) (i : ι) : EuclideanSpace ℝ (Fin d) → ℝ :=
  if h : i ∈ M.cellDofs K then
    (((M.cell K).isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis
      (Classical.choose ((M.mem_cellDofs_iff).mp h)) : EuclideanSpace ℝ (Fin d) → ℝ) else 0
@[simp] theorem cellShape_dof (K : κ) (α : MvPolynomial.PrincipalLattice d k) :
    M.cellShape K (M.dof K α) =
      (((M.cell K).isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis α :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hmem : M.dof K α ∈ M.cellDofs K := (M.mem_cellDofs_iff).mpr ⟨α, rfl⟩
  simp only [cellShape, hmem, ↓reduceDIte]
  rw [M.dof_injective K (Classical.choose_spec ((M.mem_cellDofs_iff).mp hmem))]
theorem cellShape_of_notMem {K : κ} {i : ι} (h : i ∉ M.cellDofs K) : M.cellShape K i = 0 := by
  simp [cellShape, h]
theorem cellShape_mem_polyFunSubmodule (K : κ) (i : ι) :
    M.cellShape K i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  by_cases h : i ∈ M.cellDofs K
  · obtain ⟨α, rfl⟩ := (M.mem_cellDofs_iff).mp h; rw [M.cellShape_dof]
    exact (((M.cell K).isUnisolvent_polyFunSubmodule_euclidean_principalNode k).nodalBasis α).2
  · rw [M.cellShape_of_notMem h]; exact Submodule.zero_mem _
@[simp, grind =] theorem cellShape_dof_node (K : κ) (α β : MvPolynomial.PrincipalLattice d k) :
    M.cellShape K (M.dof K α) (M.node (M.dof K β)) = if α = β then 1 else 0 := by
  let hU := (M.cell K).isUnisolvent_polyFunSubmodule_euclidean_principalNode k
  rw [M.cellShape_dof, ← M.cell_principalNode_eq]
  by_cases hab : α = β
  · subst hab; simp only [↓reduceIte]; exact hU.apply_nodalBasis_self α
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]; exact hU.apply_nodalBasis_of_ne hab

theorem sum_cellShape_cellDofs (K : κ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ M.cellDofs K, M.cellShape K j x = 1 := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (∑ j ∈ M.cellDofs K, M.cellShape K j) - 1
  have hg_mem : g ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ ↦ M.cellShape_mem_polyFunSubmodule K j)
      (one_mem_polyFunSubmodule_euclidean d k)
  have hg_zero : g = 0 :=
    (M.cell K).eq_zero_of_forall_apply_euclidean_principalNode_eq_zero hg_mem fun β ↦ by
      simp only [g, Pi.sub_apply, Finset.sum_apply, Pi.one_apply]
      rw [M.cell_principalNode_eq, cellDofs,
        Finset.sum_image (fun a _ b _ h ↦ M.dof_injective K h)]
      simp_rw [M.cellShape_dof_node]; simp
  have hx := congrFun hg_zero x
  simp only [g, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, Pi.zero_apply] at hx; linarith

theorem sum_cellShape_univ (K : κ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : ι, M.cellShape K j x = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (M.cellDofs K))]
  · exact M.sum_cellShape_cellDofs K x
  · intro j _ hj; rw [M.cellShape_of_notMem hj]; rfl

/-- Cellwise degree-`k` Lagrange evaluation `u_h|_K(x) = ∑_{j ∈ I(K)} u_j φ_j|_K(x)`. -/
def evalOnCell (K : κ) (u : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ M.cellDofs K, u j * M.cellShape K j x
theorem evalOnCell_apply (K : κ) (u : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.evalOnCell K u x = ∑ j ∈ M.cellDofs K, u j * M.cellShape K j x := by rfl
theorem evalOnCell_mem_polyFunSubmodule (K : κ) (u : ι → ℝ) :
    M.evalOnCell K u ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  rw [show M.evalOnCell K u = ∑ j ∈ M.cellDofs K, u j • M.cellShape K j by
    ext x; simp [evalOnCell_apply, Finset.sum_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (u j)
    (M.cellShape_mem_polyFunSubmodule K j)
@[simp, grind =] theorem evalOnCell_dof_node (K : κ) (u : ι → ℝ)
    (α : MvPolynomial.PrincipalLattice d k) :
    M.evalOnCell K u (M.node (M.dof K α)) = u (M.dof K α) := by
  rw [evalOnCell_apply, cellDofs, Finset.sum_image (fun a _ b _ h ↦ M.dof_injective K h)]
  simp_rw [M.cellShape_dof_node]; simp

/-- Spatial gradient `∇(u_h|_K)(x)` of a degree-`k` finite element field on cell `K`. -/
def gradOnCell (K : κ) (u : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (M.evalOnCell K u) x
@[simp, grind =] theorem gradOnCell_apply (K : κ) (u : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.gradOnCell K u x = gradient (M.evalOnCell K u) x := by rfl

/-- Consistent `P_k` mass matrix entry `m_{ij} = ∑_{K ∈ T_h} ∫_K φ_j|_K(x) φ_i|_K(x) dx`. -/
def consistentMass (i j : ι) : ℝ :=
  ∑ K : κ, ∫ x in (M.cell K).closedInterior, M.cellShape K j x * M.cellShape K i x ∂volume
theorem consistentMass_def (i j : ι) : M.consistentMass i j =
    ∑ K : κ, ∫ x in (M.cell K).closedInterior, M.cellShape K j x * M.cellShape K i x ∂volume := by
  rfl

/-- Lumped `P_k` mass matrix entry `m_i = ∑_{K ∈ S_i} ∫_K φ_i|_K(x) dx`. -/
def lumpedMass (i : ι) : ℝ :=
  ∑ K ∈ M.patchCells i, ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume
theorem lumpedMass_def (i : ι) : M.lumpedMass i =
    ∑ K ∈ M.patchCells i, ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume := by rfl
theorem lumpedMass_eq_sum_consistentMass (i : ι) :
    M.lumpedMass i = ∑ j : ι, M.consistentMass i j := by
  rw [lumpedMass_def]; simp_rw [consistentMass_def]; rw [Finset.sum_comm]
  have hall : ∀ K : κ,
      ∑ j : ι, ∫ x in (M.cell K).closedInterior, M.cellShape K j x * M.cellShape K i x ∂volume =
        ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume := fun K ↦ by
    have hint : ∀ j : ι, IntegrableOn (fun x ↦ M.cellShape K j x * M.cellShape K i x)
        (M.cell K).closedInterior volume := fun j ↦
      ((continuous_of_mem_polyFunSubmodule_euclidean (M.cellShape_mem_polyFunSubmodule K j)).mul
        (continuous_of_mem_polyFunSubmodule_euclidean
          (M.cellShape_mem_polyFunSubmodule K i))).continuousOn.integrableOn_compact
        (M.cellClosedInterior_isCompact K)
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
    congr 1; ext x; rw [← Finset.sum_mul, M.sum_cellShape_univ K x, one_mul]
  simp_rw [hall]
  refine Finset.sum_subset (Finset.subset_univ (M.patchCells i)) fun K _ hK ↦ ?_
  have hnot : i ∉ M.cellDofs K := by rwa [M.mem_cellDofs_iff, ← M.mem_patchCells_iff]
  rw [M.cellShape_of_notMem hnot]; simp

/-! ### 2. High-Order `P_k` Viscous MHD Galerkin System, Residual Smoothing, and Algorithm 1 -/

/-- Continuous linear adjoint `J_Kᵀ` of `equilateralAffineEquiv` on coarse cell `K`. -/
def cellJacobianAdj (K : κ) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (equilateralAffineEquiv (M.cell K)).toContinuousAffineEquiv.toContinuousAffineMap.contLinear
    |>.adjoint

/-- High-order cellwise Guermond–Nazarov viscous bilinear form. -/
def cellViscousForm (K : κ) (ε u v : ι → ℝ) : ℝ :=
  ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
    ⟪M.cellJacobianAdj K (M.gradOnCell K u x), M.cellJacobianAdj K (M.gradOnCell K v x)⟫ ∂volume
theorem cellViscousForm_def (K : κ) (ε u v : ι → ℝ) : M.cellViscousForm K ε u v =
    ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
      ⟪M.cellJacobianAdj K (M.gradOnCell K u x),
        M.cellJacobianAdj K (M.gradOnCell K v x)⟫ ∂volume := by rfl

/-- Global high-order Guermond–Nazarov viscous bilinear form `b(u_h, v_h) = ∑_K b_K(u_h, v_h)`. -/
def viscousForm (ε u v : ι → ℝ) : ℝ := ∑ K : κ, M.cellViscousForm K ε u v
theorem viscousForm_def (ε u v : ι → ℝ) :
    M.viscousForm ε u v = ∑ K : κ, M.cellViscousForm K ε u v := by rfl
theorem viscousForm_symm (ε u v : ι → ℝ) : M.viscousForm ε u v = M.viscousForm ε v u := by
  simp_rw [M.viscousForm_def, M.cellViscousForm_def]
  exact Finset.sum_congr rfl fun K _ ↦ by congr 1; ext x; rw [real_inner_comm]
theorem viscousForm_self_nonneg {ε : ι → ℝ}
    (hε : ∀ K : κ, ∀ x ∈ (M.cell K).closedInterior, 0 ≤ M.evalOnCell K ε x) (u : ι → ℝ) :
    0 ≤ M.viscousForm ε u u := by
  rw [M.viscousForm_def]; refine Finset.sum_nonneg fun K _ ↦ ?_; rw [M.cellViscousForm_def]
  refine setIntegral_nonneg (M.cellClosedInterior_measurableSet K) fun x hx ↦ ?_
  rw [real_inner_self_eq_norm_sq]; exact mul_nonneg (hε K x hx) (sq_nonneg _)

/-- Cellwise degree-`k` conserved MHD state field `(ρ_h, m_h, E_h, B_h)|_K` on cell `K`. -/
def mhdEvalOnCell (K : κ) (U : ι → State d) (x : EuclideanSpace ℝ (Fin d)) : State d :=
  { ρ := M.evalOnCell K (fun j ↦ (U j).ρ) x
    m := WithLp.toLp 2 fun a ↦ M.evalOnCell K (fun j ↦ (U j).m a) x
    E := M.evalOnCell K (fun j ↦ (U j).E) x
    B := WithLp.toLp 2 fun a ↦ M.evalOnCell K (fun j ↦ (U j).B a) x }
@[simp, grind =] theorem mhdEvalOnCell_ρ (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M.mhdEvalOnCell K U x).ρ = M.evalOnCell K (fun j ↦ (U j).ρ) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_m_apply (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (M.mhdEvalOnCell K U x).m a = M.evalOnCell K (fun j ↦ (U j).m a) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_E (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M.mhdEvalOnCell K U x).E = M.evalOnCell K (fun j ↦ (U j).E) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_B_apply (K : κ) (U : ι → State d)
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (M.mhdEvalOnCell K U x).B a = M.evalOnCell K (fun j ↦ (U j).B a) x := by rfl
@[simp, grind =] theorem mhdEvalOnCell_dof_node (K : κ) (U : ι → State d)
    (α : MvPolynomial.PrincipalLattice d k) :
    M.mhdEvalOnCell K U (M.node (M.dof K α)) = U (M.dof K α) := by ext <;> simp

/-- Componentwise high-order Guermond–Nazarov viscous bilinear form `b(U_h, V_h)`. -/
def mhdViscousForm (ε : ι → ℝ) (U V : ι → State d) : ℝ :=
  M.viscousForm ε (fun j ↦ (U j).ρ) (fun j ↦ (V j).ρ) +
    (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (V j).m a)) +
    M.viscousForm ε (fun j ↦ (U j).E) (fun j ↦ (V j).E) +
    ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (V j).B a)
theorem mhdViscousForm_def (ε : ι → ℝ) (U V : ι → State d) : M.mhdViscousForm ε U V =
    M.viscousForm ε (fun j ↦ (U j).ρ) (fun j ↦ (V j).ρ) +
    (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (V j).m a)) +
    M.viscousForm ε (fun j ↦ (U j).E) (fun j ↦ (V j).E) +
    ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (V j).B a) := by rfl
theorem mhdViscousForm_symm (ε : ι → ℝ) (U V : ι → State d) :
    M.mhdViscousForm ε U V = M.mhdViscousForm ε V U := by
  have hm : (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (V j).m a)) =
      ∑ a : Fin d, M.viscousForm ε (fun j ↦ (V j).m a) (fun j ↦ (U j).m a) :=
    Finset.sum_congr rfl fun a _ ↦ M.viscousForm_symm ε _ _
  have hB : (∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (V j).B a)) =
      ∑ a : Fin d, M.viscousForm ε (fun j ↦ (V j).B a) (fun j ↦ (U j).B a) :=
    Finset.sum_congr rfl fun a _ ↦ M.viscousForm_symm ε _ _
  rw [mhdViscousForm_def, mhdViscousForm_def, M.viscousForm_symm ε _ (fun j ↦ (V j).ρ),
    M.viscousForm_symm ε _ (fun j ↦ (V j).E), hm, hB]
theorem mhdViscousForm_self_nonneg {ε : ι → ℝ}
    (hε : ∀ K : κ, ∀ x ∈ (M.cell K).closedInterior, 0 ≤ M.evalOnCell K ε x) (U : ι → State d) :
    0 ≤ M.mhdViscousForm ε U U := by
  rw [mhdViscousForm_def]
  have hm : 0 ≤ ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).m a) (fun j ↦ (U j).m a) :=
    Finset.sum_nonneg fun a _ ↦ M.viscousForm_self_nonneg hε _
  have hB : 0 ≤ ∑ a : Fin d, M.viscousForm ε (fun j ↦ (U j).B a) (fun j ↦ (U j).B a) :=
    Finset.sum_nonneg fun a _ ↦ M.viscousForm_self_nonneg hε _
  linarith [M.viscousForm_self_nonneg hε (fun j ↦ (U j).ρ),
    M.viscousForm_self_nonneg hε (fun j ↦ (U j).E), hm, hB]

/-- Semi-discrete viscosity-regularized degree-`k` MHD Galerkin formulation on `[0, tHat]`. -/
def SolvesViscousMHDGalerkin (γ tHat : ℝ) (ε : ℝ → ι → ℝ) (U : ℝ → ι → State d) : Prop :=
  ∀ t ∈ Set.Icc 0 tHat, ∀ V : ι → State d,
    (∑ K : κ, ∫ x in (M.cell K).closedInterior,
      stateInner (timeDeriv (fun s y ↦ M.mhdEvalOnCell K (U s) y) t x)
        (M.mhdEvalOnCell K V x) ∂volume) +
    (∑ K : κ, ∫ x in (M.cell K).closedInterior,
      stateInner (divFlux γ (fun s y ↦ M.mhdEvalOnCell K (U s) y) t x)
        (M.mhdEvalOnCell K V x) ∂volume) + M.mhdViscousForm (ε t) (U t) V = 0

/-- Elliptic-smoothed `L² + H¹` residual projection bilinear form on `ConformingLagrangeMesh`. -/
def smoothedResidualBilinear (p : ℝ) (u v : ι → ℝ) : ℝ :=
  (∑ K : κ, ∫ x in (M.cell K).closedInterior, M.evalOnCell K u x * M.evalOnCell K v x ∂volume) +
    ∑ K : κ, ((M.cellVol K) ^ ((2 : ℝ) / (d : ℝ)) / p) *
      ∫ x in (M.cell K).closedInterior, ⟪M.gradOnCell K u x, M.gradOnCell K v x⟫ ∂volume
theorem smoothedResidualBilinear_def (p : ℝ) (u v : ι → ℝ) : M.smoothedResidualBilinear p u v =
    (∑ K : κ, ∫ x in (M.cell K).closedInterior, M.evalOnCell K u x * M.evalOnCell K v x ∂volume) +
    ∑ K : κ, ((M.cellVol K) ^ ((2 : ℝ) / (d : ℝ)) / p) *
      ∫ x in (M.cell K).closedInterior, ⟪M.gradOnCell K u x, M.gradOnCell K v x⟫ ∂volume := by rfl
theorem smoothedResidualBilinear_symm (p : ℝ) (u v : ι → ℝ) :
    M.smoothedResidualBilinear p u v = M.smoothedResidualBilinear p v u := by
  rw [smoothedResidualBilinear_def, smoothedResidualBilinear_def]; congr 1
  · exact Finset.sum_congr rfl fun K _ ↦ by congr 1; ext x; exact mul_comm _ _
  · exact Finset.sum_congr rfl fun K _ ↦ by congr 2; ext x; exact real_inner_comm _ _
theorem sum_l2_sq_le_smoothedResidualBilinear {p : ℝ} (hp : 0 < p) (u : ι → ℝ) :
    (∑ K : κ, ∫ x in (M.cell K).closedInterior, (M.evalOnCell K u x) ^ 2 ∂volume) ≤
      M.smoothedResidualBilinear p u u := by
  rw [smoothedResidualBilinear_def]
  have h1 : (∑ K : κ, ∫ x in (M.cell K).closedInterior, (M.evalOnCell K u x) ^ 2 ∂volume) =
      ∑ K : κ, ∫ x in (M.cell K).closedInterior,
        M.evalOnCell K u x * M.evalOnCell K u x ∂volume :=
    Finset.sum_congr rfl fun K _ ↦ by congr 1; ext x; exact sq (M.evalOnCell K u x)
  have hsmooth : 0 ≤ ∑ K : κ, ((M.cellVol K) ^ ((2 : ℝ) / (d : ℝ)) / p) *
      ∫ x in (M.cell K).closedInterior, ⟪M.gradOnCell K u x, M.gradOnCell K u x⟫ ∂volume :=
    Finset.sum_nonneg fun K _ ↦ mul_nonneg
      (div_nonneg (Real.rpow_nonneg (by rw [M.cellVol_def]; exact (M.cellVol_pos K).le) _) hp.le)
      (setIntegral_nonneg (M.cellClosedInterior_measurableSet K) fun _ _ ↦ by
        rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
  linarith

/-- Variational characterization of the elliptic-smoothed scalar `P_k` residual `R : ι → ℝ`. -/
def SolvesSmoothedResidualProjection (p : ℝ) (rawRes : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (R : ι → ℝ) : Prop := ∀ v : ι → ℝ, M.smoothedResidualBilinear p R v =
      ∑ K : κ, ∫ x in (M.cell K).closedInterior, rawRes K x * M.evalOnCell K v x ∂volume

/-- Four-field MHD elliptic-smoothed residual projection against `|D_τ U_h + ∇ · F_a(U_h)|`. -/
def SolvesMHDSmoothedResidualProjection (γ p : ℝ) (dtU U R : ι → State d) : Prop :=
  M.SolvesSmoothedResidualProjection p (fun K x ↦ |(M.mhdEvalOnCell K dtU x).ρ +
    (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K U y) 0 x).ρ|) (fun j ↦ (R j).ρ) ∧
  (∀ a : Fin d, M.SolvesSmoothedResidualProjection p (fun K x ↦ |(M.mhdEvalOnCell K dtU x).m a +
    (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K U y) 0 x).m a|) (fun j ↦ (R j).m a)) ∧
  M.SolvesSmoothedResidualProjection p (fun K x ↦ |(M.mhdEvalOnCell K dtU x).E +
    (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K U y) 0 x).E|) (fun j ↦ (R j).E) ∧
  (∀ a : Fin d, M.SolvesSmoothedResidualProjection p (fun K x ↦ |(M.mhdEvalOnCell K dtU x).B a +
    (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K U y) 0 x).B a|) (fun j ↦ (R j).B a))

/-- Local coarse-patch nodal oscillation `max_{j ∈ I(S_i)} x_j - min_{j ∈ I(S_i)} x_j`. -/
def localOscillation (x : ι → ℝ) (i : ι) : ℝ :=
  (M.patchVerts i).sup' (M.patchVerts_nonempty i) x -
    (M.patchVerts i).inf' (M.patchVerts_nonempty i) x
theorem localOscillation_def (x : ι → ℝ) (i : ι) : M.localOscillation x i =
    (M.patchVerts i).sup' (M.patchVerts_nonempty i) x -
      (M.patchVerts i).inf' (M.patchVerts_nonempty i) x := by rfl

/-- Nodal smoothness indicator `θ_i = M.localOscillation x i / globalOscillation x ∈ [0, 1]`. -/
def smoothnessIndicator [Nonempty ι] (x : ι → ℝ) (i : ι) : ℝ :=
  M.localOscillation x i / globalOscillation x
theorem smoothnessIndicator_def [Nonempty ι] (x : ι → ℝ) (i : ι) :
    M.smoothnessIndicator x i = M.localOscillation x i / globalOscillation x := by rfl
theorem smoothnessIndicator_mem_Icc [Nonempty ι] (x : ι → ℝ) (i : ι) :
    M.smoothnessIndicator x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [smoothnessIndicator_def]
  have hloc : 0 ≤ M.localOscillation x i := by
    rw [localOscillation_def]
    linarith [Finset.inf'_le x (M.mem_patchVerts_self i),
      Finset.le_sup' x (M.mem_patchVerts_self i)]
  have hle : M.localOscillation x i ≤ globalOscillation x := by
    rw [localOscillation_def, globalOscillation_def]
    have hsup : (M.patchVerts i).sup' (M.patchVerts_nonempty i) x ≤
        Finset.univ.sup' Finset.univ_nonempty x :=
      (Finset.sup'_le_iff _ _).mpr fun j _ ↦ Finset.le_sup' x (Finset.mem_univ j)
    have hinf : Finset.univ.inf' Finset.univ_nonempty x ≤
        (M.patchVerts i).inf' (M.patchVerts_nonempty i) x :=
      (Finset.le_inf'_iff _ _).mpr fun j _ ↦ Finset.inf'_le x (Finset.mem_univ j)
    linarith
  rcases (hloc.trans hle).eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg hloc hpos.le, (div_le_one hpos).mpr hle⟩

/-- Total `d`-dimensional Lebesgue measure `|Ω| = ∑_{K ∈ T_h} |K|`. -/
def meshDomainVol : ℝ := ∑ K : κ, M.cellVol K
theorem meshDomainVol_def : M.meshDomainVol = ∑ K : κ, M.cellVol K := by rfl
theorem meshDomainVol_pos [Nonempty ι] : 0 < M.meshDomainVol := by
  have := M.nonempty_cell_of_nonempty_node; rw [meshDomainVol_def]
  exact Finset.sum_pos (fun K _ ↦ by rw [M.cellVol_def]; exact M.cellVol_pos K)
    Finset.univ_nonempty

/-- Domain mean `x̄_h = (1 / |Ω|) ∑_{K ∈ T_h} ∫_K x_h(y) dy` of a `P_k` finite element field. -/
def feDomainMean (x : ι → ℝ) : ℝ :=
  (∑ K : κ, ∫ y in (M.cell K).closedInterior, M.evalOnCell K x y ∂volume) / M.meshDomainVol

/-- Global `L^∞(Ω)` supremum norm `max_{K ∈ T_h} sup_{y ∈ K} |x_h(y)|` of a `P_k` field. -/
def feSupNorm [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
    fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y|) '' (M.cell K).closedInterior)
theorem feSupNorm_def [Nonempty ι] (x : ι → ℝ) : M.feSupNorm x = Finset.univ.sup'
    (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
    fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y|) '' (M.cell K).closedInterior) := by rfl

/-- Global `L^∞(Ω)` mean-deviation norm `‖x_h - x̄_h‖_{L^∞(Ω)}` of a `P_k` field. -/
def feMeanDevNorm [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
    fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y - M.feDomainMean x|) '' (M.cell K).closedInterior)

private lemma abs_sub_le_sup_cell_sSup [Nonempty ι] (x : ι → ℝ) (c : ℝ) (j : ι) :
    |x j - c| ≤ Finset.univ.sup'
      (by have := M.nonempty_cell_of_nonempty_node; exact Finset.univ_nonempty)
      (fun K ↦ sSup ((fun y ↦ |M.evalOnCell K x y - c|) '' (M.cell K).closedInterior)) := by
  have := M.nonempty_cell_of_nonempty_node; obtain ⟨K, α, hα⟩ := M.node_covered j
  have hpt : M.node (M.dof K α) ∈ (M.cell K).closedInterior := by
    rw [← M.cell_principalNode_eq]; exact (M.cell K).principalNode_mem_closedInterior α
  have hcont : Continuous fun y ↦ |M.evalOnCell K x y - c| :=
    ((continuous_of_mem_polyFunSubmodule_euclidean (M.evalOnCell_mem_polyFunSubmodule K x)).sub
      continuous_const).abs
  have hbdd := (M.cellClosedInterior_isCompact K).bddAbove_image hcont.continuousOn
  have hev : |M.evalOnCell K x (M.node (M.dof K α)) - c| = |x j - c| := by
    rw [M.evalOnCell_dof_node, hα]
  exact (hev ▸ le_csSup hbdd (Set.mem_image_of_mem _ hpt)).trans (Finset.le_sup'
    (fun K' ↦ sSup ((fun y ↦ |M.evalOnCell K' x y - c|) '' (M.cell K').closedInterior))
    (Finset.mem_univ K))

/-- Smoothness-weighted `P_k` residual normalization `Ψ_i(x_h)`. -/
def residualNormalization [Nonempty ι] (x : ι → ℝ) (epsSafety : ℝ) (i : ι) : ℝ :=
  (1 / 4 : ℝ) * M.feMeanDevNorm x * (1 - M.smoothnessIndicator x i) + epsSafety * M.feSupNorm x
theorem residualNormalization_def [Nonempty ι] (x : ι → ℝ) (epsSafety : ℝ) (i : ι) :
    M.residualNormalization x epsSafety i =
      (1 / 4 : ℝ) * M.feMeanDevNorm x * (1 - M.smoothnessIndicator x i) +
        epsSafety * M.feSupNorm x := by rfl
theorem residualNormalization_nonneg [Nonempty ι] (x : ι → ℝ) {epsSafety : ℝ} (he : 0 ≤ epsSafety)
    (i : ι) : 0 ≤ M.residualNormalization x epsSafety i := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hdev : 0 ≤ M.feMeanDevNorm x :=
    (abs_nonneg _).trans (M.abs_sub_le_sup_cell_sSup x (M.feDomainMean x) j₀)
  have hsup : 0 ≤ M.feSupNorm x := (abs_nonneg _).trans
    (by simpa [feSupNorm_def, sub_zero] using M.abs_sub_le_sup_cell_sSup x 0 j₀)
  have hθ : 0 ≤ 1 - M.smoothnessIndicator x i :=
    sub_nonneg.mpr (M.smoothnessIndicator_mem_Icc x i).2
  rw [residualNormalization_def]; positivity
theorem residualNormalization_pos [Nonempty ι] {x : ι → ℝ} {epsSafety : ℝ} (hx : ∃ j : ι, x j ≠ 0)
    (he : 0 < epsSafety) (i : ι) : 0 < M.residualNormalization x epsSafety i := by
  obtain ⟨j₀, hj₀⟩ := hx
  have hdev : 0 ≤ M.feMeanDevNorm x :=
    (abs_nonneg _).trans (M.abs_sub_le_sup_cell_sSup x (M.feDomainMean x) j₀)
  have hsup : 0 < M.feSupNorm x := (abs_pos.mpr hj₀).trans_le
    (by simpa [feSupNorm_def, sub_zero] using M.abs_sub_le_sup_cell_sSup x 0 j₀)
  have hθ : 0 ≤ 1 - M.smoothnessIndicator x i :=
    sub_nonneg.mpr (M.smoothnessIndicator_mem_Icc x i).2
  have h1 : 0 ≤ (1 / 4 : ℝ) * M.feMeanDevNorm x * (1 - M.smoothnessIndicator x i) :=
    mul_nonneg (mul_nonneg (by norm_num) hdev) hθ
  rw [residualNormalization_def]; linarith [mul_pos he hsup]

/-- Composite four-field `P_k` MHD residual artificial viscosity `ε_{h,i}^{RV}(U_h)`. -/
def mhdResidualViscosity [Nonempty ι] {κf : Type*} [Fintype κf] [DecidableEq κf]
    (Mfine : SimplicialP1Mesh d κf ι) (γ epsSafety : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (U R : ι → State d) (i : ι) : ℝ :=
  M.residualNodalViscosity Mfine (mhdLocalMaxWaveSpeed Mfine γ e U)
    (mhdMaxScaledResidual R
      (M.residualNormalization (fun j ↦ (U j).ρ) epsSafety)
      (M.residualNormalization (fun j ↦ (U j).E) epsSafety)
      (M.residualNormalization (fun j ↦ ‖(U j).m‖) epsSafety)
      (M.residualNormalization (fun j ↦ ‖(U j).B‖) epsSafety)) i
theorem mhdResidualViscosity_bounds [Nonempty ι] {κf : Type*} [Fintype κf] [DecidableEq κf]
    (Mfine : SimplicialP1Mesh d κf ι) {γ epsSafety : ℝ} (heps : 0 ≤ epsSafety)
    (e : EuclideanSpace ℝ (Fin d)) (U R : ι → State d) (i : ι) :
    0 ≤ M.mhdResidualViscosity Mfine γ epsSafety e U R i ∧
      M.mhdResidualViscosity Mfine γ epsSafety e U R i ≤
        M.firstOrderNodalViscosity Mfine (mhdLocalMaxWaveSpeed Mfine γ e U) i :=
  M.residualNodalViscosity_bounds Mfine i (mhdLocalMaxWaveSpeed_nonneg Mfine γ e U i)
    (mhdMaxScaledResidual_nonneg R (M.residualNormalization_nonneg (fun j ↦ (U j).ρ) heps i))

/-- Block-diagonal `(2 d + 2) |ι|` consistent mass matrix across conserved MHD components. -/
def mhdMassMatrix : Matrix (ι × MHDComp d) (ι × MHDComp d) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then M.consistentMass p.1 q.1 else 0

private def compGalerkinRhs (ε w : ι → ℝ) (df : κ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ι) : ℝ :=
  -(∑ K : κ, ∫ x in (M.cell K).closedInterior, df K x * M.cellShape K i x ∂volume) -
    M.viscousForm ε w (Pi.single i 1)

/-- Spatial Galerkin right-hand side `F(W_h, ε_h)` of the viscous `P_k` MHD system. -/
def mhdGalerkinRhs (γ : ℝ) (ε : ι → ℝ) (W : ι → State d) (i : ι) : State d where
  ρ := M.compGalerkinRhs ε (fun j ↦ (W j).ρ)
    (fun K x ↦ (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K W y) 0 x).ρ) i
  m := WithLp.toLp 2 fun a ↦ M.compGalerkinRhs ε (fun j ↦ (W j).m a)
    (fun K x ↦ (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K W y) 0 x).m a) i
  E := M.compGalerkinRhs ε (fun j ↦ (W j).E)
    (fun K x ↦ (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K W y) 0 x).E) i
  B := WithLp.toLp 2 fun a ↦ M.compGalerkinRhs ε (fun j ↦ (W j).B a)
    (fun K x ↦ (divFlux γ (fun _ y ↦ M.mhdEvalOnCell K W y) 0 x).B a) i

/-- Discrete weak Poisson equation `(∇Ψ_p, ∇v) = -(∇ · B_h', v)` (`mhd2.tex` Section 2.3, line 203)
for the Brackbill–Barnes divergence-cleaning potential `Psi : ι → ℝ`, with homogeneous Dirichlet
data on `dirichletNodes` (reducing to natural homogeneous Neumann when `dirichletNodes = ∅`). -/
def SolvesDivCleaningPoisson (dirichletNodes : Finset ι) (U' : ι → State d) (Psi : ι → ℝ) :
    Prop :=
  (∀ j ∈ dirichletNodes, Psi j = 0) ∧
  ∀ v : ι → ℝ, (∀ j ∈ dirichletNodes, v j = 0) →
    (∑ K : κ, ∫ x in (M.cell K).closedInterior,
      ⟪M.gradOnCell K Psi x, M.gradOnCell K v x⟫ ∂volume) =
    -(∑ K : κ, ∫ x in (M.cell K).closedInterior,
      fieldDiv (fun y ↦ (M.mhdEvalOnCell K U' y).B) x * M.evalOnCell K v x ∂volume)

/-- Componentwise `L²` finite element projection `(gradPsi_h, v_h) = (∇Ψ_p, v_h)` (`mhd2.tex`
Section 2.3, line 203) determining the discrete gradient `gradPsi : ι → EuclideanSpace ℝ (Fin d)`
from `Psi : ι → ℝ`. -/
def SolvesGradientProjection (Psi : ι → ℝ) (gradPsi : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (a : Fin d) (v : ι → ℝ),
    (∑ K : κ, ∫ x in (M.cell K).closedInterior,
      M.evalOnCell K (fun j ↦ gradPsi j a) x * M.evalOnCell K v x ∂volume) =
    ∑ K : κ, ∫ x in (M.cell K).closedInterior,
      (M.gradOnCell K Psi x) a * M.evalOnCell K v x ∂volume

/-- Single time-step transition relation of Algorithm 1 for the high-order
multimesh residual-viscosity MHD solver. -/
def IsAlgorithm1Step [Nonempty ι] {κf : Type*} [Fintype κf] [DecidableEq κf] {r : ℕ}
    (Mfine : SimplicialP1Mesh d κf ι) (bt : ButcherTableau r) (γ p epsSafety cfl : ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (slipNodes dirichletNodes : Finset ι)
    (normal : ι → EuclideanSpace ℝ (Fin d)) (bcVal U dtU : ι → State d) (τ : ℝ)
    (U_next : ι → State d) (τ_next : ℝ) : Prop :=
  Mfine.node = M.node ∧
  ∃ (R U_rk : ι → State d) (W K : Fin r → (ι × MHDComp d → ℝ))
    (Psi : ι → ℝ) (gradPsi : ι → EuclideanSpace ℝ (Fin d)),
    M.SolvesMHDSmoothedResidualProjection γ p dtU U R ∧
    IsMassRKStageSolution bt M.mhdMassMatrix
      (fun w ↦ mhdStateEquivVec
        (M.mhdGalerkinRhs γ (M.mhdResidualViscosity Mfine γ epsSafety e U R)
          (mhdStateEquivVec.symm w)))
      τ (mhdStateEquivVec U) W K ∧
    U_rk = mhdStateEquivVec.symm (explicitRKStep bt τ (mhdStateEquivVec U) K) ∧
    M.SolvesDivCleaningPoisson dirichletNodes U_rk Psi ∧
    M.SolvesGradientProjection Psi gradPsi ∧
    U_next = mhdEnforceBoundaryNodes slipNodes dirichletNodes normal bcVal
      (mhdCleanMagneticPreservePressure U_rk gradPsi) ∧
    τ_next = inverseCflTimeStep Mfine cfl (mhdLocalMaxWaveSpeed Mfine γ e U_next)

theorem isAlgorithm1Step_invariants [Nonempty ι] {κf : Type*} [Fintype κf] [DecidableEq κf]
    {r : ℕ} {Mfine : SimplicialP1Mesh d κf ι} {bt : ButcherTableau r} {γ p epsSafety cfl : ℝ}
    {e : EuclideanSpace ℝ (Fin d)} {slipNodes dirichletNodes : Finset ι}
    {normal : ι → EuclideanSpace ℝ (Fin d)} {bcVal U dtU : ι → State d} {τ : ℝ}
    {U_next : ι → State d} {τ_next : ℝ}
    (hstep : M.IsAlgorithm1Step Mfine bt γ p epsSafety cfl e slipNodes dirichletNodes normal bcVal
      U dtU τ U_next τ_next) :
    Mfine.node = M.node ∧ (∀ j ∈ dirichletNodes, U_next j = bcVal j) ∧
    (∀ j, j ∉ dirichletNodes → j ∈ slipNodes → ‖normal j‖ = 1 → ⟪(U_next j).m, normal j⟫ = 0) ∧
    (0 < cfl → (∃ i : ι, 0 < mhdLocalMaxWaveSpeed Mfine γ e U_next i) → 0 < τ_next) := by
  obtain ⟨hnode, _, _, _, _, _, _, _, _, _, _, _, hUnext, hτnext⟩ := hstep
  refine ⟨hnode, fun j hj ↦ ?_, fun j hnd hs hn ↦ ?_, fun hcfl hlam ↦ ?_⟩
  · rw [hUnext, mhdEnforceBoundaryNodes_of_mem_dirichlet hj]
  · rw [hUnext]; exact (mhdEnforceBoundaryNodes_slip_impermeable hnd hs hn).1
  · rw [hτnext]; exact inverseCflTimeStep_pos Mfine hcfl hlam

private lemma evalOnCell_const (K : κ) (c : ℝ) : M.evalOnCell K (fun _ ↦ c) = fun _ ↦ c := by
  ext x; simp_rw [M.evalOnCell_apply, ← Finset.mul_sum, M.sum_cellShape_cellDofs, mul_one]

private lemma gradOnCell_const (K : κ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    M.gradOnCell K (fun _ ↦ c) x = 0 := by
  rw [M.gradOnCell_apply, M.evalOnCell_const, gradient, fderiv_const_apply, map_zero]

/-- Joint satisfiability of `IsAlgorithm1Step` on any node-matching `(M, Mfine)` multimesh for a
stationary magnetized state `U₀` with positive fast magnetosonic wave speed. -/
theorem isAlgorithm1Step_const_stationary [Nonempty ι] {κf : Type*} [Fintype κf] [DecidableEq κf]
    {Mfine : SimplicialP1Mesh d κf ι} (hnode : Mfine.node = M.node)
    (γ p epsSafety : ℝ) {cfl : ℝ} (hcfl : 0 < cfl) (e : EuclideanSpace ℝ (Fin d))
    (normal : ι → EuclideanSpace ℝ (Fin d)) (bcVal : ι → State d) (τ : ℝ) (U₀ : State d)
    (hspd : 0 < maxWaveSpeed (acousticSpeedSq γ (pressure γ U₀) U₀.ρ) (velocity U₀) U₀.B e U₀.ρ) :
    ∃ τ_next : ℝ, 0 < τ_next ∧
      M.IsAlgorithm1Step Mfine forwardEulerTableau γ p epsSafety cfl e ∅ ∅ normal bcVal
        (fun _ ↦ U₀) (fun _ ↦ ⟨0, 0, 0, 0⟩) τ (fun _ ↦ U₀) τ_next := by
  let U : ι → State d := fun _ ↦ U₀
  let Z : ι → State d := fun _ ↦ ⟨0, 0, 0, 0⟩
  have hmhd_const : ∀ K : κ, M.mhdEvalOnCell K U = fun _ ↦ U₀ := fun K ↦ by
    ext x : 1; ext <;> simp [U, M.evalOnCell_const]
  have hmhd_zero : ∀ K : κ, M.mhdEvalOnCell K Z = fun _ ↦ ⟨0, 0, 0, 0⟩ := fun K ↦ by
    ext x : 1; ext <;> simp [Z, M.evalOnCell_const]
  have hdivFlux : ∀ (K : κ) (x : EuclideanSpace ℝ (Fin d)),
      divFlux γ (fun _ y ↦ M.mhdEvalOnCell K U y) 0 x = ⟨0, 0, 0, 0⟩ := fun K x ↦ by
    simp_rw [hmhd_const K]
    ext <;> simp [divFlux_ρ, divFlux_m_apply, divFlux_E, divFlux_B_apply]
  have hvisc_const : ∀ (ε v : ι → ℝ) (c : ℝ), M.viscousForm ε (fun _ ↦ c) v = 0 := fun ε v c ↦ by
    simp_rw [M.viscousForm_def, M.cellViscousForm_def, M.gradOnCell_const, map_zero,
      inner_zero_left, mul_zero, MeasureTheory.integral_zero, Finset.sum_const_zero]
  have hrhs_zero : ∀ ε : ι → ℝ, M.mhdGalerkinRhs γ ε U = Z := fun ε ↦ by
    ext i : 1; ext <;> simp [mhdGalerkinRhs, compGalerkinRhs, U, Z, hdivFlux, hvisc_const]
  have hvec_zero : mhdStateEquivVec Z = 0 := by
    ext ⟨i, c⟩; rcases c with s | ⟨s, a⟩ <;> fin_cases s <;> rfl
  have hres : M.SolvesMHDSmoothedResidualProjection γ p Z U Z := by
    have hcomp : M.SolvesSmoothedResidualProjection p (fun _ _ ↦ 0) (fun _ ↦ 0) := fun v ↦ by
      simp_rw [M.smoothedResidualBilinear_def, M.gradOnCell_const, M.evalOnCell_const]
      simp
    refine ⟨?_, fun a ↦ ?_, ?_, fun a ↦ ?_⟩ <;>
      simpa [Z, hmhd_zero, hdivFlux] using hcomp
  let τ_next := inverseCflTimeStep Mfine cfl (mhdLocalMaxWaveSpeed Mfine γ e U)
  have hlam : ∃ i : ι, 0 < mhdLocalMaxWaveSpeed Mfine γ e U i := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨j₀, hj₀⟩ := Mfine.patchNeighbors_nonempty i₀
    refine ⟨i₀, ?_⟩
    rw [mhdLocalMaxWaveSpeed_def]
    exact hspd.trans_le (speed_le_localMaxWaveSpeed Mfine
      (fun j ↦ maxWaveSpeed (acousticSpeedSq γ (pressure γ (U j)) (U j).ρ)
        (velocity (U j)) (U j).B e (U j).ρ) hj₀)
  refine ⟨τ_next, inverseCflTimeStep_pos Mfine hcfl hlam, hnode, Z, U,
    fun _ ↦ mhdStateEquivVec U, 0, 0, 0, hres, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [isMassRKStageSolution_iff]; intro l; fin_cases l
    refine ⟨by simp [U], ?_⟩
    simp [Equiv.symm_apply_apply, U, hrhs_zero, hvec_zero]
  · simp [explicitRKStep_forwardEuler, U]
  · refine ⟨by simp, fun v _ ↦ ?_⟩
    have hfdiv : ∀ (K : κ) (x : EuclideanSpace ℝ (Fin d)),
        fieldDiv (fun y ↦ (M.mhdEvalOnCell K U y).B) x = 0 := fun K x ↦ by
      simp_rw [hmhd_const K]; simp [fieldDiv_apply]
    simp_rw [Pi.zero_def, M.gradOnCell_const, hfdiv]
    simp
  · intro a v
    simp_rw [Pi.zero_def, M.evalOnCell_const, M.gradOnCell_const]
  · ext j : 1
    have hclean : mhdCleanMagneticPreservePressure U 0 j = U₀ := by
      ext <;> simp [U, mhdCleanMagneticPreservePressure_ρ, mhdCleanMagneticPreservePressure_m,
        mhdCleanMagneticPreservePressure_E]
    simp [mhdEnforceBoundaryNodes_def, hclean, U]

end ConformingLagrangeMesh

/-! ### 3. Concrete High-Order `P_k` (`P_2`, `P_3`) 1D Multimesh Witnesses and CFL Scaling -/

/-- Coarse degree-`k` (`k ≥ 1`) conforming Lagrange mesh of `n ≥ 1` equal intervals of width
`h > 0` on `[0, n h]`, with `n * k + 1` equispaced global Lagrange nodes at spacing `h / k`. -/
def uniformIntervalLagrangeMesh {h : ℝ} (hh : 0 < h) (n k : ℕ) [NeZero n] [NeZero k] :
    ConformingLagrangeMesh 1 k (Fin n) (Fin (n * k + 1)) where
  cell K := SimplicialP1Mesh.euclideanIntervalSimplex
    (a := (K : ℝ) * h) (b := ((K : ℝ) + 1) * h) (by linarith)
  node i := WithLp.toLp 2 ![(i : ℝ) * (h / (k : ℝ))]
  dof K α := ⟨K.val * k + MvPolynomial.barycentricSlack α, by
    have hK := Nat.mul_le_mul_right k (Nat.succ_le_of_lt K.isLt)
    have hα := MvPolynomial.barycentricSlack_le α; linarith⟩
  cell_principalNode_eq K α := by
    have hk : 0 < k := NeZero.pos k
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    rw [Affine.Simplex.principalNode_fin_one_of_pos _ hk α]; ext m; fin_cases m
    simp only [Fin.zero_eta, SimplicialP1Mesh.euclideanIntervalSimplex_points,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_add, WithLp.ofLp_smul,
      WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_mul]
    field_simp [hk0]; ring
  dof_injective K α β hab := by
    have hv : K.val * k + MvPolynomial.barycentricSlack α =
        K.val * k + MvPolynomial.barycentricSlack β := congrArg Fin.val hab
    have hα := MvPolynomial.sum_add_barycentricSlack α
    have hβ := MvPolynomial.sum_add_barycentricSlack β
    rw [Fin.sum_univ_one] at hα hβ
    exact Subtype.ext (funext fun j ↦ by fin_cases j; dsimp; omega)
  cellVol_pos K := by rw [SimplicialP1Mesh.volume_real_euclideanIntervalSimplex]; linarith
  node_covered i := by
    have hk : 0 < k := NeZero.pos k
    rcases Nat.lt_or_ge i.val (n * k) with hlt | hge
    · let K : Fin n := ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr hlt⟩
      let r : ℕ := i.val % k
      have hr : r ≤ k := (Nat.mod_lt i.val hk).le
      let α : MvPolynomial.PrincipalLattice 1 k := ⟨fun _ ↦ k - r, by simp⟩
      have hslack : MvPolynomial.barycentricSlack α = r := by
        rw [MvPolynomial.barycentricSlack_def, Fin.sum_univ_one]; dsimp [α]; omega
      refine ⟨K, α, Fin.ext ?_⟩
      dsimp [K, r]; rw [hslack, mul_comm (i.val / k) k, Nat.div_add_mod]
    · have hi_eq : i.val = n * k := by omega
      let K : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      let α : MvPolynomial.PrincipalLattice 1 k := ⟨0, by simp⟩
      have hslack : MvPolynomial.barycentricSlack α = k := by
        rw [MvPolynomial.barycentricSlack_def, Fin.sum_univ_one]; simp [α]
      refine ⟨K, α, Fin.ext ?_⟩; dsimp [K]; rw [hslack, hi_eq]
      calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
        _ = n * k := by rw [Nat.sub_add_cancel (NeZero.pos n)]

@[simp] theorem uniformIntervalLagrangeMesh_cell {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] (K : Fin n) : (uniformIntervalLagrangeMesh hh n k).cell K =
      SimplicialP1Mesh.euclideanIntervalSimplex
        (a := (K : ℝ) * h) (b := ((K : ℝ) + 1) * h) (by linarith) := by rfl
@[simp] theorem uniformIntervalLagrangeMesh_node {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] (i : Fin (n * k + 1)) :
    (uniformIntervalLagrangeMesh hh n k).node i =
      WithLp.toLp 2 ![(i : ℝ) * (h / (k : ℝ))] := by rfl

/-- Companion fine `P₁` submesh of `n * k` subintervals of width `h / k` sharing the global nodes
of `uniformIntervalLagrangeMesh hh n k`. -/
def uniformIntervalFineMesh {h : ℝ} (hh : 0 < h) (n k : ℕ) [NeZero n] [NeZero k] :
    SimplicialP1Mesh 1 (Fin (n * k)) (Fin (n * k + 1)) :=
  have : NeZero (n * k) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne k)⟩
  SimplicialP1Mesh.uniformIntervalMesh (h := h / (k : ℝ))
    (div_pos hh (Nat.cast_pos.mpr (NeZero.pos k))) (n * k)

@[simp] theorem uniformIntervalFineMesh_node_eq {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] :
    (uniformIntervalFineMesh hh n k).node = (uniformIntervalLagrangeMesh hh n k).node := by
  have : NeZero (n * k) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne k)⟩
  ext i : 1
  rw [uniformIntervalFineMesh, SimplicialP1Mesh.uniformIntervalMesh_node,
    uniformIntervalLagrangeMesh_node]
theorem uniformIntervalFineMesh_node_eq_P2 {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    (uniformIntervalFineMesh hh n 2).node = (uniformIntervalLagrangeMesh hh n 2).node :=
  uniformIntervalFineMesh_node_eq hh n 2
theorem uniformIntervalFineMesh_node_eq_P3 {h : ℝ} (hh : 0 < h) (n : ℕ) [NeZero n] :
    (uniformIntervalFineMesh hh n 3).node = (uniformIntervalLagrangeMesh hh n 3).node :=
  uniformIntervalFineMesh_node_eq hh n 3

@[simp] theorem uniformIntervalLagrangeMesh_cellVol {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] (K : Fin n) :
    (uniformIntervalLagrangeMesh hh n k).cellVol K = h := by
  rw [ConformingLagrangeMesh.cellVol_def, uniformIntervalLagrangeMesh_cell,
    SimplicialP1Mesh.volume_real_euclideanIntervalSimplex]; ring

@[simp] theorem uniformIntervalLagrangeMesh_minPatchVol {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] (i : Fin (n * k + 1)) :
    (uniformIntervalLagrangeMesh hh n k).minPatchVol i = h := by
  let M := uniformIntervalLagrangeMesh hh n k; rw [ConformingLagrangeMesh.minPatchVol_def]
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun K _ ↦
    (uniformIntervalLagrangeMesh_cellVol hh n k K).symm.le)
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (Finset.inf'_le _ hK).trans (uniformIntervalLagrangeMesh_cellVol hh n k K).le

@[simp] theorem uniformIntervalFineMesh_patchGradIndicator {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] (i : Fin (n * k + 1)) :
    patchGradIndicator (uniformIntervalFineMesh hh n k) i = (k : ℝ) / h := by
  have : NeZero (n * k) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne k)⟩
  rw [uniformIntervalFineMesh, SimplicialP1Mesh.uniformIntervalMesh_patchGradIndicator, inv_div]

theorem uniformIntervalFineMesh_lumpedMass_interior {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] {i : Fin (n * k + 1)} (hi0 : 0 < i.val) (hin : i.val < n * k) :
    (uniformIntervalFineMesh hh n k).lumpedMass i = h / (k : ℝ) := by
  have : NeZero (n * k) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne k)⟩
  exact SimplicialP1Mesh.uniformIntervalMesh_lumpedMass_interior
    (div_pos hh (Nat.cast_pos.mpr (NeZero.pos k))) (n * k) hi0 hin

private lemma mem_patchCells_uniformIntervalLagrangeMesh_iff {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] (i : Fin (n * k + 1)) (K : Fin n) :
    K ∈ (uniformIntervalLagrangeMesh hh n k).patchCells i ↔
      K.val * k ≤ i.val ∧ i.val ≤ (K.val + 1) * k := by
  rw [ConformingLagrangeMesh.mem_patchCells_iff]
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨hle, hge⟩ ↦ ?_⟩
  · have hv : K.val * k + MvPolynomial.barycentricSlack α = i.val := congrArg Fin.val hα
    have hα_le := MvPolynomial.barycentricSlack_le α; exact ⟨by omega, by nlinarith⟩
  · have hr : i.val - K.val * k ≤ k := by
      have : i.val ≤ K.val * k + k := by simpa [Nat.succ_mul] using hge
      omega
    let α : MvPolynomial.PrincipalLattice 1 k := ⟨fun _ ↦ k - (i.val - K.val * k), by simp⟩
    have hslack : MvPolynomial.barycentricSlack α = i.val - K.val * k := by
      rw [MvPolynomial.barycentricSlack_def, Fin.sum_univ_one]; dsimp [α]; omega
    refine ⟨α, Fin.ext ?_⟩
    change K.val * k + MvPolynomial.barycentricSlack α = i.val; rw [hslack]; omega

theorem uniformIntervalLagrangeMesh_nel_coarseInterior {h : ℝ} (hh : 0 < h) (n k : ℕ)
    [NeZero n] [NeZero k] {i : Fin (n * k + 1)} (hi0 : 0 < i.val) (hin : i.val < n * k)
    (hdiv : k ∣ i.val) : (uniformIntervalLagrangeMesh hh n k).nel i = 2 := by
  have hk : 0 < k := NeZero.pos k; obtain ⟨m, hm_eq⟩ := hdiv
  have hm_eq' : i.val = m * k := by rw [hm_eq, mul_comm]
  have hm0 : 0 < m := by nlinarith
  have hmn : m < n := (Nat.mul_lt_mul_right hk).mp (hm_eq' ▸ hin)
  let K₀ : Fin n := ⟨m - 1, by omega⟩; let K₁ : Fin n := ⟨m, hmn⟩
  have hset : (uniformIntervalLagrangeMesh hh n k).patchCells i = {K₀, K₁} := by
    ext K; rw [mem_patchCells_uniformIntervalLagrangeMesh_iff, Finset.mem_insert,
      Finset.mem_singleton, hm_eq', Nat.mul_le_mul_right_iff hk, Nat.mul_le_mul_right_iff hk]
    simp only [Fin.ext_iff, K₀, K₁]; omega
  have hne : K₀ ≠ K₁ := fun heq ↦ by have hv := congrArg Fin.val heq; dsimp [K₀, K₁] at hv; omega
  rw [ConformingLagrangeMesh.nel_def, hset, Finset.card_pair hne]

theorem uniformIntervalLagrangeMesh_nodalViscosityConst_coarseInterior {h : ℝ} (hh : 0 < h)
    (n k : ℕ) [NeZero n] [NeZero k] {i : Fin (n * k + 1)} (hi0 : 0 < i.val)
    (hin : i.val < n * k) (hdiv : k ∣ i.val) :
    (uniformIntervalLagrangeMesh hh n k).nodalViscosityConst i = 1 / (2 * h) := by
  rw [ConformingLagrangeMesh.nodalViscosityConst_eq_inv_gnAlpha,
    uniformIntervalLagrangeMesh_nel_coarseInterior hh n k hi0 hin hdiv,
    uniformIntervalLagrangeMesh_minPatchVol, gnAlpha_def]
  field_simp [hh.ne']; ring

theorem uniformIntervalLagrangeMesh_firstOrderNodalViscosity_coarseInterior {h : ℝ} (hh : 0 < h)
    (n k : ℕ) [NeZero n] [NeZero k] (lamMax : Fin (n * k + 1) → ℝ)
    {i : Fin (n * k + 1)} (hi0 : 0 < i.val) (hin : i.val < n * k) (hdiv : k ∣ i.val) :
    (uniformIntervalLagrangeMesh hh n k).firstOrderNodalViscosity
      (uniformIntervalFineMesh hh n k) lamMax i = (1 / 2 : ℝ) * lamMax i / h := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [ConformingLagrangeMesh.firstOrderNodalViscosity_def,
    uniformIntervalLagrangeMesh_nodalViscosityConst_coarseInterior hh n k hi0 hin hdiv,
    uniformIntervalFineMesh_lumpedMass_interior hh n k hi0 hin,
    uniformIntervalFineMesh_patchGradIndicator hh n k i]
  field_simp [hh.ne', hk0]

theorem uniformIntervalLagrangeMesh_firstOrderNodalViscosity_cellInterior {h : ℝ} (hh : 0 < h)
    (n k : ℕ) [NeZero n] [NeZero k] (lamMax : Fin (n * k + 1) → ℝ)
    {i : Fin (n * k + 1)} (hndiv : ¬ k ∣ i.val) :
    (uniformIntervalLagrangeMesh hh n k).nel i = 1 ∧
      (uniformIntervalLagrangeMesh hh n k).firstOrderNodalViscosity
        (uniformIntervalFineMesh hh n k) lamMax i = lamMax i / h := by
  have hk : 0 < k := NeZero.pos k
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hr0 : 0 < i.val % k := Nat.pos_of_ne_zero fun hm ↦ hndiv (Nat.dvd_of_mod_eq_zero hm)
  have hrk : i.val % k < k := Nat.mod_lt i.val hk
  have hdiv_mod := Nat.div_add_mod i.val k
  have hi0 : 0 < i.val := by omega
  have hin : i.val < n * k :=
    (Nat.lt_succ_iff.mp i.isLt).lt_or_eq.resolve_right fun heq ↦ hndiv ⟨n, by rw [heq, mul_comm]⟩
  let K₀ : Fin n := ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr hin⟩
  have hset : (uniformIntervalLagrangeMesh hh n k).patchCells i = {K₀} := by
    ext K; rw [mem_patchCells_uniformIntervalLagrangeMesh_iff, Finset.mem_singleton, Fin.ext_iff]
    dsimp [K₀]
    refine ⟨fun ⟨hle, hge⟩ ↦ ?_, fun hK ↦ by rw [hK]; exact ⟨by nlinarith, by nlinarith⟩⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt); nlinarith
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hgt); nlinarith
  have hnel : (uniformIntervalLagrangeMesh hh n k).nel i = 1 := by
    rw [ConformingLagrangeMesh.nel_def, hset, Finset.card_singleton]
  refine ⟨hnel, ?_⟩
  rw [ConformingLagrangeMesh.firstOrderNodalViscosity_def,
    ConformingLagrangeMesh.nodalViscosityConst_eq_inv_gnAlpha, hnel,
    uniformIntervalLagrangeMesh_minPatchVol, gnAlpha_def,
    uniformIntervalFineMesh_lumpedMass_interior hh n k hi0 hin,
    uniformIntervalFineMesh_patchGradIndicator hh n k i]
  field_simp [hh.ne', hk0]; ring

theorem uniformIntervalLagrangeMesh_firstOrderNodalViscosity_P2 {h : ℝ} (hh : 0 < h)
    (lamMax : Fin 5 → ℝ) :
    (uniformIntervalLagrangeMesh hh 2 2).firstOrderNodalViscosity
      (uniformIntervalFineMesh hh 2 2) lamMax ⟨2, by decide⟩ =
        (1 / 2 : ℝ) * lamMax ⟨2, by decide⟩ / h :=
  uniformIntervalLagrangeMesh_firstOrderNodalViscosity_coarseInterior hh 2 2 lamMax
    (by decide) (by decide) ⟨1, rfl⟩

theorem uniformIntervalLagrangeMesh_firstOrderNodalViscosity_P3 {h : ℝ} (hh : 0 < h)
    (lamMax : Fin 7 → ℝ) :
    (uniformIntervalLagrangeMesh hh 2 3).firstOrderNodalViscosity
      (uniformIntervalFineMesh hh 2 3) lamMax ⟨3, by decide⟩ =
        (1 / 2 : ℝ) * lamMax ⟨3, by decide⟩ / h :=
  uniformIntervalLagrangeMesh_firstOrderNodalViscosity_coarseInterior hh 2 3 lamMax
    (by decide) (by decide) ⟨1, rfl⟩

end

end Papers.arxiv_2404_09311
