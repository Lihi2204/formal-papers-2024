module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha,
   "Well-balanced convex limiting for finite element discretizations of steady
   convection-diffusion-reaction equations", arXiv:2401.03964 (v1),
   https://arxiv.org/abs/2401.03964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convection-Diffusion-Reaction Model Problem and Galerkin / Convective MCL Discretization

This module formalizes Sections 2 and 3 of Knobloch, Kuzmin, and Jha (`arXiv:2401.03964v1`):

1. **Steady convection-diffusion-reaction (CDR) boundary value problem (`CDRData`)**:
   $-\varepsilon \Delta u + \mathbf{v} \cdot \nabla u + c u = f$ in $\Omega \subset \mathbb{R}^d$
   with Dirichlet data $u = u_D$ on $\Gamma_D$.
2. **Conforming $P_1$ Lagrange finite element mesh and Galerkin system (`P1LagrangeMesh`)**:
   piecewise linear basis functions $\varphi_1, \dots, \varphi_{N_h}$ on a conforming simplicial
   mesh $\mathcal{T}_h$, interior nodes $1, \dots, M_h$, Dirichlet boundary nodes
   $M_h + 1, \dots, N_h$, diffusive/convective/reactive matrices $A^D, A^C, A^R$, load vector $b$,
   lumped reactive mass $a_i^R$, row-sum identities, and the rewritten Galerkin system.
3. **Artificial diffusion and convective monolithic convex limiting (MCL)**:
   graph Laplacian $D = (d_{ij})$, low-order bar states $\bar{u}_{ij}$, target antidiffusive
   fluxes $f_{ij}$, bar-state Galerkin equivalence, and the convective MCL limiter $f_{ij}^*$
   satisfying skew-symmetry and local discrete maximum principle bounds.

## Main declarations

* `Papers.arxiv_2401_03964.CDRData`, `Papers.arxiv_2401_03964.IsIntegrableCDRData`:
  continuous CDR problem data and integrability / sign admissibility hypotheses.
* `Papers.arxiv_2401_03964.P1LagrangeMesh`: conforming $P_1$ Lagrange finite element
  discretization on `FiniteElement.IsConformingMesh`.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.feApprox`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.diffMat`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.convMat`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.reacMat`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.loadVec`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.lumpedReac`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.IsGalerkinSolution`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.isGalerkinSolution_iff_lumped`:
  Galerkin matrices, load vector, and equivalent lumped-difference form.
* `Papers.arxiv_2401_03964.P1LagrangeMesh.artDiff`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.barState`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.targetFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.galerkin_lumped_iff_barState`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.convMCLFlux`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.convMCLFlux_skew`,
  `Papers.arxiv_2401_03964.P1LagrangeMesh.convMCLBarState_bounds`:
  artificial diffusion, bar states, target fluxes, and convective MCL limiter.

## Source correspondence

Corresponds to `AFC_Source_Terms.tex` (`arXiv:2401.03964v1`):
* Section 2 (`\label{sec:std_galerkin}`), `\label{bvp}`, `\label{eq:cdr_eqn}`, `\label{eq:cdr_dbc}`,
  `\label{uhdef}`, `\label{gal}`, `\label{eq:gal_eq}`, `\label{eq:gal_bc}`:
  `CDRData`, `IsIntegrableCDRData`, `P1LagrangeMesh`, `P1LagrangeMesh.feApprox`,
  `P1LagrangeMesh.diffMat`, `P1LagrangeMesh.convMat`, `P1LagrangeMesh.reacMat`,
  `P1LagrangeMesh.loadVec`, `P1LagrangeMesh.IsGalerkinSolution`.
* Section 3 (`\label{subsec:convective}`), `\label{galR}`, `\label{eq:ubar}`, `\label{gal:bar}`,
  `\label{MClimiter}`:
  `P1LagrangeMesh.lumpedReac`, `P1LagrangeMesh.isGalerkinSolution_iff_lumped`,
  `P1LagrangeMesh.artDiff`, `P1LagrangeMesh.barState`, `P1LagrangeMesh.targetFlux`,
  `P1LagrangeMesh.galerkin_lumped_iff_barState`, `P1LagrangeMesh.convMCLFlux`,
  `P1LagrangeMesh.convMCLFlux_skew`, `P1LagrangeMesh.convMCLBarState_bounds`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_03964

open Bornology Filter Function MeasureTheory Metric Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Steady Convection-Diffusion-Reaction Problem Data -/

section ProblemData

variable (d : ℕ)

/-- Problem data for the steady convection-diffusion-reaction boundary value problem
`-ε Δu + v ⋅ ∇u + c u = f` in `Ω`, `u = u_D` on `Γ_D`. -/
structure CDRData where
  /-- Constant diffusion coefficient `ε ≥ 0`. -/
  eps : ℝ
  /-- Velocity field `v : ℝ^d → ℝ^d`. -/
  vel : Euc[d] → Euc[d]
  /-- Nonnegative reaction coefficient `c : ℝ^d → ℝ`. -/
  reac : Euc[d] → ℝ
  /-- Source term `f : ℝ^d → ℝ`. -/
  src : Euc[d] → ℝ
  /-- Dirichlet boundary datum `u_D : ℝ^d → ℝ`. -/
  bc : Euc[d] → ℝ

/-- Sign and Bochner integrability admissibility conditions for `CDRData` on a domain `Ω`. -/
structure IsIntegrableCDRData {d : ℕ} (data : CDRData d) (Ω : Set Euc[d]) : Prop where
  /-- Nonnegativity of diffusion `ε ≥ 0`. -/
  eps_nonneg : 0 ≤ data.eps
  /-- Nonnegativity of reaction rate `c(x) ≥ 0` on `Ω`. -/
  reac_nonneg : ∀ x ∈ Ω, 0 ≤ data.reac x
  /-- Square-integrability of velocity field on `Ω` (ensuring `φ_i v ⋅ ∇_h φ_j` is integrable). -/
  vel_memLp : MemLp data.vel 2 (volume.restrict Ω)
  /-- Integrability of reaction coefficient on `Ω`. -/
  reac_integrableOn : IntegrableOn data.reac Ω volume
  /-- Integrability of source term on `Ω`. -/
  src_integrableOn : IntegrableOn data.src Ω volume

/-- Every tuple of data with `ε ≥ 0`, `c ≥ 0`, and functions continuous on `closure Ω` satisfies
`IsIntegrableCDRData` on any `(σ, Q)`-conforming mesh domain `Ω`. -/
theorem isIntegrableCDRData_of_continuousOn {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {data : CDRData d} (heps : 0 ≤ data.eps) (hc : ∀ x ∈ Ω, 0 ≤ data.reac x)
    (hv : ContinuousOn data.vel (closure Ω)) (hcr : ContinuousOn data.reac (closure Ω))
    (hf : ContinuousOn data.src (closure Ω)) : IsIntegrableCDRData data Ω where
  eps_nonneg := heps
  reac_nonneg := hc
  vel_memLp := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
    exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
      hmesh.isBounded hv).mono_exponent le_top
  reac_integrableOn := (hcr.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure
  src_integrableOn := (hf.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure

end ProblemData

/-! ### 2. Conforming `P₁` Lagrange Finite Element Mesh and Galerkin System -/

section P1Mesh

/-- Conforming `P₁` Lagrange finite element mesh on `Ω ⊆ ℝ^d` with `N` vertices (`0 .. M - 1`
interior, `M .. N - 1` Dirichlet boundary), nodal basis `φ_j`, adjacency neighborhoods `𝒩_i`,
and fictitious-node cells `K_j^i`. -/
structure P1LagrangeMesh {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (N M : ℕ) where
  /-- Interior node count `M ≤ N`. -/
  hMN : M ≤ N
  /-- Mesh vertex coordinates `x_i ∈ closure Ω`. -/
  node : Fin N → Euc[d]
  /-- `P₁` Lagrange basis functions `φ_j ∈ V_h`. -/
  basis : Fin N → FiniteElement.lagrangeSimplexSubmodule Ω mesh 1
  /-- Overlapping-support vertex neighborhood `𝒩_i`. -/
  nbr : Fin N → Finset (Fin N)
  /-- Mesh cell `K_j^i ∈ mesh` containing `x_i` and intersected by the ray from `x_i` through
  `x_i - x_j` (used to evaluate fictitious nodal values `u_j^i`). -/
  fictCell : Fin M → Fin N → MeshSimplex[d]
  /-- Every mesh vertex lies in `closure Ω`. -/
  node_mem_closure : ∀ i, node i ∈ closure Ω
  /-- Cardinal Lagrange Kronecker property `φ_j(x_i) = δ_{ij}`. -/
  basis_node : ∀ i j, (basis j : Euc[d] → ℝ) (node i) = if i = j then 1 else 0
  /-- Nonnegativity of `P₁` hat basis functions on `closure Ω`. -/
  basis_nonneg : ∀ j, ∀ x ∈ closure Ω, 0 ≤ (basis j : Euc[d] → ℝ) x
  /-- Partition of unity `∑_j φ_j(x) = 1` on `closure Ω`. -/
  sum_basis : ∀ x ∈ closure Ω, ∑ j : Fin N, (basis j : Euc[d] → ℝ) x = 1
  /-- Exact reproduction of affine functions `p` on `closure Ω`. -/
  affine_repro : ∀ (p : Euc[d] →ᵃ[ℝ] ℝ), ∀ x ∈ closure Ω,
    ∑ j : Fin N, p (node j) * (basis j : Euc[d] → ℝ) x = p x
  /-- Interior basis functions vanish on `frontier Ω`. -/
  basis_interior_zero_frontier : ∀ i : Fin M, ∀ x ∈ frontier Ω,
    (basis ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩ : Euc[d] → ℝ) x = 0
  /-- Symmetry of the overlapping-support neighborhood relation `j ∈ 𝒩_i ↔ i ∈ 𝒩_j`. -/
  nbr_symm : ∀ i j, j ∈ nbr i ↔ i ∈ nbr j
  /-- Every node belongs to its own neighborhood `i ∈ 𝒩_i`. -/
  self_mem_nbr : ∀ i, i ∈ nbr i
  /-- Every interior node has at least one distinct neighbor in `𝒩_i \ {i}`. -/
  nbr_nonempty_offDiag : ∀ i : Fin M,
    ((nbr ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩).erase ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩).Nonempty
  /-- Non-neighboring basis functions have disjoint supports on `closure Ω`. -/
  disjoint_support_of_notMem_nbr : ∀ i j, j ∉ nbr i →
    ∀ x ∈ closure Ω, (basis i : Euc[d] → ℝ) x = 0 ∨ (basis j : Euc[d] → ℝ) x = 0
  /-- Each fictitious-node cell `K_j^i` belongs to `mesh`. -/
  fictCell_mem : ∀ (i : Fin M) (j : Fin N),
    j ∈ (nbr ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩).erase ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩ →
    fictCell i j ∈ mesh
  /-- Each cell `K_j^i` contains `x_i` and meets `{x_i + θ (x_i - x_j) : θ > 0}`. -/
  fictCell_ray : ∀ (i : Fin M) (j : Fin N),
    j ∈ (nbr ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩).erase ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩ →
    node ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩ ∈ (fictCell i j).closedInterior ∧
      ∃ θ : ℝ, 0 < θ ∧
        node ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩ +
          θ • (node ⟨i.1, Nat.lt_of_lt_of_le i.2 hMN⟩ - node j) ∈ (fictCell i j).closedInterior

namespace P1LagrangeMesh

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {N M : ℕ}

/-- Embed an interior vertex index `i : Fin M` into `Fin N`. -/
def intIdx (m : P1LagrangeMesh hmesh N M) (i : Fin M) : Fin N :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 m.hMN⟩

/-- Off-diagonal neighborhood `𝒩_i \ {i}`. -/
def offDiagNbr (m : P1LagrangeMesh hmesh N M) (i : Fin N) : Finset (Fin N) :=
  (m.nbr i).erase i

@[simp, grind =]
theorem mem_offDiagNbr_iff (m : P1LagrangeMesh hmesh N M) {i j : Fin N} :
    j ∈ m.offDiagNbr i ↔ j ≠ i ∧ j ∈ m.nbr i :=
  Finset.mem_erase

theorem offDiagNbr_symm (m : P1LagrangeMesh hmesh N M) {i j : Fin N} :
    j ∈ m.offDiagNbr i ↔ i ∈ m.offDiagNbr j := by
  simp only [mem_offDiagNbr_iff, m.nbr_symm i j, ne_comm]

/-- Finite element approximation `u_h = ∑_{j=1}^{N_h} u_j φ_j ∈ V_h`. -/
def feApprox (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) :
    FiniteElement.lagrangeSimplexSubmodule Ω mesh 1 :=
  ∑ j : Fin N, u j • m.basis j

theorem feApprox_apply (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (x : Euc[d]) :
    (m.feApprox u : Euc[d] → ℝ) x = ∑ j : Fin N, u j * (m.basis j : Euc[d] → ℝ) x := by
  simp [feApprox, Finset.sum_apply, smul_eq_mul]

@[simp, grind =]
theorem feApprox_node (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin N) :
    (m.feApprox u : Euc[d] → ℝ) (m.node i) = u i := by
  rw [feApprox_apply]
  simp [m.basis_node]

/-- Diffusive Galerkin matrix `a_{ij}^D = ε ∫_Ω ∇_h φ_i ⋅ ∇_h φ_j dx`. -/
def diffMat (m : P1LagrangeMesh hmesh N M) (eps : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    eps * ∫ x in Ω, inner ℝ (FiniteElement.piecewiseGrad (m.basis i) x)
      (FiniteElement.piecewiseGrad (m.basis j) x)

/-- Convective Galerkin matrix `a_{ij}^C = ∫_Ω φ_i v ⋅ ∇_h φ_j dx`. -/
def convMat (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Ω, (m.basis i : Euc[d] → ℝ) x *
      inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.basis j) x)

/-- Reactive Galerkin matrix `a_{ij}^R = ∫_Ω c φ_i φ_j dx`. -/
def reacMat (m : P1LagrangeMesh hmesh N M) (reac : Euc[d] → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Ω, reac x * (m.basis i : Euc[d] → ℝ) x * (m.basis j : Euc[d] → ℝ) x

/-- Discretized source load vector `b_i = ∫_Ω φ_i f dx`. -/
def loadVec (m : P1LagrangeMesh hmesh N M) (src : Euc[d] → ℝ) (i : Fin N) : ℝ :=
  ∫ x in Ω, (m.basis i : Euc[d] → ℝ) x * src x

/-- Diagonal entry `a_i^R = ∑_{j ∈ 𝒩_i} a_{ij}^R` of the lumped reactive mass matrix. -/
def lumpedReac (m : P1LagrangeMesh hmesh N M) (reac : Euc[d] → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ m.nbr i, m.reacMat reac i j

/-- Standard Galerkin system `(A^D + A^C + A^R) u = b` at interior nodes `0 .. M - 1` and
Dirichlet boundary condition `u_i = u_D(x_i)` at boundary nodes `M .. N - 1`. -/
def IsGalerkinSolution (m : P1LagrangeMesh hmesh N M) (data : CDRData d) (u : Fin N → ℝ) : Prop :=
  (∀ i : Fin M,
    ∑ j : Fin N,
      (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
        m.reacMat data.reac (m.intIdx i) j) * u j =
      m.loadVec data.src (m.intIdx i)) ∧
  (∀ i : Fin N, M ≤ i.1 → u i = data.bc (m.node i))

/-! #### Matrix Symmetry, Support Locality, and Row-Sum Identities -/

theorem diffMat_symm (m : P1LagrangeMesh hmesh N M) (eps : ℝ) (i j : Fin N) :
    m.diffMat eps i j = m.diffMat eps j i := by
  simp only [diffMat, Matrix.of_apply]
  congr 1
  exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _

theorem reacMat_symm (m : P1LagrangeMesh hmesh N M) (reac : Euc[d] → ℝ) (i j : Fin N) :
    m.reacMat reac i j = m.reacMat reac j i := by
  simp only [reacMat, Matrix.of_apply]
  exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by ring

theorem reacMat_nonneg (m : P1LagrangeMesh hmesh N M) {reac : Euc[d] → ℝ}
    (hc : ∀ x ∈ Ω, 0 ≤ reac x) (i j : Fin N) :
    0 ≤ m.reacMat reac i j := by
  simp only [reacMat, Matrix.of_apply]
  refine setIntegral_nonneg hmesh.isOpen.measurableSet fun x hx ↦ ?_
  have hcl : x ∈ closure Ω := subset_closure hx
  exact mul_nonneg (mul_nonneg (hc x hx) (m.basis_nonneg i x hcl)) (m.basis_nonneg j x hcl)

theorem lumpedReac_nonneg (m : P1LagrangeMesh hmesh N M) {reac : Euc[d] → ℝ}
    (hc : ∀ x ∈ Ω, 0 ≤ reac x) (i : Fin N) :
    0 ≤ m.lumpedReac reac i :=
  Finset.sum_nonneg fun j _ ↦ m.reacMat_nonneg hc i j

theorem loadVec_nonneg (m : P1LagrangeMesh hmesh N M) {src : Euc[d] → ℝ}
    (hf : ∀ x ∈ Ω, 0 ≤ src x) (i : Fin N) :
    0 ≤ m.loadVec src i := by
  simp only [loadVec]
  refine setIntegral_nonneg hmesh.isOpen.measurableSet fun x hx ↦ ?_
  exact mul_nonneg (m.basis_nonneg i x (subset_closure hx)) (hf x hx)

theorem loadVec_nonpos (m : P1LagrangeMesh hmesh N M) {src : Euc[d] → ℝ}
    (hf : ∀ x ∈ Ω, src x ≤ 0) (i : Fin N) :
    m.loadVec src i ≤ 0 := by
  simp only [loadVec]
  rw [← neg_nonneg, ← integral_neg]
  refine setIntegral_nonneg hmesh.isOpen.measurableSet fun x hx ↦ ?_
  simp only [← mul_neg]
  exact mul_nonneg (m.basis_nonneg i x (subset_closure hx)) (neg_nonneg.mpr (hf x hx))

private lemma integrableOn_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact ha_int.add hI_int

private lemma setIntegral_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ I, f i x ∂μ) = ∑ i ∈ I, ∫ x in s, f i x ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
      have ha_int : IntegrableOn (f a) s μ := hf a (Finset.mem_insert_self a I)
      have hI_int : IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ :=
        integrableOn_finsetSum I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hI_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [NeZero d] in
private lemma integrableOn_inner_memLp {f g : Euc[d] → Euc[d]}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ inner ℝ (f x) (g x)) Ω volume := by
  have hpt : (fun x ↦ inner ℝ (f x) (g x)) =
      fun x ↦ ∑ c : Fin d, (f x).ofLp c * (g x).ofLp c := by
    ext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [mul_comm]
  rw [hpt]
  refine integrableOn_finsetSum Finset.univ fun c _ ↦ ?_
  exact FiniteElement.integrableOn_mul_of_memLp
    ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hf)
    ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hg)

/-- If `j ∉ 𝒩_i`, then on every simplex `T ∈ mesh` at least one of `φ_i|_T` or `φ_j|_T` vanishes. -/
theorem localPolyRep_zero_or_zero_of_notMem_nbr (m : P1LagrangeMesh hmesh N M)
    {i j : Fin N} (hij : j ∉ m.nbr i) {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    FiniteElement.localPolyRep hT (m.basis i) = 0 ∨
      FiniteElement.localPolyRep hT (m.basis j) = 0 := by
  by_cases hi : FiniteElement.localPolyRep hT (m.basis i) = 0
  · exact Or.inl hi
  · right
    have hcont_i : Continuous (FiniteElement.localPolyRep hT (m.basis i) : Euc[d] → ℝ) :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (FiniteElement.localPolyRep hT (m.basis i)).2).1.continuous
    have hex : ∃ x₀ ∈ interior T.closedInterior,
        (FiniteElement.localPolyRep hT (m.basis i) : Euc[d] → ℝ) x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcl_eq : EqOn (FiniteElement.localPolyRep hT (m.basis i) : Euc[d] → ℝ)
          0 T.closedInterior := by
        have hcl_sub := Set.EqOn.closure (s := interior T.closedInterior)
          (f := (FiniteElement.localPolyRep hT (m.basis i) : Euc[d] → ℝ))
          (g := (0 : Euc[d] → ℝ)) hall hcont_i continuous_const
        rwa [FiniteElement.closure_interior_closedInterior T] at hcl_sub
      exact hi (Subtype.ext (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
        (FiniteElement.nonempty_interior_closedInterior T)
        (FiniteElement.localPolyRep hT (m.basis i)).2 hcl_eq))
    obtain ⟨x₀, hx₀_int, hx₀_ne⟩ := hex
    let U := interior T.closedInterior ∩
      {x | (FiniteElement.localPolyRep hT (m.basis i) : Euc[d] → ℝ) x ≠ 0}
    have hU_open : IsOpen U := isOpen_interior.inter (isOpen_ne.preimage hcont_i)
    have hU_ne : (interior U).Nonempty := by
      rw [hU_open.interior_eq]
      exact ⟨x₀, hx₀_int, hx₀_ne⟩
    refine Subtype.ext (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hU_ne
      (FiniteElement.localPolyRep hT (m.basis j)).2 fun x hx ↦ ?_)
    have hx_cl : x ∈ closure Ω :=
      hmesh.closedInterior_subset_closure hT (interior_subset hx.1)
    have hpi : (m.basis i : Euc[d] → ℝ) x ≠ 0 := by
      rw [FiniteElement.eqOn_localPolyRep hT (m.basis i) (interior_subset hx.1)]
      exact hx.2
    have hpj : (m.basis j : Euc[d] → ℝ) x = 0 :=
      (m.disjoint_support_of_notMem_nbr i j hij x hx_cl).resolve_left hpi
    rw [← FiniteElement.eqOn_localPolyRep hT (m.basis j) (interior_subset hx.1)]
    exact hpj

theorem diffMat_eq_zero_of_notMem_nbr (m : P1LagrangeMesh hmesh N M)
    (eps : ℝ) {i j : Fin N} (hij : j ∉ m.nbr i) :
    m.diffMat eps i j = 0 := by
  simp only [diffMat, Matrix.of_apply]
  suffices h0 : ∫ x in Ω, inner ℝ (FiniteElement.piecewiseGrad (m.basis i) x)
      (FiniteElement.piecewiseGrad (m.basis j) x) = 0 by
    rw [h0, mul_zero]
  have hint : IntegrableOn (fun x ↦ inner ℝ (FiniteElement.piecewiseGrad (m.basis i) x)
      (FiniteElement.piecewiseGrad (m.basis j) x)) Ω volume :=
    integrableOn_inner_memLp
      (FiniteElement.memLp_piecewiseGrad hmesh (m.basis i))
      (FiniteElement.memLp_piecewiseGrad hmesh (m.basis j))
  rw [hmesh.setIntegral_eq_sum_closedInterior hint]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hae : (fun x ↦ inner ℝ (FiniteElement.piecewiseGrad (m.basis i) x)
      (FiniteElement.piecewiseGrad (m.basis j) x))
      =ᵐ[volume.restrict T.closedInterior] fun _ ↦ 0 := by
    rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
    dsimp only
    rw [hmesh.piecewiseGrad_eq_of_mem_interior hT (m.basis i) hx,
      hmesh.piecewiseGrad_eq_of_mem_interior hT (m.basis j) hx]
    rcases m.localPolyRep_zero_or_zero_of_notMem_nbr hij hT with h0 | h0
    · rw [h0]; simp [gradient]
    · rw [h0]; simp [gradient]
  rw [integral_congr_ae hae, integral_zero]

theorem convMat_eq_zero_of_notMem_nbr (m : P1LagrangeMesh hmesh N M)
    (vel : Euc[d] → Euc[d]) {i j : Fin N} (hij : j ∉ m.nbr i) :
    m.convMat vel i j = 0 := by
  simp only [convMat, Matrix.of_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  by_cases hbi : (m.basis i : Euc[d] → ℝ) x = 0
  · simp [hbi]
  · suffices hgj : FiniteElement.piecewiseGrad (m.basis j) x = 0 by simp [hgj]
    by_cases hmem : x ∈ ⋃ T ∈ mesh, interior T.closedInterior
    · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hmem
      rw [hmesh.piecewiseGrad_eq_of_mem_interior hT (m.basis j) hxT]
      rcases m.localPolyRep_zero_or_zero_of_notMem_nbr hij hT with h0 | h0
      · exfalso
        apply hbi
        rw [FiniteElement.eqOn_localPolyRep hT (m.basis i) (interior_subset hxT), h0]
        rfl
      · rw [h0]; simp [gradient]
    · exact FiniteElement.piecewiseGrad_eq_zero_of_notMem hmem

theorem reacMat_eq_zero_of_notMem_nbr (m : P1LagrangeMesh hmesh N M)
    (reac : Euc[d] → ℝ) {i j : Fin N} (hij : j ∉ m.nbr i) :
    m.reacMat reac i j = 0 := by
  simp only [reacMat, Matrix.of_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rcases m.disjoint_support_of_notMem_nbr i j hij x (subset_closure hx) with h0 | h0 <;>
    simp [h0]

/-- Partition of unity implies `∑_{j=1}^{N_h} ∇_h φ_j(x) = 0` everywhere on `ℝ^d`. -/
theorem sum_piecewiseGrad_eq_zero (m : P1LagrangeMesh hmesh N M) (x : Euc[d]) :
    ∑ j : Fin N, FiniteElement.piecewiseGrad (m.basis j) x = 0 := by
  have hlin : (∑ j : Fin N, FiniteElement.piecewiseGrad (m.basis j)) x =
      FiniteElement.piecewiseGrad (∑ j : Fin N, m.basis j) x := by
    rw [map_sum]
  rw [← Finset.sum_apply, hlin]
  by_cases hmem : x ∈ ⋃ T ∈ mesh, interior T.closedInterior
  · obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hmem
    rw [hmesh.piecewiseGrad_eq_of_mem_interior hT _ hxT]
    let e := (Module.finBasis ℝ Euc[d]).equivFun
    have hconst_mem : (fun _ : Euc[d] ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule Euc[d] 1 :=
      (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr
        ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
          (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1), fun _ ↦ by simp⟩
    have heq : FiniteElement.localPolyRep hT (∑ j : Fin N, m.basis j) =
        ⟨fun _ ↦ 1, hconst_mem⟩ := by
      refine FiniteElement.localPolyRep_eq_of_eqOn hT fun y hy ↦ ?_
      simp [Finset.sum_apply, m.sum_basis y (hmesh.closedInterior_subset_closure hT hy)]
    rw [heq]
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, inner_zero_left]
    change fderiv ℝ (fun _ : Euc[d] ↦ (1 : ℝ)) x v = 0
    simp
  · exact FiniteElement.piecewiseGrad_eq_zero_of_notMem hmem

/-- Zero row-sum property `∑_j a_{ij}^D = 0` of the discrete diffusion matrix `A^D`. -/
theorem sum_diffMat_row (m : P1LagrangeMesh hmesh N M) (eps : ℝ) (i : Fin N) :
    ∑ j : Fin N, m.diffMat eps i j = 0 := by
  simp only [diffMat, Matrix.of_apply, ← Finset.mul_sum]
  suffices hint0 : ∑ j : Fin N, ∫ x in Ω, inner ℝ (FiniteElement.piecewiseGrad (m.basis i) x)
      (FiniteElement.piecewiseGrad (m.basis j) x) = 0 by
    rw [hint0, mul_zero]
  have hint : ∀ j : Fin N, IntegrableOn (fun x ↦
      inner ℝ (FiniteElement.piecewiseGrad (m.basis i) x)
        (FiniteElement.piecewiseGrad (m.basis j) x)) Ω volume := fun j ↦
    integrableOn_inner_memLp
      (FiniteElement.memLp_piecewiseGrad hmesh (m.basis i))
      (FiniteElement.memLp_piecewiseGrad hmesh (m.basis j))
  rw [← setIntegral_finsetSum Finset.univ (fun j _ ↦ hint j)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  simp_rw [← inner_sum, m.sum_piecewiseGrad_eq_zero x, inner_zero_right]

/-- Integrability of the convective Galerkin integrand `φ_i (v ⋅ ∇_h φ_j)` on `Ω`. -/
theorem integrableOn_convIntegrand (m : P1LagrangeMesh hmesh N M) {vel : Euc[d] → Euc[d]}
    (hvel : MemLp vel 2 (volume.restrict Ω)) (i j : Fin N) :
    IntegrableOn (fun x ↦ (m.basis i : Euc[d] → ℝ) x *
      inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.basis j) x)) Ω volume := by
  obtain ⟨C, hC⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn (m.basis i).2.1
  have hinner : IntegrableOn (fun x ↦
      inner ℝ (vel x) (FiniteElement.piecewiseGrad (m.basis j) x)) Ω volume :=
    integrableOn_inner_memLp hvel (FiniteElement.memLp_piecewiseGrad hmesh (m.basis j))
  have hmeas : AEStronglyMeasurable (fun x ↦ (m.basis i : Euc[d] → ℝ) x) (volume.restrict Ω) :=
    ((m.basis i).2.1.mono subset_closure).aestronglyMeasurable hmesh.isOpen.measurableSet
  refine (hinner.norm.const_mul C).mono' (hmeas.mul hinner.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hmesh.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (abs_nonneg _)

/-- Zero row-sum property `∑_j a_{ij}^C = 0` of the discrete convection matrix `A^C`. -/
theorem sum_convMat_row (m : P1LagrangeMesh hmesh N M) {vel : Euc[d] → Euc[d]}
    (hvel : MemLp vel 2 (volume.restrict Ω)) (i : Fin N) :
    ∑ j : Fin N, m.convMat vel i j = 0 := by
  simp only [convMat, Matrix.of_apply]
  rw [← setIntegral_finsetSum Finset.univ
    (fun j _ ↦ m.integrableOn_convIntegrand hvel i j)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  simp_rw [← Finset.mul_sum, ← inner_sum, m.sum_piecewiseGrad_eq_zero x, inner_zero_right, mul_zero]

/-- Equivalence between the Galerkin linear equation `\eqref{eq:gal_eq}` and the lumped-reactive
difference form `\eqref{galR}`:
`a_i^R u_i + ∑_{j ∈ 𝒩_i \ {i}} (a_{ij}^D + a_{ij}^C + a_{ij}^R)(u_j - u_i) = b_i`. -/
theorem galerkin_row_iff_lumped (m : P1LagrangeMesh hmesh N M) (data : CDRData d)
    (hvel : MemLp data.vel 2 (volume.restrict Ω)) (u : Fin N → ℝ) (i : Fin N) :
    (∑ j : Fin N,
      (m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j) * u j =
      m.loadVec data.src i) ↔
    (m.lumpedReac data.reac i * u i +
      ∑ j ∈ m.offDiagNbr i,
        (m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j) *
          (u j - u i) =
      m.loadVec data.src i) := by
  suffices hrel :
      ∑ j : Fin N,
        (m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j) * u j =
      m.lumpedReac data.reac i * u i +
        ∑ j ∈ m.offDiagNbr i,
          (m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j) *
            (u j - u i) by
    rw [hrel]
  let a : Fin N → ℝ := fun j ↦
    m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j
  have hsub_nbr : ∑ j : Fin N, a j * u j = ∑ j ∈ m.nbr i, a j * u j := by
    rw [← Finset.sum_subset (Finset.subset_univ (m.nbr i))]
    intro j _ hj
    simp [a, m.diffMat_eq_zero_of_notMem_nbr data.eps hj,
      m.convMat_eq_zero_of_notMem_nbr data.vel hj,
      m.reacMat_eq_zero_of_notMem_nbr data.reac hj]
  have hsum_a : ∑ j ∈ m.nbr i, a j = m.lumpedReac data.reac i := by
    simp only [a, Finset.sum_add_distrib, lumpedReac]
    have hD : ∑ j ∈ m.nbr i, m.diffMat data.eps i j = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ (m.nbr i))
        (fun j _ hj ↦ m.diffMat_eq_zero_of_notMem_nbr data.eps hj)]
      exact m.sum_diffMat_row data.eps i
    have hC : ∑ j ∈ m.nbr i, m.convMat data.vel i j = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ (m.nbr i))
        (fun j _ hj ↦ m.convMat_eq_zero_of_notMem_nbr data.vel hj)]
      exact m.sum_convMat_row hvel i
    linarith
  change ∑ j : Fin N, a j * u j =
    m.lumpedReac data.reac i * u i + ∑ j ∈ (m.nbr i).erase i, a j * (u j - u i)
  rw [hsub_nbr, ← hsum_a]
  have hsplit1 := Finset.add_sum_erase (m.nbr i) (fun j ↦ a j * u j) (m.self_mem_nbr i)
  have hsplit2 := Finset.add_sum_erase (m.nbr i) a (m.self_mem_nbr i)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← hsplit1, ← hsplit2]
  ring

/-- Equivalence between `IsGalerkinSolution` (`\label{gal}`) and the lumped-difference system
(`\label{galR}` + `\label{eq:gal_bc}`). -/
theorem isGalerkinSolution_iff_lumped (m : P1LagrangeMesh hmesh N M) {data : CDRData d}
    (hdata : IsIntegrableCDRData data Ω) (u : Fin N → ℝ) :
    m.IsGalerkinSolution data u ↔
      (∀ i : Fin M,
        m.lumpedReac data.reac (m.intIdx i) * u (m.intIdx i) +
          ∑ j ∈ m.offDiagNbr (m.intIdx i),
            (m.diffMat data.eps (m.intIdx i) j + m.convMat data.vel (m.intIdx i) j +
              m.reacMat data.reac (m.intIdx i) j) * (u j - u (m.intIdx i)) =
          m.loadVec data.src (m.intIdx i)) ∧
      (∀ i : Fin N, M ≤ i.1 → u i = data.bc (m.node i)) := by
  simp only [IsGalerkinSolution, m.galerkin_row_iff_lumped data hdata.vel_memLp u]

/-! ### 3. Artificial Diffusion and Convective Monolithic Convex Limiting -/

/-- Artificial diffusion (graph Laplacian) matrix `D = (d_{ij})` with parameter `δ > 0`:
`d_{ij} = max{|a_{ij}^C|, δ h^{d-1}, |a_{ji}^C|}` for `j ∈ 𝒩_i \ {i}`, `0` for `j ∉ 𝒩_i`,
and `d_{ii} = -∑_{k ∈ 𝒩_i \ {i}} d_{ik}`. -/
def artDiff (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (δ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j ∈ m.offDiagNbr i then
      max |m.convMat vel i j| (max (δ * (FiniteElement.simplexMeshDiam mesh) ^ (d - 1))
        |m.convMat vel j i|)
    else if j = i then
      -∑ k ∈ m.offDiagNbr i,
        max |m.convMat vel i k| (max (δ * (FiniteElement.simplexMeshDiam mesh) ^ (d - 1))
          |m.convMat vel k i|)
    else 0

theorem artDiff_offDiag_apply (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (δ : ℝ)
    {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    m.artDiff vel δ i j =
      max |m.convMat vel i j| (max (δ * (FiniteElement.simplexMeshDiam mesh) ^ (d - 1))
        |m.convMat vel j i|) := by
  simp only [artDiff, Matrix.of_apply, hij, ↓reduceIte]

theorem artDiff_symm (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (δ : ℝ)
    (i j : Fin N) :
    m.artDiff vel δ i j = m.artDiff vel δ j i := by
  by_cases hji : j ∈ m.offDiagNbr i
  · have hij : i ∈ m.offDiagNbr j := (m.offDiagNbr_symm).mp hji
    rw [m.artDiff_offDiag_apply vel δ hji, m.artDiff_offDiag_apply vel δ hij]
    ac_rfl
  · have hij : i ∉ m.offDiagNbr j := fun h ↦ hji (m.offDiagNbr_symm.mpr h)
    by_cases heq : j = i
    · subst heq; rfl
    · have heq' : i ≠ j := Ne.symm heq
      simp only [artDiff, Matrix.of_apply, hji, hij, heq, heq', ↓reduceIte]

theorem artDiff_offDiag_pos (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) {δ : ℝ}
    (hδ : 0 < δ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    0 < m.artDiff vel δ i j := by
  rw [m.artDiff_offDiag_apply vel δ hij]
  have hh : 0 < FiniteElement.simplexMeshDiam mesh := hmesh.simplexMeshDiam_pos
  have hterm : 0 < δ * (FiniteElement.simplexMeshDiam mesh) ^ (d - 1) :=
    mul_pos hδ (pow_pos hh (d - 1))
  exact lt_of_lt_of_le hterm (le_trans (le_max_left _ _) (le_max_right _ _))

theorem abs_convMat_le_artDiff (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (δ : ℝ)
    {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    |m.convMat vel i j| ≤ m.artDiff vel δ i j := by
  rw [m.artDiff_offDiag_apply vel δ hij]
  exact le_max_left _ _

/-- Low-order auxiliary bar state
`ū_{ij} = (u_j + u_i) / 2 - a_{ij}^C (u_j - u_i) / (2 d_{ij})`. -/
def barState (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (δ : ℝ) (u : Fin N → ℝ)
    (i j : Fin N) : ℝ :=
  (u j + u i) / 2 - m.convMat vel i j * (u j - u i) / (2 * m.artDiff vel δ i j)

/-- Target antidiffusive convective-reactive flux `f_{ij} = (d_{ij} + a_{ij}^R)(u_i - u_j)`. -/
def targetFlux (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (reac : Euc[d] → ℝ)
    (δ : ℝ) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (m.artDiff vel δ i j + m.reacMat reac i j) * (u i - u j)

theorem targetFlux_skew (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d])
    (reac : Euc[d] → ℝ) (δ : ℝ) (u : Fin N → ℝ) (i j : Fin N) :
    m.targetFlux vel reac δ u i j = -m.targetFlux vel reac δ u j i := by
  simp only [targetFlux, m.artDiff_symm vel δ i j, m.reacMat_symm reac i j]
  ring

/-- Convex-combination bounds `min(u_i, u_j) ≤ ū_{ij} ≤ max(u_i, u_j)` for the low-order bar state
when `δ > 0` and `j ∈ 𝒩_i \ {i}`. -/
theorem barState_mem_Icc (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) {i j : Fin N} (hij : j ∈ m.offDiagNbr i) :
    min (u i) (u j) ≤ m.barState vel δ u i j ∧ m.barState vel δ u i j ≤ max (u i) (u j) := by
  have hd : 0 < m.artDiff vel δ i j := m.artDiff_offDiag_pos vel hδ hij
  have habs : |m.convMat vel i j| ≤ m.artDiff vel δ i j := m.abs_convMat_le_artDiff vel δ hij
  have hle : -m.artDiff vel δ i j ≤ m.convMat vel i j ∧ m.convMat vel i j ≤ m.artDiff vel δ i j :=
    abs_le.mp habs
  have h2d : (2 * m.artDiff vel δ i j) ≠ 0 := by linarith
  have hid : m.barState vel δ u i j =
      ((m.artDiff vel δ i j + m.convMat vel i j) * u i +
        (m.artDiff vel δ i j - m.convMat vel i j) * u j) / (2 * m.artDiff vel δ i j) := by
    simp only [barState]
    field_simp
    ring
  rw [hid]
  have hw1 : 0 ≤ m.artDiff vel δ i j + m.convMat vel i j := by linarith [hle.1]
  have hw2 : 0 ≤ m.artDiff vel δ i j - m.convMat vel i j := by linarith [hle.2]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    calc min (u i) (u j) * (2 * m.artDiff vel δ i j)
        = (m.artDiff vel δ i j + m.convMat vel i j) * min (u i) (u j) +
            (m.artDiff vel δ i j - m.convMat vel i j) * min (u i) (u j) := by ring
      _ ≤ (m.artDiff vel δ i j + m.convMat vel i j) * u i +
            (m.artDiff vel δ i j - m.convMat vel i j) * u j :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw1)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hw2)
  · rw [div_le_iff₀ (by linarith)]
    calc (m.artDiff vel δ i j + m.convMat vel i j) * u i +
          (m.artDiff vel δ i j - m.convMat vel i j) * u j
        ≤ (m.artDiff vel δ i j + m.convMat vel i j) * max (u i) (u j) +
            (m.artDiff vel δ i j - m.convMat vel i j) * max (u i) (u j) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hw2)
      _ = max (u i) (u j) * (2 * m.artDiff vel δ i j) := by ring

/-- Algebraic identity equating the lumped Galerkin residual (`\label{galR}`) with the low-order
bar-state and antidiffusive flux decomposition (`\label{gal:bar}`):
`a_i^R u_i - ∑_{j ∈ 𝒩_i \ {i}} [2 d_{ij} (ū_{ij} - u_i) + f_{ij} - a_{ij}^D (u_j - u_i)] = b_i`.
-/
theorem galerkin_lumped_iff_barState (m : P1LagrangeMesh hmesh N M) (data : CDRData d) {δ : ℝ}
    (hδ : 0 < δ) (u : Fin N → ℝ) (i : Fin N) :
    (m.lumpedReac data.reac i * u i +
      ∑ j ∈ m.offDiagNbr i,
        (m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j) *
          (u j - u i) =
      m.loadVec data.src i) ↔
    (m.lumpedReac data.reac i * u i -
      ∑ j ∈ m.offDiagNbr i,
        (2 * m.artDiff data.vel δ i j * (m.barState data.vel δ u i j - u i) +
          m.targetFlux data.vel data.reac δ u i j -
          m.diffMat data.eps i j * (u j - u i)) =
      m.loadVec data.src i) := by
  suffices hterm : ∀ j ∈ m.offDiagNbr i,
      -(2 * m.artDiff data.vel δ i j * (m.barState data.vel δ u i j - u i) +
        m.targetFlux data.vel data.reac δ u i j -
        m.diffMat data.eps i j * (u j - u i)) =
      (m.diffMat data.eps i j + m.convMat data.vel i j + m.reacMat data.reac i j) *
        (u j - u i) by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm]
  intro j hij
  have hd : m.artDiff data.vel δ i j ≠ 0 := (m.artDiff_offDiag_pos data.vel hδ hij).ne'
  simp only [barState, targetFlux]
  field_simp
  ring

/-- Local nodal minimum `u_i^{min} = min_{j ∈ 𝒩_i} u_j`. -/
def localMin (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  (m.nbr i).inf' ⟨i, m.self_mem_nbr i⟩ u

/-- Local nodal maximum `u_i^{max} = max_{j ∈ 𝒩_i} u_j`. -/
def localMax (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  (m.nbr i).sup' ⟨i, m.self_mem_nbr i⟩ u

theorem localMin_le_self (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin N) :
    m.localMin u i ≤ u i :=
  Finset.inf'_le u (m.self_mem_nbr i)

theorem self_le_localMax (m : P1LagrangeMesh hmesh N M) (u : Fin N → ℝ) (i : Fin N) :
    u i ≤ m.localMax u i :=
  Finset.le_sup' u (m.self_mem_nbr i)

/-- Convective monolithic convex limiter (MCL) flux `f_{ij}^*` (`\label{MClimiter}`). -/
def convMCLFlux (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d]) (reac : Euc[d] → ℝ)
    (δ : ℝ) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  let fij := m.targetFlux vel reac δ u i j
  let dij := m.artDiff vel δ i j
  if 0 < fij then
    min fij (min (2 * dij * (m.localMax u i - m.barState vel δ u i j))
      (2 * dij * (m.barState vel δ u j i - m.localMin u j)))
  else if fij = 0 then 0
  else
    max fij (max (2 * dij * (m.localMin u i - m.barState vel δ u i j))
      (2 * dij * (m.barState vel δ u j i - m.localMax u j)))

theorem convMCLFlux_skew (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d])
    (reac : Euc[d] → ℝ) (δ : ℝ) (u : Fin N → ℝ) (i j : Fin N) :
    m.convMCLFlux vel reac δ u i j = -m.convMCLFlux vel reac δ u j i := by
  have hf : m.targetFlux vel reac δ u j i = -m.targetFlux vel reac δ u i j :=
    m.targetFlux_skew vel reac δ u j i
  have hd : m.artDiff vel δ j i = m.artDiff vel δ i j := m.artDiff_symm vel δ j i
  simp only [convMCLFlux]
  rw [hf, hd]
  have hneg_min : ∀ a b : ℝ, -min a b = max (-a) (-b) :=
    fun a b ↦ by rw [max_neg_neg]
  have hneg_max : ∀ a b : ℝ, -max a b = min (-a) (-b) :=
    fun a b ↦ by rw [min_neg_neg]
  rcases lt_trichotomy (m.targetFlux vel reac δ u i j) 0 with hneg | hzero | hpos
  · have h1 : ¬0 < m.targetFlux vel reac δ u i j := not_lt.mpr hneg.le
    have h2 : m.targetFlux vel reac δ u i j ≠ 0 := hneg.ne
    have h3 : 0 < -m.targetFlux vel reac δ u i j := neg_pos.mpr hneg
    simp only [h1, h2, h3, ↓reduceIte]
    rw [hneg_min, hneg_min, neg_neg]
    congr 1
    rw [max_comm]
    congr 1 <;> ring
  · simp [hzero]
  · have h1 : ¬0 < -m.targetFlux vel reac δ u i j := by linarith
    have h2 : -m.targetFlux vel reac δ u i j ≠ 0 := by linarith
    simp only [hpos, h1, h2, ↓reduceIte]
    rw [hneg_max, hneg_max, neg_neg]
    congr 1
    rw [min_comm]
    congr 1 <;> ring

/-- Local discrete maximum principle bounds
`u_i^{min} ≤ ū_{ij} + f_{ij}^* / (2 d_{ij}) ≤ u_i^{max}`
for the convective MCL intermediate state when `δ > 0` and `j ∈ 𝒩_i \ {i}`. -/
theorem convMCLBarState_bounds (m : P1LagrangeMesh hmesh N M) (vel : Euc[d] → Euc[d])
    (reac : Euc[d] → ℝ) {δ : ℝ} (hδ : 0 < δ) (u : Fin N → ℝ) {i j : Fin N}
    (hij : j ∈ m.offDiagNbr i) :
    m.localMin u i ≤
        m.barState vel δ u i j + m.convMCLFlux vel reac δ u i j / (2 * m.artDiff vel δ i j) ∧
      m.barState vel δ u i j + m.convMCLFlux vel reac δ u i j / (2 * m.artDiff vel δ i j) ≤
        m.localMax u i := by
  have hd : 0 < m.artDiff vel δ i j := m.artDiff_offDiag_pos vel hδ hij
  have h2d : 0 < 2 * m.artDiff vel δ i j := by linarith
  have hbar := m.barState_mem_Icc vel hδ u hij
  have hmin_i : m.localMin u i ≤ min (u i) (u j) :=
    le_min (m.localMin_le_self u i) (Finset.inf'_le u (m.mem_offDiagNbr_iff.mp hij).2)
  have hmax_i : max (u i) (u j) ≤ m.localMax u i :=
    max_le (m.self_le_localMax u i) (Finset.le_sup' u (m.mem_offDiagNbr_iff.mp hij).2)
  have hbar_lo : m.localMin u i ≤ m.barState vel δ u i j := hmin_i.trans hbar.1
  have hbar_hi : m.barState vel δ u i j ≤ m.localMax u i := hbar.2.trans hmax_i
  simp only [convMCLFlux]
  split_ifs with hpos hzero
  · have hnonneg : 0 ≤ min (m.targetFlux vel reac δ u i j)
        (min (2 * m.artDiff vel δ i j * (m.localMax u i - m.barState vel δ u i j))
          (2 * m.artDiff vel δ i j * (m.barState vel δ u j i - m.localMin u j))) := by
      refine le_min hpos.le (le_min ?_ ?_)
      · exact mul_nonneg h2d.le (sub_nonneg.mpr hbar_hi)
      · have hji : i ∈ m.offDiagNbr j := m.offDiagNbr_symm.mp hij
        have hbar_ji := m.barState_mem_Icc vel hδ u hji
        have hmin_j : m.localMin u j ≤ min (u j) (u i) :=
          le_min (m.localMin_le_self u j) (Finset.inf'_le u (m.mem_offDiagNbr_iff.mp hji).2)
        exact mul_nonneg h2d.le (sub_nonneg.mpr (hmin_j.trans hbar_ji.1))
    constructor
    · exact le_add_of_le_of_nonneg hbar_lo (div_nonneg hnonneg h2d.le)
    · have hle : min (m.targetFlux vel reac δ u i j)
          (min (2 * m.artDiff vel δ i j * (m.localMax u i - m.barState vel δ u i j))
            (2 * m.artDiff vel δ i j * (m.barState vel δ u j i - m.localMin u j))) ≤
          2 * m.artDiff vel δ i j * (m.localMax u i - m.barState vel δ u i j) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hdiv : min (m.targetFlux vel reac δ u i j)
          (min (2 * m.artDiff vel δ i j * (m.localMax u i - m.barState vel δ u i j))
            (2 * m.artDiff vel δ i j * (m.barState vel δ u j i - m.localMin u j))) /
          (2 * m.artDiff vel δ i j) ≤ m.localMax u i - m.barState vel δ u i j :=
        (div_le_iff₀ h2d).mpr (by linarith)
      linarith
  · simp [hbar_lo, hbar_hi]
  · have hneg : m.targetFlux vel reac δ u i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
    have hnonpos : max (m.targetFlux vel reac δ u i j)
        (max (2 * m.artDiff vel δ i j * (m.localMin u i - m.barState vel δ u i j))
          (2 * m.artDiff vel δ i j * (m.barState vel δ u j i - m.localMax u j))) ≤ 0 := by
      refine max_le hneg.le (max_le ?_ ?_)
      · exact mul_nonpos_of_nonneg_of_nonpos h2d.le (sub_nonpos.mpr hbar_lo)
      · have hji : i ∈ m.offDiagNbr j := m.offDiagNbr_symm.mp hij
        have hbar_ji := m.barState_mem_Icc vel hδ u hji
        have hmax_j : max (u j) (u i) ≤ m.localMax u j :=
          max_le (m.self_le_localMax u j) (Finset.le_sup' u (m.mem_offDiagNbr_iff.mp hji).2)
        exact mul_nonpos_of_nonneg_of_nonpos h2d.le (sub_nonpos.mpr (hbar_ji.2.trans hmax_j))
    constructor
    · have hge : 2 * m.artDiff vel δ i j * (m.localMin u i - m.barState vel δ u i j) ≤
          max (m.targetFlux vel reac δ u i j)
            (max (2 * m.artDiff vel δ i j * (m.localMin u i - m.barState vel δ u i j))
              (2 * m.artDiff vel δ i j * (m.barState vel δ u j i - m.localMax u j))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hdiv : m.localMin u i - m.barState vel δ u i j ≤
          max (m.targetFlux vel reac δ u i j)
            (max (2 * m.artDiff vel δ i j * (m.localMin u i - m.barState vel δ u i j))
              (2 * m.artDiff vel δ i j * (m.barState vel δ u j i - m.localMax u j))) /
            (2 * m.artDiff vel δ i j) :=
        (le_div_iff₀ h2d).mpr (by linarith)
      linarith
    · exact add_le_of_le_of_nonpos hbar_hi (div_nonpos_of_nonpos_of_nonneg hnonpos h2d.le)

end P1LagrangeMesh

end P1Mesh

end Papers.arxiv_2401_03964
